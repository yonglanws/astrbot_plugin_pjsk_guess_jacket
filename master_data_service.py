"""歌曲题库数据服务（学习 PJSK Wordle 的 master 自动同步机制）。

数据来源与职责：
- 日服题库: https://github.com/Team-Haruki/haruki-sekai-master   (master/musics.json)
- 国服题库: https://github.com/Team-Haruki/haruki-sekai-sc-master (master/musics.json)
- 歌曲中文译名: https://translation.exmeaning.com/files/translation/music.json （Moesekai 同款翻译源）
- 歌曲别名:     https://moe.exmeaning.com/data/music_alias/music_aliases.json （Moesekai 同款别名源）

拉取策略：优先 raw.githubusercontent.com（不占 GitHub API 匿名配额），失败后
回退 GitHub Contents API（base64 / raw 媒体类型）与 jsDelivr。
非 GitHub 托管的翻译/别名直接从其官方源拉取。

为节省流量：每次周期检查先拉取很小的 current_version.json，若 dataVersion 没有变化
（新歌曲只会随游戏数据版本更新上架），则跳过 musics.json 重新下载；
翻译/别名数据属于社区日常维护，每次周期检查都按间隔刷新。

所有文件持久化在 plugin_data 目录，每 24 小时自动更新一次；
基于原始数据构建派生题库 derived.json（含中文名/别名），游戏运行时只读派生题库。
"""

from __future__ import annotations

import asyncio
import base64
import gc
import json
import os
import random
import threading
import time
import uuid
from datetime import datetime
from pathlib import Path

import aiohttp


def _atomic_write_text(path: Path, text: str) -> None:
    """使用唯一临时文件原子落盘，避免多插件并发写共享目录碰撞，失败时清理临时文件。"""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(
        f".{path.name}.{os.getpid()}.{threading.get_ident()}.{uuid.uuid4().hex[:8]}.tmp"
    )
    try:
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(path)
    except BaseException:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _decode_json_bytes(raw: bytes) -> object:
    return json.loads(raw.decode("utf-8"))


def _decode_base64_json(content: str) -> object:
    return json.loads(base64.b64decode(content))


def _sanitize_single_line(text: object) -> str:
    return " ".join(str(text or "").split())


try:  # 在 AstrBot 内使用其 logger，脱离 AstrBot（单测）时退回标准 logging
    from astrbot.api import logger
except ImportError:  # pragma: no cover
    import logging

    logger = logging.getLogger("astrbot_plugin_pjsk_guess_jacket")

SERVER_JP = "jp"
SERVER_SC = "sc"
SERVER_LABELS = {SERVER_JP: "日服", SERVER_SC: "国服"}

_SERVER_FILES = {
    SERVER_JP: [
        ("master/musics.json", "musics.json"),
        ("versions/current_version.json", "current_version.json"),
    ],
    SERVER_SC: [
        ("master/musics.json", "musics.json"),
        ("versions/current_version.json", "current_version.json"),
    ],
}

_GITHUB_REPOS = {
    SERVER_JP: "Team-Haruki/haruki-sekai-master",
    SERVER_SC: "Team-Haruki/haruki-sekai-sc-master",
}
_GITHUB_BRANCH = "main"

# 派生题库构建规则版本：规则变更时 +1，启动时用本地原始文件离线重建
DERIVED_RULE = 1

_EXTRA_SOURCES = {
    "translation": "https://translation.exmeaning.com/files/translation/music.json",
    "alias": "https://moe.exmeaning.com/data/music_alias/music_aliases.json",
}

_HARUKI_ALIAS_API_TPL = "https://neo-api.haruki.seiunx.com/api/bot/v2/pjsk/alias/music/{id}"

_JSDELIVR_TPL = "https://cdn.jsdelivr.net/gh/{repo}@{branch}/{path}"
# raw.githubusercontent.com 不占 GitHub API 的匿名配额（60 次/小时/IP），优先用它
_RAW_GITHUB_TPL = "https://raw.githubusercontent.com/{repo}/{branch}/{path}"


class MasterDataService:
    """歌曲题库下载、缓存、派生与查询。"""

    def __init__(
        self,
        data_dir: Path,
        update_interval_hours: int = 24,
        request_timeout: int = 90,
        shared_cache_dir: Path | str | None = None,
        startup_delay: float | None = None,
    ):
        self.data_dir = Path(data_dir)
        self.music_dir = self.data_dir / "musicdata"
        self.music_dir.mkdir(parents=True, exist_ok=True)
        self.update_interval_hours = max(1, int(update_interval_hours))
        self.request_timeout = request_timeout
        raw_shared = str(shared_cache_dir or "").strip()
        self.shared_cache_dir: Path | None = Path(raw_shared) if raw_shared else None
        self.startup_delay: float | None = startup_delay

        self.meta_path = self.music_dir / "meta.json"
        self.meta: dict = {}

        self.songs: dict[str, list[dict]] = {SERVER_JP: [], SERVER_SC: []}
        # 翻译/别名属于两服共用的补充数据
        self.cn_by_title: dict[str, str] = {}
        self.alias_by_id: dict[int, list[str]] = {}
        self.alias_by_title: dict[str, list[str]] = {}

        self._fetch_lock = asyncio.Lock()
        self._session: aiohttp.ClientSession | None = None
        self._update_task: asyncio.Task | None = None
        self._callback_tasks: set[asyncio.Task] = set()
        self._stopping = False
        # 题库更新后的回调（由插件主流程注入，用于刷新匹配数据）
        self.on_songs_updated = None

    # ---------- 路径辅助 ----------

    def _server_dir(self, server: str) -> Path:
        return self.music_dir / server

    def _shared_server_dir(self, server: str) -> Path | None:
        if self.shared_cache_dir is None:
            return None
        return self.shared_cache_dir / server

    @property
    def derived_path(self) -> dict[str, Path]:
        return {s: self._server_dir(s) / "derived.json" for s in (SERVER_JP, SERVER_SC)}

    # ---------- 生命周期 ----------

    def _startup_load_sync(
        self,
    ) -> tuple[
        dict,
        dict[str, str],
        dict[int, list[str]],
        dict[str, list[str]],
        dict[str, list[dict]],
    ]:
        """在工作线程完成启动期本地缓存加载与离线自愈，绝不回写未修改的 extras 文件。"""
        self.music_dir.mkdir(parents=True, exist_ok=True)
        meta = self._read_meta_sync()
        cn_by_title, alias_by_id, alias_by_title = self._read_extras_sync()

        loaded_songs: dict[str, list[dict]] = {}
        meta_dirty = False

        for server in (SERVER_JP, SERVER_SC):
            songs = self._read_derived_sync(server)
            info = meta.setdefault("servers", {}).get(server, {})
            if songs is None:
                rebuilt = self._rebuild_from_local_prepare(
                    server,
                    info,
                    cn_by_title=cn_by_title,
                    alias_by_id=alias_by_id,
                    alias_by_title=alias_by_title,
                )
                if rebuilt is None:
                    continue
                songs, server_info = rebuilt
                meta.setdefault("servers", {})[server] = server_info
                meta_dirty = True
            elif info.get("derived_rule") != DERIVED_RULE:
                rebuilt = self._rebuild_from_local_prepare(
                    server,
                    info,
                    cn_by_title=cn_by_title,
                    alias_by_id=alias_by_id,
                    alias_by_title=alias_by_title,
                )
                if rebuilt is not None:
                    songs, server_info = rebuilt
                    meta.setdefault("servers", {})[server] = server_info
                    meta_dirty = True
                else:
                    info.pop("updated_at", None)
                    meta_dirty = True
            loaded_songs[server] = songs

        if meta_dirty:
            self._write_meta_sync(meta)
        return meta, cn_by_title, alias_by_id, alias_by_title, loaded_songs

    async def start(self):
        """启动：在工作线程加载本地缓存，缺失则立即离线重建或拉取，并启动周期更新任务。"""
        if self._stopping:
            return
        (
            meta,
            cn_by_title,
            alias_by_id,
            alias_by_title,
            loaded_songs,
        ) = await asyncio.to_thread(self._startup_load_sync)
        if self._stopping:
            return

        self.meta = meta
        self.cn_by_title = cn_by_title
        self.alias_by_id = alias_by_id
        self.alias_by_title = alias_by_title
        for server, songs in loaded_songs.items():
            self.songs[server] = songs

        if loaded_songs:
            logger.info("[PJSK猜曲绘] 本地题库加载完成。")
            self._notify_updated()

        if not self._stopping:
            self._update_task = asyncio.create_task(self._update_loop())

    async def terminate(self):
        self._stopping = True
        if self._update_task:
            self._update_task.cancel()
            try:
                await self._update_task
            except (asyncio.CancelledError, Exception):
                pass
            self._update_task = None
        if self._callback_tasks:
            cb_tasks = list(self._callback_tasks)
            for t in cb_tasks:
                t.cancel()
            await asyncio.gather(*cb_tasks, return_exceptions=True)
            self._callback_tasks.clear()
        if self._session and not self._session.closed:
            await self._session.close()
        self._session = None
        self.songs = {SERVER_JP: [], SERVER_SC: []}
        self.cn_by_title.clear()
        self.alias_by_id.clear()
        self.alias_by_title.clear()
        gc.collect()

    # ---------- 对外查询接口 ----------

    def get_songs(self, server: str) -> list[dict]:
        return self.songs.get(server, [])

    def get_song_count(self, server: str) -> int:
        return len(self.songs.get(server, []))

    def get_version(self, server: str) -> str:
        """题库版本号：优先游戏数据版本 dataVersion（如 6.8.0.12），否则更新日期。"""
        info = self.meta.get("servers", {}).get(server, {})
        version = info.get("version")
        if version:
            return str(version)
        updated = info.get("updated_at")
        if updated:
            return datetime.fromtimestamp(updated).strftime("%Y%m%d")
        return "unknown"

    def is_ready(self, server: str) -> bool:
        return bool(self.songs.get(server))

    # ---------- 周期更新 ----------

    async def _update_loop(self):
        """启动错峰后每 30 分钟检查一次，超过更新间隔（默认 24h）的数据源自动重新拉取。"""
        has_local = any(self.songs.values())
        if self.startup_delay is not None:
            delay = max(0.0, float(self.startup_delay))
        else:
            delay = random.uniform(15.0, 90.0) if has_local else random.uniform(2.0, 8.0)
        if delay > 0:
            await asyncio.sleep(delay)
        if self._stopping:
            return
        try:
            await self.refresh_if_stale()
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.error(f"[PJSK猜曲绘] 首次题库检查失败: {e}", exc_info=True)
        while not self._stopping:
            await asyncio.sleep(1800)
            if self._stopping:
                break
            try:
                await self.refresh_if_stale()
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logger.error(f"[PJSK猜曲绘] 周期题库更新失败: {e}", exc_info=True)

    async def refresh_if_stale(self, force: bool = False):
        """按 24h 间隔刷新所有数据源；force=True 时无视间隔与版本守卫强制刷新。"""
        async with self._fetch_lock:
            if self._stopping:
                return
            now = time.time()
            interval = self.update_interval_hours * 3600
            stale_servers = [
                server
                for server in (SERVER_JP, SERVER_SC)
                if force
                or not self.songs.get(server)
                or now - self.meta.get("servers", {}).get(server, {}).get("updated_at", 0)
                >= interval
            ]
            stale_extras = [
                key
                for key in _EXTRA_SOURCES
                if force
                or now - self.meta.get("extras", {}).get(key, {}).get("updated_at", 0) >= interval
            ]

            updated = False
            meta_dirty = False
            extras_updated = False
            updated_servers: set[str] = set()

            # 先更新共用补充数据（别名/翻译），重建派生数据时才能带上它们
            if stale_extras:
                try:
                    extras_updated = await self._update_extras(stale_extras)
                    if extras_updated:
                        updated = True
                        meta_dirty = True
                except asyncio.CancelledError:
                    raise
                except Exception as e:
                    logger.error(
                        f"[PJSK猜曲绘] 补充数据（别名/翻译）更新失败: {e}",
                        exc_info=True,
                    )

            for server in stale_servers:
                if self._stopping:
                    return
                try:
                    changed, touched_meta = await self._update_server(server, force=force)
                    if changed:
                        updated = True
                        updated_servers.add(server)
                    if touched_meta:
                        meta_dirty = True
                except asyncio.CancelledError:
                    raise
                except Exception as e:
                    logger.error(
                        f"[PJSK猜曲绘] {SERVER_LABELS[server]}题库更新失败: {e}",
                        exc_info=True,
                    )

            # 仅对本轮尚未重建的服务器离线重算派生题库（避免与 stale_servers 双重重建）
            if extras_updated and not self._stopping:
                cn_snap = dict(self.cn_by_title)
                aid_snap = {k: list(v) for k, v in self.alias_by_id.items()}
                atitle_snap = {k: list(v) for k, v in self.alias_by_title.items()}
                for server in (SERVER_JP, SERVER_SC):
                    if server in updated_servers or not self.songs.get(server):
                        continue
                    existing_info = dict(self.meta.get("servers", {}).get(server, {}))
                    rebuilt = await asyncio.to_thread(
                        self._rebuild_from_local_prepare,
                        server,
                        existing_info,
                        cn_snap,
                        aid_snap,
                        atitle_snap,
                    )
                    if self._stopping:
                        return
                    if rebuilt is not None:
                        songs, server_info = rebuilt
                        self._commit_server_state(server, songs, server_info)
                        updated = True
                        meta_dirty = True

            if self._stopping:
                return
            if updated or meta_dirty:
                meta_snapshot = json.loads(json.dumps(self.meta))
                await asyncio.to_thread(self._write_meta_sync, meta_snapshot)
            if updated and not self._stopping:
                self._notify_updated()

    def _notify_updated(self):
        if self._stopping:
            return
        if self.on_songs_updated:
            try:
                result = self.on_songs_updated()
                if asyncio.iscoroutine(result):
                    task = asyncio.get_running_loop().create_task(result)
                    self._callback_tasks.add(task)
                    task.add_done_callback(self._callback_tasks.discard)
            except RuntimeError:
                try:
                    result.close()
                except Exception:
                    pass
            except Exception as e:
                logger.warning(f"[PJSK猜曲绘] 题库更新回调执行失败: {e}")

    # ---------- 单服务器题库更新 ----------

    def _load_shared_cache_prepare(
        self,
        server: str,
        expected_version: str = "",
        cn_by_title: dict[str, str] | None = None,
        alias_by_id: dict[int, list[str]] | None = None,
        alias_by_title: dict[str, list[str]] | None = None,
    ) -> tuple[list[dict], dict] | None:
        """在工作线程读取并校验共享本地 masterdata 缓存，返回 (songs, server_info)。"""
        shared_dir = self._shared_server_dir(server)
        if shared_dir is None or not shared_dir.is_dir():
            return None
        parsed: dict = {}
        try:
            for _, local_name in _SERVER_FILES[server]:
                src = shared_dir / local_name
                if not src.is_file():
                    return None
                parsed[local_name] = json.loads(src.read_text(encoding="utf-8"))
            shared_ver = str(
                (parsed.get("current_version.json") or {}).get("dataVersion") or ""
            ).strip()
            if expected_version and shared_ver != expected_version:
                return None
            return self._prepare_store_server_sync(
                server,
                parsed,
                shared_ver,
                via="shared-cache",
                write_raw=False,
                cn_by_title=cn_by_title,
                alias_by_id=alias_by_id,
                alias_by_title=alias_by_title,
            )
        except Exception as e:
            logger.debug(f"[PJSK猜曲绘] 读取共享缓存失败({server}): {e}")
            return None
        finally:
            parsed.clear()
            del parsed
            gc.collect()

    def _try_load_from_shared_cache(self, server: str, expected_version: str = "") -> bool:
        """同步辅助接口（供单测与离线路径直接调用）：从共享缓存加载并提交。"""
        prepared = self._load_shared_cache_prepare(server, expected_version)
        if prepared is None:
            return False
        songs, server_info = prepared
        self._commit_server_state(server, songs, server_info)
        self._save_meta()
        return True

    def _commit_server_state(self, server: str, songs: list[dict], server_info: dict) -> None:
        """仅在事件循环（或同步单测）提交内存状态，防止 terminate() 后数据回写复活。"""
        if self._stopping:
            return
        self.songs[server] = songs
        self.meta.setdefault("servers", {})[server] = server_info

    async def _update_server(self, server: str, force: bool = False) -> tuple[bool, bool]:
        """更新单个服务器的歌曲题库，返回 (题库是否变化, meta 是否需要落盘)。"""
        repo = _GITHUB_REPOS[server]

        # 先拉取很小的版本文件做版本守卫：dataVersion 未变则跳过大文件下载
        version_data, _ = await self._fetch_remote_json(
            repo, "versions/current_version.json", small=True
        )
        data_version = str((version_data or {}).get("dataVersion") or "").strip()

        info = self.meta.setdefault("servers", {}).setdefault(server, {})
        if (
            not force
            and data_version
            and info.get("data_version") == data_version
            and self.songs.get(server)
            and info.get("derived_rule") == DERIVED_RULE
        ):
            if info.get("updated_at", 0) < time.time() - 300:
                info["updated_at"] = time.time()
                return False, True
            return False, False

        cn_snap = dict(self.cn_by_title)
        aid_snap = {k: list(v) for k, v in self.alias_by_id.items()}
        atitle_snap = {k: list(v) for k, v in self.alias_by_title.items()}

        if not force:
            shared_prepared = await asyncio.to_thread(
                self._load_shared_cache_prepare,
                server,
                data_version,
                cn_snap,
                aid_snap,
                atitle_snap,
            )
            if shared_prepared is not None:
                if self._stopping:
                    return False, False
                songs, server_info = shared_prepared
                self._commit_server_state(server, songs, server_info)
                return True, True

        parsed: dict = {}
        try:
            for remote_path, local_name in _SERVER_FILES[server]:
                if local_name == "current_version.json" and version_data is not None:
                    parsed[local_name] = version_data
                    continue
                data, _ = await self._fetch_remote_json(repo, remote_path, small=False)
                if data is None:
                    raise RuntimeError(f"拉取 {repo}/{remote_path} 失败（所有通道）")
                parsed[local_name] = data
                await asyncio.sleep(0.3)  # 轻微限速，尊重匿名 API 配额

            if not data_version:
                data_version = str(
                    (parsed.get("current_version.json") or {}).get("dataVersion") or ""
                ).strip()

            songs, server_info = await asyncio.to_thread(
                self._prepare_store_server_sync,
                server,
                parsed,
                data_version,
                "github",
                True,
                cn_snap,
                aid_snap,
                atitle_snap,
            )
            if self._stopping:
                return False, False
            self._commit_server_state(server, songs, server_info)
            return True, True
        finally:
            parsed.clear()
            del parsed
            gc.collect()

    def _find_raw_source_dir(self, server: str) -> Path | None:
        """优先读取本插件原始缓存目录，缺失时回退共享本地 masterdata 缓存目录。"""
        candidates = [self._server_dir(server)]
        shared_dir = self._shared_server_dir(server)
        if shared_dir is not None:
            candidates.append(shared_dir)
        for directory in candidates:
            if directory.is_dir() and all(
                (directory / local_name).is_file() for _, local_name in _SERVER_FILES[server]
            ):
                return directory
        return None

    def _rebuild_from_local_prepare(
        self,
        server: str,
        existing_info: dict | None = None,
        cn_by_title: dict[str, str] | None = None,
        alias_by_id: dict[int, list[str]] | None = None,
        alias_by_title: dict[str, list[str]] | None = None,
    ) -> tuple[list[dict], dict] | None:
        """用本地或共享缓存的原始 JSON 离线重建派生题库，返回 (songs, server_info)。"""
        source_dir = self._find_raw_source_dir(server)
        if source_dir is None:
            logger.warning(
                f"[PJSK猜曲绘] 本地与共享缓存均缺少 {SERVER_LABELS[server]} 原始题库文件，跳过离线重建"
            )
            return None

        parsed: dict = {}
        try:
            for _, local_name in _SERVER_FILES[server]:
                f = source_dir / local_name
                try:
                    parsed[local_name] = json.loads(f.read_text(encoding="utf-8"))
                except Exception as e:
                    logger.warning(f"[PJSK猜曲绘] 本地文件 {local_name} 解析失败: {e}")
                    return None
            info = (
                existing_info
                if isinstance(existing_info, dict)
                else self.meta.get("servers", {}).get(server, {})
            )
            file_ver = str(
                (parsed.get("current_version.json") or {}).get("dataVersion") or ""
            ).strip()
            data_version = file_ver or str(info.get("data_version") or "").strip()
            return self._prepare_store_server_sync(
                server,
                parsed,
                data_version,
                via="local-rebuild",
                write_raw=False,
                cn_by_title=cn_by_title,
                alias_by_id=alias_by_id,
                alias_by_title=alias_by_title,
            )
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] {SERVER_LABELS[server]}离线重建失败: {e}")
            return None
        finally:
            parsed.clear()
            del parsed
            gc.collect()

    def _rebuild_from_local(self, server: str) -> bool:
        """同步辅助接口：用本地或共享缓存的原始 JSON 离线重建并提交。"""
        prepared = self._rebuild_from_local_prepare(server)
        if prepared is None:
            return False
        songs, server_info = prepared
        self._commit_server_state(server, songs, server_info)
        self._save_meta()
        return True

    def _prepare_store_server_sync(
        self,
        server: str,
        parsed: dict,
        data_version: str,
        via: str,
        write_raw: bool = True,
        cn_by_title: dict[str, str] | None = None,
        alias_by_id: dict[int, list[str]] | None = None,
        alias_by_title: dict[str, list[str]] | None = None,
    ) -> tuple[list[dict], dict]:
        """在工作线程落盘原始文件与派生题库，不直接修改 self.songs/self.meta。"""
        sdir = self._server_dir(server)
        sdir.mkdir(parents=True, exist_ok=True)
        if write_raw:
            for name, data in parsed.items():
                _atomic_write_text(sdir / name, json.dumps(data, ensure_ascii=False))
            shared_dir = self._shared_server_dir(server)
            if shared_dir is not None:
                try:
                    shared_dir.mkdir(parents=True, exist_ok=True)
                    for name, data in parsed.items():
                        _atomic_write_text(
                            shared_dir / name, json.dumps(data, ensure_ascii=False)
                        )
                except OSError:
                    pass

        songs = self._build_derived(
            parsed,
            cn_by_title=cn_by_title,
            alias_by_id=alias_by_id,
            alias_by_title=alias_by_title,
        )
        parsed.clear()
        if not songs:
            raise RuntimeError(f"{SERVER_LABELS[server]}题库解析结果为空")

        _atomic_write_text(
            self.derived_path[server], json.dumps(songs, ensure_ascii=False)
        )

        display_version = data_version or datetime.now().strftime("%Y%m%d")
        server_info = {
            "version": display_version,
            "data_version": data_version or None,
            "updated_at": time.time(),
            "via": via,
            "count": len(songs),
            "derived_rule": DERIVED_RULE,
        }
        logger.info(
            f"[PJSK猜曲绘] {SERVER_LABELS[server]}题库已更新: "
            f"{len(songs)} 首, 版本 {display_version} (via {via})"
        )
        gc.collect()
        return songs, server_info

    def _store_server(
        self,
        server: str,
        parsed: dict,
        data_version: str,
        via: str,
        write_raw: bool = True,
    ):
        """兼容旧调用方：同步落盘并提交状态。"""
        songs, server_info = self._prepare_store_server_sync(
            server, parsed, data_version, via, write_raw=write_raw
        )
        self._commit_server_state(server, songs, server_info)
        self._save_meta()

    # ---------- 补充数据（别名 / 翻译） ----------

    async def _fetch_haruki_single_alias(
        self, session: aiohttp.ClientSession, mid: int, sem: asyncio.Semaphore
    ) -> tuple[int, list[str]]:
        """从 Haruki API 单首拉取别名列表。"""
        url = _HARUKI_ALIAS_API_TPL.format(id=mid)
        async with sem:
            try:
                async with session.get(url, timeout=aiohttp.ClientTimeout(total=5)) as resp:
                    if resp.status == 200:
                        payload = await resp.json()
                        if (
                            isinstance(payload, dict)
                            and payload.get("status") == 200
                            and isinstance(payload.get("data"), dict)
                        ):
                            raw_aliases = payload["data"].get("aliases", [])
                            if isinstance(raw_aliases, list):
                                return mid, [str(a).strip() for a in raw_aliases if str(a).strip()]
            except asyncio.CancelledError:
                raise
            except Exception:
                pass
        return mid, []

    def _collect_known_music_ids(self, moe_json: dict | None = None) -> list[int]:
        """收集已知歌曲 ID（来自已加载题库与 Moesekai 别名库），避免硬编码上限与空洞请求。"""
        mids: set[int] = set()
        for server in (SERVER_JP, SERVER_SC):
            for song in self.songs.get(server, []):
                mid = song.get("id")
                if isinstance(mid, int) and mid > 0:
                    mids.add(mid)
        if isinstance(moe_json, dict):
            for entry in moe_json.get("musics", []):
                mid = entry.get("music_id")
                if isinstance(mid, int) and mid > 0:
                    mids.add(mid)
        return sorted(mids)

    async def _fetch_haruki_all_aliases(
        self,
        music_ids: list[int] | None = None,
        max_id: int = 850,
        concurrency: int = 25,
    ) -> dict[int, list[str]]:
        """并发拉取 Haruki 别名库；优先按已知歌曲 ID 拉取，避免硬编码 850 截断新曲。"""
        target_ids = sorted({mid for mid in (music_ids or []) if isinstance(mid, int) and mid > 0})
        if not target_ids:
            target_ids = list(range(1, max_id + 1))
        sem = asyncio.Semaphore(concurrency)
        session = await self._get_session()
        tasks = [self._fetch_haruki_single_alias(session, mid, sem) for mid in target_ids]
        results = await asyncio.gather(*tasks, return_exceptions=True)
        haruki_map: dict[int, list[str]] = {}
        for item in results:
            if isinstance(item, tuple) and len(item) == 2:
                mid, aliases = item
                if aliases:
                    haruki_map[mid] = aliases
        return haruki_map

    @staticmethod
    def _merge_aliases(moe_data: dict, haruki_map: dict[int, list[str]]) -> dict:
        """将 Moesekai 别名与 Haruki 别名无损合并，大小写不敏感去重并保持原有顺序。"""
        moe_musics = moe_data.get("musics", []) if isinstance(moe_data, dict) else []
        title_by_id: dict[int, str] = {}
        moe_map: dict[int, list[str]] = {}
        for entry in moe_musics:
            mid = entry.get("music_id")
            if isinstance(mid, int):
                title = entry.get("title", "")
                if title:
                    title_by_id[mid] = title
                moe_map[mid] = [str(a).strip() for a in entry.get("aliases", []) if str(a).strip()]

        all_mids = set(moe_map.keys()) | set(haruki_map.keys())
        merged_musics = []
        for mid in sorted(all_mids):
            seen_keys = set()
            merged_list = []
            for a in moe_map.get(mid, []) + haruki_map.get(mid, []):
                if not a:
                    continue
                cleaned = str(a).strip()
                if not cleaned:
                    continue
                k = cleaned.lower()
                if k not in seen_keys:
                    seen_keys.add(k)
                    merged_list.append(cleaned)
            merged_musics.append(
                {
                    "music_id": mid,
                    "title": title_by_id.get(mid, f"Song_{mid}"),
                    "aliases": merged_list,
                }
            )
        return {
            "generated_at": int(time.time()),
            "source": "moesekai + haruki",
            "musics": merged_musics,
        }

    @staticmethod
    def _parse_extra_payload(
        key: str, data: object
    ) -> tuple[dict[str, str], dict[int, list[str]], dict[str, list[str]]]:
        cn_by_title: dict[str, str] = {}
        alias_by_id: dict[int, list[str]] = {}
        alias_by_title: dict[str, list[str]] = {}
        if not isinstance(data, dict):
            return cn_by_title, alias_by_id, alias_by_title
        if key == "translation":
            for raw_title, raw_cn in (data.get("title") or {}).items():
                cleaned_cn = _sanitize_single_line(raw_cn)
                if raw_title and cleaned_cn:
                    cn_by_title[str(raw_title)] = cleaned_cn
        elif key == "alias":
            for entry in data.get("musics", []):
                if not isinstance(entry, dict):
                    continue
                mid = entry.get("music_id")
                aliases = [_sanitize_single_line(a) for a in entry.get("aliases", [])]
                aliases = [a for a in aliases if a]
                if not isinstance(mid, int):
                    continue
                alias_by_id[mid] = aliases
                title = entry.get("title")
                if title:
                    alias_by_title[str(title)] = aliases
        return cn_by_title, alias_by_id, alias_by_title

    def _write_extra_sync(self, key: str, data: object) -> None:
        if key == "translation":
            _atomic_write_text(
                self.music_dir / "translation_music.json",
                json.dumps(data, ensure_ascii=False),
            )
        elif key == "alias":
            _atomic_write_text(
                self.music_dir / "alias.json",
                json.dumps(data, ensure_ascii=False),
            )

    def _apply_extra_memory(
        self,
        key: str,
        cn_by_title: dict[str, str],
        alias_by_id: dict[int, list[str]],
        alias_by_title: dict[str, list[str]],
        data: object = None,
        update_meta: bool = False,
    ) -> None:
        if self._stopping:
            return
        if key == "translation":
            self.cn_by_title = cn_by_title
        elif key == "alias":
            self.alias_by_id = alias_by_id
            self.alias_by_title = alias_by_title
        if update_meta:
            extras = self.meta.setdefault("extras", {})
            extras[key] = {
                "updated_at": time.time(),
                "generated_at": data.get("generated_at") if isinstance(data, dict) else None,
            }

    async def _update_extras(self, keys: list[str]) -> bool:
        """更新补充数据，返回至少一个数据源是否成功刷新。"""
        errors = []
        updated = False
        for key in keys:
            if self._stopping:
                return updated
            try:
                if key == "alias":
                    moe_raw = await self._fetch_url(_EXTRA_SOURCES["alias"])
                    moe_json = await asyncio.to_thread(_decode_json_bytes, moe_raw)
                    final_alias_data = moe_json
                    try:
                        known_ids = self._collect_known_music_ids(moe_json if isinstance(moe_json, dict) else None)
                        haruki_map = await self._fetch_haruki_all_aliases(music_ids=known_ids)
                        if haruki_map:
                            final_alias_data = await asyncio.to_thread(
                                self._merge_aliases, moe_json, haruki_map
                            )
                            logger.info(
                                f"[PJSK猜曲绘] 别名库已从 Moesekai 与 Haruki 合并更新: "
                                f"{len(final_alias_data.get('musics', []))} 首"
                            )
                    except asyncio.CancelledError:
                        raise
                    except Exception as e:
                        logger.warning(f"[PJSK猜曲绘] 拉取 Haruki 别名失败，仅使用 Moesekai 别名: {e}")

                    cn_map, aid_map, atitle_map = await asyncio.to_thread(
                        self._parse_extra_payload, "alias", final_alias_data
                    )
                    await asyncio.to_thread(self._write_extra_sync, "alias", final_alias_data)
                    if not self._stopping:
                        self._apply_extra_memory(
                            "alias",
                            cn_map,
                            aid_map,
                            atitle_map,
                            data=final_alias_data,
                            update_meta=True,
                        )
                        updated = True
                else:
                    raw = await self._fetch_url(_EXTRA_SOURCES[key])
                    parsed = await asyncio.to_thread(_decode_json_bytes, raw)
                    cn_map, aid_map, atitle_map = await asyncio.to_thread(
                        self._parse_extra_payload, key, parsed
                    )
                    await asyncio.to_thread(self._write_extra_sync, key, parsed)
                    if not self._stopping:
                        self._apply_extra_memory(
                            key,
                            cn_map,
                            aid_map,
                            atitle_map,
                            data=parsed,
                            update_meta=True,
                        )
                        updated = True
            except asyncio.CancelledError:
                raise
            except Exception as e:
                errors.append(f"{key}: {e}")
                logger.warning(f"[PJSK猜曲绘] 拉取 {key} 数据失败: {e}")
        if not updated and errors:
            raise RuntimeError("全部补充数据拉取失败: " + "; ".join(errors))
        return updated

    def _store_extra(
        self,
        key: str,
        data,
        update_meta: bool = False,
        write_disk: bool = True,
    ):
        """兼容同步写入接口；支持 write_disk=False 避免启动加载时无谓重落盘。"""
        cn_map, aid_map, atitle_map = self._parse_extra_payload(key, data)
        if write_disk:
            self._write_extra_sync(key, data)
        self._apply_extra_memory(
            key,
            cn_map,
            aid_map,
            atitle_map,
            data=data,
            update_meta=update_meta,
        )
        if update_meta:
            self._save_meta()

    def _read_extras_sync(
        self,
    ) -> tuple[dict[str, str], dict[int, list[str]], dict[str, list[str]]]:
        """只读加载本地别名/翻译缓存，不写盘、不改时间戳。"""
        cn_by_title: dict[str, str] = {}
        alias_by_id: dict[int, list[str]] = {}
        alias_by_title: dict[str, list[str]] = {}
        path_map = {
            "translation": self.music_dir / "translation_music.json",
            "alias": self.music_dir / "alias.json",
        }
        for key, path in path_map.items():
            if not path.exists():
                continue
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
                parsed_cn, parsed_aid, parsed_atitle = self._parse_extra_payload(key, data)
                if key == "translation":
                    cn_by_title = parsed_cn
                elif key == "alias":
                    alias_by_id = parsed_aid
                    alias_by_title = parsed_atitle
            except Exception as e:
                logger.warning(f"[PJSK猜曲绘] 加载本地 {key} 数据失败: {e}")
        return cn_by_title, alias_by_id, alias_by_title

    def _load_extras_memory(self):
        """启动时从本地缓存恢复别名/翻译数据（只读，不回写磁盘、不刷新更新时间戳）。"""
        cn_by_title, alias_by_id, alias_by_title = self._read_extras_sync()
        self.cn_by_title = cn_by_title
        self.alias_by_id = alias_by_id
        self.alias_by_title = alias_by_title

    # ---------- 派生题库构建 ----------

    def _build_derived(
        self,
        parsed: dict,
        cn_by_title: dict[str, str] | None = None,
        alias_by_id: dict[int, list[str]] | None = None,
        alias_by_title: dict[str, list[str]] | None = None,
    ) -> list[dict]:
        cn_map = self.cn_by_title if cn_by_title is None else cn_by_title
        aid_map = self.alias_by_id if alias_by_id is None else alias_by_id
        atitle_map = self.alias_by_title if alias_by_title is None else alias_by_title

        musics = parsed.get("musics.json", [])
        result: list[dict] = []
        for m in musics:
            mid = m.get("id")
            raw_title = m.get("title")
            title = _sanitize_single_line(raw_title)
            if mid is None or not title:
                continue
            aliases = list(aid_map.get(mid, []))
            if not aliases:
                aliases = list(atitle_map.get(str(raw_title), []) or atitle_map.get(title, []))
            raw_cn = cn_map.get(str(raw_title)) or cn_map.get(title) or ""
            cn = _sanitize_single_line(raw_cn) or title
            result.append({"id": mid, "title": title, "cn": cn, "aliases": aliases})
        result.sort(key=lambda x: x["id"])
        return result

    # ---------- 本地加载 ----------

    def _read_meta_sync(self) -> dict:
        if not self.meta_path.exists():
            return {}
        try:
            data = json.loads(self.meta_path.read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else {}
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] meta.json 解析失败，将重建: {e}")
            return {}

    def _load_meta(self):
        self.meta = self._read_meta_sync()

    def _write_meta_sync(self, meta: dict) -> None:
        self.music_dir.mkdir(parents=True, exist_ok=True)
        _atomic_write_text(
            self.meta_path, json.dumps(meta, ensure_ascii=False, indent=1)
        )

    def _save_meta(self):
        self._write_meta_sync(self.meta)

    def _read_derived_sync(self, server: str) -> list[dict] | None:
        path = self.derived_path[server]
        if not path.exists():
            return None
        try:
            songs = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(songs, list) or not songs:
                return None
            return songs
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] 加载 {SERVER_LABELS[server]}派生题库失败: {e}")
            return None

    def _load_derived(self, server: str) -> bool:
        songs = self._read_derived_sync(server)
        if songs is None:
            return False
        self.songs[server] = songs
        return True

    # ---------- 网络层 ----------

    async def _get_session(self) -> aiohttp.ClientSession:
        if self._session is None or self._session.closed:
            self._session = aiohttp.ClientSession(
                timeout=aiohttp.ClientTimeout(total=self.request_timeout),
                headers={
                    "User-Agent": "astrbot_plugin_pjsk_guess_jacket (+https://github.com/AstrBotDevs/AstrBot)"
                },
            )
        return self._session

    async def _fetch_url(self, url: str) -> bytes:
        session = await self._get_session()
        async with session.get(url) as resp:
            resp.raise_for_status()
            return await resp.read()

    async def _fetch_remote_json(
        self, repo: str, remote_path: str, small: bool
    ) -> tuple[object | None, str | None]:
        """优先 raw.githubusercontent.com 拉取 JSON，失败回退 GitHub Contents API 与 jsDelivr。"""
        api_url = f"https://api.github.com/repos/{repo}/contents/{remote_path}?ref={_GITHUB_BRANCH}"
        session = await self._get_session()

        # 0) raw.githubusercontent.com 通道：不消耗 GitHub API 匿名配额
        raw_url = _RAW_GITHUB_TPL.format(
            repo=repo, branch=_GITHUB_BRANCH, path=remote_path
        )
        try:
            async with session.get(raw_url) as resp:
                if resp.status == 200:
                    data = await resp.read()
                    parsed = (
                        _decode_json_bytes(data)
                        if small
                        else await asyncio.to_thread(_decode_json_bytes, data)
                    )
                    return parsed, None
                logger.warning(
                    f"[PJSK猜曲绘] raw.githubusercontent 返回 {resp.status}: {repo}/{remote_path}"
                )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] raw.githubusercontent 拉取失败({repo}/{remote_path}): {e}")

        # 1) base64 通道（同时拿到 blob sha）
        try:
            async with session.get(api_url) as resp:
                if resp.status == 200:
                    payload = await resp.json()
                    content = payload.get("content")
                    encoding = payload.get("encoding", "base64")
                    sha = payload.get("sha")
                    if content and encoding == "base64":
                        parsed = (
                            _decode_base64_json(content)
                            if small
                            else await asyncio.to_thread(_decode_base64_json, content)
                        )
                        return parsed, sha
                    if small:
                        logger.warning(
                            f"[PJSK猜曲绘] GitHub API 未返回 {repo}/{remote_path} 的内容，回退 jsDelivr"
                        )
                    # 大文件 content 为空（超过 1MB），进入 raw 通道
                elif resp.status == 403:
                    logger.warning(
                        "[PJSK猜曲绘] GitHub API 限流(403)。"
                        "提示: 匿名限额 60 次/小时/IP，可等待配额恢复。"
                    )
                else:
                    logger.warning(
                        f"[PJSK猜曲绘] GitHub API 返回 {resp.status}: {repo}/{remote_path}"
                    )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] GitHub API 拉取失败({repo}/{remote_path}): {e}")

        # 2) raw 媒体类型通道（1MB ~ 100MB 文件）
        if not small:
            try:
                async with session.get(api_url, headers={"Accept": "application/vnd.github.raw"}) as resp:
                    if resp.status == 200:
                        data = await resp.read()
                        parsed = await asyncio.to_thread(_decode_json_bytes, data)
                        return parsed, None
                    logger.warning(
                        f"[PJSK猜曲绘] GitHub API raw 通道返回 {resp.status}: {repo}/{remote_path}"
                    )
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logger.warning(
                    f"[PJSK猜曲绘] GitHub API raw 通道拉取失败({repo}/{remote_path}): {e}"
                )

        # 3) jsDelivr 回退
        jsd_url = _JSDELIVR_TPL.format(repo=repo, branch=_GITHUB_BRANCH, path=remote_path)
        try:
            data = await self._fetch_url(jsd_url)
            parsed = (
                _decode_json_bytes(data)
                if small
                else await asyncio.to_thread(_decode_json_bytes, data)
            )
            return parsed, None
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.warning(f"[PJSK猜曲绘] jsDelivr 回退失败({repo}/{remote_path}): {e}")
            return None, None
