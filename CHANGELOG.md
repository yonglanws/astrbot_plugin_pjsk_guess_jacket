# 更新日志

### v1.4.5
- 修复自动模式第 2 局起过早释放 `active_sessions` 导致并发重入/局中切服，以及 `start_auto_guess_jacket` 校验前污染 `auto_sessions`/`auto_quit_flags` 的问题。
- 修复结算分支顺序：`answered_correctly` 优先于超时/退出，防止奖励有效时间内超时或退出丢失获奖者分数；提前退出不再误扣开局者失败次数，取消残留延时任务，多赢家按 `(user_id, platform_name)` 去重。
- 排行榜 Pilmoji 远程拉取增加 SSL/网络异常降级与 120s 熔断，纯 ASCII/CJK 文本直接用 Pillow 绘制；修复 PIL Image 泄漏并清洗昵称换行/空值。
- `SessionFilter` 统一命名空间前缀（`guess_jacket:`）并检查 `activated_handlers` 放行无关指令；官机群聊在 `SessionFilter` 与 waiter 双层执行 `_is_at_bot` 过滤，非官机群聊保留免 @ 回答并同步开局文案；间隙 waiter 仅拦截退出词。
- 修复国服未就绪回退日服时服务器未对齐、`daily_plays` 在发图前提前扣减、手动局触发自动模式退出文案重复与 `answer_timeout` 未限幅问题；`CloudJacketLoader` 改为唯一临时文件原子缓存写并校验 `img.load()`。
- 修复 `master_data_service` 共享缓存离线重建、唯一 `.tmp`、版本守卫、启动重落盘与 `extras_updated` 双重重建；Haruki 别名按已知曲目 ID 动态拉取并清洗中文译名换行；SQLite WAL 仅在 `init_db` 设置并补齐索引，同步 DB/文件 I/O 移出事件循环，`is_known_song_name` 优化为 O(1) 集合查询。
- 统一 `mzkbot_openid`/黑名单/管理员 `.strip().casefold()` 归一化，补齐查分/改名/切服/退出黑名单校验并修复 `per_user_replace` 查分统计账号展示；保留 v1.4.3 宽松答案匹配逻辑不变。

### v1.4.4
- 识别 QQ 官方 Webhook 适配器（qq_official_webhook），与 qq_official 一起归一到本插件的官方平台键；此前 Webhook 模式下绑定解析不生效，分数会按 qq_official_webhook 另记一份。
- 黑名单/超级用户判定补上 event.extra 里的 mzkbot_openid：per_user_replace 后 sender 已换成绑定 QQ，按 openid 配置的拉黑/管理员权限不再失效。

### v1.4.3
- 按用户要求把答案匹配回滚到原逻辑：恢复 `len(answer) >= 1` 的子串命中与 `_similar` / `_fuzzy_match` / `_typo_tolerant_match` 的旧阈值。v1.4.2 收紧后过严，玩家常用的短缩写、半截标题会被判错。
- 其余 v1.4.2 修复保持不变：每日次数只限开局、UPSERT 写分、无效果局 1 分、题库原子写、raw.githubusercontent 优先、对局 waiter 忽略超长消息。

### v1.4.2
- 答案匹配收紧：去掉任意 1 字符子串命中（输入 e / 世 就能过关），改为精确 → 包含（短侧≥3 字且≥45% 长度）→ 相似度≥0.75，2 字中文标题仍可精确命中。
- 每日次数只限制开局；移除答题者超限就静默 return 的逻辑，自动模式每轮开局前复查次数，超限时明确提示并停止。
- _is_bound_qq_sender 兜底分支调用 self.db.count_qq_bindings（原来调用不存在的 self._count_qq_bindings，per_user_replace 下会 AttributeError）。
- update_user_score / set_custom_name 改为单条 UPSERT，并发开局不再撞 UNIQUE 约束；首次插入的 daily_plays 统一为 0。
- 全部效果关闭的「无效果局」统一按 1 分结算，与图片处理返回值一致。
- 题库原始文件与 derived.json 改为原子写（tmp + replace）；derived 读不出时先尝试本地离线重建。
- 题库下载优先 raw.githubusercontent.com（不占匿名 API 配额），失败再回退 GitHub Contents API / jsDelivr。

### v1.4.1
- 修复用「@机器人 + 指令」开局时，插件回复后人格 LLM 又对同一条指令回复一遍的问题：所有指令入口统一关闭 AstrBot 默认 LLM 链路（不影响其他插件继续处理同名指令别名）。
- 同步 `PLUGIN_VERSION` 与 metadata 版本号。

### v1.4.0
- 全部指令支持「/」前缀触发：每条指令的名称与全部别名均新增对应 `/` 前缀别名（如 `/猜曲绘`、`/自动猜封面`、`/猜曲绘绑定QQ`），发送 `/指令` 即可触发。
- 对局等待器与间隙等待器中的退出类关键字（`退出本局`、`退出自动模式`、`退出`）同步兼容 `/` 前缀（如 `/退出`、`/退出本局`）。

### v1.3.0
- 「猜曲绘分数」文本不再显示「👤 用户ID」行与平台代号，平台仅显示「QQ官方机器人 / QQ个人号」。

### v1.2.1
- 「猜曲绘绑定 / 猜曲绘解绑」指令扩充别名：新增 `曲绘绑定`、`猜封面绑定QQ`、`pjsk猜曲绘绑定qq` 等简称、前缀与大小写组合。

### v1.2.0
- 官机绑定支持多账号：每个 QQ 号最多可绑定 2 个官机身份；目标 QQ 已绑定 1 个时，绑定确认会提示「你已经绑定过一个官机了，你只能绑定两个官机」；绑满 2 个后拒绝新的绑定。
- 新增 `猜曲绘解绑` 指令：官机账号本人发送并确认后解除绑定、释放绑定名额（已合并的历史分数不回退）；结算账号连接行新增「猜曲绘解绑QQ」入口。

### v1.1.2
- 修复自动猜曲绘对局中发送“退出自动模式”不返回即时反馈的问题。
- 新增局外顶层退出指令，退出自动模式时会返回明确提示。

### v1.1.1
- 修复对局中发送“退出自动模式”没有即时反馈的问题，并补充顶层退出指令。
- 修复缓存题库重启后新曲、译名和别名无法答对的问题；补充数据刷新现在会重建派生曲库。
- 修复开局者日限额不递增、答题统计重复扣日限额以及不同平台相同 ID 冲突的问题。
- 修复全部效果关闭仍强制模糊的问题，移除无实现的 `glitch` WebUI 配置。
- 修复无事件循环构造时未启动主数据同步，以及卸载后同步任务可能复活的问题。
- 释放曲绘图片资源，新增日限额和无效果局回归测试。

### v1.1.0
- **双服资源路由**：曲绘资源随当前题库服务器自动切换：日服使用 `https://storage.exmeaning.com/sekai-jp-assets`，国服使用 `https://storage.exmeaning.com/sekai-sc-assets`；缓存按服务器隔离；新增 `jp_resource_url_base` / `sc_resource_url_base` 配置项

- **题库 master 数据自动同步**：曲库改从 Haruki master 数据（`musics.json`）+ 中文翻译 + 社区别名自动拉取，每 24 小时检查一次，新歌随游戏版本更新自动入库；GitHub API 不可用时回退 jsDelivr，dataVersion 未变化时跳过大文件下载
- **新增日服/国服题库切换**：`猜曲绘切换日服题库` / `猜曲绘切换国服题库`，按群独立记忆，结算显示当前题库服务器
- **新增 QQ 官方机器人 markdown 机制**：官方平台改为 @机器人 应答制（开局附「点击回答 / 仅退出本局 / 退出自动模式」连接）；结算以 markdown 渲染，附切换题库、绑定QQ、个人分数、排行榜连接与快捷入口
- **结算精简**：正确答案只显示中文名，删除"原名"和"别名"行
- **统一退出机制**：`仅退出本局` 只结束当前对局（自动模式继续），`退出自动模式` 停止自动续局（本局继续打完），任何时候可触发；旧的 `退出` 指令废除
- **自动模式优化**：自动模式期间不出现任何 markdown 按钮，结算只显示结果、歌名与下一局提示，退出自动模式后恢复
- 曲绘封面 URL 解除歌曲 id ≤ 732 的旧上限（新歌 id 已到 800+）
- 新增 `default_server`、`update_interval_hours`、`connect_link_template` 配置项

### v1.0.0

- 实现基本功能
