# 竞彩足球云端监控

主工作流为 `.github/workflows/odds_watcher.yml`。每天北京时间 12:00 开始，工作日 22:00、周末 23:00 停止启动扫描。保留外部定时器调用的 `workflow_dispatch` 和 `mode=auto`，增加每小时第 5、15、25、35、45、55 分钟的 GitHub 备用调度。实际启动受排队影响。每十分钟按时段去重，正式任务串行，运行前读取最新 main。失败允许重试，超时段不追补。

## 数据和提醒

- 先取体彩开售表，失败再查 500。明确停售或空盘时不重启旧场次。缓存只补赛程，不能用于判断当前价差。
- 外盘按 Pinnacle、DraftKings、500 百家欧赔顺序选取，分别保存观察起点、上次提醒和真实时间采样。不能用切换来源产生的价差判断变盘。只迁移能辨认来源的旧报价。
- 规则见 `watch_config.json` 和 `cloud_odds_watcher.py`。外盘异动或已核实的首发轮换触发查因，按原规则分级和冷却。没有固定晚报。配置 Gemini 时可补充摘要。
- 正式邮件由 GitHub Secrets 中的 QQ_EMAIL、QQ_SMTP_AUTH_CODE 和可选 NOTIFY_TO_EMAIL 配置。SMTP 接受后才更新已发记录。被服务器接受不保证进收件箱。
- 新发出的 GOLDEN_BUY 中方向明确的单场信号记入 `state/watch_state.json` 的 signal_reviews。从次日开始核对 ESPN 常规时间完赛比分。只认相同开球时间、赛事及双方 ID。加时、点球、身份或比分不明保持 pending，超过 8 天不再自动请求。只核对信号方向，不推算实际购彩或收益。

## 检查

`state/scan_health.json` 记录当天实际执行时间、时段、延迟、数据覆盖、发信状态和运行编号。degraded 表示数据不齐，empty 表示没有符合监控范围的比赛，source_error 表示赛程源不可用。首次部署前的时段不推断漏扫。

在根目录执行 `python -m unittest discover -s tests -p "test_*.py"` 做离线回归。代码推送触发只读检查，巡检时段内附加一次无发信凭据的实抓。手动 `dry-run-test` 只预览，`test` 会发送测试邮件，均不写入生产状态。
