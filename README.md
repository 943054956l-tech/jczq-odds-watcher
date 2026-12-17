# JCZQ Cloud Odds Watcher (竞足首推云端自动盯盘 + QQ 邮箱推送)

支持**本地电脑彻底关机**后的 24/7 云端自动盯盘（Pinnacle 尖端初→即外盘、亚盘变盘、DraftKings 赔率及体彩竞彩官方实时 SP）：

1. **平时静默防打扰**：每 20 分钟自动在 GitHub 云端巡检一次，盘口平稳时不发垃圾邮件。
2. **盘口异动即时预警**：当首推场次外盘去水真胜率较基线变动 `≥ 1.5pp`、亚盘盘口线变盘，或竞彩推荐项 SP 变动 `≥ 0.05` 时，立即发邮件到 QQ 邮箱预警。
3. **停售前自动拍板（`21:05 ~ 21:55 CST`）**：在每晚 `22:00` 竞彩截单前自动发一封**最终定稿 + 最新 100 元精确配注表**邮件，截单后自动停止打扰。

## GitHub Secrets 配置项（仅需配置一次）

在 GitHub 私有仓库的 `Settings` -> `Secrets and variables` -> `Actions` -> `New repository secret` 中添加 2 个密钥：

- `QQ_EMAIL`：你的完整 QQ 邮箱地址（例如 `123456789@qq.com`）
- `QQ_SMTP_AUTH_CODE`：QQ 邮箱网页版 `设置 -> 账号 -> POP3/IMAP/SMTP服务` 中生成的 **16 位授权码**（不是 QQ 登录密码）
