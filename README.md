# JCZQ Cloud Odds Watcher V3.0 (竞足当日实时外盘盯盘 + OpenAI GPT 原生联网查因与买点直判 + 零额度静默巡检)

支持**本地电脑彻底关机**后的 24/7 云端全自动外盘异动追踪、**OpenAI 官方 `Responses API + web_search` 原生联网查因**与**竞彩买点一步拍板**（无需再耗费对话额度来回二次咨询）：

1. **只盯当天期次 & 无变盘绝对静默（0 邮件 / 0 次 GPT 调用）**：
   - 自动识别并只监控**当天竞彩期次**（如周六只盯 `周六*`，周日自动切为 `周日*`）；
   - 当外盘未发生显著调整（单步 `<1.8pp` 且无亚盘/大小球变盘）时，纯 Python 秒级静默退出，**不发任何垃圾邮件，也不消耗 1 个 OpenAI Token**。
2. **🤖 OpenAI GPT (`gpt-4.1` / `gpt-4o`) + 原生 `web_search` 实时查清降赔真因**：
   - 一旦捕捉到外盘显著降水/退水，自动唤醒 OpenAI 官方联网搜索，实时检索两队近 48 小时英文/当地一手权威体育媒体（俱乐部官网、联赛官网、BBC/Sky/Kicker/WhoScored 等，严厉屏蔽 `forebet/mightytips` 等垃圾预测站），查明具体伤停、停赛、发布会口风或官宣 `11v11` 首发变化。
3. **🎯 严守【反二次计价铁律】一步给出买点拍板（`🟢值得抢水出手` / `🟡暂缓观望` / `🔴性价比不足跳过`）**：
   - 底层 Python 预先精确核算竞彩 `0球`、`[胜+平]` 包平与 `(+1)` 受让的客观单腿真返还率喂给 GPT，严禁脱离外盘肉眼二次虚增胜率，邮件顶栏直接给出能不能买的明确结论。

## GitHub Secrets 配置项

在仓库 `Settings` -> `Secrets and variables` -> `Actions` -> `New repository secret` 中配置：

- `QQ_EMAIL`：发件/收件 QQ 邮箱地址
- `QQ_SMTP_AUTH_CODE`：QQ 邮箱 16 位 SMTP 授权码
- `OPENAI_API_KEY`：**你的 OpenAI 官方 API Key（`sk-...`）**
- *(可选)* `OPENAI_MODEL`：默认自动使用 `gpt-4.1`（若不填无需配置）

## GitHub Actions 永久零额度运行技巧

将本仓库在 `Settings` -> 最底部 `Danger Zone` -> `Change repository visibility` 切换为 **`Public`（公开仓库）** 后，GitHub Actions 运行分钟数**永久无限免费（0 额度消耗）**。由于所有密钥均保存在加密的 `Secrets` 中，代码仓库不含任何隐私信息，公开仓库 100% 安全。
