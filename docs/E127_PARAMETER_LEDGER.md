# E127（Round 52 / M1 白桥）参数与模块对比账本

本表对比上游基线 **`E163`**（`c2e1f71`）、上一本地最优 **`E135`**（`b85933d`）与本轮 **`E127`**（`979c26c`）的全部关键常数。所有 `E127` 数值均来自 [round52_e127_constants.json](../scripts/round52_e127_constants.json) 并经 Lean 4 内核验收。

## 1. 核心参数对比

| 参数 | 含义 | `E135` (`b85933d`) | `E127` (`979c26c`) | 变化说明 |
| :--- | :--- | :--- | :--- | :--- |
| `bridge` | Case3 白桥 | H17 表格桥 | **M1 递归平滑斜坡白桥** | 新增 `C3RampPhi` / `C3M1Cost` / `C3M1Bridge` |
| `δ` | 斜坡参数 | — | **`1/80`** | 部分行 `(5,5)`，135/135 基线逐比特一致 |
| `G_gap` | 阶段间隙 | `12288` | **`16384`** | `trStageHold .b 16384 = 4265` |
| `stage_d` | 阶段深度 | `6` | **`7`** | 尾项 `≤ 1/2^160` |
| `stageRate` | 单阶段衰减率上界 | `232771/10^6` | **`178767/10^6`** | `stageRate^7` 显著收紧 |
| `Aexp .b` | Bootstrap 指数 | — (旧值) | **`5/2`** | `c3NeartopPaid_gate (k := 2) (j := 5)` |
| `amix .b` | 混合衰减指数 | `199/100` | **`9/4`** | 首次突破 `2`；`amix_lt_two` 干净拆分 |
| `rStar .b` | 调度阶数 | `3` | **`3`** | 不变 |
| `Kstar .b` | 调度系数 | `[1600, 500, 4500]` | **`[2500, 625, 9000]`** | `S02K.lean` |
| `ccont .b` | 连续性常数 | 旧值 | **`127466117/2500000`** | `S02Cont.lean` / `S02ContLem.lean` |
| `xW .b` | 白桥阈值 | 旧值 | **`643701/200000`** | `S02Xwc.lean` |
| `PW_b` | 白桥概率包络 | 旧值 | **`[24990731, 24990732]/10^6`** | `S02PW.lean` |
| `ROmega_mult` | 远端乘子 | `120` | **`112`** | `ROmega_b = 441328496` |
| `log₂ B_F(b)` | 傅里叶前置因子对数 | `< 132.2945493798` | **`< 151.8912086673`** | `S02Log2Bstar.lean`（11 项 atanh） |
| `boot_z0` | `c_bt^(amix .b)` 下界 | `1163356109/10^9` | **`1186583351/10^9`** | `PhBootPowerLower.lean` |
| `bootU .b` | Bootstrap 线性项上界 | `612159537/10^8` | **`535953500/10^8`** | `PhBootUUpper.lean` |
| `bootV .b` | Bootstrap 常数项上界 | `331477209/10^8` | **`259157769/10^8`** | `PhBootVUpper.lean` |
| `cap_denom` | 帽和分母 | `77` | **`75`** | `FcCapSumProp.lean` |
| `d_wd` | 宽度对数分母 | `60` | **`59`** | `S05WidthSumBound.lean` |
| `S05_wd_K` | 宽度主系数 (`×100`) | `9422` | **`9502`** | `S05WidthSumBound.lean` |
| `S05_wd_total_coeff` | 宽度和总系数 | `37783` | **`38104`** | `HistogramBound.lean` / `PairingSharp.lean` |
| `H_hist` | 直方图常数 | `200` | **`199`** | `25·38104/(64·75) = 4763/24 ≤ 199` |
| `N_*` | 生成阈值 | `7917` | **`7353`** | 降低 `564` 代 |
| `scale_N_div_5` | `⌊b_{N_*}/5⌋` 下界 | `266153` | **`247428`** | `S05HistFiberBound.lean` |
| `emx_N_*` | 混合主项起始上界 | `9882/10^6` | **`14305/10^6`** | `PhTailMainStart.lean` |
| `ρ_mx` | 混合衰减比 | `985721/10^6` | **`983207/10^6`** | `PhTailMainRatio.lean` |
| `ρ_central` | 中心衰减比 | `990413/10^6` | **`990437/10^6`** | `PhEjGeometric.lean` |
| `cap_tail_pow` | 帽尾 2 幂指数 | `2^(-70)` | **`2^(-64)`** | `PhEjGeometric.lean` / `NstarTail.lean` |
| `gap_to_6_7` | 距 `6/7` 尾余量 | — | **`0.005195257613295611`** | `834314/160591459` |
| `q_*` | 导体整数 | 44 位整数 | **`99413869197830189381238968578504142943`** (38 位) | 缩减 6 位十进制 |
| `E_tow` | 三重指数塔指数 | `135` (`E163` 为 `163`) | **`127`** | 较 `E135` 降 **`8`**，较 `E163` 降 **`36`** |
| `ratio_to_2^E` | `(4 + 317/200·q_*)/2^E` | — | **`0.926119`** | 距 `E_tow = 126` 仍有约 `1.85×` |

## 2. 新增模块清单（共 45 个新建文件）

- **独立挑战 / 解答 / 配置（3）**：`Challenge/E127.lean`、`Solution/E127.lean`、`Comparator/comparator_e127.json`
- **M1 平滑斜坡白桥核心（3）**：`CollatzPosDens/Case3/C3RampPhi.lean`、`C3M1Cost.lean`、`C3M1Bridge.lean`
- **M1 内核验算数据表（39）**：
  - 节点表（18）：`C3M1DataNodeTabA.lean`、`C3M1DataNodeTabB.lean`、`C3M1DataNode.lean`、`C3M1DataNodeCheck01..14.lean`、`C3M1DataNodeSpec.lean`
  - 常数与 Lipschitz（1）：`C3M1DataConst.lean`
  - 行表（19）：`C3M1DataRow.lean`、`C3M1DataRowTab.lean`、`C3M1DataRowCheck02..16.lean`、`C3M1DataRowSpecA.lean`、`C3M1DataRowSpecB.lean`
  - 汇总值（1）：`C3M1Values.lean`
- **导出与元数据更新**：`CollatzPosDens.lean`、`README.md`、`formalization.yaml`

## 3. 内核校验规模

- 节点点内核验算：`458,752` 点（`C3M1DataNodeCheck01..14.lean`）
- 行点内核验算：`4,423,680` 点（`C3M1DataRowCheck02..16.lean`）
- 常数 Lipschitz 内核验算：`14` 组（`c3M1Lip_1..14`，`LIP_DEN = 234881024`）
- C++17 数值排雷样本：`120,000,000` 样本，`0` 失败
- 全部 Lean 证明均零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`
