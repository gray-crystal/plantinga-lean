# 普兰丁格的模态本体论论证：Lean 4 形式化

> **English README:** [README.md](README.md)
>
> **Overview:** [English](OVERVIEW.md) · [中文](OVERVIEW.zh-CN.md) — formal setup, translation choices, results, and boundaries.
>
> **Detailed report:** [REPORT.md](REPORT.md) · **Part 1:** [PART1.md](PART1.md) · **Part 3:** [PART3.md](PART3.md)

> **声明：** 本工程仅为尝试，可能会有不完备的地方，请各位读者批评指正。

本工程把 Alvin Plantinga 的 S5 模态本体论论证翻译成 Lean 4，并在 K、T、B、KB、S4、K5、KD45、S5、KB4 以及另外十个模态系统中比较其形式有效性，同时建立命题层和一阶层的 Hilbert 证明系统与相应的可靠性/完全性结果。

**项目定位。** 这是一个**翻译与形式化**项目：主要目标是用形式语言尽可能完整、显式地表达论证中的自然语言概念、量词、模态词和未明说的逻辑假设，并让每一步都可被 Lean 检验。它不承担对论证的哲学评价；交付物是翻译规格、形式结果与边界说明，说明文档以逻辑内容为主。

**当前状态。** Lean 4.36.0，`lake build` 成功（82 jobs），`.\verify.cmd` 通过；没有 `sorry`/`admit`，没有自定义公理，审计只出现 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。工程只依赖 Lean 核心库与 `Init`，Lake manifest 不含任何外部包。

属性层现包含全知、道德完美的最小语义分析，以及选定的全能核心 / 自由选择模型；主线 S5 结果仍对属性参数化，不依赖这些独立语义层。

《必然性的本性》第十章简化版（43）把不可超越的伟大等同于处处极大卓越，（44）从卓越单向推出三属性；本工程主定义对应（42）–（45）的组合。较早的（34）只要求伟大蕴含处处卓越；《上帝、自由与恶》的弱版本从原始伟大出发只得到“处处存在且卓越”，推不出原始伟大在实际世界被实例化。`TextualGreatness.lean` 形式化这一弱读法：`primitiveGreat_countermodel` 给出反例；`necessary_attributes_of_box_entailment` 对应（31）。一般 S5 里的“处处”限于评价世界的可及分量。

`DivinePower.lean` 在同一组世界上解释全知、道德完美和全能，证明了联合 S5 定理。四世界例子用可操作的两个控制输入计算两位主体的不同能力。道义层用封闭的布尔行动公式描述义务：既能表达“做 a 或 b”的析取义务，也能表达“不得同时做 a 与 b”的合取禁止；另有指定给主体的命题义务。求援反例见 `DisjunctiveDuty.lean`，合取禁止反例见 `DutyClosure.lean`。详见 [全能与自由选择](OMNIPOTENCE.md#5-反事实回应与同一主体的三属性)。

## 快速开始

在 `plantinga-lean/` 目录下：

```powershell
lake build
.\verify.cmd
```

`Verify.ps1` 依次执行：`lake build`；`lake env lean Audit.lean`（`#print axioms` 审计）；扫描 `sorry`/`admit`；打印关键定理签名。

## 翻译规格摘要

完整的自然语言 → 形式语言对应放在 [OVERVIEW.zh-CN.md](OVERVIEW.zh-CN.md) 与 [REPORT.md](REPORT.md) §1；这里只列主对应：

| 自然语言 | Lean 表示 | 说明 |
|---|---|---|
| 极大卓越 | `MaxExc : World → Being → Prop` | 一元谓词参数；主结果不分析其内部结构。Plantinga 的明确前提是它蕴含全知/全能/道德完美；双条件读法是更强的可选重构 |
| 极大伟大 | `MaxGreat M w x := ∀ v, w R v → MaxExc v x` | 即 `□MaxExc`；不是三属性本身，而是把极大卓越与跨世界的必然结构结合起来；量词范围为 `w` 可及的世界 |
| 上帝存在 / 极大伟大者存在 | `GreatExists M w := ∃ x, Exists w x ∧ MaxGreat M w x` | 见证 `x`；不编码专名、唯一性、人格等 |
| 可能存在极大伟大者 | `PossibleGreat M w := ◇ GreatExists` | 也可在命题骨架中用原子 `G` 表示 |
| 实际存在极大卓越者 | `ActualExcellent M w := ∃ x, Exists w x ∧ MaxExc w x` | 结论的较弱形式 |
| 必然存在 | `□`；主读法取 S5 | S5 为等价关系帧类；比较系统见下表 |
| 必要性前提 | `□(G → □G)` | 命题骨架中是前提；一阶定义论读法下在 S5/S4 中可证 |
| 严肃现实论 | `SeriousActualism M := ∀ w x, MaxExc w x → Exists w x` | 三属性版本逐属性施加 |
| 全知、全能、道德完美 | 简单层：可选原始谓词 `Omniscient`、`Omnipotent`、`MorallyPerfect`；`RichAttributes`：全知与道德完美有内部语义，`Omnipotent` 仍为原始参数；`Omnipotence`：选定的核心 / 自由选择模型 | 文本近读法假设 `MaxExc → O ∧ P ∧ M`；双条件读法取 `MaxExc := O ∧ P ∧ M`。`RichAttributes` 用“认知关系包含实际世界 + 知道所有真命题”（由此得到事实性知识）分析全知；道德完美要求履行理想世界中义务的所有布尔行动公式，以及显式指派给主体的命题义务（非行动义务需指派）。`Omnipotence` 区分 `Omnipotent` 与 `CanGuarantee`，并证明保证读法的 I-omnipotence 在具体模型中不成立；见 [OMNIPOTENCE.md](OMNIPOTENCE.md) |
| 可能世界 | Kripke 帧的 `World` 与 `rel` | 对 Plantinga 的“可能世界”作标准 Kripke 重构，不主张形而上学同一 |

**抽象边界（重要）。**

- **“所有可能世界”** 在当前语义中读作从评价世界可及的所有世界。对单个全通 S5 帧，这等于所有世界；对一般 S5 帧，它是所在等价类；对不要求自反性的系统，它不等于“所有世界”。本工程没有引入全局全称模态或单独的 actuality 算子；“实际”由评价世界 `w` 表示。`Plantinga/Modal/ActualInclusive.lean` 另做了一个**局部**变体：把实际世界加入 `MaxGreat`，但不改变 `□`/`◇`；该变体下自反帧逐点等价，`KB4` 中可能性前提等价且 `◇G` 使评价世界局部自反，因此相关结果不变；但 K5/KD45 常域正结果失效。这个变体不是完整的“所有世界”语义，也不保证非自反帧中的“实际存在⇒可能”（`QF_dead`）；相关 K5/KD45 第一阶对照已移入 [REPORT.md](REPORT.md) 附录 A。更彻底的全局读法仍需重算，本工程未形式化。
- **属性内容**：主结果把 `MaxExc` 当作未解释谓词。Plantinga 的明确前提是单向的：极大卓越蕴含全知、全能、道德完美（*The Nature of Necessity*（44））；他同时允许把这些条件看作定义的后果。因此本工程分两个简单读法：文本近的单向读法（`Plantinga/Modal/AttributeEntailment.lean`，只假设 `MaxExc → O ∧ P ∧ M`）与定义/双条件读法（`Plantinga/Modal/Perfections.lean`，取 `MaxExc := O ∧ P ∧ M`）。这两种简单读法把三属性当作原始谓词；`Plantinga/Modal/RichAttributes.lean` 在不改动主线的前提下进一步分析其中两个：全知用“认知关系包含实际世界 + 知道所有真命题”（由此得到事实性知识），道德完美用封闭的布尔行动公式（含合取、析取、否定）加指派命题义务来刻画，因此既检查析取义务，也检查合取禁止。全能选定的核心 / 自由选择模型在 `Plantinga/Modal/Omnipotence.lean` 中实现：它区分“可能”与“可保证”，但 `CanGuarantee` 不是 `Omnipotent` 的定义；主线中的 `Omnipotent` 仍是原始参数。对象语言仍只有一个谓词符号。极大伟大不是三属性本身；即使取双条件，三属性在实际世界成立也不足以推出 `◇G`（`QF_iffAttrs`），`◇G` 仍是独立的模态前提。全知的 Cantor 式限制见 REPORT §4.9 与 Plantinga–Grim 交换；拒绝 I-omnipotence 的理据见同节及 `OMNIPOTENCE.md` 所引 Plantinga 对 Basingers 的回应。
- **自然语言的其余部分**：本工程不形式化 Plantinga 的整个形而上学、自由意志辩护、上帝论的其他论证，也不编码“上帝”的专名性、唯一性、位格性、行动等。它形式化的是标准重构中的模态论证骨架及其显式语义假设。

## 结果速览

记 `G` 为“存在一个极大伟大的存在者”，`P1 = ◇G`，`P2 = □(G → □G)`。

### 命题层

| 系统 | 框架条件 | `◇□G→□G` | `◇□G→G` | `P1,P2→□G` | `P1,P2→G` |
|---|---|---|---|---|---|
| K | 无 | ✗ | ✗ | ✗ | ✗ |
| T | 自反 | ✗ | ✗ | ✗ | ✗ |
| KB | 对称 | ✗ | ✓ | ✗ | ✓ |
| B | 自反+对称 | ✗ | ✓ | ✓ | ✓ |
| S4 | 自反+传递 | ✗ | ✗ | ✗ | ✗ |
| K5 | 欧几里得 | ✓ | ✗ | ✓ | ✗ |
| KD45 | 序列+传递+欧几里得 | ✓ | ✗ | ✓ | ✗ |
| S5 | 等价关系 | ✓ | ✓ | ✓ | ✓ |
| KB4 | 对称+传递 | ✓ | ✓ | ✓ | ✓ |

每个 ✓ 有对应的 Lean 定理，每个 ✗ 有有限反模型（`Countermodels.lean`）。

### 必要性前提下的等价

在 `P2 := □(G → □G)` 下：

```lean
valid_S5_P2_equivalences :
  ValidIn .S5 (P2 → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_B_P2_equivalences :
  ValidIn .B  (P2 → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_S4_P2_g_iff_box :
  ValidIn .S4 (P2 → (G ↔ □G))
valid_T_P2_g_iff_box :
  ValidIn .T  (P2 → (G ↔ □G))
```

也就是说：

- 在 **S5 与 B** 中，假设 `P2` 时，`◇G`、`G`、`□G` 三者等价；
- 在 **T 与 S4** 中，假设 `P2` 时只有 `G ↔ □G`；`◇G ↔ G` 失败（`not_valid_S4_MOA`、`not_valid_T_MOA`）；
- 这不是说 `P2` 可以省略；它说明：一旦接受 `P2`，命题层的“可能性前提”与结论之间的距离已经被抹平。论证的负担落在 `P2` 与 `◇G` 的可接受性上。

### 一阶层

在 S5 框架 + 严肃现实论下：

```lean
theorem S5_PossibleGreat_imp_GreatExists :
    PossibleGreat M w₀ → GreatExists M w₀
theorem S5_PossibleGreat_imp_ActualExcellent :
    PossibleGreat M w₀ → ActualExcellent M w₀
```

`GreatExists` 与 `ActualExcellent` 的定义见上表。必要性前提 `□(GreatExists → □GreatExists)` 在 S5 和 S4 中都是定理（`S5_necessity_premise`、`S4_necessity_premise`）。

一阶层的一阶语义比较：

| 语义假设 | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | 依据 |
|---|---|---|---|
| S5，常域或变域，+ SA | ✓ | ✓ | 主定理 |
| S5，变域，无 SA | ✗ | ✗ | `QF_varyS5` |
| B，常域，+ SA，裸前提 | ✗ | ✓ | `QF_b` |
| B，加必要性前提 | ✓ | ✓ | `B_MOA_from_necessity` 等 |
| S4/T/K，常域，+ SA | ✗ | ✗ | `QF_rt` |

K5/KD45 家族（常域和变域）的第一阶对照不列入本主线表：其常域正结果依赖可及世界读法，局部 actual-inclusive 变体也不是完整替代语义。模型与限制见 [REPORT.md](REPORT.md) 附录 A。

### 一阶层：必要性前提下与假设冗余

在 S5 + SA 下，`P2` 对 `GreatExists` 是定理，因此：

```lean
S5_PossibleGreat_iff_GreatExists : PossibleGreat ↔ GreatExists
S5_GreatExists_iff_box           : GreatExists ↔ □GreatExists
S5_PossibleGreat_iff_box         : PossibleGreat ↔ □GreatExists
```

在 B 中，若显式假设 `P2`，同样有：

```lean
B_PossibleGreat_iff_GreatExists_of_necessity
B_GreatExists_iff_box_of_necessity
B_PossibleGreat_iff_box_of_necessity
```

在 S4 + SA 中只有 `GreatExists ↔ □GreatExists`（`S4_GreatExists_iff_box`）；`PossibleGreat → GreatExists` 不成立。

此外，假设审计给出两个更弱的充分条件：

```lean
KB4_PossibleGreat_imp_GreatExists    -- 证明不调用 T 公理；但 ◇G 使评价世界局部自反（KB4_possible_world_refl）
KB_PossibleGreat_imp_ActualExcellent -- 对称 + SA 已足够推出实际卓越；这里确实不需要评价世界自反
```

在 `KB4` 中，`◇G` 给出 `w R v`，对称 + 传递推出 `w R w`，所以“证明未使用 T 公理”不等于“前提世界可以不自反”。`KB` 的 `ActualExcellent` 才是真正只靠对称性的弱化。这不改变 S5/B/S4 的对照表，但精确说明了各结论实际需要哪些框架条件。

### 非空洞性检查

`Plantinga/Modal/Nonvacuity.lean` 给出小的具体模型，说明上述框架类和假设不是空的：

```lean
F_top_frameClass   -- 两世界全通帧满足原有九个系统
F_top_extFrameClass -- 同一帧满足扩展系统中除 GL 外的九个
F_gl_GLFrame       -- 两世界、传递、反自反、带降秩函数的 GL 帧
S5_premises_satisfiable -- 命题层 P1、P2 在一个 S5 模型中同时为真
QTop_frameClass    -- 两世界、非空域、MaxExc 处处为真的 QFrame，满足所有原有系统
QTop_seriousActualism, QTop_possibleGreat, QTop_greatExists, QTop_actualExcellent
S5_firstOrder_assumptions_consistent -- S5 主定理的假设与 PossibleGreat 可同时满足（常域）
QVary_not_constantDomain           -- 两世界 S5 模型，域真实随世界变化
S5_varyingDomain_assumptions_consistent -- 变域 S5 模型中上述假设与正结论同样可满足
```

`QTop` 是常域，严肃现实论自动成立；`QVary` 才是真正变域的检查。这些检查只证明假设相容/非空，不证明自然语言概念被忠实表达；忠实性由上述“翻译规格与抽象边界”负责说明。

### 读法敏感性（非主线，详见 REPORT 附录 A）

`Plantinga/Modal/ActualInclusive.lean` 只检验一个局部变体：只把评价世界加入 `MaxGreat`，**不改变** `□`/`◇`。它显示 K5/KD45 常域的正结果依赖读法，但**不是**完整的“所有世界”语义：在非自反且无后继的 `QF_dead` 中，`GreatExistsIncl` 真而 `PossibleGreatIncl` 假（`greatExistsIncl_not_imp_possibleGreatIncl`），所以不保证“实际存在⇒可能”。K5/KD45 家族的第一阶对照因此从主线表移出，完整模型、反例与限制见 [REPORT.md](REPORT.md) 附录 A。

### 十个扩展系统

`MOA = (◇G ∧ □(G→□G)) → G`，`MOABox = (◇G ∧ □(G→□G)) → □G`：

| 系统 | 框架条件 | `◇□G→□G` | `◇□G→G` | `MOABox` | `MOA` |
|---|---|---|---|---|---|
| S4.2 | 自反、传递、有向 | ✗ | ✗ | ✗ | ✗ |
| S4.3 | 自反、传递、弱连通 | ✗ | ✗ | ✗ | ✗ |
| K4 | 传递 | ✗ | ✗ | ✗ | ✗ |
| K4.2 | 传递、有向 | ✗ | ✗ | ✗ | ✗ |
| K4.3 | 传递、弱连通 | ✗ | ✗ | ✗ | ✗ |
| KD | 序列 | ✗ | ✗ | ✗ | ✗ |
| KD4 | 序列、传递 | ✗ | ✗ | ✗ | ✗ |
| KD5 | 序列、欧几里得 | ✓ | ✗ | ✓ | ✗ |
| K45 | 传递、欧几里得 | ✓ | ✗ | ✓ | ✗ |
| GL | 传递、反自反、有秩 | ✗ | ✗ | ✗ | ✗ |

要点：S4.2/S4.3 的收敛性/线性不能替代对称层；K45/KD5 只推出必然性；GL 两者都失败。S4.2/S4.3 加对称性、K45/KD5 加自反性都回到 S5。扩展系统只做命题层；反模型与定理见 [PART3.md](PART3.md)。

### 逆论证

记 `RMOA = (◇¬G ∧ □(G→□G)) → ¬G`，`RMOABox = (◇¬G ∧ □(G→□G)) → □¬G`。

- S5 同时验证正论证与逆论证；
- 最小的不对称其实已在 T 中出现：T 验证 `RMOA`（`valid_T_RMOA`），但不验证 `MOA`（`not_valid_T_MOA`）；
- S4 同样验证 `RMOA`，但不验证 `MOA`，也不验证 `RMOABox`；
- S5 中给定 `P2`，`◇G` 与 `◇¬G` 不能同时成立（`S5_incompatible_possibilities`）。

这些是形式逻辑事实；本工程不对“应接受哪个可能性前提”作取舍判断。

## 证明论与完全性

- 原有九个命题系统：Hilbert 可靠、完全（`complete_of_valid`、`validIn_iff_derivable`，需 `[Enumerable Atom]`）。
- 十个扩展系统中除 GL 外九个：Hilbert 可靠、完全（`complete_ext_of_valid`，`S ≠ GL`）；K45、KD5 的 `MOABox` 有句法推导。
- 一阶层：`QDerivable` 可靠；S5 一阶论证有句法推导（`S5_moaGuarded_derivable`、`S5_actualist_argument_translation_derivable`）；S4 一阶不可证由反模型 + 可靠性得到。
- **一阶完全性**：数学上是标准结果（Gödel 1929/1930；Kripke 1963；Hughes & Cresswell 1996；Fitting & Mendelsohn 1998），但**本工程没有在 Lean 中形式化**它，只按标准结果引用，不写成公理、不写 `sorry`。
- **GL**：本工程只证可靠性、有限反模型、Löb 在 `GLFrame` 上的有效性与不可证性；未证明 GL 的完全性（GL 非 canonical；标准有限模型完全性未在本工程展开）。这是工程范围限制。
- **GL 帧类**：`GLFrame` 使用有秩子类，与标准“传递、反自反、逆良基”帧类的关系未在本工程证明；反模型结果在此子类上有效。

## 约定与边界

- `B` 指**自反 + 对称**帧；`KB` 指仅对称；`KB4` 指对称 + 传递。文献中偶有不同命名，本工程以 `FrameClass` 为准。
- 一阶层有两条互补路线：`Modal/Quantified.lean` 的语义嵌入，以及 `FirstOrder/` 的深嵌入语法 + Hilbert 系统。后者用 possibilist 量词 + `E!`，actualist 读法通过 `relativize` 接入；两条线由 `Bridge.lean` 连接。
- 工程的定理是条件形式：`框架条件 → 语义假设 → 前提 → 结论`。它不证明前提 `◇∃x MaxGreat(x)` 为真，也不证明 S5 是唯一或正确的模态逻辑；这些不是 Lean 证明的结论。
- 属性形式化：主结果只把 `MaxExc` 当作谓词参数；三属性展开有单向（文本近）与双条件（定义）两个可选读法。`RichAttributes.lean` 进一步给出全知与道德完美的内部语义；全能选定核心 / 自由选择模型（`Omnipotence.lean`），但主线中的 `Omnipotent` 仍是参数。见 [OMNIPOTENCE.md](OMNIPOTENCE.md)。总说明见 [REPORT.md](REPORT.md) §4.6、§4.9、§7.5。
- 一阶语言只有一元谓词、变量、`E!`、量词和 `□`；没有函数符号、常元、等号、多元谓词。这足以覆盖目标论证与 Barcan 对应，但不是完整的一阶模态逻辑。
- 没有原生 actualist Hilbert 系统；actualist 读法通过翻译接入 possibilist 系统。
- 没有形式化“实际世界算子”；实际世界是评价点。

## 文件地图

```text
Plantinga.lean                          -- 导入全部模块
Audit.lean                              -- #print axioms 审计
Verify.ps1 / verify.cmd                 -- 构建 + 审计 + sorry 扫描 + 关键签名
OMNIPOTENCE.md                          -- 全能的选定路线（核心 / 自由选择）与实现说明
Plantinga/Modal/
  Syntax.lean                           -- 命题模态逻辑语法
  Semantics.lean                        -- Kripke 语义、有效性
  Frames.lean                           -- 系统、框架条件、公理可靠性
  Propositional.lean                    -- S5 主定理、各系统对照、P2 等价
  Countermodels.lean                    -- 命题层有限反模型
  Quantified.lean                       -- 一阶层语义嵌入、S5 主定理、等价与 KB/KB4 弱化
  DeepQuantified.lean                   -- 一阶模态公式深嵌入与公式级 S5 定理
  QuantifiedCountermodels.lean          -- 一阶层反模型
  ActualInclusive.lean                  -- 非主线：actual-inclusive 局部诊断（见 REPORT 附录 A）
  Perfections.lean                      -- 定义/双条件读法：极大卓越的三属性展开与旧结果迁移
  AttributeEntailment.lean              -- 文本近单向读法：MaxExc → O∧P∧M，反模型与模型分离
  RichAttributes.lean                   -- 全知与道德完美的内部语义；类 S5 迁移、模型与反例
  Omnipotence.lean                      -- 全能的选定模型：核心 / 自由选择、Possible / CanGuarantee / I_Omnipotent
  DivinePower.lean                      -- 在同一组世界上解释全能、全知与道德完美的联合 S5 模型
  DisjunctiveDuty.lean                  -- 反例：逐行动检查会漏掉“做 a 或 b”的析取义务
  DutyClosure.lean                      -- 闭合性测试：两个行动各自获准，但同时做二者被禁止
  TextualGreatness.lean                 -- GF&E 弱读法（原始伟大谓词）的 S5 后果与反模型
  Hilbert.lean                          -- Hilbert 证明系统、可靠性、S5 句法推导
  FrameCorrespondence.lean              -- 公理 ↔ 框架条件（反方向）
  Enumeration.lean                      -- 公式枚举（Enumerable）
  Canonical.lean                        -- 极大一致集、canonical model、真值引理
  Completeness.lean                     -- 九个系统的完全性定理
  Reverse.lean                          -- 逆论证、对称性/不对称性
  Extensions.lean                       -- 十个扩展系统及其语义
  ExtHilbert.lean                       -- 扩展系统的 Hilbert 公理与可靠性
  ExtCanonical.lean                     -- 扩展系统的 canonical model 与真值引理
  ExtCompleteness.lean                  -- 九个 canonical 扩展系统的完全性
  Nonvacuity.lean                       -- 框架类非空、S5 假设相容的具体模型
Plantinga/FirstOrder/
  Syntax.lean                           -- 一阶模态语法（一元谓词、E!、∀、∃）
  Substitution.lean                     -- freeIn/freeFor/subst 及句法引理
  Semantics.lean                        -- ASat/PSat、SeriousActualism、赋值更新
  SubstitutionSemantics.lean            -- 语义替换引理 Sat_subst
  Hilbert.lean                          -- 一阶 Hilbert 系统、可靠性
  Translation.lean                      -- actualist → possibilist 的 relativize 翻译
  Argument.lean                         -- 一阶论证、S5 句法推导、actualist 推论
  Barcan.lean                           -- Barcan/逆 Barcan 与域单调性对应
  Countermodel.lean                     -- S4 一阶反模型与不可证性
  Bridge.lean                           -- 与原 Quantified.lean 语义的桥接
  Perfections.lean                      -- 三属性富解释下的对象语言 actualist 论证
  Alpha.lean                            -- （未导入的）α-转换实验，为将来可能的完全性形式化保留
```

## 关键定理

### 命题层与等价

```lean
valid_S5_MOA, valid_S5_MOABox
valid_S5_P2_equivalences, valid_B_P2_equivalences
valid_S4_P2_g_iff_box, valid_T_P2_g_iff_box
```

### 一阶层

```lean
S5_PossibleGreat_imp_GreatExists
S5_PossibleGreat_imp_ActualExcellent
S5_PossibleGreat_iff_GreatExists
S5_GreatExists_iff_box
S5_PossibleGreat_iff_box
S4_GreatExists_iff_box
B_PossibleGreat_iff_GreatExists_of_necessity
KB4_PossibleGreat_imp_GreatExists
KB_PossibleGreat_imp_ActualExcellent
KB4_possible_world_refl                     -- KB4 中 ◇G 使评价世界局部自反
S5_QPossibleGreat_imp_QGreatExists          -- DeepQuantified
```

### Hilbert、完全性、Barcan

```lean
complete_of_valid, validIn_iff_derivable
complete_ext_of_valid, extValid_iff_derivable
S5_MOA_derivable_formula, S4_MOA_not_derivable
QDerivable.sound
S5_moaGuarded_derivable, S5_actualist_argument_translation_derivable
bf_valid_iff_decreasingDomains, cbf_valid_iff_expandingDomains,
constantDomains_iff_bf_and_cbf
```

### 属性展开（可选技术变体）

```lean
Plantinga.Modal.Perfections.S5_PossibleGreat_imp_GreatExists
Plantinga.Modal.Attributes.S5_PossibleGreat_imp_actualAttributes
Plantinga.Modal.Attributes.S5_PossibleGreat_imp_boxAttributes
Plantinga.Modal.Attributes.QF_attrs_not_PossibleGreat
Plantinga.Modal.Attributes.QF_iffAttrs_not_PossibleGreat
Plantinga.Modal.FO.S5_rich_actualist_argument_valid
```

单向读法与双条件读法的区别见 [REPORT.md](REPORT.md) §4.6；简单/复杂版边界见 §7.5。

### 属性内部语义（全知、道德完美与全能）

```lean
Plantinga.Modal.RichAttributes.omniscient_knows_iff_true
Plantinga.Modal.RichAttributes.omniscient_cell_eq          -- 认知坍缩
Plantinga.Modal.RichAttributes.morallyPerfect_no_forbidden_action
Plantinga.Modal.RichAttributes.morallyPerfect_iff_fulfilsObligations
Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_actualAttributes
Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_boxAttributes
Plantinga.Modal.RichAttributes.S5_rich_assumptions_consistent
Plantinga.Modal.RichAttributes.QF_notOmni_not_omniscient
Plantinga.Modal.RichAttributes.QF_notMoral_not_morallyPerfect
Plantinga.Modal.RichAttributes.DutyClosure.closure_catches_conjunctive_prohibition

-- 全能的选定模型：核心 / 自由选择
Plantinga.Modal.Omnipotence.CoreChoiceModel.Omnipotent
Plantinga.Modal.Omnipotence.CoreChoiceModel.CanGuarantee
Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent
Plantinga.Modal.Omnipotence.CoreChoiceModel.canGuarantee_imp_possible
Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent_imp_Omnipotent
Plantinga.Modal.Omnipotence.boolModel_omnipotent_and_not_I_Omnipotent
Plantinga.Modal.Omnipotence.omnipotent_not_imp_I_Omnipotent
```

说明见 [REPORT.md](REPORT.md) §4.9；全能的选定路线、模型与边界见 [OMNIPOTENCE.md](OMNIPOTENCE.md)。

## 参考文献

- Alvin Plantinga, *The Nature of Necessity*, Oxford University Press, 1974.
- Alvin Plantinga, *God, Freedom, and Evil*, Harper & Row, 1974; reprint Eerdmans, 1977.
- Graham Oppy, “Ontological Arguments,” *The Stanford Encyclopedia of Philosophy*, §8 (Modal), <https://plato.stanford.edu/entries/ontological-arguments/>.
- Kurt Gödel, “Die Vollständigkeit der Axiome des logischen Funktionenkalküls,” *Monatshefte für Mathematik und Physik* 37 (1930), 349–360.
- Saul A. Kripke, “Semantical Analysis of Modal Logic I: Normal Modal Propositional Calculi,” *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 9 (1963), 67–96.
- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996.
- Melvin Fitting and Richard L. Mendelsohn, *First-Order Modal Logic*, Kluwer, 1998.
- Patrick Blackburn, Maarten de Rijke, and Yde Venema, *Modal Logic*, Cambridge University Press, 2001.
- George Boolos, *The Logic of Provability*, Cambridge University Press, 1993.
- Christoph Benzmüller and Bruno Woltzenlogel Paleo, “Gödel's God in Isabelle/HOL,” *Archive of Formal Proofs*, 2013, <https://www.isa-afp.org/entries/GoedelGod.shtml>.
- Christoph Benzmüller, Leon Weber, and Bruno Woltzenlogel Paleo, “Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy,” *Logica Universalis* 11 (2017), 139–151, <https://doi.org/10.1007/s11787-017-0160-9>.
- John Rushby, “Mechanized Analysis of Anselm's Modal Ontological Argument,” *International Journal for Philosophy of Religion* 89 (2021), 135–152, <https://doi.org/10.1007/s11153-020-09768-6>.
- Peter Fritz, Tien-Chun Lo, and Joseph C. Schmid, “Symmetry lost: A modal ontological argument for atheism?,” *Noûs* 60(2) (2026), 313–327, <https://doi.org/10.1111/nous.70009>.
- Kenneth L. Pearce and Ted Poston, “Metaphysical symmetry and the modal ontological argument,” *Religious Studies* (2026), 1–13, <https://doi.org/10.1017/S0034412526101905>.
- Peter van Inwagen, “Some Remarks on the Modal Ontological Argument,” *Philo* 12(2) (2009), 217–227, <https://doi.org/10.5840/philo200912215>.
- Alvin Plantinga, “Reply to the Basingers on Divine Omnipotence,” *Process Studies* 11(1) (1981), 25–29.
- Alvin Plantinga, “Divine Knowledge,” in C. S. Evans and M. Westphal (eds.), *Christian Perspectives on Religious Knowledge*, Eerdmans, 1993, pp. 40–65.
- Alvin Plantinga and Patrick Grim, “Truth, Omniscience, and Cantorian Arguments: An Exchange,” *Philosophical Studies* 71 (1993), 267–306.
- Edward R. Wierenga, *The Nature of God: An Inquiry into Divine Attributes*, Cornell University Press, 1989.
- Edward R. Wierenga, “Omniscience,” *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/omniscience/>.
- Joshua Hoffman and Gary S. Rosenkrantz, “Omnipotence,” *The Stanford Encyclopedia of Philosophy* (Summer 2026 Edition), <https://plato.stanford.edu/archives/sum2026/entries/omnipotence/>.
- Mark C. Murphy, “Perfect Goodness,” *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/perfect-goodness/>.
- jamesj64, `lean-modal-logic`, <https://github.com/jamesj64/lean-modal-logic>.
- Bulhwi Cha, `lean-notes`, <https://git.sr.ht/~chabulhwi/lean-notes>.
- Lean 4 documentation and theorem prover, <https://lean-lang.org/>.

更完整的翻译规格、技术细节与反模型表见 [REPORT.md](REPORT.md)；第一部分（命题层完全性、框架对应、一阶 Hilbert 与 Barcan）见 [PART1.md](PART1.md)；第三部分（更多模态系统）见 [PART3.md](PART3.md)。
