# 普兰丁格 S5 模态本体论证明的 Lean 4 形式化

> **总览：** [中文](OVERVIEW.zh-CN.md) · [English](OVERVIEW.md)

> **声明：** 本工程仅为尝试，可能会有不完备的地方，请各位读者批评指正。

**摘要.** 本工程在 Lean 4.36.0 中把 Alvin Plantinga 的 S5 模态本体论证明翻译成形式语言，并在 K、T、B、KB、S4、K5、KD45、S5、KB4 等正规模态系统中检验其形式有效性。首要目标是**忠实翻译**：列出自然语言概念与 Lean 表示的对应，把论证依赖的框架条件、严肃现实论、域语义等假设显式化，并为正结果给出证明、为负结果给出有限反模型。主要结论是：

1. **命题层**：S5 验证“正论证”（从 `◇G` 和 `□(G → □G)` 推出 `G` 和 `□G`）；S4 不能验证它；B、K5/KD45、KB、KB4 在“裸 collapse”和“带必要性前提的论证”上有精细差异。
2. **一阶层**：在 S5 框架 + 严肃现实论（serious actualism）下，`PossibleGreat → GreatExists` 和 `PossibleGreat → ActualExcellent` 都成立；必要性前提 `GreatExists → □GreatExists` 在 S5 和 S4 中都是定理。常域/变域与 B 的反模型显示“存在”假设和模态系统的共同作用；K5/KD45 的第一阶对照因依赖可及世界读法，不进入主线表，见附录 A。
3. **必要性前提下的等价**：在 `P2 := □(G → □G)` 下，S5 与 B 中 `◇G ↔ G ↔ □G`；T 与 S4 中只有 `G ↔ □G`。一阶层 S5 中 `PossibleGreat ↔ GreatExists ↔ □GreatExists`；B 中在显式假设 `P2` 时同样成立。这把论证的负担精确定位到 `P2` 与可能性前提。
4. **假设审计与非空洞性**：在严肃现实论下，`KB4`（对称 + 传递）已足够推出 `GreatExists`，`KB`（仅对称）已足够推出 `ActualExcellent`。但这不等于前提世界可以不自反：在 `KB4` 中，`◇G` 给出的 `w R v` 经对称与传递推出 `w R w`（`KB4_possible_world_refl`），所以只是证明没有调用 T 公理，评价世界是**局部自反**的；`KB` 的 `ActualExcellent` 才确实只需要对称性。`Nonvacuity.lean` 给出具体有居民的帧/模型，包括一个真正变域的 S5 模型 `QVary`，证明主要框架类与 S5 假设相容。
5. **命题层句法**：构造了带假设的 Hilbert 系统，证明其可靠性，并在 S5 中实际推导出论证；同时用反模型 + 可靠性证明 S4 连论证的蕴含形式都不可证。原有九个命题系统与扩展系统中除 GL 外的九个都有完全性；一阶 Hilbert 系统有可靠性、S5 句法推导、S4 反模型和 Barcan 对应。
6. **逆论证**：S5 同时验证正论证和逆论证（从 `◇¬G` 推出 `□¬G`）；S4 则正论证到实际存在失败，而逆论证到实际不存在成功。S5 中给定 `P2`，`◇G` 与 `◇¬G` 不能同时成立。
7. **边界**：Lean 证明的是条件句 `(框架条件) → (语义假设) → (前提) → (结论)` 的有效性，不证明可能性前提 `◇∃x MaxGreat(x)`，不证明 S5 是形而上学模态的正确逻辑，也不主张 Kripke 语义穷尽了 Plantinga 的全部形而上学。**一阶完全性**按标准结果引用，不在本工程内形式化（§9.7）；**GL 完全性**未形式化；十个扩展系统只做命题层。
8. **属性展开（可选技术变体，§4.6）**：主结果对 `MaxExc` 参数化。文本近读法只假设 `MaxExc → O ∧ P ∧ M`（`AttributeEntailment.lean`）；定义/双条件读法直接取 `MaxExc := O ∧ P ∧ M`（`Perfections.lean`）。前者足以迁移 S5 结果并推出实际/可及世界上的三属性，且不假设逆方向；`QF_attrs` 显示三属性可成立而 `MaxExc` 假，故单向读法不使三属性成为极大卓越的充分条件。即使取双条件，三属性在某世界实际成立也不足以推出 `◇G`（`QF_iffAttrs`），因为极大伟大还要求跨世界的必然结构。对象语言仍只有一个“卓越”谓词。
9. **读法敏感性的边界（附录 A，非主线）**：在主定义中 `MaxGreat` 只量化可及世界。局部 actual-inclusive 变体（`MaxGreatIncl`）只强化极大伟大，不改变 `□`/`◇`；它在自反系统与 `KB4` 的相关结论上保持等价，但**不是**统一的“所有世界”语义，也不保证非自反世界中的“实际存在 ⇒ 可能”：`QF_dead` 满足 `GreatExistsIncl` 却不满足 `PossibleGreatIncl`（`greatExistsIncl_not_imp_possibleGreatIncl`）。K5/KD45 常域下 `PossibleGreat → GreatExists` 由 ✓ 变为 ✗（`K5_actualInclusive_greatExists_invalid`、`KD45_actualInclusive_greatExists_invalid`），说明该正结果依赖读法。K5/KD45 家族的第一阶对照已整体移出主线表，降为附录 A；不作为“已解决”的读法方案。
10. **属性内部语义（§4.9）**：`RichAttributes.lean` 在不改变主论证的前提下，把全知分析为“包含实际世界的认知关系 + 知道所有真命题”（`Omniscient`，由此得到事实性知识），并证明全知者的认知替代集坍缩为单点（`omniscient_cell_eq`）；把道德完美分析为“归属于该主体的每项义务均被履行”（`MorallyPerfect`），其义务内容由对否定/合取/析取封闭的布尔行动公式以及显式指派命题组成，使用独立于模态关系的道义关系（在用于一致性检查的模型中设为序列且非自反），并允许超义务行动；析取义务与合取禁止的闭合性反例分别见 `DisjunctiveDuty.lean`、`DutyClosure.lean`。全能选定**核心 / 自由选择**模型（`Omnipotence.lean`，`OMNIPOTENCE.md` 路线 3）：`Omnipotent` 能强现实化每个可行核心，`CanGuarantee` 表示能选出一个核心并保证所有相容自由选择都满足命题；`boolModel` 证明 `Possible(alwaysRight) ∧ Omnipotent ∧ ¬CanGuarantee`，且保证读法的 `I_Omnipotent` 不成立；一般地 `I_Omnipotent → Omnipotent` 但反方向失败。该模型是独立的选定语义层，主 S5 迁移中的 `Omnipotent` 仍为原始参数；S5 主推理在富语义下仍有效（`S5_PossibleGreat_imp_actualAttributes`、`S5_PossibleGreat_imp_boxAttributes`），S4 反模型保持。

形式化模块只使用 Lean 核心库与 `Init`；Lake manifest 不含任何外部包，全新克隆无需解析或下载 Mathlib 等依赖。`lake build` 全绿，审计只显示 Lean 标准公理，没有 `sorry`，没有用户自定义公理。

---

## 1. 论证的重构与翻译规格

### 1.1 Plantinga 的定义

本工程的首要任务不是对论证作哲学评价，而是**把论证忠实地翻译成形式语言**。这里的“忠实”指：论证的每个前提和结论都有显式公式；未说出的语义假设（模态系统、域语义、严肃现实论等）作为显式假设出现；正结果有证明、负结果有反模型；没有被形式化的自然语言内容明确列出（§1.4、§7）。它不要求把 Plantinga 的全部形而上学、神学或自然语言修辞编码进 Lean。

Plantinga 在 *The Nature of Necessity* (1974) 和 *God, Freedom, and Evil* (Harper & Row, 1974；Eerdmans 1977 重印) 中给出了一个基于 S5 的模态本体论证明。标准重构（参见 SEP “Ontological Arguments” §8）使用两个概念：

- **极大卓越**（maximal excellence）：一个存在者在世界 `w` 中的卓越达到最大；按常见重构，这包含（或被定义为）全知、全能、道德完美。严格按 Plantinga 的论证原文，三属性是极大卓越的**必要内容**（见下）；把它直接等同于三属性合取是更强的定义读法。
- **极大伟大**（maximal greatness）：一个存在者在所有可能世界中都具有极大卓越；用模态语言说，就是“必然地极大卓越”。

**文本版本：主定义对应哪一处。** 需要区分 Plantinga 的两处表述。*The Nature of Necessity* (1974) 第十章简化版给出的组合是：

> (42) There is a possible world in which maximal greatness is exemplified.
>
> (43) A being has maximal greatness in a given world if and only if it has maximal excellence in every world.
>
> (44) A being has maximal excellence in a given world only if it has omniscience, omnipotence, and moral perfection in that world.
>
> (45) If a being has maximal excellence in every world, then it has maximal greatness in every world.

本工程主定理的组合更接近 **(42)–(45)**：极大伟大按 (43) 的定义性展开取 `MaxGreat := □MaxExc`，而三属性在 (44) 中只取单向 `MaxExc → O ∧ P ∧ M`（`AttributeEntailment`）。因此主版本不是把 GF&E 的弱读法当作字面直译；准确地说，是采用 NN 简化版的跨世界双条件，同时保留 (44) 的单向属性蕴含。

另一方面，*God, Freedom, and Evil* (1974), pp. 108–112 的 (27)–(31) 使用原始伟大谓词：它单向蕴含处处极大卓越（(30) 一带），极大卓越再单向蕴含每个世界的三属性（(31) 带有 `□`）。在这个更弱的版本下，从 `◇∃x Great(x)` 只能推出每个可及世界有一个对象具有三属性，不能推出**原始** `Great` 或 `MaxExc` 在评价世界被实例化。`TextualGreatness.lean` 形式化了这一弱读法：`possibleGreat_to_necessaryExcellence` 是弱的正面结果，`primitiveGreat_countermodel` 证明从该弱前提推不出原始 `Great` 的实际实例化。`necessary_attributes_of_box_entailment` 则记录 (31) 在可及 S5 分量上需要把三属性归于同一个见证者。

因此本工程区分三个层次：

* **主定义（NN (42)–(45) 简化版）**：`MaxGreat := □MaxExc`；`AttributeEntailment` 为 `MaxExc → O ∧ P ∧ M`；
* **GF&E 弱读法（`TextualGreatness.lean`）**：原始 `Great` 只单向蕴含 `□MaxExc`；弱版本推不出原始 `Great` 的实际实例化；
* **属性读法（§4.6、§4.9）**：`MaxExc` 与三属性的关系另有“文本近单向”与“定义/双条件”两种变体。

无论取哪一种，**极大伟大都不是 O/P/M 三属性的合取本身**：`MaxGreat = □MaxExc`，它把“极大卓越”与跨世界的必然性结构结合起来。本工程主线把 `MaxExc` 当作谓词参数；两种属性读法在 §4.6 分别形式化。

在 Lean 中，一阶层把极大卓越处理成一个一元谓词 `MaxExc : World → Being → Prop`；它的内部结构——全知、全能、道德完美——不影响论证的有效性。属性层有两个简单变体：单向读法（`AttributeEntailment.lean`）和双条件读法（`Perfections.lean`，§4.6）；`RichAttributes.lean` 另给出全知与道德完美的最小内部语义（§4.9），全能选定核心 / 自由选择模型见 §4.9，但主线的 `Omnipotent` 仍是参数。下面的主定义仍用 `MaxExc` 书写，因为这些展开都不改变模态结构：

```text
MaxGreat(w,x)    := ∀ v, R(w,v) → MaxExc(v,x)          -- 即 □MaxExc
GreatExists(w)   := ∃ x, Exists(w,x) ∧ MaxGreat(w,x)
PossibleGreat(w) := ∃ v, R(w,v) ∧ GreatExists(v)      -- 即 ◇GreatExists
ActualExcellent(w) := ∃ x, Exists(w,x) ∧ MaxExc(w,x)
```

`Exists(w,x)` 是“x 在世界 w 中存在”的谓词；一阶量词只作用于当前世界中存在的对象（actualist 读法）。`GreatExists` 的结论明确包含 `Exists`，避免把“x 是极大伟大的”误当成“x 存在”。

论证的两种常见形式如下。

**（A）定义论读法（Plantinga 定义）**

```text
P: ◊∃x MaxGreat(x)        -- 可能有一个极大伟大者
--------------------------------------
C: ∃x MaxGreat(x)          -- 实际上有一个极大伟大者
C': ∃x MaxExc(x)           -- 实际上有一个极大卓越者
```

**（B）SEP 的命题骨架**

```text
P1: ◇G
P2: □(G → □G)
----------------
    □G
    G
```

其中 `G` 可读作“存在一个极大伟大者”或“上帝存在”。在定义论读法下，如果取 `G := GreatExists = ∃x□MaxExc(x)`，那么 `P2` 在 S5 中其实是定理（见 §4.3）；在命题骨架里，`G` 被当作原子命题，`P2` 是额外前提。本工程同时形式化了这两种读法，并明确区分它们。

### 1.2 需要分清的三组滑移

形式化 Plantinga 的论证时，以下几组公式很容易被混同；本工程在 Lean 中把它们分开：

1. **`◊∃x□E(x)` 与 `◊□∃x E(x)`**：前者是“可能有一个必然极大卓越者”，后者是“可能必然存在某个极大卓越者”。前者才是 Plantinga 的定义论前提；后者涉及“必然存在一个”与“存在一个必然的”之间的量词/模态次序，不能混用。
2. **`∃x□E(x)` 与 `∃x E(x)`**：前者是“有一个必然极大卓越者”（极大伟大），后者是“实际存在一个极大卓越者”。S5 中前者蕴含后者（用 `T`），但二者并非同一命题；在不要求自反性的系统（如 K5/KD45，按当前可及世界读法）中前者不蕴含后者。读法细节见附录 A。
3. **`G` 作为原子命题与 `G` 作为 `∃x□E(x)`**：原子读法下 `□(G → □G)` 是独立前提；定义论读法下，`G → □G` 可以从“极大伟大”的定义和 S5（以及严肃现实论）推出。B 系统正好体现了这两种读法的差别：裸 `◇G → G` 不成立，但加上 `□(G → □G)` 后，B 可以推出 `G`（甚至 `□G`）。

### 1.3 严肃现实论

Plantinga 自己接受**严肃现实论**：一个对象在一个世界中具有属性，仅当它在该世界中存在；用他的话说，“a being has no properties at all … in a world in which it does not exist.”（*The Nature of Necessity*, 1974）本工程把它形式化为：

```lean
def SeriousActualism (M : QFrame Being) : Prop :=
  ∀ w x, M.MaxExc w x → M.Exists w x
```

在这个假设下，`MaxGreat`（在每个可及世界都极大卓越）自动蕴含每个可及世界中的存在：

```lean
theorem maxGreat_implies_existence (hSA : SeriousActualism M)
    (hMG : MaxGreat M w x) :
    ∀ v, M.rel w v → M.Exists v x ∧ M.MaxExc v x
```

没有这个假设，`MaxExc` 可以适用于不存在的对象；`QF_varyS5` 反模型表明，即便在 S5 中，论证也会失败（见 §4.5）。因此，严肃现实论不是装饰性假设，而是论证有效性的实质条件之一。

### 1.4 翻译规格与抽象边界

下表汇总主对应关系；更完整的讨论见 [OVERVIEW.zh-CN.md](OVERVIEW.zh-CN.md) §2。

| 自然语言 | Lean 表示 | 抽象/说明 |
|---|---|---|
| 极大卓越 | `MaxExc : World → Being → Prop` | 自由一元谓词参数；主结果不分析其内部结构 |
| 极大伟大 | `MaxGreat M w x := ∀ v, M.rel w v → MaxExc v x` | 即 `□MaxExc`；量词范围为 `w` 可及的世界 |
| 上帝存在 | `GreatExists M w := ∃ x, M.Exists w x ∧ MaxGreat M w x` | 见证 `x`；不编码专名、唯一性、位格等 |
| 可能存在极大伟大者 | `PossibleGreat M w := ◇ (GreatExists M) w` | 命题骨架中对应 `◇G` |
| 实际存在极大卓越者 | `ActualExcellent M w := ∃ x, M.Exists w x ∧ MaxExc w x` | 较弱结论 |
| 必然 | `□` | 主读法 S5；其他系统另行比较 |
| 必要性前提 | `□(G → □G)` | 原子读法中为额外前提；定义论读法中在 S5/S4 可证 |
| 严肃现实论 | `SeriousActualism M := ∀ w x, MaxExc w x → M.Exists w x` | 三属性变体逐属性施加 |
| 可能世界 | Kripke 帧的 `World` 与 `rel` | 对 Plantinga“最大可能事态”的标准模态抽象 |
| 所有可能世界 | 从评价世界可及的世界 | 单簇全通 S5 中等于所有世界；一般 S5 中是等价类；不要求自反性的系统中不相同 |
| 实际世界 | 评价世界 `w0` | 没有独立 actuality 算子或实际世界常元 |
| 全知、全能、道德完美 | 简单层：三个原始谓词；`RichAttributes`：全知与道德完美有内部语义，`Omnipotent` 仍为参数；`Omnipotence`：选定的核心 / 自由选择模型 | 简单层只做合取展开；`RichAttributes` 另行给出知识/道义—行动语义（§4.9）；全能选定模型区分 `Omnipotent` 与 `CanGuarantee`，主线仍把 `Omnipotent` 当作参数，见 `OMNIPOTENCE.md` |

**Adequacy 标准。** 一个阶段的翻译在下述意义上 adequate：每个前提/结论有显式公式；每条定理所需的语义假设是显式 Lean 假设；正结果有证明、负结果有反模型；未表示的自然语言内容被记录。这是规格说明，不是 Lean 能自动检查的元性质。`Nonvacuity.lean` 的模型只证明假设相容与框架类非空，不替代这一说明。

**“所有世界”的读法。** `MaxGreat` 与 `□` 量化从评价世界可及的世界。在一般 S5 帧中可及关系可以有多个等价类；若把“所有可能世界”读作单一全通簇，那是 S5 的一个特例。本工程**没有**引入全局全称模态或单独的 actuality 算子，也没有把“实际世界”加入 `□` 的一般语义。`ActualInclusive.lean`（附录 A）只研究了一个*局部*变体：把评价世界加入 `MaxGreat` 的定义（`MaxGreatIncl`），而 `□`/`◇` 保持原义。该变体在自反系统与 `KB4` 的相关结论上保持等价，但**不是**统一的“所有世界”语义；由于 `◇` 仍只看可及世界，非自反且无后继的世界仍可满足 `GreatExistsIncl` 而不满足 `PossibleGreatIncl`（`QF_dead`、`greatExistsIncl_not_imp_possibleGreatIncl`）。K5/KD45 常域的 `GreatExists` 正结果依赖原来的可及世界读法，相关对照已从主线表移入附录 A；更彻底的全局读法仍需重算。该边界在 §7.2 与 §7.4 再次列出。

---

## 2. Lean 工程结构

### 2.1 文件地图

```text
Plantinga.lean                          -- 导入所有模块
Audit.lean                              -- #print axioms 审计
Verify.ps1                              -- 构建 + 审计 + sorry 扫描
OMNIPOTENCE.md                          -- 全能的选定路线（核心 / 自由选择）与实现说明
Plantinga/Modal/
  Syntax.lean                           -- 命题模态逻辑语法（深嵌入）
  Semantics.lean                        -- Kripke 语义、有效性
  Frames.lean                           -- 系统、框架条件、公理可靠性
  Propositional.lean                    -- 命题层 S5 主定理、各系统对照、P2 等价
  Countermodels.lean                    -- 命题层有限反模型
  Quantified.lean                       -- 一阶层语义嵌入、S5 主定理、等价与 KB/KB4 弱化
  DeepQuantified.lean                   -- 一阶模态公式的深嵌入与公式级 S5 定理
  QuantifiedCountermodels.lean          -- 一阶层反模型
  Perfections.lean                      -- 定义/双条件读法：极大卓越的三属性展开与旧结果迁移
  AttributeEntailment.lean              -- 文本近的单向读法：MaxExc → O∧P∧M，属性反模型与模型分离
  RichAttributes.lean                   -- 富语义层：全知、道德完美（布尔行动公式闭合）、S5 迁移与分离模型
  Omnipotence.lean                      -- 全能的选定模型：核心 / 自由选择、Possible / CanGuarantee / I_Omnipotent
  DivinePower.lean                      -- 在全能模型世界上联合解释全知、道德完美与全能，并证明联合 S5 定理
  DisjunctiveDuty.lean                  -- 反例：逐行动检查会漏掉“做 a 或 b”的析取义务
  DutyClosure.lean                      -- 反例：两个行动各自获准但同时做二者被禁止；闭合公式捕获该违反
  TextualGreatness.lean                 -- GF&E 弱读法（原始伟大谓词）的 S5 后果与反模型
  Hilbert.lean                          -- Hilbert 证明系统、可靠性、S5 句法推导
  FrameCorrespondence.lean              -- 公理模式 ↔ 框架条件（反方向）
  Enumeration.lean                      -- 公式枚举（Enumerable）
  Canonical.lean                        -- 极大一致集、canonical model、真值引理
  Completeness.lean                     -- 九个系统的完全性定理
  Reverse.lean                          -- 逆论证、对称性/不对称性
  Extensions.lean                       -- 第三部分：十个扩展系统及其语义
  ExtHilbert.lean                       -- 扩展系统的 Hilbert 公理与可靠性（含 .2/.3w/Löb）
  ExtCanonical.lean                     -- 扩展系统的 canonical model 与真值引理
  ExtCompleteness.lean                  -- 九个 canonical 扩展系统的完全性与不可证性
  Nonvacuity.lean                       -- 框架类非空、S5 假设相容的具体模型
Plantinga/FirstOrder/
  Syntax.lean                           -- 一阶模态语法
  Substitution.lean                     -- freeIn / freeFor / subst
  Semantics.lean                        -- ASat / PSat / SeriousActualism
  SubstitutionSemantics.lean            -- 语义替换引理 Sat_subst
  Hilbert.lean                          -- 一阶 Hilbert 系统与可靠性
  Translation.lean                      -- relativize 翻译
  Argument.lean                         -- 一阶论证与 S5 句法推导
  Barcan.lean                           -- Barcan 与域单调性对应
  Countermodel.lean                     -- S4 一阶反模型
  Bridge.lean                           -- 与原语义定义桥接
  Perfections.lean                      -- 对象语言在富解释下的 actualist 论证
  Alpha.lean                            -- （未导入的）α-转换实验，为将来可能的完全性形式化保留
```

### 2.2 命题层：深嵌入

`Syntax.lean` 定义了带原子、假、蕴含和 `□` 的公式；`◇` 由 `¬□¬` 定义。`Semantics.lean` 定义框架、模型和满足关系：

```lean
structure Frame where
  World : Type
  rel : World → World → Prop

structure Model (F : Frame) (Atom : Type) where
  val : Atom → F.World → Prop

def Sat (M : Model F Atom) (w : F.World) : Formula Atom → Prop
  | .atom a => M.val a w
  | .falsum => False
  | .imp φ ψ => Sat M w φ → Sat M w ψ
  | .box φ => ∀ v, F.rel w v → Sat M v φ
```

这是标准的 Kripke 语义，且 `◇` 通过经典逻辑与 `∃ v` 等价（`Sat.diamond`）。`Frames.lean` 定义系统与框架条件，并证明每条特征公理在相应框架类上的可靠性。

### 2.3 一阶层：语义嵌入

一阶层的主体采用**语义嵌入**：`QFrame` 直接包含世界类型、可及关系、对象类型、存在谓词和极大卓越谓词；`Box`/`Dia` 直接定义为对可及世界的全称/存在量化；`MaxGreat`、`GreatExists`、`PossibleGreat`、`ActualExcellent` 是普通的 Lean 定义。这样做的理由是把语义假设（常域/变域、存在谓词、严肃现实论）逐条显式暴露出来，并可以直接用有限模型做反例；命题层则保留完整的深嵌入语法、语义和证明论。

为了不让“一阶没有句法”成为一个缺口，`DeepQuantified.lean` 另外提供了一个带变量、量词和 `□` 的一阶模态公式深嵌入 `QFormula`，以及公式级定理：

```lean
theorem S5_QPossibleGreat_imp_QGreatExists :
    QSat M w₀ σ qPossibleGreat → QSat M w₀ σ qGreatExists
```

它通过桥接引理 `QSat_qGreatExists`、`QSat_qPossibleGreat` 与 `Quantified.lean` 的语义主定理相连，因此公式级命题和语义级命题是同一个结果的两面。`DeepQuantified.lean` 本身只实现了这个论证所需的最小语言（一个一元谓词、量词、`□`）；更完整的一阶语法、替换、量词公理与 Barcan 对应由 `FirstOrder/` 在 §9.3 提供。`FirstOrder/Perfections.lean` 再把这个一阶句法层接到三属性富解释上（§4.6）。

`Modal/Perfections.lean` 在 `QFrame` 之上做了一层语义扩展：新增全知、全能、道德完美三个语义谓词，并把 `MaxExc` 解释为它们的合取。它没有改变 `Quantified.lean` 的主定义或证明，而是通过 `toQFrame` / `ofQFrame` 两个方向把旧 S5/S4 结果迁移过来（§4.6）。`FirstOrder/Perfections.lean` 再把这一富解释接到 `FirstOrder/Argument.lean` 的 object-language 论证上。

### 2.4 系统、公理与框架条件

工程使用以下系统；注意 `B` 在本工程中取 **自反 + 对称** 框架（`K+T+B`），`KB` 取 **仅对称** 框架，以避免文献中的命名歧义：

| 系统 | 框架条件 `FrameClass` | Hilbert 公理（除 K 与 diaMono 外） |
|---|---|---|
| K | 任意 | — |
| T | 自反 | T |
| KB | 对称 | B′ |
| B | 自反 + 对称 | T, B′ |
| S4 | 自反 + 传递 | T, 4 |
| K5 | 欧几里得 | 5′ |
| KD45 | 序列 + 传递 + 欧几里得 | D, 4, 5′ |
| S5 | 等价关系（自反 + 对称 + 传递） | T, 4, 5′ |
| KB4 | 对称 + 传递 | B′, 4 |

其中 `5′ : ◇□φ → □φ` 是标准 `5 : ◇φ → □◇φ` 的对偶形式；`B′ : ◇□φ → φ` 是标准 `B : φ → □◇φ` 的对偶形式。它们分别在欧几里得框架和对称框架上可靠；在正规模态逻辑中与标准形式等价。`diaMono : □(φ → ψ) → (◇φ → ◇ψ)` 在所有框架上有效，是为了让句法推导中的“可能性单调性”步骤更直接。

框架条件对应关系（`Frames.lean`）：

```lean
theorem euclidean_of_symmetric_transitive
theorem symmetric_of_reflexive_euclidean
theorem transitive_of_reflexive_euclidean
theorem s5_iff_reflexive_euclidean
theorem kb4_euclidean
```

特别地，`S5` 可以等价地由“自反 + 欧几里得”刻画，也可以由“自反 + 对称 + 传递”刻画；`KB4` 的对称 + 传递已经蕴含欧几里得性。

关于“所有可能世界”：本工程把 S5 框架类取为**所有等价关系**（可以有多个等价类）。主定理对所有这样的框架成立，因此比“单一全通框架（universal S5）”更强；如果按 Plantinga 的字面意思把“所有可能世界”理解为绝对全部世界，那么取单簇/全通 S5 即可，它是本工程结果的一个特例。

---

## 3. 命题层结果

### 3.1 推理链

`Propositional.lean` 把论证拆成如下链条：

```text
P1: ◇G
P2: □(G → □G)
----------------
    ◇□G              -- 由 P1, P2 和 diaMono
    □G               -- 由 ◇□G 和 5′（欧几里得性）
    G                -- 由 □G 和 T（自反性）
```

对应的 Lean 定理：

```lean
premises_entail_diaBox    : ValidOn ... (((◇G) ∧ (□(G → □G))) → ◇□G)
valid_S5_diaBoxImpBox     : ValidIn .S5 (◇□G → □G)
valid_S5_diaBoxImpG       : ValidIn .S5 (◇□G → G)
valid_S5_MOABox           : ValidIn .S5 (MOABox G)
valid_S5_MOA              : ValidIn .S5 (MOA G)
```

注意 `◇□G → G` 只需要对称性（`B′`），不需要欧几里得性；`◇□G → □G` 需要欧几里得性（`5′`）。这个区分是理解各系统差异的关键。

### 3.2 比较表

表中 `P1,P2` 表示 `◇G` 与 `□(G → □G)` 同时成立；`MOA` 是 `(◇G ∧ □(G → □G)) → G`，`MOABox` 是 `(◇G ∧ □(G → □G)) → □G`。每个 ✓ 都有 Lean 定理，每个 ✗ 都有有限反模型。

| 系统 | 框架条件 | `◇□G→□G` | `◇□G→G` | `P1,P2→□G` | `P1,P2→G` |
|---|---|---|---|---|---|
| K | 任意 | ✗ | ✗ | ✗ | ✗ |
| T | 自反 | ✗ | ✗ | ✗ | ✗ |
| KB | 对称 | ✗ | ✓ | ✗ | ✓ |
| B | 自反+对称 | ✗ | ✓ | ✓ | ✓ |
| S4 | 自反+传递 | ✗ | ✗ | ✗ | ✗ |
| K5 | 欧几里得 | ✓ | ✗ | ✓ | ✗ |
| KD45 | 序列+传递+欧几里得 | ✓ | ✗ | ✓ | ✗ |
| S5 | 等价关系 | ✓ | ✓ | ✓ | ✓ |
| KB4 | 对称+传递 | ✓ | ✓ | ✓ | ✓ |

### 3.3 反模型

命题层的四个核心反模型如下（世界用 `0,1,2` 表示）：

| 模型 | 框架 | 可及关系 | `G` 为真的世界 | 反驳 |
|---|---|---|---|---|
| `F_rt` | T / S4 | `0→0, 0→1, 1→1` | `1` | `◇□G→□G`、`◇□G→G`、`MOA`、`MOABox` |
| `F_kb` | KB | `0↔1, 0↔2`（无自环） | `0,1` | `◇□G→□G`、`MOABox` |
| `F_b` | B | `0↔1, 0↔2` 且所有自环 | `0,1` | 仅 `◇□G→□G` |
| `F_k5` | K5 / KD45 | `0→1, 1→1` | `1` | `◇□G→G`、`MOA` |

这些模型对应 `Countermodels.lean` 中的 `F_rt`、`F_kb`、`F_b`、`F_k5` 与 `M_rt`、`M_kb`、`M_b`、`M_k5`。例如 `F_rt` 的 `MOA` 反例验证了：在 S4 中，前提 `◇G` 与 `□(G→□G)` 可以同时为真而 `G` 为假；因此 S4 不能推出论证的结论。

### 3.4 如何理解这些差异

- **S4 失败**：S4 有自反性和传递性，但缺少“从可能世界回到现实世界”的对称性/欧几里得性。`F_rt` 是一个自反、传递但不对称的框架：`◇G` 在 `0` 通过 `1` 成立，`□(G→□G)` 也成立，但 `G` 在 `0` 为假。这与 Fritz–Lo–Schmid (2026) 与 Pearce–Poston (2026) 讨论的 S4 失败一致；本工程把它作为机器检查的对照项，不主张这是新的逻辑发现。
- **B 的双面性**：B 验证 `◇□G→G`（对称性），但不验证 `◇□G→□G`（缺少欧几里得性）。然而，一旦把 `□(G→□G)` 作为前提，B 就能推出 `G`，并且借助自反性推出 `□G`：
  - 从 `◇G` 取 `v`，由前提得 `□G(v)`；对称性给 `G(w)`；自反性 + 前提给 `□G(w)`。
  - 对应 `valid_B_MOA` 与 `valid_B_MOABox`。
- **K5/KD45（命题层）**：欧几里得性给出 `◇□G→□G`，但没有自反性，所以 `□G` 不蕴含 `G`。这解释了为什么在命题层 K5/KD45 能推出“必然存在”却推不出“实际存在”；一阶层 K5/KD45 的读法依赖对照见附录 A。
- **KB4**：对称 + 传递已经蕴含欧几里得性，因此它同时具备 `◇□G→□G` 与 `◇□G→G`；但它没有自反性，`MOA` 的结论 `G` 仍由对称性给出（不是由 `□G→G`）。在 T 扩张中，B 与 S5 都已足够，因此“S5 不是唯一”的哲学相关版本由 B 承担；KB4 是非 T 的形式控制，不应当作形而上学模态的候选。

---

## 4. 一阶层结果

### 4.1 定义与存在

一阶层的关键定义在 `Quantified.lean`：

```lean
def MaxGreat (M : QFrame Being) (w : M.World) (x : Being) : Prop :=
  ∀ v, M.rel w v → M.MaxExc v x

def GreatExists (M : QFrame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ MaxGreat M w x

def PossibleGreat (M : QFrame Being) (w : M.World) : Prop :=
  ∃ v, M.rel w v ∧ GreatExists M v

def ActualExcellent (M : QFrame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ M.MaxExc w x
```

`MaxGreat` 是“在每个可及世界都极大卓越”，即 `□MaxExc`；`GreatExists` 和 `ActualExcellent` 都显式包含 `Exists`。

### 4.2 S5 主定理

```lean
theorem S5_PossibleGreat_imp_GreatExists
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w₀ : M.World) :
    PossibleGreat M w₀ → GreatExists M w₀

theorem S5_PossibleGreat_imp_ActualExcellent
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w₀ : M.World) :
    PossibleGreat M w₀ → ActualExcellent M w₀
```

证明思路（也是 Lean 证明的结构）：

1. 从 `PossibleGreat w₀` 取 `v` 和 `x`，使得 `w₀Rv`、`Exists(v,x)`、`MaxGreat(v,x)`。
2. S5 对称性给 `vRw₀`；由 `MaxGreat(v,x)` 得 `MaxExc(w₀,x)`；严肃现实论给 `Exists(w₀,x)`。
3. 对任意 `u` 且 `w₀Ru`：由 `vRw₀`、`w₀Ru` 和传递性得 `vRu`；由 `MaxGreat(v,x)` 得 `MaxExc(u,x)`。因此 `MaxGreat(w₀,x)`。
4. 于是 `GreatExists(w₀)`（同一个 `x`）。
5. 再用 S5 自反性 `w₀Rw₀` 得 `MaxExc(w₀,x)`，从而 `ActualExcellent(w₀)`。

注意这个证明同时适用于**常域**和**变域**语义，只要严肃现实论成立；`Exists(w₀,x)` 是从 `MaxExc(w₀,x)` 推出的，而不是偷偷假设的。

### 4.3 必要性前提是 S5 定理

```lean
theorem S5_GreatExists_imp_box
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) :
    ∀ w, GreatExists M w → Box M (GreatExists M) w

theorem S5_necessity_premise
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) :
    ∀ w, Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w
```

`S5_necessity_premise` 就是 SEP 的 `□(G → □G)` 在 `G = GreatExists` 时的实例。它的证明只用到传递性和严肃现实论；因此同样的论证在 S4 中也给出必要性前提：

```lean
theorem S4_necessity_premise ...
```

这澄清了一个重要区别：**S4 不是失败在必要性前提，而是失败在从 `◇G` 到 `G` 的“可能性→现实性”步骤**。S4 能证明“如果极大伟大实际存在，则它必然存在”，但不能证明“如果它可能存在，则它实际存在”。

与 SEP 的关系：

```lean
theorem S5_MOA_from_necessity
    (hS5 : QFrameClass .S5 M) (w₀ : M.World) :
    PossibleGreat M w₀ →
    Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w₀ →
    GreatExists M w₀
```

在 S5 中，第二个前提由 `S5_necessity_premise` 自动得到；因此定义论读法只需可能性前提 `PossibleGreat`。这正是 §1.1 中两种读法的衔接。

### 4.4 系统对照与反模型

一阶层没有为每个系统都重造一遍整套反模型；这里列出主线（S5/B/S4/T/K）已形式化的关键对照。所有模型都是有限模型，`Exists`/`MaxExc` 的取值可以在 `QuantifiedCountermodels.lean` 中直接检查。K5/KD45 家族的第一阶对照因依赖可及世界读法，不列入本表，统一放在附录 A。

| 语义 | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | 说明 |
|---|---|---|---|
| S5（常域或变域 + 严肃现实论） | ✓ | ✓ | `S5_PossibleGreat_imp_GreatExists` / `..._ActualExcellent` |
| S5（变域，无严肃现实论） | ✗ | ✗ | `QF_varyS5`：不存在的对象可以有极大卓越 |
| B（常域 + 严肃现实论，裸前提） | ✗ | ✓ | `QF_b` 反驳 `GreatExists`；`B_PossibleGreat_imp_ActualExcellent` 给出实际卓越 |
| B（加上必要性前提） | ✓ | ✓（且可得 `□G`） | `B_MOA_from_necessity` / `B_MOABox_from_necessity` |
| S4 / T / K（常域 + 严肃现实论） | ✗ | ✗ | `QF_rt`；`S4_bare_MOA_invalid` 等 |

部分反模型：

- `QF_rt`：两世界常域模型，`0→0, 0→1, 1→1`，极大卓越只在世界 `1`；`PossibleGreat(0)` 真，`GreatExists(0)` 假。它同时是 K/T/S4 的反模型。
- `QF_b`：三世界 B 模型，`0` 与 `1,2` 对称且自反，极大卓越在 `0,1`；`PossibleGreat(0)` 真，`GreatExists(0)` 假，但 `ActualExcellent(0)` 真。它说明 B 的裸可能性前提不够以保证“必然的极大伟大”；但 B 加上必要性前提后可以论证（`B_MOA_from_necessity`）。
- `QF_varyS5`：两世界全通 S5 框架，变域；对象只在世界 `1` 存在，但极大卓越在两个世界都为真。此时严肃现实论失败，`PossibleGreat(0)` 真而 `GreatExists(0)` 假。它说明严肃现实论是实质假设。

K5/KD45 家族的常域/变域反模型（`QF_k5`、`QF_varyK5`）及 actual-inclusive 读法下的敏感性检查，见附录 A。

### 4.5 常域、变域与“存在”问题

- **常域语义**（`ConstantDomain`）：所有对象在所有世界都存在；这是“possibilist”风格的语义，量词域固定。
- **变域语义**：每个世界有自己的对象域，用 `Exists : World → Being → Prop` 表示；量词只作用于当前世界中存在的对象。这是更接近 actualist 的读法。
- 在变域语义下，如果没有严肃现实论，`MaxExc` 可以适用于不存在的对象；`QF_varyS5` 表明即使 S5 也会失败。
- 在变域 + 严肃现实论下，`S5_PossibleGreat_imp_GreatExists` 仍然有效；这说明 S5 加上“有属性⇒存在”的假设，足以支撑论证。
- 关于 Barcan 公式：常域语义同时验证 Barcan 公式与其逆形式；变域语义下二者需要额外的域条件（例如域沿可及关系扩张/收缩）。**第一部分已补上**：`FirstOrder/Barcan.lean` 证明 BF ↔ 域沿可及关系收缩，CBF ↔ 域扩张，二者同时 ↔ 常域（§9.5）。原来的语义实例（`GreatExists → □GreatExists` 与 `PossibleGreat → GreatExists`）仍在 `Quantified.lean` 中。

### 4.6 可选：极大卓越的属性展开（单向与双条件两种读法）

前面各节把极大卓越当作原始谓词。Plantinga 的明确前提是单向的（§1.1）：极大卓越蕴含全知、全能、道德完美；但同一段也允许把相关条件看作定义的后果。因此本项目保留两个可选变体，而不替换主线：

| 读法 | 文件 | 假设 |
|---|---|---|
| 文本近（单向） | `Modal/AttributeEntailment.lean` | `MaxExc` 原始；`AttributeEntailment M : ∀ w x, MaxExc w x → O w x ∧ P w x ∧ M w x` |
| 定义/双条件 | `Modal/Perfections.lean` | `MaxExc := O ∧ P ∧ M`（双条件/定义读法） |

单向变体的核心定义：

```lean
structure Frame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop
  MaxExc : World → Being → Prop
  Omniscient : World → Being → Prop
  Omnipotent : World → Being → Prop
  MorallyPerfect : World → Being → Prop

def AttributeEntailment (M : Frame Being) : Prop :=
  ∀ w x, M.MaxExc w x →
    M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x
```

`AttributeEntailment` 是定理的假设（函数参数），不是 Lean 全局公理；主定理不会因此增加公理依赖。单向读法下，S5 的命名结果原样成立（`S5_PossibleGreat_imp_GreatExists`、`S5_PossibleGreat_imp_ActualExcellent`），并给出属性后果：

- `S5_PossibleGreat_imp_actualAttributes`：可能极大伟大 ⇒ 实际存在某个对象，实际全知、全能、道德完美；
- `S5_PossibleGreat_imp_boxAttributes`：更强——见证在评价世界的每个可及世界都有三属性。

所以若三属性在相关世界不可能共同成立，单向蕴含同样排除极大卓越；在 S5 中由 `S5_PossibleGreat_imp_actualAttributes` 直接可见。S4 反模型和“无严肃现实论时 S5 失败”也迁移（`S4_bare_MOA_invalid`、`S5_without_serious_actualism_invalid`）。

**逆方向与 `◇G` 的边界。** 单向读法不假设 `O ∧ P ∧ M → MaxExc`。`QF_attrs` 是单世界 S5 模型：三属性对存在对象成立，但 `MaxExc` 处处为假；因此 `PossibleAttributes` 真而 `PossibleGreat` 假（`possibleAttributes_not_possibleGreat_under_entailment`）。这说明三属性相容或成立不能代替极大卓越。

但即使采用双条件读法，也不因此得到 `◇G`。`QF_iffAttrs` 是两世界全通 S5 模型，`MaxExc` 与三属性在每个世界等价，世界 `0` 有三属性、世界 `1` 没有；于是 `PossibleAttributes(0)` 和 `ActualExcellent(0)` 都真，但没有世界有对象在所有世界极大卓越，`PossibleGreat(0)` 假（`QF_iffAttrs_PossibleAttributes`、`QF_iffAttrs_ActualExcellent`、`QF_iffAttrs_not_PossibleGreat`）。所以“三属性相容就支持 `◇G`”仍差一个模态前提：可能实际极大卓越不等于可能极大伟大。本工程不声称属性论能证明 `◇G`；`◇G` 仍是显式前提。

双条件变体 `Modal/Perfections.lean` 的已有结果保留：`maxGreat_iff_boxes`（`□(O ∧ P ∧ M) ↔ □O ∧ □P ∧ □M`）、`greatExists_iff_attributes`、`actualExcellent_iff_attributes`，S5/S4 结果迁移，`Frame.toQFrame`/`Frame.ofQFrame` 双向迁移，以及逐分量严肃现实论。这两个简单变体中的三个属性仍是**原始语义谓词**；内部语义在独立的 `RichAttributes.lean` 中给出（§4.9），不替换本节的两个变体。三个属性层（`Attributes`、`Perfections`、`RichAttributes`）都用 `Frame.toQFrame` 遗忘属性结构，并各有显式的 `*_iff_toQFrame` 与 `frameClass_iff_qFrameClass` 桥接引理，记录 `MaxExc`、`MaxGreat`、`GreatExists`、`PossibleGreat`、`ActualExcellent` 与框架类在遗忘后等价；这些引理已纳入 `Audit.lean` 的检查，若任一侧定义漂移，桥接引理会编译失败或必须随之更新。

对象语言侧（`FirstOrder/Perfections.lean`）仍保留一个“卓越”谓词 `E`，但在 `richModel` 中把它解释为双条件合取 `O ∧ P ∧ M`。因此旧的一阶 Hilbert 句法推导无需改动：`S5_rich_actualist_argument_valid` 与 `S5_rich_actualist_excellence_valid` 直接由 `S5_actualist_argument_valid` / `S5_actualist_excellence_valid` 经 `richFrame`、`richModel` 迁移；`S5_rich_actualist_possibleGreat_imp_greatExists` 和 `..._actualExcellent` 给出前提→结论的读法。单向读法目前只在语义层形式化；若要在对象语言里写三个独立的谓词符号，仍需要新的谓词替换定理或重做推导。

检查状态：`lake build` 与 `verify.cmd` 通过；无 `sorry`/`admit`；`Audit.lean` 覆盖了上述定理。展开引理、迁移后的 S5 正结果和 `QF_attrs` 的模型事实不依赖任何公理；`QF_iffAttrs` 的模型事实只依赖 `propext`；其余只使用 Lean 标准公理（§8.2）。

### 4.7 必要性前提下的等价

命题层中，记 `P2 := □(G → □G)`。在 `P2` 下：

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

证明拆分如下：

- `G ↔ □G` 在任意自反帧中、假设 `P2` 时成立（`valid_P2_g_iff_box_of_reflexive`）；因此 T、S4、B、S5 都有这一半。
- `◇G ↔ G` 在自反 + 对称帧中、假设 `P2` 时成立（`valid_P2_dia_iff_g_of_reflexive_symmetric`）；因此 B、S5 有这一半，而 T、S4 没有。

也就是说，在 S5 和 B 中，接受 `P2` 后 `◇G`、`G`、`□G` 三者等价；在 T 和 S4 中，`G ↔ □G` 成立但 `◇G ↔ G` 失败（反模型 `not_valid_T_MOA`、`not_valid_S4_MOA`）。这并不取消 `P2` 的负担：它说明命题层的可能性前提与结论在 `P2` 下等价，论证的关键在于 `P2` 与 `◇G` 本身。

一阶层中，S5 + 严肃现实论下 `P2` 对 `GreatExists` 本身是定理，因此有：

```lean
S5_PossibleGreat_iff_GreatExists : PossibleGreat M w0 ↔ GreatExists M w0
S5_GreatExists_iff_box           : GreatExists M w0 ↔ Box M (GreatExists M) w0
S5_PossibleGreat_iff_box         : PossibleGreat M w0 ↔ Box M (GreatExists M) w0
```

在 B 中，显式假设 `P2` 时同样有 `B_PossibleGreat_iff_GreatExists_of_necessity`、`B_GreatExists_iff_box_of_necessity`、`B_PossibleGreat_iff_box_of_necessity`。在 S4 + 严肃现实论下，`S4_GreatExists_iff_box` 给出 `GreatExists ↔ □GreatExists`，但 `PossibleGreat → GreatExists` 失败。

### 4.8 假设审计与非空洞性

**更弱的充分条件。** 对一阶 S5 主定理逐条检查证明中实际使用的假设：

- `S5_PossibleGreat_imp_GreatExists` 的证明不调用 T 公理，只使用对称性（`hS5.2.1`）和传递性（`hS5.2.2`）；因此 `KB4_PossibleGreat_imp_GreatExists` 在对称 + 传递帧（连同严肃现实论）中成立。
- **但这不是“在世界不自反的帧中仍成立”**：在 `KB4` 中，`◇G` 给出 `w₀ R v`；对称给出 `v R w₀`，传递再给出 `w₀ R w₀`（`KB4_possible_world_refl`）。因此 `GreatExists` 这一半的“未使用自反性”是证明层面的事实；前提成立的世界其实由 B+4 **局部推出**了自反性。`KB4_accessible_world_refl` 还给出每个可及世界也自反。
- `S5_PossibleGreat_imp_ActualExcellent` 的证明经 `GreatExists` 再使用自反性；但直接检查可知只需对称性：`KB_PossibleGreat_imp_ActualExcellent` 在仅对称帧（连同严肃现实论）中成立。这里 `w₀` 不必自反（`KB` 无传递性），所以这是真正只靠对称性的弱化，与上一条不同。

这些弱化结果不改变 B/S4/S5 的对照，但需要准确表述：`GreatExists` 在 `KB4` 的证明不调用 T 公理，但前提已给出局部自反性；`ActualExcellent` 在 `KB` 中则确实只靠对称性。`KB4` 不是“非自反帧中的反例”，而是“结论对 T 公理的依赖性比表面弱”的更精细说明。

**非空洞性。** `Modal/Nonvacuity.lean` 给出小的有居民模型：

- `F_top`：两世界全通帧；`F_top_frameClass` 证明它满足原有九个系统，`F_top_extFrameClass` 证明它满足除 GL 外的九个扩展系统。注意 `K` 等不要求自反性的系统也允许这个帧；因此原有九个系统和九个可 canonical 化的扩展系统都有非空的两世界实例。
- `F_gl`：两世界帧 `true → false`，秩 `true ↦ 1`、`false ↦ 0`；`F_gl_GLFrame` 证明它属于 `GLFrame`，所以 `GLFrame` 类非空。
- `M_top` 与 `S5_premises_satisfiable`：在 `F_top` 上让唯一原子处处为真，则 `◇G` 与 `□(G → □G)` 在 S5 世界同时为真。
- `QTop`：两世界、域 `Unit`、全通、`Exists` 与 `MaxExc` 处处为真；`QTop_frameClass` 证明它满足原有九个系统，`QTop_seriousActualism`、`QTop_possibleGreat`、`QTop_greatExists`、`QTop_actualExcellent` 给出具体满足关系，`S5_firstOrder_assumptions_consistent` 汇总 S5 主定理假设与 `PossibleGreat` 的相容性。`QTop` 是常域，严肃现实论自动成立，因此它只检验一致性，不检验变域情形。
- `QVary`：两世界、对象类型 `Bool`；`false` 只存在于 `true` 世界，`true` 在两个世界都存在；`MaxExc` 只在 `true` 为真，关系全通。`QVary_not_constantDomain` 证明域确实变化；`QVary_seriousActualism`、`QVary_possibleGreat`、`QVary_greatExists`、`QVary_actualExcellent`、`QVary_boxGreatExists` 给出具体满足关系；`S5_varyingDomain_assumptions_consistent` 汇总 S5 主定理假设与这些正结论在真正变域模型中的相容性。S5 + 严肃现实论下见证者本身被自反性迫使在各世界存在，变域由非见证对象承担。

这些检查只说明假设不是空真/矛盾；它们不证明谓词解释是对自然语言的忠实翻译（见 §1.4 与 §7）。

### 4.9 属性内部语义：全知、道德完美与全能

§4.6 的两种读法把全知、全能、道德完美都当作原始谓词。本节新增 `Modal/RichAttributes.lean`，在不改动主论证的前提下，对其中两个属性给出最小语义分析；全能选定核心 / 自由选择模型（见下文及 `OMNIPOTENCE.md`），但 `RichAttributes.Omnipotent` 仍留在参数位置。这一分离的原因是：全知与道德完美的最小桥接可直接挂在 `RichAttributes.Frame` 上；全能的自由意志辩护结构需要独立的 `Core` / `Choice` 两层，不能在没有论证的情况下替换主参数。

**全知（知识语义）。** 在帧中新增一个认知可及关系 `knows : Being → World → World → Prop`。命题取为世界的集合 `P : World → Prop`，令

```lean
def Knows (M : Frame Being) (x : Being) (w : M.World)
    (P : M.World → Prop) : Prop :=
  ∀ v, M.knows x w v → P v

def Omniscient (M : Frame Being) (x : Being) (w : M.World) : Prop :=
  M.knows x w w ∧ ∀ P : M.World → Prop, P w → Knows M x w P
```

第一项是认知关系包含实际世界（`knows x w w`，即关系在评价世界上的自反/居中）；第二项是“知道所有真命题”。两者合起来使 `Knows` 成为事实性知识：`omniscient_knows_iff_true` 证明 `Knows x w P ↔ P w`。这对应 Plantinga 在与 Grim 的交换中使用的表述：“for every proposition p, God knows p if and only if p is true”（Plantinga and Grim 1993）。由定义直接得到：

* `omniscient_knows_iff_true`：在全知下，`Knows x w P ↔ P w`；
* `omniscient_cell_eq`：在全知下，`knows x w v ↔ v = w`。

第二条是**认知坍缩**：取 `P := (· = w)`，从“知道每个真命题”得到所有认知可及世界都等于实际世界；事实性再给出反方向。这说明在“命题 = 任意世界集合”的全命题模型中，全知者的认知替代集必然是单点。它是该模型的强承诺，不是“知识在一般情况下都平凡”的定理；本项目明确记录这一边界，而不把它藏起来。若要在形式上避免坍缩，需要限制命题空间（指定一个命题类型与真值谓词）或把知识当作带公理的原始算子；这两种替代方案本轮没有实现。模型 `QF_notOmni` 让知识关系为全通，因而 `Omniscient` 为假，说明该定义并非空真。

此外，这里只形式化了“命题知识”的 extent；没有单独的 `Believes` 算子，因此 Plantinga 的“believes no false propositions”只通过知识的事实性间接体现，并没有独立建模。`de se`、`de re`、时态知识、知识的多主体嵌套以及 Grim 的 Cantor 式“所有真命题”问题都没有被解决。把命题取为 `World → Prop` 是模型内的技术选择，不是对“所有命题”的本体论承诺。

**道德完美（行动公式与指派义务）。** 新增独立于 `rel` 的道义关系 `deon : World → World → Prop`。在用于模型与一致性检查的富语义帧中，它被设为**序列**（每个世界有至少一个道义替代）但**不自反**；`DeonticSerial` 是单独谓词，S5 迁移定理本身并不把序列性作为前提。定义

```lean
def Obligatory (M) (w) (P : M.World → Prop) : Prop :=
  ∀ v, M.deon w v → P v
def Permitted (M) (w) (P : M.World → Prop) : Prop :=
  ¬ Obligatory M w (fun v => ¬ P v)
def Forbidden (M) (w) (P : M.World → Prop) : Prop :=
  Obligatory M w (fun v => ¬ P v)
```

行动是显式的类型 `Action`；`Does x w a` 表示 `x` 在 `w` 执行行动 `a`。道义算子作用于命题“`x` 执行 `a`”，而不是直接作用于行动本身。直接写 `E_g φ → O φ` 会把“上帝做 φ”和“φ 是义务”混在一个类型里；或者若把 `O` 读到行动上，就缺少“谁做”的维度。这里用 `Obligatory w (fun v => Does x v a)` 显式表达“x 做 a 是义务”。

只检查单个行动或行动集合 `DoesAny x A` 不够。一个析取义务“做 `a` 或 `b`”在 `a`、`b` 单独都不是义务时会被漏掉；一个合取禁止“不得同时做 `a` 与 `b`”在二者分别获准时也会被漏掉。为此，`RichAttributes.lean` 引入对**布尔行动公式**的闭合：

```lean
inductive ActFormula (Action : Type) : Type
  | any : (Action → Prop) → ActFormula Action
  | neg : ActFormula Action → ActFormula Action
  | conj : ActFormula Action → ActFormula Action → ActFormula Action
  | disj : ActFormula Action → ActFormula Action → ActFormula Action

def Sat (M) (x) (w) : ActFormula M.Action → Prop
  | .any A => DoesAny M x A w
  | .neg φ => ¬ Sat M x w φ
  | .conj φ ψ => Sat M x w φ ∧ Sat M x w ψ
  | .disj φ ψ => Sat M x w φ ∨ Sat M x w ψ

def ObligatoryAct (M) (x) (w) (φ) := ∀ v, M.deon w v → Sat M x v φ

def ObligationFor (M) (x) (w) (P : M.World → Prop) : Prop :=
  (∃ φ, P = (fun v => Sat M x v φ) ∧ ObligatoryAct M x w φ) ∨ M.Assigned x w P

def DoesAllObligations (M) (x) (w) : Prop :=
  (∀ φ, ObligatoryAct M x w φ → Sat M x w φ) ∧
  (∀ p, M.Assigned x w p → p w)

def MorallyPerfect (M) (x) (w) : Prop := DoesAllObligations M x w
```

`morallyPerfect_iff_fulfilsObligations` 证明

```lean
MorallyPerfect M x w ↔ ∀ P : M.World → Prop, ObligationFor M x w P → P w
```

即道德完美**字面上就是**“归属于 `x` 的每项义务内容在 `w` 成立”。义务内容有两大类：理想世界中成立的布尔行动公式（`ObligatoryAct`），以及显式指派给 `x` 的命题义务（`Assigned`）。`DoesOnlyPermitted` 与“不做错事”不再是独立合取项，而是定理：`morallyPerfect_no_forbidden_action` 与 `morallyPerfect_actions_permitted` 从行动公式 `¬a` 和上述等价推出。

归属是通过公式中的行动主体 `x` 和 `Assigned x w` 实现的：`ObligatoryAct x` 只谈 `x` 自己的行动，`ObligationFor x` 也只收集属于 `x` 的内容。道义可及关系 `deon` 本身仍是世界层面的（所有主体共享同一组理想世界）；如果需要的不是“共同理想世界 + 各主体自己的行动”，而是每个主体一组独立的理想世界，就应把 `deon` 扩展为带主体索引的 `deonFor`。本工程没有做这个扩展，这一点与“非行动义务需列入 `Assigned`”一并构成当前语义的边界。

**为什么不对所有世界命题量化。** 若把 `MorallyPerfect` 写成 `∀ P : World → Prop, Obligatory w P → P w`，则只要理想世界 `v ≠ w`，取 `P := (· = v)`（或“属于理想世界集合”的析取）就会得到 `Obligatory P` 但 `P w` 为假；这会迫使实际世界与每个理想世界完全相同，从而把“履行义务”和“占据理想世界”混为一谈。行动公式与显式指派义务避免了这一坍缩。代价是明确的：非行动义务只有在列入 `Assigned` 时才被检查。

**两个闭合性反例。** `DisjunctiveDuty.lean` 中，实际世界只做日常行动，两个理想世界分别求援（`call` / `fetch`）；“求援”作为析取义务成立，旧的逐行动检查会通过，但新定义拒绝 `MorallyPerfect`（`missed_disjunctive_duty`）。`DutyClosure.lean` 中，实际世界同时 `call` 与 `fetch`，两个理想世界分别只做其中之一；`call` 与 `fetch` 各自获准，但“不得同时做二者”是义务，新定义下实际世界不是道德完美（`closure_catches_conjunctive_prohibition`、`not_morallyPerfect`）。

它允许**超义务行动**（supererogation）：不要求每个已做行动都是义务。`DoesOnlyObligatory`（每个已做行动都是义务）更强，会排除超义务行动，仅作对照保留；旧的 `doesOnlyObligatory_implies_morallyPerfect` 已随旧的逐行动定义一起删除。

`QF_rich` 是二世界全通 S5 模型：道义关系是二世界循环（序列、非自反），唯一行动处处执行，因而 `MorallyPerfect` 处处成立；`QF_rich_not_deonticReflexive` 证明道义关系不必自反。`QF_notMoral` 则在世界 `false` 执行该行动、而其唯一道义替代世界 `true` 不执行该行动，所以该行动被禁止，`MorallyPerfect` 为假。这两个模型说明定义有实质约束，而不是“只要没有行动就自动完美”的纯空真。

道德完美的范围仍是有限的：这个定义只分析行动与道义地位，不分析欲望、品格、动机、道德价值或“道德上不可超越的能动性”（SEP “Perfect Goodness” 把这些列为 perfect goodness 的实质内容）。它不要求每项行动义务都可被主体完成（ought-implies-can）；非行动义务只有列入 `Assigned` 才被检查；在序列道义帧中，行动公式义务未履行会使 `MorallyPerfect` 失败，但一个不行动者仍可能空真地满足所有公式与指派义务（`DoesOnlyPermitted` 本身也是空真的）。本项目没有把“有行动”或“有能动性”加进 `MorallyPerfect` 的定义，因为那会把“上帝没有创造/没有行动”的世界排除掉，而这不是这里要做的神学承诺。作为可选的加强，`MoralIntegrity` 另外要求对象存在且至少执行一个行动（`MoralIntegrity = Exists ∧ (∃a, Does) ∧ MorallyPerfect`），并证明它蕴含 `MorallyPerfect`；它不被 `AttributeEntailment` 或 S5 迁移结果使用。还有两点需明说：其一，把道义算子应用于上帝，等于假设上帝受道德义务约束；这在完美存在神学中本身有争议（SEP “Perfect Goodness” §6）。其二，指派的命题义务可以表达不作为。
定义没有额外要求每项指定的义务都在主体的能力范围内（ought-implies-can）。这里的 `MorallyPerfect` 应读作**行动—道义层面的最小必要重建**，不是对全善的完整分析。

**与主论证的衔接。** `RichAttributes.Frame` 保留原始 `MaxExc` 和原始 `Omnipotent`，新增 `knows`、`deon`、`Action`、`Does`。`AttributeEntailment` 仍是一向假设：

```lean
∀ w x, M.MaxExc w x → Omniscient M x w ∧ M.Omnipotent w x ∧ MorallyPerfect M x w
```

于是：

* `S5_PossibleGreat_imp_actualAttributes`：S5 + 严肃现实论 + `AttributeEntailment` 下，`PossibleGreat →` 实际存在一个全知、全能、道德完美的对象；
* `S5_PossibleGreat_imp_boxAttributes`：见证在每个可及世界都具有这三个属性；
* `S4_bare_MOA_invalid`：S4 反模型在富语义层仍反驳裸前提；
* `S5_rich_assumptions_consistent`：S5、严肃现实论、属性蕴含、知识关系的居中/自反性（`KnowledgeFactive`）、道义序列性与 `PossibleGreat` 可同时成立（`QF_rich`）。

这些结果不声称“全知/道德完美的内部语义会证明 `◇G`”；`◇G` 仍是独立前提。`S5_PossibleGreat_imp_actualAttributes` 也没有证明“如果三属性相容就有 `◇G`”：它不是从属性相容出发，而是从 `PossibleGreat` 出发；后者的必要性在属性层之外。

**全能：选定的核心 / 自由选择模型。** 选定 `OMNIPOTENCE.md` 三条路线中的第 3 条，即核心 / 自由选择两层模型，实现于 `Modal/Omnipotence.lean`。模型的数据是 `Core`（上帝可以强现实化的核心事态）、`Choice`（自由受造者的选择剖面）、`Compat : Core → Choice → Prop` 与 `CanStrongCore : Being → Core → Prop`；`World := Σ c, { s // Compat c s }`，`Viable c := ∃ s, Compat c s`。定义：

```lean
variable (M : CoreChoiceModel)

Possible P := ∃ c s, Compat c s ∧ P c s
Omnipotent x := ∀ c, Viable c → CanStrongCore x c
CanGuarantee x P :=
  ∃ c, CanStrongCore x c ∧ Viable c ∧ ∀ s, Compat c s → P c s
I_Omnipotent x := ∀ P, Possible P → CanGuarantee x P
```

这里 `Omnipotent` 只表示“每个可行核心都能被强现实化”；`CanGuarantee` 另外要求存在一个核心使所有相容自由选择都满足 `P`；`I_Omnipotent` 是“每个可能命题都可被保证”的保证读法，不是“can bring about”的唯一形式化。

关键结果：

* `canGuarantee_imp_possible`：可保证蕴含可能；
* `canGuarantee_of_possible_of_choice_independent`：若 `P` 可能且不依赖自由选择，则 `Omnipotent` 可保证 `P`；
* `not_canGuarantee_of_bad_choices` 与 `not_I_Omnipotent_of_bad_choices`：若每个可行核心都有相容的坏选择使 `P` 假且 `P` 可能，则不能保证 `P`，并且 `I_Omnipotent` 失败；
* `I_Omnipotent_imp_Omnipotent`：保证读法强于 `Omnipotent`；
* `boolModel`（`Being := Unit`、`Core := Unit`、`Choice := Bool`、`Compat := True`、`CanStrongCore := True`、`alwaysRight c s := s = true`）满足 `Omnipotent ()`、`Possible alwaysRight`、`¬ CanGuarantee () alwaysRight`、`¬ I_Omnipotent ()`；`boolModel_omnipotent_and_not_I_Omnipotent` 记录这四项；`omnipotent_not_imp_I_Omnipotent` 给出反例，即 `Omnipotent` 不蕴含 `I_Omnipotent`。

这就是自由意志辩护所需的“可能但不可保证”结构：`Choice := true` 是“自由受造者总是做对”的可能选择，但上帝不能选一个核心保证所有相容选择都如此。**这不是全能的完整分析**：`Core` / `Choice` / `CanStrongCore` 是模型参数，没有时间、历史 / 初始片段或 TWD；反事实回应和与 `MorallyPerfect` 的联合模型见 `DivinePower.lean`；`CanGuarantee` 也不是“弱现实化”的同义词。它不把 I-omnipotence 当作 Plantinga 的定义；Plantinga 在回应 Basingers 时明确拒绝 I-omnipotence（自由受造者的自由选择可能但不在上帝单方面能力之内，Plantinga 1981, p. 25）。Wierenga 式带历史参数的最大力量是另一条未形式化的路线，详见 `OMNIPOTENCE.md`。主线的 `RichAttributes.Omnipotent` 仍是原始谓词；本模型不替换它，也不把 `CanGuarantee` 当作 `Omnipotent` 的定义。

**联合模型：把全能参数接回同一组世界。** `DivinePower.lean` 在 `CoreChoiceModel` 的世界上构造 `AttributeData`，用世界依赖的能力关系解释 `AttributeData.frame.Omnipotent`，同时保留全知与道德完美。`S5_possibleGreat_to_joint_attributes` 证明：S5 + 严肃现实论 + 属性蕴含下，`PossibleGreat` 的同一个见证者在每个可及世界都存在、全知、道德完美且具有（该世界的）全能；`joint_model` 汇总假设与结论的联合一致性。`Example` 是一个两主体、两干预、四世界的具体模型：`limited_not_omnipotent`、`limited_misses_duty` 与 `separation` 显示有限能力者会漏掉义务，并区分“弱现实化”“可保证”与“可能”；`possible_iff_diamond` 把 `CoreChoiceModel.Possible` 与联合帧的 `◇` 对齐。这不改变主线：`AttributeEntailment` 中的 `Omnipotent` 仍是原始参数，`DivinePower` 是把它实例化的独立语义层。

**对象语言与审计。** 对象语言仍只有一个“卓越”谓词；本层只是语义层的富解释，不是新的 Hilbert 语法。`Audit.lean` 覆盖了上述定义与结果：纯语义引理（如 `omniscient_knows_iff_true`、`omniscient_cell_eq`、`obligatory_imp_permitted`、`S5_PossibleGreat_imp_actualAttributes`）不依赖公理；`QF_rich_*` 的模型事实视具体定理而定：部分不依赖公理，部分依赖 `propext` 或 `propext, Quot.sound`；`S4_bare_MOA_invalid` 依赖 `propext, Quot.sound`。全能的纯语义引理不依赖公理；`boolModel_not_canGuaranteeAlwaysRight`、`boolModel_not_I_Omnipotent`、`boolModel_omnipotent_and_not_I_Omnipotent` 与 `omnipotent_not_imp_I_Omnipotent` 依赖 `propext`，其余 `boolModel` 事实不依赖公理。没有 `sorry`/`admit`，没有自定义公理。具体输出以 `Verify.ps1` 的生成结果为准（§8.2）。

---

## 5. 命题层 Hilbert 证明系统

### 5.1 公理与规则

`Hilbert.lean` 定义了一个带假设的证明系统 `Derivable S Γ φ`，其中 `S` 是系统，`Γ` 是假设列表，`φ` 是结论。下面是初始版本；§9.1 为完全性补入了经典命题基础 `efq`、`peirce` 以及一批推导引理。规则：

- 假设引入：`φ ∈ Γ`；
- 公理：`Axiom S φ`；
- 分离规则（MP）：从 `φ → ψ` 和 `φ` 得 `ψ`；
- 必然化（NEC）：仅对**无假设**的定理 `Derivable S [] φ` 推出 `Derivable S Γ (□φ)`；
- 蕴含引入：从 `Derivable S (φ :: Γ) ψ` 推出 `Derivable S Γ (φ → ψ)`。

公理包括 `K`、`T`、`4`、`5′`、`B′`、`D` 和 `diaMono`；每个系统的公理由 `hasT`/`has4`/`has5`/`hasB`/`hasD` 标志选择。`5′` 与 `5`、`B′` 与 `B` 的对偶关系在前言中说明。

### 5.2 可靠性

```lean
theorem Derivable.sound {S : System} {Γ : List (Formula Atom)}
    {φ : Formula Atom} (h : Derivable S Γ φ) :
    ∀ (F : Frame), FrameClass S F → ∀ (M : Model F Atom) (w : F.World),
      (∀ ψ ∈ Γ, Sat M w ψ) → Sat M w φ
```

证明对推导树归纳：每个公理在对应框架类上有效（`Axiom.valid`，由 `Frames.lean` 的公理可靠性引理得到），MP、NEC 和蕴含引入保持有效性。NEC 只允许无假设定理，这是为了保证可靠性：不能从假设 `φ` 直接必然化出 `□φ`。

### 5.3 S5 句法推导

```lean
theorem S5_MOA_derivable (G : Formula Atom) :
    Derivable .S5 [□(G ⟶ □G), ◇G] G

theorem S5_MOA_derivable_formula (G : Formula Atom) :
    Derivable .S5 [] (◇G ⟶ (□(G ⟶ □G) ⟶ G))

theorem S5_MOABox_derivable (G : Formula Atom) :
    Derivable .S5 [□(G ⟶ □G), ◇G] (□G)
```

推导步骤：

1. `P2 = □(G → □G)`（假设）；
2. `diaMono`：`□(G → □G) → (◇G → ◇□G)`；
3. MP 与 `P1 = ◇G` 得 `◇□G`；
4. `5′ : ◇□G → □G` 得 `□G`；
5. `T : □G → G` 得 `G`。

`S5_MOA_derivable_formula` 用两次 `imp_intro` 把带假设的推导包装成单个蕴含公式。`S5_MOA_derivable` 与 `S5_MOA_derivable_formula` 都通过了 `#print axioms` 检查；它们只依赖 `propext`（以及证明中经典逻辑所需的 Lean 标准公理），没有 `sorry`。

### 5.4 S4 的不可证性

```lean
theorem S4_MOA_not_derivable :
    ¬ Derivable .S4 [] (◇G0 ⟶ (□(G0 ⟶ □G0) ⟶ G0))
```

证明：假设 S4 可证，则由可靠性，该公式在 S4 的所有框架/模型中有效；但 `F_rt`, `M_rt`, 世界 `0` 反驳其蕴含形式（`◇G0` 真、`□(G0 → □G0)` 真、`G0` 假）。矛盾。这里 `G0` 是 `Formula.atom ()`；公式是 `MOA` 的蕴含形式，与带合取的 `MOA` 在经典逻辑下等价。

### 5.5 局限

- 初始版本没有证明完全性；**§9.1 已补上命题层完全性**（九个系统，`[Enumerable Atom]`）。一阶完全性不在本工程内形式化，按标准结果引用（§9.7）。
- 为了让句法证明直接可写，S5 使用 `5′`（标准 5 的对偶形式）和 `diaMono` 作为公理；两者在相应框架上可靠。它们不改变 S5 的语义有效性图景，但不声称这是最小或最标准的 Hilbert 公理集。
- 初始版本的一阶层只有语义嵌入；**§9.3 已补上一阶 Hilbert 系统**（possibilist 量词 + `E!` + relativization 翻译）。语义有效性仍由 `Quantified.lean` 覆盖，两者通过 `Bridge.lean` 互相校验。

---

## 6. 逆论证与对称性问题

### 6.1 定义

SEP 给出的逆模态本体论论证（RMOA）使用同一个必要性前提，但从“上帝可能不存在”出发：

```text
RMOA:     ◇¬G, □(G → □G)  ⊢  ¬G
RMOABox:  ◇¬G, □(G → □G)  ⊢  □¬G
```

在 `Reverse.lean` 中：

```lean
def RMOA    (G) := ((◇¬G) ∧ (□(G ⟶ □G))) ⟶ (¬G)
def RMOABox (G) := ((◇¬G) ∧ (□(G ⟶ □G))) ⟶ (□¬G)
```

### 6.2 正反结果表

| 系统 | `RMOA`（`¬G`） | `RMOABox`（`□¬G`） |
|---|---|---|
| K | ✗ | ✗ |
| T | ✓ | ✗ |
| KB | ✗ | ✗ |
| B | ✓ | ✓ |
| S4 | ✓ | ✗ |
| K5 | ✗ | ✓ |
| KD45 | ✗ | ✓ |
| S5 | ✓ | ✓ |
| KB4 | ✓ | ✓ |

### 6.3 S5 对称性与 S4 不对称性

```lean
theorem S5_symmetry :
    ValidIn .S5 (MOA G0) ∧ ValidIn .S5 (RMOABox G0)

theorem S4_asymmetry :
    ValidIn .S4 (RMOA G0) ∧ ¬ ValidIn .S4 (MOA G0)
```

在 S5 中，正论证（从 `◇G` 到 `G`/`□G`）和逆论证（从 `◇¬G` 到 `¬G`/`□¬G`）都有效。这就是 SEP 所说的对称性问题的最直接形式化：**逻辑本身不偏爱其中一个可能性前提**。

在 S4 中，情况不对称：

- 正论证到实际存在 `G` 失败（`F_rt` 反模型）；
- 逆论证到实际不存在 `¬G` 成功（`valid_S4_RMOA`）；
- 逆论证到必然不存在 `□¬G` 仍失败（`M_rt` 反模型）。

这个结果与“S4 中正论证失效而逆论证仍有效”的文献讨论相呼应；本工程把“实际不存在”和“必然不存在”分开后，可以看到准确的失效点。

更小的不对称其实已在 **T** 中出现：`valid_T_RMOA` 给出 T 中逆论证到实际不存在有效，而 `not_valid_T_MOA` 给出正论证无效（`§6.2` 的 T 行已列出）。T 有自反性，但不要求对称性或传递性；正向的“可能性→实际性”步骤在缺少对称性时失败。S4 的不对称是同一现象在传递条件下的加强版，并非 S4 特有。此前概览只点出 S4，容易让读者忽略这个最小情形。

此外：

```lean
theorem S5_incompatible_possibilities :
    (hS5 : FrameClass .S5 F) → ...
    Sat M w (□(G → □G)) →
    Sat M w (◇G) →
    Sat M w (◇¬G) → False
```

在 S5 中，给定必要性前提，`◇G` 与 `◇¬G` 不能同时成立。因此 `P2` 与两个可能性前提构成一个不相容的公式组；本工程记录的是这一相容性边界，并分别给出接受不同可能性前提时的形式后果。它不决定应当接受哪个前提，也不把“选择”编码为逻辑规则。

### 6.4 正/逆论证的形式对照

逆论证与正论证共享必要性前提 `□(G → □G)`，只是可能性前提从 `◇G` 换成 `◇¬G`。形式对照如下：

1. **S5 同时验证 `◇G, P2 ⊢ G` 与 `◇¬G, P2 ⊢ □¬G`**；因此在 S5 中，`P2` 与两个可能性前提不能同时成立（`S5_incompatible_possibilities`）。这是公式集之间的不相容性，不是论证方向的优劣判断。
2. **S4 在正/逆方向不对称**：`◇¬G, P2 ⊢ ¬G` 成立，而 `◇G, P2 ⊢ G` 与 `◇¬G, P2 ⊢ □¬G` 都失败。S4 缺少的是从可能见证返回实际世界的对称/欧几里得层。更小的 T 中已有同一现象（`valid_T_RMOA`、`not_valid_T_MOA`）。
3. **命题层：K5/KD45 与 K45/KD5 只在一个层次给出结论**：它们能推出必然结论（`□G` 或 `□¬G`），但缺自反性，不能推出实际结论（`G` 或 `¬G`）；B 在加必要性前提时得到实际结论。

这些结果说明：不同 modal system 改变的不只是“是否有效”，还包括“在哪个存在层次上有效”。本工程只记录这些形式依赖，不对可能性前提作取舍（见 §7）。

---

## 7. 范围、翻译边界与假设

### 7.1 定理的逻辑形式

Lean 证明的定理形式是：

```text
(框架条件) → (语义假设) → (前提) → (结论)
```

例如 `S5_PossibleGreat_imp_GreatExists` 的准确含义是：对任意 S5 框架、任意满足严肃现实论的 `QFrame`、任意世界 `w₀`，如果 `PossibleGreat(w₀)` 成立，那么 `GreatExists(w₀)` 成立。它没有证明 `PossibleGreat(w₀)` 本身为真。

因此，本工程的“形式有效性”是相对于明确写出的语义假设而言的。`#print axioms` 与无 `sorry` 只说明证明在 Lean 内核中完整；它们不证明这些假设是自然语言中的唯一读法，也不证明定义是充分翻译。后者由 §1.4 的翻译规格和 `Nonvacuity.lean` 的一致性检查共同说明，而不是由 Lean 自动判定。

### 7.2 翻译覆盖与未覆盖

**已显式表示的**：

- 命题骨架中的 `◇G`、`□(G → □G)`、`G`、`□G`；
- 一阶定义论读法中的 `MaxExc`、`MaxGreat`、`GreatExists`、`PossibleGreat`、`ActualExcellent`；
- 存在谓词与 actualist/possibilist 两种量词读法，以及二者之间的 `relativize` 翻译；
- 严肃现实论；常域、变域、Barcan/逆 Barcan 对应；
- 模态框架条件，以及 `◇□G → □G`、`◇□G → G`、`G → □G` 等步骤对不同条件的依赖；
- 命题层与一阶层的主要证明论结果（Hilbert、可靠性、完全性/反模型、不可证性）。

**没有被表示的（或只作为参数/假设出现）**：

- “所有可能世界”的另一种读法：含实际世界、或全局全称模态；本工程采用可及世界读法（§1.4）；`ActualInclusive` 只是局部诊断（附录 A），不是完整替代语义；
- 独立的 actuality 算子、实际世界常元、限定摹状词、专名、等号、函数符号、多元谓词；
- “上帝”的位格、唯一性、行动、位格同一性等；
- 全能的完整哲学分析（时间、历史、TWD、道德上不可超越的能动性等），以及对象语言中的三个谓词符号；全知与道德完美已有最小语义分析（§4.9；道德完美只覆盖布尔行动公式与显式指派义务，未指派的非行动义务不在检查范围内），全能的选定核心 / 自由选择模型也已实现，但均非完整哲学分析；
- Plantinga 的整个形而上学、自由意志辩护、恶的问题、其他本体论论证。

这些缺口的完整清单与后续阶段见 §7.4。

### 7.3 S5 的地位与系统比较

S5 是本工程的主读法。比较表显示：

- S5 足以验证正论证到实际存在和必然存在；
- S4 不足，且 S4.2/S4.3 的收敛性/线性不能补上对称层；
- B（自反 + 对称）在加入必要性前提后足以验证，裸 `◇G → G` 在 B 中不成立；
- KB4（对称 + 传递）验证命题层全部形式，且在严肃现实论下已足够推出 `GreatExists`；
- 命题层：K5/KD45 与 K45/KD5 能推出必然性，但缺自反性，推不出实际存在；
- 一阶层中，常域/变域和严肃现实论进一步区分了 S5、B、S4/T/K 等主线系统；在严肃现实论下，`KB` 仅凭对称性已足够推出 `ActualExcellent`。

一阶层的 K5/KD45 常域/变域对照因依赖可及世界读法，不进入主线表，统一放在附录 A。

所以“Plantinga 使用了 S5”不等于“只有 S5 可以”；本工程把 S5 作为主语义假设，同时逐条记录更弱/替代系统的结果。S5 的形而上学适当性不在 Lean 证明范围内；本工程只把它作为一个明确的语义假设处理。S4 与 S5 的反模型差异说明这一假设会改变结果，因此必须在翻译规格中写明。

### 7.4 形式化边界与后续工作

1. **一阶完全性**：不形式化，按标准结果引用（§9.7）。本工程只有一阶可靠性、S5 句法推导、S4 反模型和 Barcan 对应。若将来机器检查，需要项/常元扩张、量词与替换的完备性，以及对 actualist 翻译的句法桥接。
2. **GL 完全性**：不形式化。GL 只通过有秩帧类 `GLFrame` 处理；`GLFrame` 与标准逆良基帧类的关系未证明。Löb 在有秩帧上的可靠性、有限反模型与不可证性已形式化。
3. **扩展系统**：只做命题层；未在一阶层重跑。
4. **一阶表达力**：一元谓词、变量、`E!`、量词、`□`；没有函数符号、常元、等号、多元谓词、actuality 算子、全局模态或限定摹状词。没有原生 actualist Hilbert 系统；actualist 读法经 `relativize` 接入。
5. **“所有可能世界”读法**：本工程没有形式化全局全模态或统一的 `□⁺/◇⁺` 语义；`ActualInclusive.lean` 只研究了一个局部 actual-inclusive 变体（把评价世界加入 `MaxGreat`，`□`/`◇` 保持原义）。该变体不改 `◇`，因此非自反且无后继的世界仍可满足 `GreatExistsIncl` 而不满足 `PossibleGreatIncl`（`QF_dead`、`greatExistsIncl_not_imp_possibleGreatIncl`）；它不是“已解决”的替代语义。K5/KD45 的常域/变域对照及读法敏感材料已移至附录 A，主线表不再列出。这是翻译/语义边界，不是 Lean 结果。
6. **可选扩展**：actuality 算子、全局模态、限定摹状词/专名、三个属性的句法谓词、更完整的知识/行动/道义语义、全能的带历史 Wierenga 式最大力量与时间语义，都需要单独模块与新的翻译规格。它们不与主结果混在一起。全知与道德完美的最小语义已由 `RichAttributes.lean` 单独承担（§4.9）；全能的选定核心 / 自由选择模型由 `Omnipotence.lean` 承担，亦不进入主结论。

### 7.5 关于 `MaxExc` 与三属性的简化

主开发把 `MaxExc` 当作谓词参数；因此形式有效性对谓词内容不敏感：把 `MaxExc` 换成另一个一元谓词，同样的模式适用于“极大 F 存在”。这是主结果的一般性，也是它的抽象边界：本工程没有证明这个谓词在自然语言中对应哪个属性内容。

属性层分为**简单层**（§4.6）与**富语义层**（§4.9）。简单层中三个属性仍是原始语义谓词；富语义层给出全知的“认知关系包含实际世界 + 知道所有真命题”（由此得到事实性知识）语义与道德完美的道义—行动语义；全能选定核心 / 自由选择模型在 `Omnipotence.lean` 中实现，但主线的 `Omnipotent` 仍为参数。对象语言仍只有一个谓词 `E`。对于极大卓越与三属性的关系，主线保留两个简单读法：

* **文本近读法（单向）**：`AttributeEntailment.lean`，假设 `MaxExc → O ∧ P ∧ M`，不假设逆方向。它足以迁移 S5/S4 的命名结果，并推出 `PossibleGreat → actualAttributes` 及 `PossibleGreat → boxAttributes`；`QF_attrs` 表明三属性成立并不保证 `MaxExc`。
* **定义/双条件读法**：`Perfections.lean`，取 `MaxExc := O ∧ P ∧ M`，逐分量施加严肃现实论；对象语言侧 `FirstOrder/Perfections.lean` 的 `richModel` 也取这个解释。它比文本的明确前提更强，但符合常见的标准重构。

两个读法都不声称“三属性相容 ⇒ `◇G`”。即使取双条件，`QF_iffAttrs` 也显示：三属性在世界 `0` 实际成立、`PossibleAttributes(0)` 与 `ActualExcellent(0)` 为真，但没有任何对象在所有世界极大卓越，`PossibleGreat(0)` 为假。`◇G` 仍是一个独立的模态前提；本工程不将其归约为属性论。对**有效性**而言，内部结构不改变模态结构；这里只证明列出的命名结果可迁移，不声称关于全部理论的一般保守性定理，也不声称 `QFrame` 与三属性 `Frame` 在模型层面一一对应。

富语义层（§4.9）进一步显示：即使把全知与道德完美换成内部语义，S5 的命名推理仍成立（`S5_PossibleGreat_imp_actualAttributes`）；但它的结论仍以 `PossibleGreat` 为前提，不证明 `◇G`。全能选定核心 / 自由选择模型（`Omnipotence.lean`）区分“可能”与“可保证”，并在 `boolModel` 中证明 `Possible(alwaysRight) ∧ Omnipotent ∧ ¬CanGuarantee`；它仍不是完整分析，主线 `RichAttributes.Omnipotent` 仍作为参数出现在 `AttributeEntailment` 中。

**对象语言中的三谓词语法、全能的完整哲学分析，以及属性的完整哲学分析**仍留待后续单独处理；全知与道德完美的内部语义已经在 `RichAttributes.lean` 中最小实现，全能选定的核心 / 自由选择模型已经在 `Omnipotence.lean` 中实现，但两者都不作为主定理的前提，也不替换主开发。若将来扩展，应继续单开模块，保持主论证的可审计性。

---

## 8. 复现与审计

### 8.1 构建

```powershell
cd plantinga-lean
lake build
.\verify.cmd
```

工程使用 Lean 4.36.0，`lean-toolchain` 固定为 `leanprover/lean4:v4.36.0`。工程只使用 Lean 核心库与 `Init`；`lakefile.toml` 和 `lake-manifest.json` 不含任何外部包，因此全新克隆只需 Lean 工具链本身，不需要预置或下载 Mathlib。

当前 `lake build` 成功构建 82 个 job；`Audit.lean` 包含 299 条 `#print axioms` 检查。

### 8.2 审计

```powershell
lake env lean Audit.lean
```

输出中所有定理只依赖 Lean 标准公理：

```text
propext, Classical.choice, Quot.sound
```

部分一阶层定理（如 `S5_PossibleGreat_imp_GreatExists`）甚至不依赖任何公理。`Verify.ps1` 还会扫描 `sorry`/`admit`；当前工程没有发现。

`Audit.lean` 也已覆盖第一部分的定理：`complete_of_valid`、`validIn_iff_derivable`、框架对应、`QDerivable.sound`、`S5_moaGuarded_derivable`、`S5_actualist_argument_valid`、Barcan 对应与 S4 一阶反模型。审计结果同样只出现 `propext, Classical.choice, Quot.sound`；其中 `S5_moaGuarded_derivable` 与 `S5_actualist_argument_translation_derivable` 只依赖 `propext`。

`Audit.lean` 还覆盖属性层的两个简单读法：双条件变体的 `maxGreat_iff_boxes`、`greatExists_iff_attributes`、`actualExcellent_iff_attributes`、`S5_PossibleGreat_imp_GreatExists`、`S5_PossibleGreat_imp_ActualExcellent`、`S4_bare_MOA_invalid`、`S5_without_serious_actualism_invalid`、`ofQFrame_*` 迁移引理，以及 `FirstOrder/Perfections.lean` 的 `S5_rich_actualist_argument_valid` 等；单向变体的 `AttributeEntailment`、`S5_PossibleGreat_imp_actualAttributes`、`S5_PossibleGreat_imp_boxAttributes`、`S4_bare_MOA_invalid`、`S5_without_serious_actualism_invalid` 及 `QF_attrs`/`QF_iffAttrs` 的模型事实。展开引理、迁移后的 S5 正结果和 `QF_attrs` 的模型事实不依赖任何公理；`QF_iffAttrs` 的模型事实只依赖 `propext`；其余只依赖标准公理。

`Audit.lean` 也覆盖富语义层 `RichAttributes`：`omniscient_knows_iff_true`、`omniscient_cell_subset`、`omniscient_cell_eq`、`obligatory_imp_permitted`、`morallyPerfect_iff_fulfilsObligations`、`morallyPerfect_no_forbidden_action`、`morallyPerfect_actions_permitted`、`moralIntegrity_imp_morallyPerfect`、`morallyPerfect_of_constant_action_profile`、`morallyPerfect_of_does_everything`、`S5_PossibleGreat_imp_actualAttributes`、`S5_PossibleGreat_imp_boxAttributes`、`S5_PossibleGreat_imp_actualAttributes_of_equiv`、`S4_bare_MOA_invalid`，以及 `QF_rich`/`QF_notOmni`/`QF_notMoral` 的模型事实。纯语义引理与 S5 迁移结果不依赖公理；`QF_rich_*`、`QF_notMoral_*` 依赖 `propext` 或 `propext, Quot.sound`；`S4_bare_MOA_invalid` 依赖 `propext, Quot.sound`；完整结果以 `Audit.lean` 输出为准。

`Audit.lean` 还覆盖全能选定的核心 / 自由选择模型：`CoreChoiceModel.possible_iff_exists_world`、`canGuarantee_imp_possible`、`canGuarantee_of_possible_of_choice_independent`、`not_canGuarantee_of_bad_choices`、`not_I_Omnipotent_of_bad_choices`、`I_Omnipotent_imp_Omnipotent`，以及 `boolModel_omnipotent`、`boolModel_possibleAlwaysRight`、`boolModel_not_canGuaranteeAlwaysRight`、`boolModel_not_I_Omnipotent`、`boolModel_omnipotent_and_not_I_Omnipotent`、`omnipotent_not_imp_I_Omnipotent`。纯语义引理与 `boolModel_omnipotent`、`boolModel_possibleAlwaysRight` 等不依赖公理；`boolModel_not_canGuaranteeAlwaysRight`、`boolModel_not_I_Omnipotent`、`boolModel_omnipotent_and_not_I_Omnipotent`、`omnipotent_not_imp_I_Omnipotent` 依赖 `propext`。

`Audit.lean` 还覆盖本轮新增的边界测试与联合模型：`DisjunctiveDuty.missed_disjunctive_duty`、`DutyClosure.closure_catches_conjunctive_prohibition`、`DutyClosure.not_morallyPerfect`、`TextualGreatness.possibleGreat_to_actualExcellence`、`TextualGreatness.possibleGreat_to_necessaryExcellence`、`TextualGreatness.primitiveGreat_countermodel`、`TextualGreatness.necessary_attributes_of_box_entailment`，以及 `DivinePower` 的 `CoreChoiceModel.omnipotent_iff_guarantees_cores`、`guarantee_implies_weak`、`weak_implies_possible`、`weak_world_iff`、`S5_possibleGreat_to_joint_attributes`、`Example.joint_model`、`possible_iff_diamond`、`Example.separation`、`Example.limited_not_omnipotent`、`Example.limited_misses_duty`。这些结果只依赖标准公理或不依赖公理；具体输出以 `Audit.lean` 为准。

`Audit.lean` 也覆盖第三部分的主要扩张定理：`not_valid_S42_MOA`、`not_valid_S42_MOABox`、`not_valid_GL_MOABox`、`valid_K45_MOABox`、`S42_asymmetry` 等；归约定理 `s42_symmetric_is_s5`、`k45_reflexive_is_s5` 不依赖任何公理。

本轮新增的审计覆盖：

- 必要性前提等价：`valid_S5_P2_equivalences`、`valid_B_P2_equivalences`、`valid_S4_P2_g_iff_box`、`valid_T_P2_g_iff_box`；
- 一阶等价与冗余：`S5_PossibleGreat_iff_GreatExists`、`S5_GreatExists_iff_box`、`S5_PossibleGreat_iff_box`、`S4_GreatExists_iff_box`、`B_PossibleGreat_iff_GreatExists_of_necessity`、`B_GreatExists_iff_box_of_necessity`、`B_PossibleGreat_iff_box_of_necessity`、`KB4_PossibleGreat_imp_GreatExists`、`KB_PossibleGreat_imp_ActualExcellent`；
- 非空洞性：`F_top_frameClass`、`F_top_extFrameClass`、`F_gl_GLFrame`、`S5_premises_satisfiable`、`QTop_frameClass`、`QTop_seriousActualism`、`QTop_possibleGreat`、`QTop_greatExists`、`QTop_boxGreatExists`、`S5_firstOrder_assumptions_consistent`、`QVary_frameClass`、`QVary_not_constantDomain`、`QVary_seriousActualism`、`QVary_possibleGreat`、`QVary_greatExists`、`QVary_actualExcellent`、`QVary_boxGreatExists`、`S5_varyingDomain_assumptions_consistent`；
- actual-inclusive 读法（附录 A，非主线）：`maxGreatIncl_iff_maxGreat_of_refl`、`greatExistsIncl_iff_greatExists_of_refl`、`possibleGreatIncl_iff_possibleGreat_of_accessible_refl`、`S5_PossibleGreatIncl_imp_GreatExistsIncl`、`S5_PossibleGreatIncl_imp_ActualExcellent`、`KB4_PossibleGreatIncl_imp_GreatExistsIncl`、`KB4_PossibleGreatIncl_imp_ActualExcellent`、`KB_PossibleGreatIncl_imp_ActualExcellent`、`QF_k5_BoxGreatExists`、`QF_k5_actualInclusive_possibleGreat`、`QF_k5_actualInclusive_not_greatExists`、`QF_k5_actualInclusive_not_actualExcellent`、`QF_k5_actualInclusive_boxGreatExists`、`QF_k5_underlying_K45`、`QF_k5_underlying_KD5`、`K5_actualInclusive_greatExists_invalid`、`KD45_actualInclusive_greatExists_invalid`、`K5_actualInclusive_actualExcellent_invalid`、`KD45_actualInclusive_actualExcellent_invalid`、`QF_dead_GreatExistsIncl`、`QF_dead_not_PossibleGreatIncl`、`greatExistsIncl_not_imp_possibleGreatIncl`。
- 属性单向读法：`AttributeEntailment`、`S5_PossibleGreat_imp_actualAttributes`、`S5_PossibleGreat_imp_boxAttributes`、`S4_bare_MOA_invalid`、`S5_without_serious_actualism_invalid`、`QF_attrs_possibleAttributes`、`QF_attrs_not_PossibleGreat`、`possibleAttributes_not_possibleGreat_under_entailment`、`QF_iffAttrs_attributeEquivalence`、`QF_iffAttrs_possibleAttributes`、`QF_iffAttrs_ActualExcellent`、`QF_iffAttrs_not_PossibleGreat`。
- 属性富语义：`omniscient_knows_iff_true`、`omniscient_cell_subset`、`omniscient_cell_eq`、`omniscient_of_knows_all_true`、`obligatory_imp_permitted`、`morallyPerfect_iff_fulfilsObligations`、`morallyPerfect_no_forbidden_action`、`morallyPerfect_actions_permitted`、`moralIntegrity_imp_morallyPerfect`、`morallyPerfect_of_constant_action_profile`、`morallyPerfect_of_does_everything`、`S5_PossibleGreat_imp_actualAttributes`、`S5_PossibleGreat_imp_boxAttributes`、`S5_PossibleGreat_imp_actualAttributes_of_equiv`、`S4_bare_MOA_invalid`、`QF_rich_S5`、`QF_rich_omniscient`、`QF_rich_morallyPerfect`、`QF_rich_moralIntegrity`、`QF_rich_not_deonticReflexive`、`QF_rich_possibleGreat`、`QF_rich_actualAttributes`、`S5_rich_assumptions_consistent`、`QF_notOmni_not_omniscient`、`QF_notOmni_not_attributeEntailment`、`QF_notMoral_not_morallyPerfect`、`QF_notMoral_attributeEntailment_fails`、`DutyClosure.closure_catches_conjunctive_prohibition`、`DutyClosure.not_morallyPerfect`。

其中多数一阶层等价/冗余定理不依赖公理；`F_gl_GLFrame` 只依赖 `propext`；`QVary_*` 只依赖 `propext`。完整输出以 `Audit.lean` 为准。

### 8.3 关键定理签名

```lean
-- 命题层
valid_S5_MOA : ValidIn .S5 (MOA G)
valid_S5_MOABox : ValidIn .S5 (MOABox G)
valid_S5_diaBoxImpBox : ValidIn .S5 (◇□G ⟶ □G)
valid_S5_diaBoxImpG : ValidIn .S5 (◇□G ⟶ G)
valid_S5_P2_equivalences :
  ValidIn .S5 (□(G ⟶ □G) ⟶ ((◇G ↔ₘ G) ∧ₘ (G ↔ₘ □G)))
valid_B_P2_equivalences :
  ValidIn .B (□(G ⟶ □G) ⟶ ((◇G ↔ₘ G) ∧ₘ (G ↔ₘ □G)))
valid_S4_P2_g_iff_box : ValidIn .S4 (□(G ⟶ □G) ⟶ (G ↔ₘ □G))
valid_T_P2_g_iff_box : ValidIn .T (□(G ⟶ □G) ⟶ (G ↔ₘ □G))

-- 一阶层
S5_PossibleGreat_imp_GreatExists :
  QFrameClass .S5 M → SeriousActualism M →
  PossibleGreat M w₀ → GreatExists M w₀
S5_PossibleGreat_imp_ActualExcellent :
  QFrameClass .S5 M → SeriousActualism M →
  PossibleGreat M w₀ → ActualExcellent M w₀
S5_QPossibleGreat_imp_QGreatExists :
  QSat M w₀ σ qPossibleGreat → QSat M w₀ σ qGreatExists   -- 公式级
S5_GreatExists_imp_box :
  QFrameClass .S5 M → SeriousActualism M →
  ∀ w, GreatExists M w → Box M (GreatExists M) w
S5_PossibleGreat_iff_GreatExists :
  QFrameClass .S5 M → SeriousActualism M → (PossibleGreat M w₀ ↔ GreatExists M w₀)
S5_GreatExists_iff_box :
  QFrameClass .S5 M → SeriousActualism M → (GreatExists M w₀ ↔ Box M (GreatExists M) w₀)
S4_GreatExists_iff_box :
  QFrameClass .S4 M → SeriousActualism M → (GreatExists M w₀ ↔ Box M (GreatExists M) w₀)
B_PossibleGreat_iff_GreatExists_of_necessity
KB4_PossibleGreat_imp_GreatExists
KB_PossibleGreat_imp_ActualExcellent
KB4_possible_world_refl

-- 非空洞性
F_top_frameClass, F_top_extFrameClass, F_gl_GLFrame
S5_premises_satisfiable, S5_firstOrder_assumptions_consistent
S5_varyingDomain_assumptions_consistent

-- actual-inclusive 读法（附录 A，非主线）
S5_PossibleGreatIncl_imp_GreatExistsIncl
K5_actualInclusive_greatExists_invalid
KD45_actualInclusive_greatExists_invalid
QF_k5_actualInclusive_boxGreatExists
QF_dead_GreatExistsIncl
QF_dead_not_PossibleGreatIncl
greatExistsIncl_not_imp_possibleGreatIncl

-- 句法
S5_MOA_derivable_formula :
  Derivable .S5 [] (◇G ⟶ (□(G ⟶ □G) ⟶ G))
S4_MOA_not_derivable :
  ¬ Derivable .S4 [] (◇G0 ⟶ (□(G0 ⟶ □G0) ⟶ G0))

-- 逆论证
S5_symmetry : ValidIn .S5 (MOA G0) ∧ ValidIn .S5 (RMOABox G0)
S4_asymmetry : ValidIn .S4 (RMOA G0) ∧ ¬ ValidIn .S4 (MOA G0)

-- 定义/双条件读法（Modal/Perfections）
maxGreat_iff_boxes :
  Perfections.MaxGreat M w x ↔
    (∀ v, M.rel w v → M.Omniscient v x) ∧
    (∀ v, M.rel w v → M.Omnipotent v x) ∧
    (∀ v, M.rel w v → M.MorallyPerfect v x)
greatExists_iff_attributes :
  Perfections.GreatExists M w ↔
    ∃ x, M.Exists w x ∧ ... ∧ ...
Perfections.S5_PossibleGreat_imp_GreatExists
Perfections.S4_bare_MOA_invalid
FO.S5_rich_actualist_argument_valid
FO.S5_rich_actualist_possibleGreat_imp_greatExists

-- 文本近的单向读法（Modal/AttributeEntailment）
AttributeEntailment M :
  ∀ w x, M.MaxExc w x → M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x
Attributes.S5_PossibleGreat_imp_actualAttributes :
  FrameClass .S5 M → SeriousActualism M → AttributeEntailment M →
  PossibleGreat M w₀ → AttributesAt M w₀
Attributes.S5_PossibleGreat_imp_boxAttributes :
  FrameClass .S5 M → SeriousActualism M → AttributeEntailment M →
  PossibleGreat M w₀ → ∃ x, M.Exists w₀ x ∧ ∀ v, w₀ R v → O v x ∧ P v x ∧ M v x
Attributes.QF_attrs_possibleAttributes, Attributes.QF_attrs_not_PossibleGreat
Attributes.QF_iffAttrs_possibleAttributes, Attributes.QF_iffAttrs_ActualExcellent,
Attributes.QF_iffAttrs_not_PossibleGreat

-- 富语义层（全知、道德完美；主线 Omnipotent 仍为参数）
RichAttributes.omniscient_knows_iff_true :
  Omniscient M x w → (Knows M x w P ↔ P w)
RichAttributes.omniscient_cell_eq :
  Omniscient M x w → (M.knows x w v ↔ v = w)
RichAttributes.morallyPerfect_no_forbidden_action :
  MorallyPerfect M x w → M.Does x w a → ¬ Forbidden M w (fun v => M.Does x v a)
RichAttributes.S5_PossibleGreat_imp_actualAttributes :
  FrameClass .S5 M → SeriousActualism M → AttributeEntailment M →
  PossibleGreat M w₀ →
    ∃ x, M.Exists w₀ x ∧ Omniscient M x w₀ ∧ M.Omnipotent w₀ x ∧
      MorallyPerfect M x w₀

-- 全能的选定模型（Modal/Omnipotence，核心 / 自由选择）
CoreChoiceModel.Omnipotent :
  (M : CoreChoiceModel) (x : M.Being) → Prop
CoreChoiceModel.CanGuarantee :
  (M : CoreChoiceModel) (x : M.Being) (P : M.Core → M.Choice → Prop) → Prop
CoreChoiceModel.I_Omnipotent :
  (M : CoreChoiceModel) (x : M.Being) → Prop
CoreChoiceModel.canGuarantee_imp_possible :
  M.CanGuarantee x P → M.Possible P
CoreChoiceModel.I_Omnipotent_imp_Omnipotent :
  M.I_Omnipotent x → M.Omnipotent x
boolModel_omnipotent_and_not_I_Omnipotent :
  boolModel.Omnipotent () ∧ boolModel.Possible alwaysRight ∧
  ¬ boolModel.CanGuarantee () alwaysRight ∧ ¬ boolModel.I_Omnipotent ()
omnipotent_not_imp_I_Omnipotent :
  ¬ (∀ (M : CoreChoiceModel.{0, 0}) (x : M.Being),
      M.Omnipotent x → M.I_Omnipotent x)
```

### 8.4 主要文件与定理对应

| 主题 | 文件 | 关键定理 |
|---|---|---|
| 命题层 S5 | `Propositional.lean` | `valid_S5_MOA`, `valid_S5_MOABox` |
| P2 等价 | `Propositional.lean` | `valid_S5_P2_equivalences`, `valid_B_P2_equivalences`, `valid_S4_P2_g_iff_box`, `valid_T_P2_g_iff_box` |
| 命题层反模型 | `Countermodels.lean` | `not_valid_S4_MOA`, `not_valid_KB_MOABox`, `not_valid_B_DiaBoxImpBox`, `not_valid_K5_MOA` |
| 一阶层 S5 | `Quantified.lean` | `S5_PossibleGreat_imp_GreatExists`, `S5_PossibleGreat_imp_ActualExcellent`, `S5_necessity_premise` |
| 一阶等价与冗余 | `Quantified.lean` | `S5_PossibleGreat_iff_GreatExists`, `S5_GreatExists_iff_box`, `S4_GreatExists_iff_box`, `KB4_PossibleGreat_imp_GreatExists`, `KB_PossibleGreat_imp_ActualExcellent` |
| 非空洞性 | `Nonvacuity.lean` | `F_top_frameClass`, `F_gl_GLFrame`, `S5_premises_satisfiable`, `S5_firstOrder_assumptions_consistent`, `S5_varyingDomain_assumptions_consistent` |
| 读法敏感性（附录 A，非主线） | `ActualInclusive.lean` | `S5_PossibleGreatIncl_imp_GreatExistsIncl`, `K5_actualInclusive_greatExists_invalid`, `QF_k5_actualInclusive_boxGreatExists`, `greatExistsIncl_not_imp_possibleGreatIncl` |
| 一阶公式级 | `DeepQuantified.lean` | `S5_QPossibleGreat_imp_QGreatExists`, `S5_QPossibleGreat_imp_QActualExcellent` |
| 一阶层反模型 | `QuantifiedCountermodels.lean` | `S4_bare_MOA_invalid`, `B_bare_MOA_invalid`, `K5_varying_domains_bare_MOA_invalid`, `S5_without_serious_actualism_invalid` |
| Hilbert | `Hilbert.lean` | `Derivable.sound`, `S5_MOA_derivable_formula`, `S4_MOA_not_derivable` |
| 命题层完全性 | `Completeness.lean` | `complete_of_valid`, `validIn_iff_derivable`, `complete_S5` |
| 框架对应 | `FrameCorrespondence.lean` | `TValid_iff_reflexive`, `fourValid_iff_transitive`, `fiveValid_iff_euclidean`, `BValid_iff_symmetric`, `DValid_iff_serial` |
| 一阶 Hilbert | `FirstOrder/Hilbert.lean` | `QDerivable.sound`, `QAxiom.sound` |
| 一阶论证/翻译 | `FirstOrder/Argument.lean`, `Translation.lean` | `S5_moaGuarded_derivable`, `S5_actualist_argument_valid`, `ASat_iff_PSat_relativize` |
| Barcan 对应 | `FirstOrder/Barcan.lean` | `bf_valid_iff_decreasingDomains`, `cbf_valid_iff_expandingDomains`, `constantDomains_iff_bf_and_cbf` |
| 一阶反模型 | `FirstOrder/Countermodel.lean` | `S4_moaGuarded_not_derivable`, `S4_moaActual_not_derivable` |
| 逆论证 | `Reverse.lean` | `S5_symmetry`, `S4_asymmetry`, `S5_incompatible_possibilities` |
| 更多模态系统 | `Extensions.lean` | `not_valid_S42_MOA`, `not_valid_GL_MOABox`, `valid_K45_MOABox`, `s42_symmetric_is_s5` |
| 扩展系统 Hilbert | `ExtHilbert.lean` | `ExtDerivable.sound`, `valid_dot2`, `valid_dot3`, `valid_lob` |
| 扩展系统完全性 | `ExtCompleteness.lean` | `complete_ext_of_valid`, `extValid_iff_derivable`, `complete_S42` 等 |
| 扩展系统句法推论 | `ExtCompleteness.lean` | `K45_MOABox_derivable`, `GL_MOA_not_derivable`, `not_derivable_of_not_valid` |
| 属性定义/双条件读法 | `Modal/Perfections.lean` | `maxGreat_iff_boxes`, `greatExists_iff_attributes`, `S5_PossibleGreat_imp_GreatExists`, `S4_bare_MOA_invalid` |
| 属性文本近/单向读法 | `Modal/AttributeEntailment.lean` | `S5_PossibleGreat_imp_actualAttributes`, `S5_PossibleGreat_imp_boxAttributes`, `QF_attrs_not_PossibleGreat`, `QF_iffAttrs_not_PossibleGreat` |
| 属性内部语义：全知与道德完美 | `Modal/RichAttributes.lean` | `omniscient_cell_eq`, `morallyPerfect_no_forbidden_action`, `S5_PossibleGreat_imp_actualAttributes`, `S5_rich_assumptions_consistent` |
| 全能：核心 / 自由选择模型 | `Modal/Omnipotence.lean` | `CoreChoiceModel.Omnipotent`, `CanGuarantee`, `I_Omnipotent`, `boolModel_omnipotent_and_not_I_Omnipotent`, `omnipotent_not_imp_I_Omnipotent` |
| 联合三属性模型 | `Modal/DivinePower.lean` | `S5_possibleGreat_to_joint_attributes`, `Example.joint_model`, `Example.separation`, `Example.limited_misses_duty` |
| 道义闭合性测试 | `Modal/DisjunctiveDuty.lean`, `Modal/DutyClosure.lean` | `missed_disjunctive_duty`, `closure_catches_conjunctive_prohibition`, `not_morallyPerfect` |
| 文本弱读法（原始伟大） | `Modal/TextualGreatness.lean` | `possibleGreat_to_necessaryExcellence`, `primitiveGreat_countermodel`, `necessary_attributes_of_box_entailment` |
| 展开后的对象语言论证 | `FirstOrder/Perfections.lean` | `S5_rich_actualist_argument_valid`, `S5_rich_actualist_possibleGreat_imp_greatExists` |

---

## 9. 第一部分补记：命题层完全性、框架对应与一阶 Hilbert

> 本节记录第一轮扩展的交付内容；更详细的复核说明与定理速查见 [PART1.md](PART1.md)。所有新增结果都通过 `lake build`、`Audit.lean` 与 `Verify.ps1`；没有 `sorry`/`admit`，没有自定义公理。

### 9.1 命题层完全性

新增 `Enumeration.lean`、`Canonical.lean`、`Completeness.lean`：

```lean
theorem complete_of_valid {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} (h : ValidIn S φ) : Derivable S [] φ

theorem validIn_iff_derivable {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} : ValidIn S φ ↔ Derivable S [] φ
```

九个系统各自有 `complete_K`、`complete_T`、`complete_B`、`complete_KB`、`complete_S4`、`complete_K5`、`complete_KD45`、`complete_S5`、`complete_KB4`。

证明路线：

1. 在 `Hilbert.lean` 中加入 `efq`、`peirce` 两个经典命题公理，保留所有旧公理、flags 和旧定理名。
2. 用 `Enumerable Atom` 枚举公式。`Enumeration.lean` 的配对 `pair a b = 2^a · (2b+1)` 用奇偶性证明单射，不需要唯一分解；`decode` 用经典选择构造。
3. 从任意一致集出发，沿枚举逐步加入公式或其否定，得到极大一致理论。
4. 以极大一致理论为世界，`R w v` 定义为“`w` 中所有 `□φ` 的 `φ` 都属于 `v`”；`mcs_truth_lemma` 给出真值引理。
5. 由 T/4/5/B/D 公理分别证明 canonical frame 的自反/传递/欧几里得/对称/序列性，得到 `canonical_frameClass`。
6. 若 `φ` 不可证，则 `{¬φ}` 一致，扩张后在 canonical model 中被反驳；反证即得完全性。

假设与边界：`Atom : Type`（universe 0）且 `[Enumerable Atom]`。前者来自 `Frame.World : Type`；后者用于枚举。`Unit`、`Nat`、`Bool`、`Empty` 都有实例，论证使用的 `Unit` 完全覆盖。没有使用 Mathlib 或 Zorn。完全性依赖 `[propext, Classical.choice, Quot.sound]`；旧定理 `S5_MOA_derivable` 仍只依赖 `propext`。

### 9.2 公理模式 ↔ 框架条件

`FrameCorrespondence.lean` 补上 `Frames.lean` 的反方向：

```lean
TValid_iff_reflexive          : TValid F ↔ Reflexive F          -- [Inhabited Atom]
fourValid_iff_transitive      : FourValid F ↔ Transitive F
fiveValid_iff_euclidean       : FiveValid F ↔ Euclidean F
fiveDualValid_iff_euclidean   : FiveDualValid F ↔ Euclidean F
BValid_iff_symmetric          : BValid F ↔ Symmetric F
BDualValid_iff_symmetric      : BDualValid F ↔ Symmetric F
DValid_iff_serial             : DValid F ↔ Serial F
```

这里的 `TValid F` 表示“`□φ → φ` 在框架 `F` 的所有模型、所有世界都有效”（模式级，而非单个实例）。`5′` 与 `B′` 是 `Hilbert.lean` 使用的对偶形式。反例赋值只需要一个原子，因此 T/4/5/B 的反方向假设 `[Inhabited Atom]`；D 使用 `⊥` 作反例，不需要原子。文件末尾还有有限反模型。`[Inhabited Atom]` 对 T 是必要的：空原子类型下所有公式都没有原子，非自反的两世界框架也可能验证 T。

### 9.3 一阶语法、语义与替换

`FirstOrder/Syntax.lean` 的语言：

```lean
inductive Formula (Pred : Type u) where
  | atom : Pred → Nat → Formula Pred      -- 一元谓词 P(x)
  | existsAt : Nat → Formula Pred         -- 存在谓词 E!x
  | falsum
  | imp  : Formula Pred → Formula Pred → Formula Pred
  | box  : Formula Pred → Formula Pred
  | all  : Nat → Formula Pred → Formula Pred
  | ex   : Nat → Formula Pred → Formula Pred
```

变量为 `Nat`；没有函数符号、常元、等号和多元谓词。`Substitution.lean` 定义 `freeIn`、`freeFor`（`y` 对 `x` 可自由替换）与 `subst`，并证明 `freeFor_self`、`subst_self`、`subst_irrel_free`、`freeFor_of_not_freeIn`。

`Semantics.lean` 用域参数 `D : World → Being → Prop` 统一两种读法：

- `ASat`：`D = F.Exists`，量词只作用于当前世界存在的对象；
- `PSat`：`D = True`，量词作用于全体 `Being`；
- `existsAt x` 在两种读法下都解释为 `F.Exists w (σ x)`；
- `SeriousActualism F M := ∀ P w x, M.interp P w x → F.Exists w x`。

`SubstitutionSemantics.lean` 证明语义替换引理：

```lean
theorem Sat_subst {y x : Nat} (φ : Formula Pred) :
    ∀ {w σ}, freeFor y x φ = true →
      (Sat F M D w σ (subst y x φ) ↔
        Sat F M D w (update σ x (σ y)) φ)
```

它对任意 `D` 成立，因此同时覆盖 actualist 与 possibilist 读法；`freeFor` 的 `z = y ⇒ ¬freeIn x body` 分支正是防止变量捕获的条件。

### 9.4 一阶 Hilbert 系统与 S5 句法推导

`FirstOrder/Hilbert.lean` 定义 `QAxiom S` 与 `QDerivable S Γ φ`。`QAxiom` 包括：

- 经典命题基础 `propK`、`propS`、`peirce`、`efq` 与 `∧` 的引入/消去；
- 模态公理 `K`、`T`、`4`、`5′`、`B′`、`D`、`diaMono`（本地 flags 与命题层一致）；
- 量词公理 `allElim`、`allDist`、`exIntro`、`exElim`（带 `freeFor` / `x ∉ FV(ψ)` 侧条件）；
- Barcan `◇∃xφ → ∃x◇φ` 与逆 Barcan `□∀xφ → ∀x□φ`；
- 严肃现实论模式 `P(x) → E!x`。

`QDerivable` 的规则：`hyp`、`ax`、`mp`、`nec`（仅无假设定理）、`imp_intro`、`gen`（`x` 不在假设中自由出现）、`const`（定理导入任意上下文，便于在额外假设下使用带 `gen` 的定理）。`const` 是为处理 `gen` 的侧条件而加的派生规则；可靠性证明中它只要求前提在空假设下成立。

可靠性：

```lean
theorem QAxiom.sound (hF : FrameClass S F) (hSA : SeriousActualism F M)
    (h : QAxiom S φ) : ∀ w σ, PSat F M w σ φ

theorem QDerivable.sound (hF : FrameClass S F) (hSA : SeriousActualism F M) :
    ∀ {Γ φ}, QDerivable S Γ φ → ∀ w σ,
      (∀ ψ ∈ Γ, PSat F M w σ ψ) → PSat F M w σ φ
```

注意这是对 `PSat`（possibilist 量词）的可靠性；actualist 读法由翻译接入（§9.4 下文）。BF/CBF 在全体对象的固定域语义下自动有效；`seriousActualism` 公理恰好用到 `hSA`。

对象语言：

```text
great(x)        := E!x ∧ □E(x)
possibleGreat   := ◇∃x great(x)
greatExists     := ∃x great(x)
moaGuarded      := possibleGreat → greatExists
moaActual       := ◇∃x□E(x) → ∃x□E(x)
```

`FirstOrder/Argument.lean` 中的主要句法结果：

```lean
theorem S5_moaGuarded_derivable :
    QDerivable .S5 [] moaGuarded

theorem S5_actualist_argument_translation_derivable :
    QDerivable .S5 [] (relativize moaActual)

theorem S5_moaGuardedExcellent_derivable :
    QDerivable .S5 [] moaGuardedExcellent

theorem S5_actualist_excellence_translation_derivable :
    QDerivable .S5 [] (relativize moaActualExcellent)
```

推导链：`great(x) → □E(x)`（`andElimRight`）→ 必然化 + `diaMono` 得 `◇great(x) → ◇□E(x)` → `5′` 得 `□E(x)` → `T` 得 `E(x)` → 严肃现实论得 `E!x` → `andIntro` 合回 `great(x)`；再 `gen`、`exElim` 与 Barcan 合成。`S5_moaGuarded_derivable` 只依赖 `propext`。

实际卓越推论也有独立句法路径：`S5_great_imp_excellent` 证明 `great(x) → E!x ∧ E(x)`（`andElimLeft`/`andElimRight` + `T` + `andIntro`），再经 `exIntro`、`gen`、`exElim` 得 `S5_moaGuardedExcellent_derivable`；其相对化是 `relativize moaActualExcellent`，经可靠性得到 `S5_actualist_excellence_valid`。

actualist 桥接由 `Translation.lean` 完成：

```lean
def relativize : Formula Pred → Formula Pred
-- atom / E! / ⊥ / → / □ 不变
-- ∀x φ  ↦  ∀x (E!x → φ)
-- ∃x φ  ↦  ∃x (E!x ∧ φ)

theorem ASat_iff_PSat_relativize (φ) :
    ∀ {w σ}, ASat F M w σ φ ↔ PSat F M w σ (relativize φ)

theorem S5_actualist_argument_valid (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) :
    ∀ w σ, ASat F M w σ moaActual

theorem S5_actualist_excellence_valid (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) :
    ∀ w σ, ASat F M w σ moaActualExcellent
```

前两条的证明：对 `relativize moaActual` / `relativize moaActualExcellent` 用 `QDerivable.sound`（在 `PSat` 下），再用 `ASat_iff_PSat_relativize` 搬回 `ASat`。实际卓越推论 `S5_actualist_possibleGreat_imp_actualExcellent` 直接由 `S5_actualist_excellence_valid` 得到。

`Bridge.lean` 把原 `QFrame` 映射到新 `FO.Frame`/`FO.Model`，并证明：

```lean
ASat_possibleGreatActual_iff
ASat_greatExistsActual_iff
ASat_actualExcellent_iff
S5_possibleGreat_imp_greatExists_from_syntax   -- 需 [Inhabited Being]
```

因此原 `Quantified.lean` 的语义主定理可由新句法路径重新得到；新旧两层是相容的。

### 9.5 Barcan 公式与域单调性

`FirstOrder/Barcan.lean` 在 actualist 变域语义下证明：

```lean
def bf  (φ) := ◇∃x φ → ∃x◇φ
def cbf (φ) := □∀x φ → ∀x□φ

theorem bf_valid_iff_decreasingDomains  [Inhabited Pred] :
    BFValid F Pred ↔ DecreasingDomains F
theorem cbf_valid_iff_expandingDomains [Inhabited Pred] :
    CBFValid F Pred ↔ ExpandingDomains F
theorem constantDomains_iff_bf_and_cbf [Inhabited Pred] :
    ConstantDomains F ↔ BFValid F Pred ∧ CBFValid F Pred
```

其中 `DecreasingDomains F : ∀ w v, wRv → D(v) ⊆ D(w)`，`ExpandingDomains F : ∀ w v, wRv → D(w) ⊆ D(v)`，`ConstantDomains := Decreasing ∧ Expanding`。

反方向用单个一元谓词构造反例：BF 用“只在 `(v,a)` 为真”的谓词，CBF 用“只为存在对象、且排除 `(v,a)`”的谓词。`[Inhabited Pred]` 保证能取到谓词符号；`Pred` 为空时对应关系不成立（文档已注明）。这些结果是对 **actualist 变域语义** 的；Hilbert 系统本身是 possibilist 量词，所以 BF/CBF 在 `PSat` 下自动有效，两个语义层通过 `relativize` 区分。

### 9.6 S4 一阶反模型

`FirstOrder/Countermodel.lean` 把命题层 `F_rt` 提升到一阶：

- 世界 `Fin 2`，`wRv := w ≤ v`（自反、传递）；
- 对象 `Fin 2`，`Exists w x := w = x`（`D(0)={0}`、`D(1)={1}`）；
- 唯一谓词 `E` 只在 `(1,1)` 为真。

在 `0` 处 `◇∃x□E(x)` 真（世界 `1` 中对象 `1` 是必然卓越的），但 `∃x□E(x)` 假（`0` 中只有对象 `0`，而 `E(0,0)` 假）。因此：

```lean
theorem S4_moaGuarded_not_derivable : ¬ QDerivable .S4 [] moaGuarded
theorem S4_moaActual_not_derivable  : ¬ QDerivable .S4 [] moaActual
theorem not_actualist_valid_S4
```

不可证性由 `QDerivable.sound` + 模型反驳直接得到；模型满足严肃现实论。即使 S4 加上 BF/CBF 和严肃现实论，一阶论证仍推不出。

### 9.7 边界与未完成项

1. **一阶完全性未在本工程内形式化（按标准结果引用）**。当前只有一阶 Hilbert 系统的可靠性；命题层完全性不能自动推广到一阶。一阶逻辑的完备性（Gödel 1929/1930）以及带 Barcan/逆 Barcan 的常域量化模态逻辑的完备性，是标准文献结果（Kripke 1963；Hughes & Cresswell 1996；Fitting & Mendelsohn 1998）。我们的 `QDerivable` 是这套标准系统的一个具体公理化，但另含本项目使用的严肃现实论模式 `P(x) → E!x`，且 actualist 读法经 `relativize` 翻译；针对这个具体系统的完全性表述没有逐条核对文献，也没有机器检查。因此本项目把一阶完全性作为**标准背景并默认成立**，而不是声称已经完成针对 `QDerivable` 的核对；这不是说一阶完备性在数学上开放。若将来要把这一步也机器检查，需要常元/项扩张、量词与替换的完备性，以及对 actualist 翻译的句法桥接；工作量仍然很大。
2. 一阶语言只有一元谓词、变量、存在谓词；没有函数符号、常元、等号、多元谓词。对 Plantinga 论证和 Barcan 对应足够，但不是完整一阶模态逻辑。
3. actualist 句法不是原生的：Hilbert 系统是 possibilist 量词的，actualist 读法经 `E!` 守卫的 relativization 接入；没有单独构造 actualist 自由逻辑 Hilbert 系统。
4. 严肃现实论只作为原子谓词模式 `P(x) → E!x`，与原语义的 `SeriousActualism` 对应；没有对任意复合公式的强版本。
5. 一阶论证的前提（`◇∃x□E(x)`）是否为真、S5 是否适合作为形而上学模态逻辑，都不在 Lean 证明范围内；Lean 证明的是条件性的形式有效性。

---

## 10. 第三部分补记：论证在更多模态系统中的有效性

### 10.1 范围

第一部分把九系统提升到“可靠 + 完全 + 一阶 Hilbert”；第三部分换一个方向：**把命题核心放到另外十个正规模态系统中检验**，看 Plantinga 论证的有效性是否依赖 S5 的某个特定条件。新系统是：

```text
S4.2  : 自反、传递、有向（收敛）
S4.3  : 自反、传递、弱连通（线性）
K4    : 传递
K4.2  : 传递、有向
K4.3  : 传递、弱连通
KD    : 序列
KD4   : 序列、传递
KD5   : 序列、欧几里得
K45   : 传递、欧几里得
GL    : 传递、反自反、有秩函数（可证性逻辑）
```

框架条件由 `Plantinga/Modal/Extensions.lean` 中的 `Directed`、`WeaklyConnected`、`Irreflexive`、`Ranked` 定义；`ExtSystem` 与 `ExtFrameClass` 给出系统对应的帧类。`GLFrame` 用“存在沿可及关系严格递减的秩函数”保证逆良基；这比标准 GL 帧类窄，但足以给出反模型。

最初这一部分只做语义有效性；随后补上了 Hilbert 证明系统、可靠性与九个 canonical 系统的完全性（见 §10.4）。本节语义表仍是基础：`ExtFrameClass` 的帧类同时用于语义有效性和证明论的可靠性/完全性。

### 10.2 主结果

记 `MOA = (◇G ∧ □(G → □G)) → G`，`MOABox = (◇G ∧ □(G → □G)) → □G`。`✓` 为一般帧类证明，`✗` 为有限反模型：

| 系统 | `◇□G → □G` | `◇□G → G` | `MOABox` | `MOA` |
|---|---|---|---|---|
| S4.2 | ✗ | ✗ | ✗ | ✗ |
| S4.3 | ✗ | ✗ | ✗ | ✗ |
| K4 | ✗ | ✗ | ✗ | ✗ |
| K4.2 | ✗ | ✗ | ✗ | ✗ |
| K4.3 | ✗ | ✗ | ✗ | ✗ |
| KD | ✗ | ✗ | ✗ | ✗ |
| KD4 | ✗ | ✗ | ✗ | ✗ |
| KD5 | ✓ | ✗ | ✓ | ✗ |
| K45 | ✓ | ✗ | ✓ | ✗ |
| GL | ✗ | ✗ | ✗ | ✗ |

关键读法：

1. **S4.2/S4.3 不是 S5 的替代品。** 它们的收敛/线性没有补上“回边”；`F_rt`（0 看到 0 和 1，1 只看到自己，`G` 只在 1 真）同时是 S4.2 和 S4.3 帧，却否定全部四列。尤其 `◇□G → G` 需要对称性/欧几里得性，而不是有向性或线性。
2. **K45/KD5 只得到必然性。** 欧几里得性验证 `◇□G → □G`，从而验证 `MOABox`；但缺少自反性时 `□G → G` 失败，`MOA` 不成立。这与原有的 K5/KD45 属于同一族。
3. **K4/K4.2/K4.3/KD/KD4 全部失败。** 三世界帧 `F_dir`（0→1、0→2、1→1、2→1，`G` 只在 1 真）同时是这些系统的帧，并否定 `MOA`、`MOABox` 及两个 collapse 公式。
4. **GL 两个结论都失败。** 在 `F_gl`（0→1、0→2，`G` 只在 1 真）中，`G` 假而 `◇G`、`□(G → □G)` 真；`□G` 也因 `¬G` 后继 2 而假。GL 的 Löb 公理方向与论证所需的自反性相反；Löb 在 `GLFrame` 上的可靠性在 §10.4 中给出。

对应的主要 Lean 定理：

```lean
-- 只有 K45/KD5 的正结果
valid_K45_MOABox, valid_KD5_MOABox
valid_K45_diaBoxImpBox, valid_KD5_diaBoxImpBox

-- 代表性反结果
not_valid_S42_MOA, not_valid_S42_MOABox
not_valid_S42_DiaBoxImpBox, not_valid_S42_DiaBoxImpG
not_valid_K4_MOA, not_valid_K4_MOABox
not_valid_K42_MOA, not_valid_K43_MOA
not_valid_KD_MOA, not_valid_KD4_MOA
not_valid_K45_MOA, not_valid_KD5_MOA
not_valid_GL_MOA, not_valid_GL_MOABox
```

### 10.3 逆论证与 S5 的特殊性

新系统继续显示“对称性”是 S5 的核心，而“收敛/线性”不是：

- **S4.2/S4.3 与 S4 一样不对称**：`RMOA`（到实际不存在）有效，`RMOABox`（到必然不存在）无效，正论证 `MOA` 无效（`S42_asymmetry`、`S43_asymmetry`、`not_valid_S42_RMOABox`、`not_valid_S43_RMOABox`）。
- **K45/KD5 对必然结论正反都有效**：正 `MOABox` 与逆 `RMOABox` 都有效；但正 `MOA` 与逆 `RMOA` 都失败（`valid_K45_RMOABox`、`valid_KD5_RMOABox`、`not_valid_K45_RMOA`、`not_valid_KD5_RMOA`）。
- **S5 的归约位置**：

  ```lean
  s42_symmetric_is_s5 : ExtFrameClass .S42 F → Symmetric F → FrameClass .S5 F
  s43_symmetric_is_s5 : ExtFrameClass .S43 F → Symmetric F → FrameClass .S5 F
  k45_reflexive_is_s5 : ExtFrameClass .K45 F → Reflexive F → FrameClass .S5 F
  kd5_reflexive_is_s5 : ExtFrameClass .KD5 F → Reflexive F → FrameClass .S5 F
  ```

  即 S4.2/S4.3 加对称性回到 S5，K45/KD5 加自反性回到 S5。十个新系统中没有一个验证 `MOA`；这进一步支持“S5 是足够且自然的系统，但真正做工作的是对称/自反层，而不是收敛或线性”。

### 10.4 补完：Hilbert 系统与完全性

这一轮把语义地形图接上了证明论。`ExtHilbert.lean` 为十个扩展系统给出统一的 Hilbert 演算；`ExtCanonical.lean` 与 `ExtCompleteness.lean` 为其中九个 canonical 系统证明完全性。

**公理与帧条件**

| 公理 | 公式 | 对应帧条件 |
|---|---|---|
| `T` | `□φ → φ` | 自反 |
| `4` | `□φ → □□φ` | 传递 |
| `5′` | `◇□φ → □φ` | 欧几里得 |
| `D` | `□φ → ◇φ` | 序列 |
| `.2` | `◇□φ → □◇φ` | 有向（收敛） |
| `.3w` | `◇φ ∧ ◇ψ → ◇(φ ∧ ◇ψ) ∨ ◇(φ ∧ ψ) ∨ ◇(ψ ∧ ◇φ)` | 弱连通（宽度 1） |
| `L` | `□(□φ → φ) → □φ` | 传递 + 反自反 + 有秩（GL） |

这里需要一个技术说明：**K4.3 不能直接用熟悉的 `.3` 形式**（`□(□φ→ψ) ∨ □(□ψ→φ)`）去配宽度 1 帧：在非自反帧上，这个形式会把“每个后继都自反”（强连通）也编码进去，而 `F_dir` 并不是它的帧。工程里 `K4.3` 用的是不预设自反性的 `.3w` 析取形式（与标准的 boxdot 形式 `□(φ∧□φ→ψ) ∨ □(ψ∧□ψ→φ)` 等价）；它对应的正是 `Extensions.lean` 中的 `WeaklyConnected`（宽度 1）。在 S4.3 中，`T` 使 `.3w` 与通常的 `.3` 等价，因此 S4.3 的帧类不变。

**完全性结果**

```lean
complete_ext_of_valid  : ExtValid S φ → ExtDerivable S [] φ    -- S ≠ GL，[Enumerable Atom]
extValid_iff_derivable : ExtValid S φ ↔ ExtDerivable S [] φ    -- 同上
```

证明路线与 §9.1 相同：`¬φ` 的单元集一致，扩张成极大一致集；真值引理在 canonical model 中反驳 `φ`；canonical frame 的帧条件分别来自 `T`（自反）、`4`（传递）、`5`（欧几里得）、`D`（序列）、`.2`（有向）、`.3w`（弱连通）。逐系统推论为 `complete_S42`、`complete_S43`、`complete_K4`、`complete_K42`、`complete_K43`、`complete_KD`、`complete_KD4`、`complete_KD5`、`complete_K45`。

**GL：一个必须明说的例外**

十个系统都有**可靠性**（`ExtDerivable.sound`），并且 `valid_lob` 证明了 Löb 公理在 `GLFrame`（传递 + 反自反 + 有秩）上有效。但 **GL 的完全性没有在本工程内证明**：GL 是标准的非 canonical 逻辑；文献中已知其 canonical frame 不属于逆良基帧类（这条元定理本工程没有形式化），因此“canonical frame 属于帧类”这一步过不去。标准 GL 本身有有限模型性质与完全性；本工程没有走有限模型/标准模型路线。我们仍能给出：

- `GL_MOA_not_derivable`：由 `not_valid_GL_MOA` + 可靠性得到 MOA 在 GL 中不可证；
- 有限反模型 `F_gl`；
- 但没有 `complete_GL`，也没有证明 GL 的有限模型性质。

这是本部分唯一的证明论缺口；其余九个系统已经完全性闭合。若以后要做，需要为 GL 走有限模型性质（或 Boolos/标准模型）路线，而不能直接复用 canonical model。

**句法侧的几个推论**

- `K45_MOABox_derivable`、`KD5_MOABox_derivable`：正论证到必然存在在 K45/KD5 中可证；
- `not_derivable_of_not_valid`：任何不有效的公式都不可证（也适用于 GL）；
- `S42_MOA_not_derivable`、`S43_MOA_not_derivable`、`K43_MOA_not_derivable`、`GL_MOA_not_derivable` 等：MOA 在这些系统中不可证。

验证状态：当前完整构建为 **82 jobs**（含 `DivinePower.lean`、`DisjunctiveDuty.lean`、`DutyClosure.lean`、`TextualGreatness.lean`）；`.\verify.cmd` 通过；无 `sorry`/`admit`；审计只出现 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。

### 10.5 边界

- 九个 canonical 扩展系统（S4.2、S4.3、K4、K4.2、K4.3、KD、KD4、KD5、K45）已证明完全性；**GL 只证了可靠性与反模型，未在本工程内证完全性**（原因见 §10.4；标准 GL 有有限模型性质与完全性）。
- GL 使用秩化子类，足以反驳但不等于完整 GL 帧类；已证明 Löb 在 `GLFrame` 上可靠，但未证明 GL 与标准逆良基帧类的关系。
- 没有把一阶层逐一重跑（一阶 S5/S4 见 §9）。
- 反模型是有限的具体模型；没有给出“S4.2 加什么条件恰好恢复论证”的充要条件。
- 论证前提 `◇G` 是否为真、S5 是否适合作为形而上学模态逻辑，不在本工程的形式化结论内。

详细说明、反模型描述与定理清单见 [PART3.md](PART3.md)。

---

## 附录 A：K5/KD45 家族与读法敏感性（非主线）

> **地位说明。** 本附录不是主线“S5 + 严肃现实论”结果的一部分。K5/KD45 家族的第一阶对照已从 §4.4 主线表移除：其常域正结果被证明依赖可及世界读法，而 `ActualInclusive` 只是一个局部诊断，不是统一的“所有世界”语义，不能称为“已解决”。这里的模型、定理与限制保留给后续研究查用。K5/KD45 的**命题层**结果（§3）不受影响，仍留在主线。

### A.1 K5/KD45 的两个第一阶模型

主读法（可及世界读法）下，K5/KD45 家族的第一阶对照如下；这两行不再进入 §4.4 的主线表：

| 语义 | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | 依据 |
|---|---|---|---|
| K5/KD45（常域 + 严肃现实论；可及世界读法） | ✓ | ✗ | `K5_PossibleGreat_imp_GreatExists`；`QF_k5` 缺自反性 |
| K5/KD45（变域 + 严肃现实论） | ✗ | ✗ | `QF_varyK5`：可能世界的见证者不在现实域 |

- `QF_k5`：两世界 K5/KD45 常域模型，`0→1, 1→1`，极大卓越只在 `1`；`PossibleGreat(0)` 和 `GreatExists(0)` 真，但 `ActualExcellent(0)` 假。`□GreatExists(0)` 也真。它说明“必然存在”与“实际存在”的区别。
- `QF_varyK5`：两世界变域 K5/KD45 模型，`0→1, 1→1`；世界 `1` 有对象、世界 `0` 没有；极大卓越只在 `1`。严肃现实论成立，但 `PossibleGreat(0)` 真而 `GreatExists(0)` 假。它说明变域语义下 S5 之外的系统确实会失效；S5 的主定理不是“随便一个系统都能用”。
- `QF_k5` 的底层帧同时也是 `K45` 和 `KD5` 帧（`QF_k5_underlying_K45`、`QF_k5_underlying_KD5`）；本工程没有为 `K45`/`KD5` 单独建立一阶层模块，但若建立，同样的常域反例在 actual-inclusive 读法下适用。

### A.2 actual-inclusive 局部变体

主定义 `MaxGreat M w x := ∀ v, w R v → MaxExc v x` 只量化从评价世界 `w` 可及的世界；在非 T 系统中，`w` 不一定可及自身。因此“所有可能世界”的另一种直觉读法——**把实际世界也算进去**——并不自动等于主定义。为检验这一点，`Plantinga/Modal/ActualInclusive.lean` 定义一个局部变体：

```lean
def MaxGreatIncl M w x : Prop := M.MaxExc w x ∧ MaxGreat M w x
def GreatExistsIncl M w : Prop := ∃ x, M.Exists w x ∧ MaxGreatIncl M w x
def PossibleGreatIncl M w : Prop := ◇ GreatExistsIncl
```

这里只强化了 `MaxGreat`；`□`、`◇`、必要性前提和 `ActualExcellent` 都保持原义。因此它是一个**局部**的 actual-inclusive 变体，不是把所有模态词都改为“包含实际世界”的统一语义；若要统一，需要另定义 `□⁺φ := φ ∧ □φ`、`◇⁺φ := φ ∨ ◇φ` 并整体重算。

**自反帧（T、B、S4、S5）逐点等价；KB4 在可能性前提下等价。**

```lean
maxGreatIncl_iff_maxGreat_of_refl
greatExistsIncl_iff_greatExists_of_refl
possibleGreatIncl_iff_possibleGreat_of_accessible_refl
```

在自反帧中评价世界已经在可及世界里，所以三个定义逐点等价。因此 S5 主定理在变体下仍成立：

```lean
S5_PossibleGreatIncl_imp_GreatExistsIncl
S5_PossibleGreatIncl_imp_ActualExcellent
```

在 `KB4` 中，`◇G` 给出的 `w₀ R v` 经对称 + 传递推出 `w₀ R w₀`（`KB4_possible_world_refl`），所以局部自反性的分析同样适用；`KB4_PossibleGreatIncl_iff_PossibleGreat`、`KB4_PossibleGreatIncl_imp_GreatExistsIncl` 与 `KB4_PossibleGreatIncl_imp_ActualExcellent` 成立。这里需要精确：`KB4` 并非每个世界都自反（无后继的世界可以不自反）；只是在 `◇G` 成立时，评价世界才由前提推出局部自反。`ActualExcellent` 在 `KB`/`KB4` 的 actual-inclusive 条件下只靠对称性（`KB_PossibleGreatIncl_imp_ActualExcellent`）。

**K5/KD45 的常域正结果依赖读法。** 取 `QF_k5`（两世界，`0 → 1`、`1 → 1`，常域，`MaxExc` 只在 `1` 为真）：

| 在 `0` 处 | 主读法 | actual-inclusive 读法 |
|---|---|---|
| `PossibleGreat` | ✓ | ✓ |
| `GreatExists` | ✓ | **✗** |
| `ActualExcellent` | ✗ | ✗ |
| `□GreatExists` | ✓ | ✓ |

主读法下 `GreatExists(0)` 为真，是因为 `0` 的世界内量词只需覆盖可及世界 `1`；加入实际世界要求后，`MaxExc(0, x)` 不成立，因此 `GreatExistsIncl(0)` 为假。`□GreatExists(0)` 与 `□GreatExistsIncl(0)` 分别由 `QF_k5_BoxGreatExists` 与 `QF_k5_actualInclusive_boxGreatExists` 验证。相应的不可证性定理是：

```lean
K5_actualInclusive_greatExists_invalid
KD45_actualInclusive_greatExists_invalid
K5_actualInclusive_actualExcellent_invalid
KD45_actualInclusive_actualExcellent_invalid
```

在这个模型中 `□GreatExistsIncl(0)` 仍为真（`QF_k5_actualInclusive_boxGreatExists`），所以“必然存在但没有实际存在”的区分并未整体消失；改变的是 `GreatExists` 这一正结论。

### A.3 局部变体只修了一半：`◇` 仍只看可及世界

这里必须明确：上面的变体只加强了 `MaxGreat`，**没有**改变 `◇`。因此它不保证非自反帧中的“实际存在 ⇒ 可能”；它不能被当作“所有世界”读法的完成版。

`ActualInclusive.lean` 给出具体反例 `QF_dead`：单世界、无后继、常域、`MaxExc` 与 `Exists` 处处为真，且满足严肃现实论（`QF_dead_constantDomain`、`QF_dead_seriousActualism`）。它是一个 K5 帧（欧几里得条件空真，`QF_dead_K5`），但不是自反帧（`QF_dead_not_reflexive`），也不是 KD45 帧（不 serial）。在唯一世界中：

- `GreatExistsIncl ()` 真（`QF_dead_GreatExistsIncl`）：`MaxGreat` 对空可及集空真；
- `PossibleGreatIncl ()` 假（`QF_dead_not_PossibleGreatIncl`）：`◇` 找不到可及世界。

因此：

```lean
greatExistsIncl_not_imp_possibleGreatIncl :
    ¬ (∀ (M : QFrame Unit) (w : M.World),
        GreatExistsIncl M w → PossibleGreatIncl M w)
```

这一失败并非局部变体独有：同一 `QF_dead` 在主读法下也满足 `GreatExists` 而不满足 `PossibleGreat`（`QF_dead_GreatExists`、`QF_dead_not_PossibleGreat`）。原因都是 `◇` 只依可及关系定义。但这正说明只强化 `MaxGreat` 不能作为完整的“所有世界”语义；若要统一，需要 `□⁺/◇⁺` 或全局模态并重算全部结果。本工程没有做这一步。

**附录结论。** K5/KD45（以及同帧的 K45/KD5）常域下的 `PossibleGreat → GreatExists` 是读法依赖的；actual-inclusive 变体只是局部诊断，且不保证“实际存在 ⇒ 可能”。因此 K5/KD45 家族的第一阶对照不进入主线表；主线仍按可及世界读法，S5 主定理与 B/S4 的相关对照不受影响，全局/统一读法仍未形式化。

---

## 11. 参考文献

1. Alvin Plantinga, *The Nature of Necessity*, Oxford University Press, 1974（属性与极大伟大的讨论见 pp. 214–215）。
2. Alvin Plantinga, *God, Freedom, and Evil*, Harper & Row, 1974；Eerdmans 1977 重印（模态论证的 (27)–(31) 见 pp. 108–112）。
3. Graham Oppy, “Ontological Arguments,” *The Stanford Encyclopedia of Philosophy*, §8 (Modal), <https://plato.stanford.edu/entries/ontological-arguments/>. 本文的模态骨架采用该标准重构，而非 Plantinga 原文的全部形而上学装置。
4. Kurt Gödel, “Die Vollständigkeit der Axiome des logischen Funktionenkalküls,” *Monatshefte für Mathematik und Physik* 37 (1930), 349–360; 亦见其 1929 年博士论文。本文所说“一阶逻辑完备性”指这一标准结果。
5. Saul A. Kripke, “Semantical Analysis of Modal Logic I: Normal Modal Propositional Calculi,” *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 9 (1963), 67–96.
6. G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996.
7. Melvin Fitting and Richard L. Mendelsohn, *First-Order Modal Logic*, Kluwer, 1998.
8. Patrick Blackburn, Maarten de Rijke, and Yde Venema, *Modal Logic*, Cambridge University Press, 2001.
9. George Boolos, *The Logic of Provability*, Cambridge University Press, 1993.
10. Christoph Benzmüller and Bruno Woltzenlogel Paleo, “Gödel's God in Isabelle/HOL,” *Archive of Formal Proofs*, 2013, <https://www.isa-afp.org/entries/GoedelGod.shtml>. 这是 Gödel/Scott 路线的机器形式化，不是 Plantinga 的 S5 论证。
11. Christoph Benzmüller, Leon Weber, and Bruno Woltzenlogel Paleo, “Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy,” *Logica Universalis* 11 (2017), 139–151, <https://doi.org/10.1007/s11787-017-0160-9>.
12. John Rushby, “Mechanized Analysis of Anselm's Modal Ontological Argument,” *International Journal for Philosophy of Religion* 89 (2021), 135–152, <https://doi.org/10.1007/s11153-020-09768-6>.
13. jamesj64, `lean-modal-logic`: Lean 4 formalizations of K and S5 soundness/completeness, <https://github.com/jamesj64/lean-modal-logic>.
14. Bulhwi Cha, `lean-notes`: formalization of St. Anselm's ontological argument, <https://git.sr.ht/~chabulhwi/lean-notes>.
15. Peter Fritz, Tien-Chun Lo, and Joseph C. Schmid, “Symmetry lost: A modal ontological argument for atheism?,” *Noûs* 60(2) (2026), 313–327, <https://doi.org/10.1111/nous.70009>. 讨论更弱模态系统中的正/逆论证；本工程不综述其哲学论证。
16. Kenneth L. Pearce and Ted Poston, “Metaphysical symmetry and the modal ontological argument,” *Religious Studies* (2026), 1–13, <https://doi.org/10.1017/S0034412526101905>. 同上，仅列为相关逻辑讨论。
17. Peter van Inwagen, “Some Remarks on the Modal Ontological Argument,” *Philo* 12(2) (2009), 217–227, <https://doi.org/10.5840/philo200912215>. 讨论对称性与传递性在模态论证中的作用；仅列为相关逻辑讨论。
18. Lean 4 documentation and theorem prover, <https://lean-lang.org/>.
19. Alvin Plantinga, “Reply to the Basingers on Divine Omnipotence,” *Process Studies* 11(1) (1981), 25–29，尤其 p. 25。明确拒绝 I-omnipotence（能单方面实现任何广义逻辑可能事态），并讨论自由受造者的自由选择不在上帝单方面控制之内；同时承认存在自由而总是做对的可能世界。
20. Alvin Plantinga, “Divine Knowledge,” in C. S. Evans and M. Westphal (eds.), *Christian Perspectives on Religious Knowledge*, Eerdmans, 1993, pp. 40–65，尤其 p. 40：“God knows every true proposition and believes no false propositions.” 本工程的 `Omniscient` 采用“认知关系包含实际世界 + 知道所有真命题”（由此得到事实性知识）的版本；没有单独的 `Believes` 算子。
21. Alvin Plantinga and Patrick Grim, “Truth, Omniscience, and Cantorian Arguments: An Exchange,” *Philosophical Studies* 71 (1993), 267–306. 全知表述 “for every proposition p, God knows p if and only if p is true” 见该交换；Grim 的 Cantor 式论证与本工程的全命题模型限制相关。
22. Edward R. Wierenga, *The Nature of God: An Inquiry into Divine Attributes*, Cornell University Press, 1989（`(O*)` 见 p. 25；历史/初始片段与反驳见 pp. 18–29）. 全知、全能、道德完美的属性分析；强/弱现实化与“最大力量”的讨论可参见该书及 SEP。
23. Edward R. Wierenga, “Omniscience,” *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/omniscience/>; Joshua Hoffman and Gary S. Rosenkrantz, “Omnipotence,” *The Stanford Encyclopedia of Philosophy* (Summer 2026 Edition), <https://plato.stanford.edu/archives/sum2026/entries/omnipotence/>; Mark C. Murphy, “Perfect Goodness,” *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/perfect-goodness/>. 作为属性分析与边界的背景。

---

*报告中的“✓/✗”均对应 Lean 中的定理或反模型；若发现表格与代码不一致，以代码和 `lake build` 为准。*
