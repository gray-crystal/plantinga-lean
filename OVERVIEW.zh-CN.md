# 普兰丁格的模态本体论论证：Lean 4 形式化

**一次形式翻译：范围、翻译选择、结果与边界**

> **English version:** [OVERVIEW.md](OVERVIEW.md)

> **声明：** 本工程仅为尝试，可能会有不完备的地方，请各位读者批评指正。

《必然性的本性》第十章简化版（43）把不可超越的伟大等同于处处极大卓越，（44）从卓越单向推出三属性；本工程主定义与迁移定理对应（42）–（45）的组合：极大伟大按（43）展开，属性蕴含取（44）的单向。较早的（34）只要求伟大蕴含处处卓越。`TextualGreatness.lean` 处理《上帝、自由与恶》的弱读法（原始伟大谓词）：证明同一见证处处存在且卓越，并用反例说明原始伟大谓词仍可随世界变化；`necessary_attributes_of_box_entailment` 对应（31）。一般 S5 里的“处处”限于评价世界的可及分量。

`DivinePower.lean` 在同一组世界上解释全知、道德完美和全能，证明了联合 S5 定理。四世界例子用可操作的两个控制输入计算两位主体的不同能力。道义层使用封闭的布尔行动公式，覆盖析取义务、合取禁止以及指定给主体的命题义务；求援反例见 `DisjunctiveDuty.lean`，合取禁止反例见 `DutyClosure.lean`。详见 [全能与自由选择](OMNIPOTENCE.md#5-反事实回应与同一主体的三属性)。

## 1. 范围与目的

本工程把 Alvin Plantinga 的 S5 模态本体论论证翻译成 Lean 4，并在一族正规模态系统中检查其形式有效性。首要目标是**忠实的形式翻译**：把论证中的自然语言概念、量词、模态词和未明说的假设显式化，并逐步检验由此得到的推理。

本工程不是对论证哲学优劣的裁决。形式有效性是条件性的：Lean 定理陈述的是，在哪些框架条件和语义假设下，哪些结论成立。可能性前提是否为真、形而上学模态应取哪种逻辑、形式词汇的进一步解释，都不在本工程的数学结论之内。因此说明文档以逻辑、定义、证明、反模型和翻译 adequacy 为主。

文本依据是 Plantinga 在 *The Nature of Necessity*（1974）和 *God, Freedom, and Evil*（Harper & Row, 1974；Eerdmans 1977 重印）中的表述；形式骨架采用 *Stanford Encyclopedia of Philosophy*（“Ontological Arguments” §8）的标准重构。下面明确说明这一重构保留了什么、抽象掉了什么。

## 2. 翻译了什么

### 2.1 翻译对照表

| 自然语言 | Lean 表示 | 翻译说明 |
|---|---|---|
| 极大卓越 | `MaxExc : World → Being → Prop` | 主开发中的自由一元谓词；其内部结构不属于核心翻译。Plantinga 的明确前提是它蕴含全知/全能/道德完美；双条件读法是更强的可选重构。 |
| 极大伟大 | `MaxGreat M w x := ∀ v, M.rel w v → MaxExc v x` | “在所有可能世界中极大卓越”译为 `□MaxExc`；不是三属性本身，而是极大卓越加跨世界的必然结构；量词范围为从 `w` 可及的世界。 |
| 上帝存在 / 一个极大伟大者存在 | `GreatExists M w := ∃ x, M.Exists w x ∧ MaxGreat M w x` | 见证 `x` 在 `w` 中存在；不编码专名、唯一性、位格或限定摹状词。 |
| 可能存在一个极大伟大者 | `PossibleGreat M w := ◇ (GreatExists M) w` | 命题骨架中对应原子 `G` 的 `◇`。 |
| 实际存在一个极大卓越者 | `ActualExcellent M w := ∃ x, M.Exists w x ∧ MaxExc M w x` | 较弱的实际存在结论。 |
| 必然…… | `□` | 主读法为 S5；其他系统另行比较。 |
| 必要性前提 | `□(G → □G)` | 原子/命题读法中为显式前提；一阶定义论读法中，在 S5/S4 + 严肃现实论下可证。 |
| 严肃现实论 | `SeriousActualism M := ∀ w x, MaxExc w x → M.Exists w x` | 对象只在存在的世界中具有属性；三属性版本逐属性施加。 |
| 可能世界 | `M.World` 与可及关系 `M.rel` | Kripke 世界。Plantinga 的可能世界是最大可能事态；Kripke 帧是论证模态结构所用的标准抽象。 |
| 所有可能世界 | 从评价世界可及的世界 | 在单簇全通 S5 帧中等于所有世界；在一般 S5 帧中是 `w` 的等价类；在不要求自反性的系统中不等于所有世界。见 §2.2。 |
| 实际世界 | 评价世界 `w` | 语言中没有单独的 actuality 算子或指定实际世界的常元。 |
| 全知、全能、道德完美 | 简单层：原始谓词 `Omniscient`、`Omnipotent`、`MorallyPerfect`；`RichAttributes`：全知、道德完美有内部语义，`Omnipotent` 仍为参数；`Omnipotence`：选定的核心 / 自由选择模型 | 文本近读法只假设 `MaxExc → O ∧ P ∧ M`；双条件读法取 `MaxExc := O ∧ P ∧ M`。`RichAttributes.lean` 另行给出“认知关系包含实际世界 + 知道所有真命题”（由此得到事实性知识）与封闭布尔行动公式加指派命题义务的道德语义；`Omnipotence` 区分 `Omnipotent` 与 `CanGuarantee`，见 [OMNIPOTENCE.md](OMNIPOTENCE.md)。 |

### 2.2 翻译选择与抽象

以下决定是 load-bearing 的，因此明确列出。

1. **可能世界的 Kripke 语义。** 本工程用 Kripke 帧，而不是 Plantinga 的“最大一致可能事态”。可及关系保留为参数，不同模态系统由框架条件区分。这是对论证模态结构的标准翻译，而非声称可能世界字面上就是 Kripke 世界。
2. **可及世界 vs. 所有世界。** `MaxGreat` 与 `□` 量化的是从评价世界可及的世界。在 S5 中，自反、对称、传递使可及关系成为等价关系，但一般 S5 帧可以有多个等价类。如果把“所有可能世界”读作单个全通簇的所有世界，那是一个特例。`Modal/ActualInclusive.lean` 研究了一个*局部*诊断：极大伟大还要求在评价世界本身极大卓越（`MaxGreatIncl`），而 `□`、`◇` 保持原义。它在自反系统与 `KB4` 的相关结论上保持等价，但**不是**完整的“所有世界”语义：`◇` 未变，故非自反且无后继的世界可满足 `GreatExistsIncl` 却不满足 `PossibleGreatIncl`（`QF_dead`）。它只用于显示 K5/KD45 常域正结果的读法依赖；这些第一阶对照已移入 [REPORT.md](REPORT.md) 附录 A。全局全称模态语义未形式化，需要另行构造。
3. **实际存在与 actualist 量化。** 量词作用于评价世界中存在的对象：`GreatExists` 和 `ActualExcellent` 中的 `∃ x` 是 actualist 读法。一阶 Hilbert 系统采用 possibilist 量词加存在谓词 `E!`，实际主义量词通过 `relativize` 翻译接入。
4. **严肃现实论。** 模式 `MaxExc(w,x) → Exists(w,x)` 是显式假设，不是定义推论。没有它，即使 S5 在变域语义中也会失败（`QF_varyS5`）。简单三属性版本对三个谓词分别施加严肃现实论。
5. **原子 `G` vs. 定义论读法。** 命题论证把 `G` 当作原子，所以 `P2 := □(G → □G)` 是额外前提。一阶定义论读法中 `G` 是 `GreatExists = ∃x(Exists(x) ∧ □MaxExc(x))`；在严肃现实论下，`GreatExists → □GreatExists` 已经是 S5 和 S4 的定理。两种读法分别形式化，不相互混同。
6. **属性内容与三属性的两种读法。** 主结果对 `MaxExc` 参数化：换成一元谓词 F，逻辑模式不变。Plantinga 的明确前提是单向的 `MaxExc → O ∧ P ∧ M`（*The Nature of Necessity*（44）），但同一段也允许把相关条件看作定义的后果。`AttributeEntailment.lean` 形式化文本近的单向读法；`Perfections.lean` 形式化更强的定义/双条件读法 `MaxExc := O ∧ P ∧ M`。这两种简单层都不分析属性内部语义；`RichAttributes.lean` 在单独一层中给出全知（事实性知识、所有真命题；伴随认知坍缩）与道德完美（封闭布尔行动公式 + 指派命题义务）的最小分析；全能选定核心 / 自由选择模型在 `Omnipotence.lean` 中实现，见 §4.9，但主线仍把 `Omnipotent` 当作参数。这些层都不在对象语言中引入三个谓词。**极大伟大不是三属性本身**：`MaxGreat = □MaxExc`；单向读法下三属性成立不保证极大卓越（`QF_attrs`），即使取双条件，三属性实际成立也不足以推出 `◇G`（`QF_iffAttrs`）；`◇G` 仍是独立的模态前提。
7. **“上帝”没有被编码成什么。** 形式化只量化满足某谓词的对象；它不编码专名、必然唯一性、位格、行动者或限定摹状词。结论应在这一抽象层次上阅读。

### 2.3 Adequacy 标准与非空洞性检查

在本工程中，一个阶段上的翻译是 adequate 的，如果：

- 目标论证的每个前提和结论都有显式公式表示；
- 每条定理所需的语义假设（框架条件、域行为、严肃现实论、存在谓词）都作为显式 Lean 假设出现，而不是隐藏在记号中；
- 正结果有证明，负结果有证明或有限反模型；
- 没有被表示的自然语言内容被列出（见 §2.2 与 §6）。

这是关于规格忠实性的说明，不是 Lean 能自动检查的结论。此外，`Nonvacuity.lean` 提供**非空洞性检查**：两世界全通帧满足除 GL 外的所有系统；两世界有秩帧满足 GL；带非空域的两世界一阶模型满足 S5、严肃现实论、可能极大伟大、极大伟大存在和实际卓越。这些检查说明假设相容、框架类非空；它们本身不证明谓词表达了自然语言中 intended 的概念，后者仍由翻译规格说明负责。

## 3. 形式架构

### 3.1 命题层

公式是包含原子、假、蕴涵和 `□` 的深嵌入；`◇`、合取、析取、双条件由定义给出。帧是世界类型及可及关系；模型给原子赋值。满足关系是标准 Kripke 语义：

```lean
def Sat (M : Model F Atom) (w : F.World) : Formula Atom → Prop
  | .atom a => M.val a w
  | .falsum => False
  | .imp φ ψ => Sat M w φ → Sat M w ψ
  | .box φ => ∀ v, F.rel w v → Sat M v φ
```

核心系统为 K、T、B、KB、S4、K5、KD45、S5、KB4，框架条件见 §4。注意本工程的 `B` 指**自反 + 对称**帧；`KB` 指仅对称、无自反的帧。

### 3.2 一阶层：两条互补路线

**语义嵌入（`Modal/Quantified.lean`）。** `QFrame` 含世界、可及关系、存在者类型、`Exists : World → Being → Prop` 和 `MaxExc : World → Being → Prop`。`MaxGreat`、`GreatExists`、`PossibleGreat`、`ActualExcellent` 都是普通 Lean 定义。这把常域/变域语义、存在谓词和严肃现实论暴露为显式假设。`DeepQuantified.lean` 为一个小的一阶模态语言提供公式级版本。

**对象语言证明论（`FirstOrder/`）。** 定义了带一元谓词、存在谓词 `E!`、变量、`∀`、`∃`、`□` 的一阶模态语言。开发包括：

- 避免捕获的替换与自由变量条件（`Substitution.lean`）；
- 语义替换引理 `Sat_subst`；
- Hilbert 系统 `QDerivable`：命题、模态、量词、Barcan/逆 Barcan、严肃现实论公理；肯定前件、必然化、带通常侧条件的概括规则、定理导入；
- 相对 possibilist 语义 + 严肃现实论的可靠性（`QAxiom.sound`、`QDerivable.sound`）；
- 用 `E!` 守护量词的翻译 `relativize`，以及
  `ASat F M w σ φ ↔ PSat F M w σ (relativize φ)`；
- 守卫论证的 S5 句法推导（`S5_moaGuarded_derivable`）及其 actualist 翻译（`S5_actualist_argument_translation_derivable`），以及相应的卓越推论；
- Barcan 对应：Barcan ↔ 域收缩、逆 Barcan ↔ 域扩张、二者同时 ↔ 常域；
- S4 一阶反模型及相应的不可证性结果。

没有独立原生的 actualist Hilbert 系统；actualist 量词通过翻译处理。对象语言没有函数符号、常元、等号或多元谓词。

### 3.3 Hilbert 系统、完全性与 GL 例外

原有九个命题系统的 Hilbert 系统对其框架类可靠且完全（可数原子）。完全性证明沿公式枚举扩张极大一致集，构造 canonical model，证明真值引理，并逐系统验证框架条件；不使用 Mathlib、Zorn 引理或自定义公理。

十个扩展系统中的九个（`S4.2`、`S4.3`、`K4`、`K4.2`、`K4.3`、`KD`、`KD4`、`KD5`、`K45`）用同样的 canonical 方法证明完全性；相应 Hilbert 系统使用 `.2`、`.3w` 和 Löb 公理。

**GL 有意不纳入 canonical 论证。** GL 非 canonical：其 canonical frame 不是逆良基的。本工程使用有秩子类 `GLFrame`（传递、反自反、带沿可及关系严格下降的秩函数），证明可靠性、Löb 在该类上的有效性，以及论证结果的有限反模型；但没有证明 GL 的完全性或标准有限模型定理。有秩类是标准逆良基类的一个更窄子类，其关系未在本工程中形式化。这是形式化的范围边界，不是对 GL 数学地位的陈述。

**一阶完全性没有形式化。** 可靠性、S5 句法推导、S4 反模型和 Barcan 对应都已机器检查；一阶逻辑以及带 Barcan/逆 Barcan 的常域量化模态逻辑的完全性是标准结果（Gödel 1930；Kripke 1963；Hughes & Cresswell 1996；Fitting & Mendelsohn 1998），本工程只引用、不声称在 Lean 中证明；没有把它写成公理，也没有使用 `sorry`。

## 4. 结果

下表中每个 ✓ 对应 Lean 定理，每个 ✗ 对应有限反模型。

### 4.1 命题有效性

记 `P1 = ◇G`，`P2 = □(G → □G)`，以及

```text
MOA    := (◇G ∧ □(G → □G)) → G
MOABox := (◇G ∧ □(G → □G)) → □G
```

| 系统 | 框架条件 | `◇□G→□G` | `◇□G→G` | `P1,P2→□G` | `P1,P2→G` |
|---|---|---|---|---|---|
| K | 无 | ✗ | ✗ | ✗ | ✗ |
| T | 自反 | ✗ | ✗ | ✗ | ✗ |
| KB | 对称 | ✗ | ✓ | ✗ | ✓ |
| B | 自反 + 对称 | ✗ | ✓ | ✓ | ✓ |
| S4 | 自反 + 传递 | ✗ | ✗ | ✗ | ✗ |
| K5 | 欧几里得 | ✓ | ✗ | ✓ | ✗ |
| KD45 | 序列 + 传递 + 欧几里得 | ✓ | ✗ | ✓ | ✗ |
| S5 | 等价关系 | ✓ | ✓ | ✓ | ✓ |
| KB4 | 对称 + 传递 | ✓ | ✓ | ✓ | ✓ |

S5 推导的常见形状是：

```text
P1: ◇G
P2: □(G → □G)
----------------
    ◇□G   -- 由 P1、P2 与 ◇ 单调性
    □G    -- 由 ◇□G 与 5′ / 欧几里得性
    G     -- 由 □G 与 T / 自反性
```

比较把这些步骤分开：`◇□G → G` 用对称性，`◇□G → □G` 用欧几里得性，`□G → G` 用自反性。S4 的有限帧 `F_rt`（世界 `0,1`；`0` 可及 `0` 和 `1`，`1` 只可及自身；`G` 只在 `1` 为真）是自反、传递的，在 `0` 使 `◇G` 和 `□(G → □G)` 为真，使 `G` 为假；同一框架反驳 `◇□G → □G`、`◇□G → G`、`MOA`、`MOABox`。失败发生在可能到实际的步骤，而不是必要性前提。

### 4.2 必要性前提诱导的等价

在 `P2` 下证明如下等价：

```lean
valid_S5_P2_equivalences : ValidIn .S5 (□(G → □G) → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_B_P2_equivalences  : ValidIn .B  (□(G → □G) → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_S4_P2_g_iff_box    : ValidIn .S4 (□(G → □G) → (G ↔ □G))
valid_T_P2_g_iff_box     : ValidIn .T  (□(G → □G) → (G ↔ □G))
```

因此，在假设 `P2` 时：

- **S5 与 B** 中，`◇G`、`G`、`□G` 三者等价；
- **T 与 S4** 中只有 `G ↔ □G`，`◇G ↔ G` 不成立（`not_valid_T_MOA`、`not_valid_S4_MOA`）。

这并不取消 `P2` 的必要性；它定位了论证的负担：一旦接受 `P2`，命题层的可能性前提和结论等价。

### 4.3 一阶结果

在 S5 + 严肃现实论下：

```lean
S5_PossibleGreat_imp_GreatExists :
    PossibleGreat M w₀ → GreatExists M w₀
S5_PossibleGreat_imp_ActualExcellent :
    PossibleGreat M w₀ → ActualExcellent M w₀
```

证明全程使用可能世界中的见证。若 `w₀ R v` 且 `x` 在 `v` 极大伟大，则对称性给出 `v R w₀`；`v` 处的极大伟大给出 `w₀` 处的极大卓越；严肃现实论给出 `w₀` 处的存在。传递性使 `x` 在 `w₀` 可及的每个世界都极大卓越，因此在 `w₀` 极大伟大；自反性再给出 `w₀` 的极大卓越和实际卓越。没有额外插入“见证在实际世界存在”的假设。

必要性前提 `□(GreatExists → □GreatExists)` 在 S5 和 S4 + 严肃现实论下都是定理（`S5_necessity_premise`、`S4_necessity_premise`）。S4 的失败点不是必要性前提，而是可能到实际的步骤。

一阶比较如下：

| 语义假设 | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | 原因 |
|---|---|---|---|
| S5，常域或变域，+ 严肃现实论 | ✓ | ✓ | 主定理 |
| S5，变域，无严肃现实论 | ✗ | ✗ | `QF_varyS5` |
| B，常域，+ 严肃现实论，裸前提 | ✗ | ✓ | 对称性给出实际卓越，但推不出极大伟大存在 |
| B，加必要性前提 | ✓ | ✓ | `B_MOA_from_necessity`、`B_MOABox_from_necessity` |
| S4/T/K，常域，+ 严肃现实论 | ✗ | ✗ | `QF_rt` |

图景显示三个独立因素：模态系统、域语义、严肃现实论。S5 + 严肃现实论在常域和变域下都足够；没有严肃现实论的变域 S5 失败。主线表只列 S5/B/S4/T/K；K5/KD45 家族的第一阶对照因读法依赖移入 [REPORT.md](REPORT.md) 附录 A，不参与主线图景。

Actualist 读法通过 `relativize` 和可靠性连接到句法推导，得到 `S5_actualist_argument_valid` 和 `S5_actualist_excellence_valid`。

### 4.4 一阶等价与假设冗余

在 S5 + 严肃现实论下，条件句构成等价链：

```lean
S5_PossibleGreat_iff_GreatExists : PossibleGreat M w₀ ↔ GreatExists M w₀
S5_GreatExists_iff_box           : GreatExists M w₀ ↔ Box M (GreatExists M) w₀
S5_PossibleGreat_iff_box         : PossibleGreat M w₀ ↔ Box M (GreatExists M) w₀
```

在 B 中，显式假设必要性前提时同样有：

```lean
B_PossibleGreat_iff_GreatExists_of_necessity
B_GreatExists_iff_box_of_necessity
B_PossibleGreat_iff_box_of_necessity
```

在 S4 + 严肃现实论下，`GreatExists ↔ □GreatExists` 成立（`S4_GreatExists_iff_box`），但 `PossibleGreat → GreatExists` 不成立。

假设审计给出更弱的充分条件：

```lean
KB4_PossibleGreat_imp_GreatExists    -- 对称 + 传递 + 严肃现实论已足够推出 GreatExists
KB_PossibleGreat_imp_ActualExcellent -- 对称 + 严肃现实论已足够推出 ActualExcellent
```

所以 `GreatExists` 的证明不调用 T 公理，`KB4` 已足够。但这只是*局部*省略自反性，不是“前提世界可以不自反”：在 `KB4` 中，`◇G` 给出 `w₀ R v`，对称与传递再给出 `w₀ R w₀`（`KB4_possible_world_refl`）。`ActualExcellent` 只需对称性（`KB`）；那里评价世界确实不必自反。S5 定理仍是主要陈述，但这些弱化结果明确了真正起作用的是哪些框架条件。

### 4.5 非空洞性

`Modal/Nonvacuity.lean` 提供以下具体检查：

- `F_top`：两世界全通帧；`F_top_frameClass` 证明它满足原有九个系统，`F_top_extFrameClass` 证明它满足除 GL 外的所有扩展系统；
- `F_gl`：两世界帧 `true → false`，秩 `true ↦ 1`、`false ↦ 0`；`F_gl_GLFrame` 证明它是 `GLFrame`，因此 GL 框架类非空；
- `S5_premises_satisfiable`：在某 S5 模型中，`◇G` 和 `□(G → □G)` 在世界中同时为真；
- `QTop`：两世界、域为 `Unit`、全通、`Exists` 和 `MaxExc` 处处为真的一阶模型；它满足所有原有系统（`QTop_frameClass`）、严肃现实论，以及 `PossibleGreat`、`GreatExists`、`ActualExcellent`、`□GreatExists`。由于域是常数，严肃现实论自动成立；`QTop` 只检验一致性，不检验变域；
- `QVary`：两世界 S5 模型，域真实变化：`false` 只在 `true` 世界存在，`true` 在两个世界都存在；`MaxExc` 只在 `true` 为真。它不满足 `ConstantDomain`（`QVary_not_constantDomain`），满足严肃现实论、`PossibleGreat`、`GreatExists`、`ActualExcellent`、`□GreatExists`；`S5_varyingDomain_assumptions_consistent` 记录这些假设的联合相容性；
- `S5_firstOrder_assumptions_consistent`：S5 假设、严肃现实论与 `PossibleGreat` 在常域模型中可同时满足。

这些是一致性和非空洞性检查，不是语义 adequacy 的证明。

K5/KD45 的第一阶对照与 actual-inclusive 局部变体不进入本主线；它们属于非主线读法敏感性材料，已移至 [REPORT.md](REPORT.md) 附录 A。该变体只加强 `MaxGreat`、不改变 `◇`，因此不是“已解决”的替代语义；`QF_dead` 给出 `GreatExistsIncl` 真而 `PossibleGreatIncl` 假的反例（`greatExistsIncl_not_imp_possibleGreatIncl`）。

### 4.6 十个扩展系统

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

没有扩展系统验证 `MOA`；只有 K45、KD5 验证 `MOABox`。S4.2/S4.3 不能补上缺失的回边；K45/KD5 只给必然性而无实际性；GL 两者都失败。还证明了 `S4.2 + 对称 = S5`、`S4.3 + 对称 = S5`、`K45 + 自反 = S5`、`KD5 + 自反 = S5`。扩展比较只做命题层，未在一阶层重跑。

### 4.7 逆论证

定义

```text
RMOA    := (◇¬G ∧ □(G → □G)) → ¬G
RMOABox := (◇¬G ∧ □(G → □G)) → □¬G
```

形式事实：

- S5 验证正论证和 `RMOABox`；在 S5 中，给定 `P2`，`◇G` 与 `◇¬G` 不能同时成立（`S5_incompatible_possibilities`）。
- 最小的不对称其实已在 T 中出现：`valid_T_RMOA` 验证逆论证到实际不存在，而 `not_valid_T_MOA` 反驳正论证。T 要求自反性，但不要求对称性或传递性；缺少对称性时正向 collapse 失败。S4 是同一不对称在传递条件下的加强版。
- S4 验证 `RMOA`，但不验证 `MOA`；`RMOABox` 也失败。
- S4.2/S4.3 在实际/必然逆结论上类似 S4；K45/KD5 验证双向的必然结论，但不验证实际结论；S5 在两个方向的两个结论上都成立。

这些是公式之间的逻辑关系；本工程不在可能性前提之间作选择。

### 4.8 证明论

- 核心命题系统：可靠且完全（`complete_of_valid`、`validIn_iff_derivable`）。
- 扩展命题系统：可靠；除 GL 外九个完全（`complete_ext_of_valid`）；K45/KD5 有 `MOABox` 句法推导；不可证性由反模型 + 可靠性得到（`not_derivable_of_not_valid`）。
- 一阶：可靠；S5 守卫论证及 actualist 翻译可推导；S4 不可证性由反模型 + 可靠性得到。一阶完全性按标准结果引用，未形式化。
- GL：在有秩帧上可靠；有有限反模型与 Löb 有效性；完全性未形式化。

### 4.9 属性内部语义（全知、道德完美与全能）

- `RichAttributes.lean` 新增认知关系、道义关系和行动谓词；`Omniscient` 定义为“认知关系包含实际世界 + 知道所有真命题”（两者合起来使 `Knows` 成为事实性知识），`omniscient_knows_iff_true` 给出 `Knows ↔ true`，`omniscient_cell_eq` 给出认知坍缩（认知替代集 = 实际世界）。全命题模型的限制与 Plantinga–Grim 交换中的 Cantor 式问题相关，详见 REPORT §4.9。
- `MorallyPerfect` 履行归属于该主体的每项义务：理想世界中义务的所有布尔行动公式，以及显式指派的命题义务；`morallyPerfect_iff_fulfilsObligations` 将其写成 `∀ P, ObligationFor x w P → P w`。行动语言对否定、合取、析取封闭，因此既检查“做 a 或 b”的析取义务（`DisjunctiveDuty.lean`），也检查“不得同时做 a 与 b”的合取禁止（`DutyClosure.lean`，其中两个行动单独都获准）。非行动义务需列入 `Assigned`；若直接对所有世界命题量化，会迫使实际世界与每个理想世界同一。在一致性模型中道义关系序列但不自反（迁移定理本身不以序列性为前提）；`DoesOnlyObligatory` 仅作对照。`QF_rich` 是 S5 的一致模型，`QF_notOmni` 与 `QF_notMoral` 分别分离全知与道德完美。
- 全能选定核心 / 自由选择模型（`Omnipotence.lean`）：`Omnipotent` 能强现实化每个可行核心；`CanGuarantee` 另外要求选出一个核心使所有相容自由选择都满足命题；`I_Omnipotent` 是保证读法的 I-omnipotence。`boolModel_omnipotent_and_not_I_Omnipotent` 证明 `Possible(alwaysRight) ∧ Omnipotent ∧ ¬CanGuarantee` 且 `¬I_Omnipotent`；`I_Omnipotent_imp_Omnipotent` 成立但反方向失败（`omnipotent_not_imp_I_Omnipotent`）。拒绝 I-omnipotence 的理据见 Plantinga 对 Basingers 的回应；详见 [OMNIPOTENCE.md](OMNIPOTENCE.md)。
- S5 迁移：`S5_PossibleGreat_imp_actualAttributes` 与 `S5_PossibleGreat_imp_boxAttributes`；S4 反模型 `S4_bare_MOA_invalid` 仍成立。主线 `Omnipotent` 仍是原始参数，核心 / 自由选择模型是独立的选定语义层。

## 5. 验证、依赖与审计

在工程根目录运行：

```powershell
lake build
.\verify.cmd
```

当前构建为 82 jobs。`Verify.ps1` 依次构建、运行 `Audit.lean`（`#print axioms`）、扫描 `sorry`/`admit`、打印关键定理签名。审计只出现 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`；若干定理不依赖任何公理；没有自定义公理。

工程只依赖 Lean 核心库与 `Init`；Lake manifest 不含任何外部包。实际好处是依赖面小、可离线复现、开发自包含。这不是逻辑信任基的差别：导入 Mathlib 不会改变 Lean 内核或标准公理。同样，“无 `sorry`”与 `#print axioms` 只证明相对于定义的证明完整性，不证明定义是对自然语言的 adequate 翻译；所以 §2 的翻译规格与 §4.5 的非空洞性检查必须分开理解。

## 6. 边界与后续工作

**形式/技术边界**

1. **一阶完全性**未形式化，按标准结果引用；不作为公理，不用 `sorry`。
2. **GL 完全性**未形式化；GL 只通过有秩子类处理，`GLFrame` 与标准逆良基帧类的关系未证明。
3. **扩展系统只做命题层**；主线一阶分析覆盖 S4、S5、B 等核心系统，K5/KD45 第一阶对照作为非主线放在附录 A，十个扩展不在一阶层重跑。
4. **对象语言表达力**：只有一元谓词、变量、`E!`、量词和 `□`；没有函数符号、常元、等号或多元谓词，没有独立 actuality 算子、全局模态或限定摹状词。
5. **原生 actualist 证明系统**：Hilbert 系统是 possibilist 的；actualist 量化通过 `relativize` 得到。
6. **翻译 adequacy**：Kripke 语义、“所有可能世界”的可及世界读法、对 Plantinga 可能世界（最大可能事态）的抽象，都是 §2 中记录的选择；它们不是 Lean 的结论，也不是对 Plantinga 全部形而上学的形式化。K5/KD45 第一阶对照与 actual-inclusive 局部变体因读法依赖降为 [REPORT.md](REPORT.md) 附录 A；该变体不是完整替代语义，不保证非自反帧的“实际存在⇒可能”（`QF_dead`）。

**翻译阶段**

7. **属性内部语义部分完成。** 主开发仍把极大卓越当作谓词参数；`AttributeEntailment.lean`（单向）与 `Perfections.lean`（双条件）是两个简单属性层。`RichAttributes.lean` 在不替换主线的前提下，对全知与道德完美给出最小语义分析；道德完美用封闭布尔行动公式加指派命题义务，不覆盖未指派的非行动义务。全能选定核心 / 自由选择模型在 `Omnipotence.lean` 中实现，并由 `DivinePower.lean` 实例化到三属性联合帧。对象语言仍只有一个“卓越”谓词，没有三个独立谓词符号；属性的完整哲学分析（欲望/品格/能动性、de se/de re 知识、全能的时间与历史语义）未完成。
8. **更多自然语言内容**：本工程不形式化自由意志辩护、恶的问题、Plantinga 更广的必然性理论、神的位格/唯一性，也不形式化其他本体论论证。

## 7. 项目地图与阅读入口

```text
Plantinga.lean                     导入全部模块
Audit.lean                         #print axioms 审计
Verify.ps1 / verify.cmd            构建 + 审计 + 扫描
Plantinga/Modal/
  Syntax, Semantics, Frames        命题语法、Kripke 语义、系统
  Propositional, Countermodels     S5 结果、系统对照、有限反模型、P2 等价
  Quantified, DeepQuantified       一阶语义嵌入与公式级版本
  QuantifiedCountermodels          一阶有限反模型
  ActualInclusive                  非主线：actual-inclusive 局部诊断（见 REPORT 附录 A）
  Perfections                      定义/双条件读法：三谓词展开与结果迁移
  AttributeEntailment              文本近单向读法：MaxExc → O∧P∧M，反模型与模型分离
  RichAttributes                   全知与道德完美内部语义、S5 迁移、模型与反例
  Omnipotence                      全能的选定模型：核心 / 自由选择、Possible / CanGuarantee / I_Omnipotent
  DivinePower                      全能、全知与道德完美的联合 S5 模型
  DisjunctiveDuty                  逐行动检查漏掉析取义务的反例
  DutyClosure                      两个行动各自获准、但同时做二者被禁止的反例
  TextualGreatness                 原始伟大谓词的弱 GF&E 读法与反模型
  Hilbert, Enumeration, Canonical  Hilbert 系统、枚举、极大一致集
  Completeness                     九个核心系统的完全性
  FrameCorrespondence              公理 ↔ 框架条件
  Reverse                          逆论证与形式不对称
  Extensions                       十个扩展系统与反模型
  ExtHilbert, ExtCanonical         扩展 Hilbert 系统与 canonical model
  ExtCompleteness                  九个扩展系统的完全性
  Nonvacuity                       有居民的帧/模型与假设相容性
Plantinga/FirstOrder/
  Syntax, Substitution             一阶公式、自由变量、替换
  Semantics, SubstitutionSemantics actualist/possibilist 满足关系、替换引理
  Hilbert, Translation             一阶 Hilbert 系统、可靠性、相对化
  Argument, Bridge                 一阶论证及其与语义层的连接
  Barcan, Countermodel             Barcan 对应与 S4 反模型
  Perfections                      三谓词模型下的对象语言论证
  Alpha                            未导入的 α-转换实验
OVERVIEW.md / OVERVIEW.zh-CN.md    中英文总览
REPORT.md                          完整中文技术报告
PART1.md, PART3.md                 两次扩展的详细交付说明
```

主要结果可从以下定理开始读：

- `valid_S5_MOA`、`S5_PossibleGreat_imp_GreatExists`；
- 等价结果：`valid_S5_P2_equivalences`、`S5_PossibleGreat_iff_GreatExists`；
- 假设审计：`KB4_PossibleGreat_imp_GreatExists`、`KB_PossibleGreat_imp_ActualExcellent`、`KB4_possible_world_refl`；
- 非空洞性：`S5_premises_satisfiable`、`S5_firstOrder_assumptions_consistent`、`S5_varyingDomain_assumptions_consistent`；
- 读法敏感性（非主线，见 [REPORT.md](REPORT.md) 附录 A）：`greatExistsIncl_not_imp_possibleGreatIncl`、`K5_actualInclusive_greatExists_invalid`；
- 否定结果：`not_valid_S4_MOA`、`S4_moaActual_not_derivable`；
- 命题层完全性：`complete_of_valid`、`complete_ext_of_valid`；
- 公理审计：`Audit.lean`。
- 属性层：`S5_PossibleGreat_imp_actualAttributes`、`QF_attrs_not_PossibleGreat`、`QF_iffAttrs_not_PossibleGreat`；见 [REPORT.md](REPORT.md) §4.6。
- 全能选定模型：`boolModel_omnipotent_and_not_I_Omnipotent`、`omnipotent_not_imp_I_Omnipotent`；见 [REPORT.md](REPORT.md) §4.9 与 [OMNIPOTENCE.md](OMNIPOTENCE.md)。

## 8. 相关工作与参考文献

### 相关形式化与逻辑背景

本工程自包含，不导入模态逻辑库。相关机器检查工作包括：

- Benzmüller 与 Woltzenlogel Paleo 的 Isabelle/HOL Gödel 本体论论证形式化及后续 Anderson–Hájek 分析。这些属于 Gödel/Scott/Anderson 路线，不是 Plantinga 的 S5 论证，但是最接近的大规模机器检查本体论论证。
- Rushby 对 Anselm 模态本体论论证的 PVS 分析，分析了论证所需的模态公理（尤其 B 和 5）。
- Lean 工程 `lean-modal-logic`（K/S5 可靠性与完全性）和 `lean-notes`（Anselm），列为相关形式化工作。

模态逻辑背景是标准的：Kripke 语义、公理与框架条件的对应、canonical model、Hilbert 系统（Hughes & Cresswell；Fitting & Mendelsohn；Blackburn、de Rijke & Venema）。GL 是 Boolos 的可证性逻辑；其非 canonical 性与有限模型完全性是标准事实，本工程不重新证明。

近期哲学文献讨论论证所需的模态系统，包括 S4、B 等较弱系统（例如 Fritz、Lo & Schmid 2026；Pearce & Poston 2026；van Inwagen 2009 讨论对称性与传递性的作用）。本工程不综述该辩论；贡献在于上文的机器检查翻译与比较，包括 S4/B/S5 区分与显式假设审计。

### 参考文献

1. Alvin Plantinga, *The Nature of Necessity*, Oxford University Press, 1974.
2. Alvin Plantinga, *God, Freedom, and Evil*, Harper & Row, 1974; reprint Eerdmans, 1977.
3. Graham Oppy, "Ontological Arguments," *The Stanford Encyclopedia of Philosophy*, §8 (Modal), <https://plato.stanford.edu/entries/ontological-arguments/>.
4. Kurt Gödel, "Die Vollständigkeit der Axiome des logischen Funktionenkalküls," *Monatshefte für Mathematik und Physik* 37 (1930), 349–360.
5. Saul A. Kripke, "Semantical Analysis of Modal Logic I: Normal Modal Propositional Calculi," *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 9 (1963), 67–96.
6. G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996.
7. Melvin Fitting and Richard L. Mendelsohn, *First-Order Modal Logic*, Kluwer, 1998.
8. Patrick Blackburn, Maarten de Rijke, and Yde Venema, *Modal Logic*, Cambridge University Press, 2001.
9. George Boolos, *The Logic of Provability*, Cambridge University Press, 1993.
10. Christoph Benzmüller and Bruno Woltzenlogel Paleo, "Gödel's God in Isabelle/HOL," *Archive of Formal Proofs*, 2013, <https://www.isa-afp.org/entries/GoedelGod.shtml>.
11. Christoph Benzmüller, Leon Weber, and Bruno Woltzenlogel Paleo, "Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy," *Logica Universalis* 11 (2017), 139–151, <https://doi.org/10.1007/s11787-017-0160-9>.
12. John Rushby, "Mechanized Analysis of Anselm's Modal Ontological Argument," *International Journal for Philosophy of Religion* 89 (2021), 135–152, <https://doi.org/10.1007/s11153-020-09768-6>.
13. Peter Fritz, Tien-Chun Lo, and Joseph C. Schmid, "Symmetry lost: A modal ontological argument for atheism?," *Noûs* 60(2) (2026), 313–327, <https://doi.org/10.1111/nous.70009>.
14. Kenneth L. Pearce and Ted Poston, "Metaphysical symmetry and the modal ontological argument," *Religious Studies* (2026), 1–13, <https://doi.org/10.1017/S0034412526101905>.
15. jamesj64, `lean-modal-logic`, <https://github.com/jamesj64/lean-modal-logic>.
16. Alvin Plantinga, "Reply to the Basingers on Divine Omnipotence," *Process Studies* 11(1) (1981), 25–29.
17. Alvin Plantinga and Patrick Grim, "Truth, Omniscience, and Cantorian Arguments: An Exchange," *Philosophical Studies* 71 (1993), 267–306.
18. Edward R. Wierenga, *The Nature of God: An Inquiry into Divine Attributes*, Cornell University Press, 1989; Edward R. Wierenga, "Omniscience," *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/omniscience/>; Joshua Hoffman and Gary S. Rosenkrantz, "Omnipotence," *The Stanford Encyclopedia of Philosophy* (Summer 2026 Edition), <https://plato.stanford.edu/archives/sum2026/entries/omnipotence/>.
19. Bulhwi Cha, `lean-notes`, <https://git.sr.ht/~chabulhwi/lean-notes>.
20. Peter van Inwagen, "Some Remarks on the Modal Ontological Argument," *Philo* 12(2) (2009), 217–227, <https://doi.org/10.5840/philo200912215>.
21. Lean 4 documentation and theorem prover, <https://lean-lang.org/>.

若本文件中的表格或边界说明与 Lean 源码不一致，以代码和成功的 `lake build` 为准。
