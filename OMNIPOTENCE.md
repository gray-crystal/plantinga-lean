# 全能：选定的核心 / 自由选择模型

> **声明：** 本工程仅为尝试，可能会有不完备的地方，请各位读者批评指正。

> 基础定义在 [Omnipotence.lean](Plantinga/Modal/Omnipotence.lean)。反事实回应、按世界解释的全能、S5 联合定理与四世界例子在 [DivinePower.lean](Plantinga/Modal/DivinePower.lean)。

本工程的定位是**翻译与形式化**：只要求在形式上把所选结构表达准确，不主张它在现实中可实现，也不主张它是 Plantinga 全部神学或形而上学立场的唯一读法。

## 1. 为什么选核心 / 自由选择模型

全能不是“能单方面实现每一个广义逻辑可能的事态”。Plantinga 在回应 Basingers 时明确拒绝所谓 **I-omnipotence**：虽然“Eve 自由地取苹果”是可能事态，但它不在上帝单方面造成的能力之内；如果上帝造成它，Eve 就不是自由地取（Plantinga 1981，p. 25）。

因此需要区分：

* **强现实化**：一个存在者直接造成某个核心事态成立；
* **弱现实化**：一个存在者强现实化核心，但完整世界还取决于自由受造者的选择；
* **保证**：存在一个强现实化的核心，使**无论**相容的自由选择如何，某命题都成立。

核心 / 自由选择模型正是把“可能但不可保证 / 不可强现实化”的形式结构显式化。它不是对全能的一般分析；它是自由意志辩护所需结构的模型。Plantinga 并没有留下一个形式化的全能定义；Wierenga 的 `(O*)` 是后来的重构，且带历史/时间参数，本工程未把它形式化。

## 2. Lean 模型

`Plantinga/Modal/Omnipotence.lean` 定义：

```lean
structure CoreChoiceModel where
  Being : Type u
  Core : Type v
  Choice : Type
  Compat : Core → Choice → Prop
  CanStrongCore : Being → Core → Prop
```

* `Core`：上帝可以强现实化的核心事态（需独立指定，不能只定义为“上帝控制的东西”）；
* `Choice`：自由受造者的选择剖面；
* `Compat c s`：选择剖面 `s` 与核心 `c` 相容；
* `CanStrongCore x c`：`x` 能强现实化核心 `c`（原始关系）。

在这个结构上：

```lean
variable (M : CoreChoiceModel)

def Viable (c : M.Core) : Prop :=
  ∃ s : M.Choice, M.Compat c s

def World : Type :=
  Σ c : M.Core, { s : M.Choice // M.Compat c s }

def Possible (P : M.Core → M.Choice → Prop) : Prop :=
  ∃ c s, M.Compat c s ∧ P c s

def CanGuarantee (x : M.Being) (P : M.Core → M.Choice → Prop) : Prop :=
  ∃ c, M.CanStrongCore x c ∧ M.Viable c ∧
    ∀ s, M.Compat c s → P c s

def Omnipotent (x : M.Being) : Prop :=
  ∀ c, M.Viable c → M.CanStrongCore x c

def I_Omnipotent (x : M.Being) : Prop :=
  ∀ P : M.Core → M.Choice → Prop, M.Possible P → M.CanGuarantee x P
```

**读法。** `Omnipotent x` 说：对每个至少有一个相容自由选择的核心，`x` 都能强现实化它。`CanGuarantee x P` 说：存在一个 `x` 能强现实化且可行的核心，并且所有与它相容的自由选择都使 `P` 成立；`Viable` 合取项防止空真。`I_Omnipotent x` 是“每个可能命题都能被保证”的**保证读法**，只是“能实现一切可能事态”的一种形式对应，不是唯一读法。

`Possible P` 与 `CanGuarantee x P` 的差别就是模型要展示的 gap：`Possible` 只要求某个相容的 `(c,s)`；`CanGuarantee` 要求选出一个核心后，所有相容的 `s` 都满足 `P`。`CanGuarantee` 不是 `Omnipotent` 的定义，也不是强现实化或弱现实化的同义词。

## 3. Lean 结果

纯语义引理：

* `canGuarantee_imp_possible`：`CanGuarantee x P → Possible P`；
* `I_Omnipotent_imp_Omnipotent`：保证读法的 I-omnipotence 蕴含 `Omnipotent`；
* `canGuarantee_of_possible_of_choice_independent`：如果 `P` 不依赖自由选择（在所有相容选择上真值不变），且 `P` 可能，那么全能的 `x` 可以保证 `P`；
* `not_canGuarantee_of_bad_choices`：如果每个可行核心都有一个相容的坏选择使 `P` 为假，那么任何 `x` 都不能保证 `P`；
* `not_I_Omnipotent_of_bad_choices`：若上述坏选择条件成立且 `P` 可能，则 `I_Omnipotent x` 失败。

具体模型 `boolModel`：

```lean
Being  := Unit
Core   := Unit
Choice := Bool
Compat c s := True
CanStrongCore x c := True
alwaysRight c s := (s = true)
```

其结果为：

```lean
boolModel_omnipotent : boolModel.Omnipotent ()
boolModel_possibleAlwaysRight : boolModel.Possible alwaysRight
boolModel_not_canGuaranteeAlwaysRight :
  ¬ boolModel.CanGuarantee () alwaysRight
boolModel_not_I_Omnipotent : ¬ boolModel.I_Omnipotent ()
boolModel_omnipotent_and_not_I_Omnipotent :
  boolModel.Omnipotent () ∧
  boolModel.Possible alwaysRight ∧
  ¬ boolModel.CanGuarantee () alwaysRight ∧
  ¬ boolModel.I_Omnipotent ()
omnipotent_not_imp_I_Omnipotent :
  ¬ (∀ (M : CoreChoiceModel.{0, 0}) (x : M.Being),
      M.Omnipotent x → M.I_Omnipotent x)
```

`boolModel` 中，唯一核心可行且可被强现实化，因此 `Omnipotent ()` 成立；“自由受造者总是做对”是一个可能事态（`Choice := true`），但上帝不能保证每一个相容选择都使它成立，因此 `¬CanGuarantee () alwaysRight`。这正是 Plantinga 自由意志辩护需要的“可能但不可保证”结构。

同时，`I_Omnipotent` 严格强于 `Omnipotent`：`I_Omnipotent_imp_Omnipotent` 给出一个方向，`boolModel_omnipotent_and_not_I_Omnipotent` 反驳反方向。不要把这个结果读成“全能的定义就是能保证所有可能命题”；恰恰相反，模型说明该读法太强，并且会把自由选择变成可保证的事态。

## 4. 边界

* `Core` / `Choice` / `Compat` / `CanStrongCore` 都是模型参数；本工程没有给出从自然语言中独立识别“哪些是核心、哪些是自由选择”的判据。`Core` 不能被循环地定义为“上帝控制的东西”。
* 模型是**非时态**的。没有形式化时间、历史/初始片段（`S(W,t)`）、跨世界堕落（TWD）、自由意志辩护的完整论证，或“上帝能否作恶”“上帝是否有自由”等规范性问题。
* 联合模型在同一主体上检验了全能与道德义务。主体的动机、德性和自身的自由仍需额外结构。
* `CanGuarantee` 不是“弱现实化”：一个世界可以被弱现实化（核心被强现实化，实际自由选择随之发生），但上帝不能保证所有相容选择都使某个命题成立。`CanGuarantee` 的失败也不等于“不全能”；它只表示不能确保所有自由选择都符合某命题。
* `I_Omnipotent` 只是保证读法，不是“can bring about”的唯一形式化；因此 `boolModel` 反驳的是这个读法，不是所有可能的 I-omnipotence 形式化。
* 这个模型不是对全能的一般分析，也不是 Plantinga 本人写下的定义；它只是本工程选定的、与自由意志辩护结构对应的形式模型。
* 审计：纯语义引理和 `boolModel` 的多数事实不依赖公理；`boolModel_not_canGuaranteeAlwaysRight`、`boolModel_not_I_Omnipotent`、`boolModel_omnipotent_and_not_I_Omnipotent`、`omnipotent_not_imp_I_Omnipotent` 依赖 `propext`。完整结果可在项目根目录运行 `.\verify.cmd` 查看。

## 5. 反事实回应与同一主体的三属性

给定评价世界 `w` 和可行核心 `c`，`Responses.would` 指定“若施加这个核心，受造者会作出的回应”。它必须与核心相容。在实际核心上，它必须与实际回应一致。每个前件取一个确定回应是本模型的选择。受造者的其他相容选择仍出现在可能世界中。能否强实现核心由主体的能力关系决定，指定回应不算作该主体的行动。

| 要问的问题 | Lean 中的判据 |
|---|---|
| 主体在这里是否全能？ | 对每个至少有一个相容回应的核心，都有能力强实现它。等价地，每个可行核心本身都能保证出现，见 `omnipotent_iff_guarantees_cores`。 |
| 主体能否保证结果 P？ | 有一种能施加的可行核心，其所有相容回应均满足 P。 |
| 主体能否弱实现 P？ | 有一种能施加的可行核心，给定评价世界的反事实回应使 P 成立。 |
| 一个完整世界能否弱实现？ | 能施加该世界的核心，且该核心会引出的回应正好等于目标世界的回应。见 `weak_world_iff`。 |

`guarantee_implies_weak` 和 `weak_implies_possible` 给出两个方向。两个逆向推论都在同一个四世界反例中失败。把两个核心读成两种可设置的环境，把两种回应读成某位受造者的两个选项。具体例子给每位主体一个布尔控制输入。第一位能用两个输入分别设置两个环境，第二位的两个输入都只能设置第一个环境。环境是否可行只由相容关系决定。

在“第一个环境、回应为否”的评价世界，保持环境时回应仍为否，切换环境时回应会为是。第一位主体因此可以弱实现“回应为是”。每个环境也都相容于回应为否，所以这个结果无法保证。“第二个环境、回应为否”本身是四个可能世界之一，却无法从给定世界弱实现。见 `Example.separation`。反事实表是一项模型假设；定理说明该种情形相容。

`AttributeData.frame` 把核心与相容回应组成的世界直接用于知识、义务、极大卓越与 S5。能力可以随评价世界变化。核心模型的可能性量化所有相容世界；当评价世界可及它们全部时，`possible_iff_diamond` 证明它与模态可能性一致。四世界例子满足这一条件。`S5_possibleGreat_to_joint_attributes` 的结论给出同一个体，它在每个可及世界存在、全知、能强实现每个可行核心，并且履行义务。`Example.joint_model` 在这四个世界验证前提和结论。能力较弱者在反例世界还遗漏了应做的援助。这里的援助义务属于行动主体，受造者的自由回应属于另一坐标。

解释能力时首先要说明哪些事态算作环境干预、哪些结果还取决于受造者，并给出主体可用的操作。由这些操作计算出的能力可以覆盖或遗漏一个可行核心。仅凭该框架无法从自然语言判定任何现实事态属于哪一类。这里采用的是一个非时态的、反事实回应确定的模型。普兰丁格讨论强弱现实化见《必然性的本性》第九章，对自由行动与全能关系的说明见下列 1981 年答辩。

## 6. 未选路线与背景

1. **I-omnipotence（未采用）**：`∀ S, Possible(S) → CanBringAbout(x,S)`。Plantinga 拒绝它，因为自由受造者的自由选择可能但不在上帝单方面能力之内。注意：如果 `◇G` 在 S5 中成立且 `G` 是必然存在，则 `¬G` 不是广义可能，不能把“上帝能让自己不存在”当作 I-omnipotence 的主要反例；真正的反例是自由选择。
2. **Wierenga 式最大力量（未形式化）**：`(O*)` 带历史参数 `S(W,t)`，其完整表述见 Wierenga, *The Nature of God*, 1989, p. 25。它是一个较有影响的后继重构，但不是 Plantinga 的公式，且受 McEar / 本质上受限主体等反驳。若以后要做“最可辩护的一般分析”，应另开模块并保留历史参数，不能把省略历史的版本称为精确的 `(O*)`。
3. **能力支配 / 总体力量（未采用）**：`∀ y P, CanStrongly(y,P) → CanStrongly(x,P)` 比 SEP 的“总体力量”定义更强，也更薄；SEP 的定义本身不推出“别人能做的每件事 x 都能做”。本工程不把它作为第一定义。
4. **核心 / 自由选择（已选）**：见 §2–§4。它更直接地形式化“可能但不可保证”，与本工程“忠实翻译”的定位一致。

## 7. 参考

- Alvin Plantinga, “Reply to the Basingers on Divine Omnipotence,” *Process Studies* 11(1) (1981), 25–29（I-omnipotence 的拒绝、Eve 示例；关键表述见 p. 25）。
- Alvin Plantinga, *The Nature of Necessity*, Oxford University Press, 1974（强/弱现实化 pp. 172–173；自由意志辩护与无法实际化的世界 pp. 180–184；极大卓越与属性 pp. 214–215）。
- Alvin Plantinga, *God, Freedom, and Evil*, Harper & Row, 1974；Eerdmans 1977 重印（自由意志辩护 pp. 44–53；极大卓越 pp. 108–112）。
- Edward R. Wierenga, *The Nature of God: An Inquiry into Divine Attributes*, Cornell University Press, 1989（`(O*)` p. 25；历史/初始片段与反驳 pp. 18–29）。
- Joshua Hoffman and Gary S. Rosenkrantz, “Omnipotence,” *The Stanford Encyclopedia of Philosophy* (Summer 2026 Edition), <https://plato.stanford.edu/archives/sum2026/entries/omnipotence/>（I-omnipotence、Wierenga 定义、McEar/本质上受限主体、总体力量、与道德完美关系）。
- Mark C. Murphy, “Perfect Goodness,” *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/perfect-goodness/>（perfect goodness 作为实践卓越/道德上不可超越的能动性；道德规范是否适用于上帝的争议）。
