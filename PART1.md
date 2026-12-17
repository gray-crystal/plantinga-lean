# 第一部分交付说明：一阶 Hilbert 系统、命题层完全性与框架对应

> 状态：**完成，可复核**。`lake build` 通过，无 `sorry`/`admit`，`Audit.lean` 中所有新增定理只依赖 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`（部分纯句法定理只依赖 `propext`）。
>
> 本轮对应上一轮列出的“第 1 部分：最明显的技术缺口”。它包含两块：
> 1. 把一阶部分从“语义嵌入”推进到**一阶 Hilbert 证明系统**：量词公理、替换引理、Barcan/逆 Barcan、可靠性，以及 S5 中的一阶句法推导；
> 2. 给命题层 Hilbert 系统补上**完全性**与**公理↔框架条件**的对应。
>
> **明确未做（后续决定）**：一阶完全性（Henkin/canonical model）未在工程内形式化。这是本轮没有假装完成的主项；后续决定按标准文献结果引用，不再作为本工程的 Lean 目标（见 §5 与 [REPORT.md](REPORT.md) §9.7）。

---

## 1. 命题层完全性

新增：

- `Plantinga/Modal/Enumeration.lean`：`Enumerable` 类型类、公式枚举。
- `Plantinga/Modal/Canonical.lean`：极大一致集、canonical model、真值引理、canonical frame 条件。
- `Plantinga/Modal/Completeness.lean`：完全性定理与九个系统的推论。

核心定理（`Plantinga.Modal`）：

```lean
theorem complete_of_valid {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} (h : ValidIn S φ) : Derivable S [] φ

theorem validIn_iff_derivable {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} : ValidIn S φ ↔ Derivable S [] φ
```

九个系统各有 `complete_K`、`complete_T`、`complete_B`、`complete_KB`、`complete_S4`、`complete_K5`、`complete_KD45`、`complete_S5`、`complete_KB4` 及对应的 `validIn_iff_derivable_*`。

**证明路线**（不依赖 Mathlib / Zorn）：

1. 在原有 Hilbert 系统中加入经典命题基础 `efq`、`peirce`（原有模态公理、flags 和所有旧定理名保持不变）。
2. 用 `Enumerable Atom` 枚举公式（`pair a b = 2^a · (2b+1)`，`pair_inj` 用奇偶性证明，不需要唯一分解）。
3. 从任意一致集出发，沿枚举逐步添加公式或其否定，得到极大一致理论。
4. 以极大一致理论为世界构造 canonical model；`mcs_truth_lemma` 给出真值引理。
5. 由 T/4/5/B/D 公理分别证明 canonical frame 的自反/传递/欧几里得/对称/序列性，从而 `canonical_frameClass` 覆盖全部九个系统。
6. 若 `φ` 不可证，则 `{¬φ}` 一致，扩张为极大一致集后在 canonical model 中被反驳；故 `ValidIn S φ → Derivable S [] φ`。

**边界**：

- `Atom : Type`（universe 0）且 `[Enumerable Atom]`。前者来自原工程 `Frame.World : Type`；后者用于枚举。`Unit`、`Nat`、`Bool`、`Empty` 都有实例，论证使用的 `Unit` 完全覆盖。
- 枚举解码使用经典选择；完全性定理依赖 `[propext, Classical.choice, Quot.sound]`，不引入自定义公理。
- 旧定理 `S5_MOA_derivable`、`S4_MOA_not_derivable` 等保留且行为不变（前者仍只依赖 `propext`）。

---

## 2. 命题层公理 ↔ 框架条件

新增 `Plantinga/Modal/FrameCorrespondence.lean`，补上 `Frames.lean` 中“条件 ⇒ 公理有效”的**反方向**：

```lean
theorem TValid_iff_reflexive      [Inhabited Atom] : TValid F ↔ Reflexive F
theorem fourValid_iff_transitive  [Inhabited Atom] : FourValid F ↔ Transitive F
theorem fiveValid_iff_euclidean   [Inhabited Atom] : FiveValid F ↔ Euclidean F
theorem fiveDualValid_iff_euclidean [Inhabited Atom] : FiveDualValid F ↔ Euclidean F
theorem BValid_iff_symmetric      [Inhabited Atom] : BValid F ↔ Symmetric F
theorem BDualValid_iff_symmetric  [Inhabited Atom] : BDualValid F ↔ Symmetric F
theorem DValid_iff_serial         : DValid F ↔ Serial F
```

其中 `TValid F` 等是“该公理模式在框架 `F` 的所有模型、所有世界都有效”。`5′` 与 `B′` 正是 `Hilbert.lean` 使用的对偶形式。`[Inhabited Atom]` 用于构造反例赋值；`D` 不需要原子。文件末尾还有有限反模型作为 sanity check。

---

## 3. 一阶 Hilbert 系统

新目录 `Plantinga/FirstOrder/`：

| 文件 | 内容 |
|---|---|
| `Syntax.lean` | 一阶模态公式：一元谓词、存在谓词 `E!`、`⊥`、`→`、`□`、`∀`、`∃`；变量为 `Nat`。 |
| `Substitution.lean` | `freeIn`、`freeFor`（`y` 对 `x` 可自由替换）、naive `subst` 及其句法引理。 |
| `Semantics.lean` | `Frame`/`Model`/`Sat`；`ASat`（actualist，量词域 `Exists`）与 `PSat`（possibilist，量词域全体对象）；`SeriousActualism`；赋值更新与 `Sat_congr`/`Sat_update_irrel`。 |
| `SubstitutionSemantics.lean` | 语义替换引理 `Sat_subst`：若 `y` 对 `x` 可自由替换，则替换后求值等于把 `x` 赋值为 `σ y` 再求值。对任意量词域 `D` 统一成立。 |
| `Hilbert.lean` | 一阶公理模式 `QAxiom`、推导关系 `QDerivable`、可靠性 `QAxiom.sound`、`QDerivable.sound`。 |
| `Translation.lean` | `relativize`：把 actualist 量词翻译为 `E!` 守卫；证明 `ASat φ ↔ PSat (relativize φ)`。 |
| `Argument.lean` | 一阶对象语言论证、S5 句法推导、actualist 推论。 |
| `Barcan.lean` | Barcan/逆 Barcan 与域单调性的对应。 |
| `Countermodel.lean` | S4 一阶反模型与不可证性。 |
| `Bridge.lean` | 与原 `Quantified.lean` 语义定义的桥接。 |

> 后续补记：`Plantinga/Modal/Perfections.lean` 与 `Plantinga/FirstOrder/Perfections.lean` 完成了“上帝属性的简单展开”（见 [REPORT.md](REPORT.md) §4.6）。`Alpha.lean` 是为将来可能的 Henkin 完全性形式化保留的 α-转换实验模块，当前未被 `Plantinga.lean` 导入；本工程不形式化一阶完全性。

### 3.1 语言与语义

```lean
inductive Formula (Pred : Type u) where
  | atom : Pred → Nat → Formula Pred      -- P(x)
  | existsAt : Nat → Formula Pred         -- E!x
  | falsum
  | imp  : Formula Pred → Formula Pred → Formula Pred
  | box  : Formula Pred → Formula Pred
  | all  : Nat → Formula Pred → Formula Pred
  | ex   : Nat → Formula Pred → Formula Pred
```

- 只有一元谓词、变量、量词；**没有函数符号、常元、等号**。这足以表达 Plantinga 论证和 Barcan 对应。
- `Sat F M D w σ φ` 对量词域 `D` 参数化：
  - `ASat := Sat F M F.Exists`：actualist，量词只作用于当前世界存在的对象；
  - `PSat := Sat F M (fun _ _ => True)`：possibilist，量词作用于全体 `Being`。
- `existsAt x` 在两种读法下都解释为 `F.Exists w (σ x)`；这正是 relativization 能把两者接起来的原因。
- `SeriousActualism F M := ∀ P w x, M.interp P w x → F.Exists w x`。

### 3.2 替换引理

```lean
theorem Sat_subst {y x : Nat} (φ : Formula Pred) :
    ∀ {w σ}, freeFor y x φ = true →
      (Sat F M D w σ (subst y x φ) ↔
        Sat F M D w (update σ x (σ y)) φ)
```

证明对 `φ` 归纳；`freeFor` 的 `z = y ⇒ ¬freeIn x body` 分支正是防止捕获的地方。它对 `D = F.Exists`（actualist）和 `D = True`（possibilist）统一成立，后续所有量词公理的可靠性都直接调用它。

### 3.3 一阶 Hilbert 系统

`QAxiom S` 包含：

- 经典命题基础：`propK`、`propS`、`peirce`、`efq`，以及 `andIntro`/`andElimLeft`/`andElimRight`（`∧` 仍由 `→`、`⊥` 定义）；
- 模态公理：`K`、`T`、`4`、`5′`、`B′`、`D`、`diaMono`，由本地 flags `qHasT`/`qHas4`/`qHas5`/`qHasB`/`qHasD` 选择（与命题层 `has*` 定义一致）；
- 量词公理：
  - `allElim : ∀x φ → φ[y/x]`（要求 `freeFor y x φ`）；
  - `allDist : ∀x(φ→ψ) → (∀xφ→∀xψ)`；
  - `exIntro : φ[y/x] → ∃x φ`（要求 `freeFor`）；
  - `exElim : ∀x(φ→ψ) → (∃xφ→ψ)`（要求 `x ∉ FV(ψ)`）；
- Barcan 与逆 Barcan：
  - `barcan : ◇∃x φ → ∃x◇φ`；
  - `converseBarcan : □∀x φ → ∀x□φ`；
- 严肃现实论模式：`seriousActualism : P(x) → E!x`（对每个原子谓词 `P`）。

`QDerivable S Γ φ` 的规则：

- `hyp`、`ax`、`mp`；
- `nec`：仅从**无假设**定理 `QDerivable S [] φ` 推出 `□φ`；
- `imp_intro`：从 `QDerivable S (φ :: Γ) ψ` 推出 `Γ ⊢ φ → ψ`；
- `gen`：若 `x` 不在 `Γ` 的任何公式中自由出现，从 `Γ ⊢ φ` 推出 `Γ ⊢ ∀x φ`；
- `const`：把无假设定理 `QDerivable S [] φ` 导入任意上下文（“定理导入”规则；为处理带 `gen` 侧条件的推导在额外假设下的使用而加入）。

**可靠性**：

```lean
theorem QAxiom.sound (hF : FrameClass S F) (hSA : SeriousActualism F M)
    (h : QAxiom S φ) : ∀ w σ, PSat F M w σ φ

theorem QDerivable.sound (hF : FrameClass S F) (hSA : SeriousActualism F M) :
    ∀ {Γ φ}, QDerivable S Γ φ → ∀ w σ,
      (∀ ψ ∈ Γ, PSat F M w σ ψ) → PSat F M w σ φ
```

也就是说：在 possibilist 读法 + 严肃现实论下，所有可证公式语义有效。Barcan/逆 Barcan 在 constant-domain（possibilist 全对象）语义下自动有效；量词公理由 `Sat_subst` 证明；`seriousActualism` 公理正是用到 `hSA` 的地方。

### 3.4 一阶论证的句法推导

对象语言记号：

```text
great(x)        := E!x ∧ □E(x)
possibleGreat   := ◇∃x great(x)
greatExists     := ∃x great(x)
moaGuarded      := possibleGreat → greatExists          -- 守卫版（possibilist 语义）
moaActual       := ◇∃x□E(x) → ∃x□E(x)                   -- actualist 原版
```

核心结果（`Plantinga.Modal.FO`）：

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

推导链：

1. `great(x) → □E(x)`（`andElimRight`），必然化后用 `diaMono` 得
   `◇great(x) → ◇□E(x)`；
2. `5′` 得 `◇□E(x) → □E(x)`；
3. `T` 得 `□E(x) → E(x)`；
4. 严肃现实论得 `E(x) → E!x`；
5. `andIntro` 合回 `great(x)`，于是 `◇great(x) → great(x)`；
6. `gen` 得 `∀x(◇great(x) → great(x))`；
7. `exElim` 得 `∃x◇great(x) → ∃xgreat(x)`；
8. Barcan `◇∃x great(x) → ∃x◇great(x)` 把 `◇` 移入；
9. 合成得到 `moaGuarded`。

这条路只用 S5 的 `T`、`5′`、`diaMono`、Barcan、量词规则和 `seriousActualism`；不依赖语义有效性。审计显示 `S5_moaGuarded_derivable` 只依赖 `propext`。

**实际卓越推论也有独立句法路径**：`S5_great_imp_excellent` 先用 `E!x ∧ □E(x) → E!x ∧ E(x)`（`andElimLeft`/`andElimRight` + `T` + `andIntro`），再经 `exIntro`、`gen`、`exElim` 得到

```lean
theorem S5_moaGuardedExcellent_derivable :
    QDerivable .S5 [] (.imp possibleGreatGuarded guardedExcellent)
```

其中 `guardedExcellent := ∃x(E!x ∧ E(x))`，是 actualist `∃xE(x)` 的相对化。它同样经 `relativize` + `QDerivable.sound` 得到实际卓越推论。

**actualist 桥接**：

```lean
theorem ASat_iff_PSat_relativize (φ) :
    ∀ {w σ}, ASat F M w σ φ ↔ PSat F M w σ (relativize φ)

theorem S5_actualist_argument_valid (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) :
    ∀ w σ, ASat F M w σ moaActual
```

`S5_actualist_argument_valid` 的证明是：对 `relativize moaActual` 用 `QDerivable.sound`（在 `PSat` 下），再用 `ASat_iff_PSat_relativize` 搬回 `ASat`。于是 S5 的**实际论读法**论证在句法侧也闭合了：先证守卫版，再经相对化翻译回到原版。

实际卓越推论：

```lean
theorem S5_actualist_excellence_valid (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) :
    ∀ w σ, ASat F M w σ moaActualExcellent

theorem S5_actualist_possibleGreat_imp_actualExcellent (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) (w) (σ) :
    ASat F M w σ possibleGreatActual → ASat F M w σ actualExcellent
```

前者由 `S5_actualist_excellence_translation_derivable` 经可靠性 + relativization 得到；后者直接是它的应用。因此主结论和实际卓越推论现在都有句法推导路径。

### 3.5 Barcan 公式与域单调性

`Barcan.lean` 在 actualist 语义下证明：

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

其中：

- `DecreasingDomains F : ∀ w v, wRv → D(v) ⊆ D(w)`；
- `ExpandingDomains F : ∀ w v, wRv → D(w) ⊆ D(v)`；
- `ConstantDomains F := DecreasingDomains F ∧ ExpandingDomains F`。

反方向用单个一元谓词构造反例：BF 用“只在 (v, a) 为真”的谓词；CBF 用“只为存在对象、且排除 (v, a)”的谓词。`[Inhabited Pred]` 保证能取到谓词符号；`Pred` 为空时公式没有原子，对应关系不成立（文档已注明）。

**注意**：这里的对应是关于 **actualist 变域语义**的。Hilbert 系统本身使用 possibilist 量词（量词域为全体 `Being`），所以 BF/CBF 在 `PSat` 下自动有效；actualist 读法通过 `relativize` 接入。两者不是同一个语义层，报告里没有混为一谈。

### 3.6 S4 一阶反模型与不可证性

`Countermodel.lean`：

- 世界 `Fin 2`，`wRv := w ≤ v`（自反、传递）；
- 对象 `Fin 2`，`Exists w x := w = x`（`D(0)={0}`、`D(1)={1}`）；
- 唯一谓词 `E` 只在 `(1,1)` 为真；
- 于是 `0` 处 `◇∃x□E(x)` 真（世界 `1` 中对象 `1`），但 `∃x□E(x)` 假（`0` 中只有对象 `0`，而 `E(0,0)` 假）。

```lean
theorem PSat_refutes_moaGuarded
theorem PSat_refutes_moaActual
theorem ASat_refutes_moaActual
theorem S4_moaGuarded_not_derivable : ¬ QDerivable .S4 [] moaGuarded
theorem S4_moaActual_not_derivable  : ¬ QDerivable .S4 [] moaActual
theorem not_actualist_valid_S4
```

不可证性直接由 `QDerivable.sound` + 模型反驳得出；模型满足 `SeriousActualism`。注意这与命题层 `S4_MOA_not_derivable` 一致，但现在是**一阶层**的结论：S4 即使加上 BF/CBF 和严肃现实论，也推不出一阶论证。

### 3.7 与原语义主定理的桥接

`Bridge.lean` 把原 `Plantinga.Modal.QFrame` 映射到新的 `FO.Frame`/`FO.Model`，并证明：

```lean
theorem ASat_possibleGreatActual_iff
theorem ASat_greatExistsActual_iff
theorem ASat_actualExcellent_iff

theorem S5_possibleGreat_imp_greatExists_from_syntax [Inhabited Being] :
    PossibleGreat Q w → GreatExists Q w
```

最后一个定理说明：原 `S5_PossibleGreat_imp_GreatExists` 的语义结论，现在可以从新的句法推导 + 相对化 + 可靠性重新得到；因此新旧两层是相容的，不是两套互不相干的说法。`[Inhabited Being]` 仅用于桥接时选一个赋值函数 `Nat → Being`；原语义定理本身不需要这个假设。

---

## 4. 关键文件与定理速查

| 主题 | 文件 | 关键定理 |
|---|---|---|
| 命题层完全性 | `Modal/Completeness.lean` | `complete_of_valid`, `validIn_iff_derivable`, `complete_S5` |
| 命题层 canonical model | `Modal/Canonical.lean` | `mcs_truth_lemma`, `canonical_frameClass` |
| 命题层枚举 | `Modal/Enumeration.lean` | `pair_inj`, `Enumerable`, `Formula.instEnumerable` |
| 命题层框架对应 | `Modal/FrameCorrespondence.lean` | `TValid_iff_reflexive`, `fourValid_iff_transitive`, `fiveValid_iff_euclidean`, `fiveDualValid_iff_euclidean`, `BValid_iff_symmetric`, `BDualValid_iff_symmetric`, `DValid_iff_serial` |
| 一阶语法/替换 | `FirstOrder/Syntax.lean`, `Substitution.lean` | `freeFor`, `subst`, `freeFor_self`, `subst_self` |
| 一阶语义/替换引理 | `FirstOrder/Semantics.lean`, `SubstitutionSemantics.lean` | `ASat`, `PSat`, `Sat_subst` |
| 一阶 Hilbert | `FirstOrder/Hilbert.lean` | `QAxiom.sound`, `QDerivable.sound` |
| 相对化翻译 | `FirstOrder/Translation.lean` | `relativize`, `ASat_iff_PSat_relativize` |
| 一阶论证 | `FirstOrder/Argument.lean` | `S5_moaGuarded_derivable`, `S5_actualist_argument_valid`, `S5_actualist_possibleGreat_imp_greatExists`, `S5_actualist_possibleGreat_imp_actualExcellent` |
| 一阶实际卓越 | `FirstOrder/Argument.lean` | `S5_moaGuardedExcellent_derivable`, `S5_actualist_excellence_valid` |
| Barcan 对应 | `FirstOrder/Barcan.lean` | `bf_valid_iff_decreasingDomains`, `cbf_valid_iff_expandingDomains`, `constantDomains_iff_bf_and_cbf` |
| S4 一阶反模型 | `FirstOrder/Countermodel.lean` | `S4_moaGuarded_not_derivable`, `S4_moaActual_not_derivable` |
| 旧语义桥接 | `FirstOrder/Bridge.lean` | `ASat_possibleGreatActual_iff`, `S5_possibleGreat_imp_greatExists_from_syntax` |
| 上帝属性的简单展开 | `Modal/Perfections.lean`, `FirstOrder/Perfections.lean` | `Perfections.S5_PossibleGreat_imp_GreatExists`, `Perfections.S4_bare_MOA_invalid`, `S5_rich_actualist_argument_valid` |

---

## 5. 这证明了什么、没证明什么

### 已证明

1. **命题层**：九个正规模态系统的 Hilbert 系统对其框架类**可靠且完全**（countable Atom，universe 0）。
2. **框架对应**：T/4/5/5′/B/B′/D 的“公理模式有效”与相应框架条件**双向等价**。
3. **一阶系统**：给出含经典命题基础、量词公理、替换、Barcan/逆 Barcan、严肃现实论的 Hilbert 系统，并证明其**可靠性**。
4. **一阶论证**：S5 中句法推出守卫版论证和守卫版实际卓越推论；经相对化翻译，得到 actualist 读法下 S5 + 严肃现实论中论证**有效**，实际卓越推论也给出。
5. **一阶反例**：S4 即使加 BF/CBF 和严肃现实论，也推不出一阶论证；给出有限反模型。
6. **Barcan 对应**：在 actualist 变域语义下，BF ↔ 域沿可及关系收缩，CBF ↔ 域扩张，两者同时 ↔ 常域。
7. **与旧语义结果相容**：原 `S5_PossibleGreat_imp_GreatExists` 可由新句法路径重新推出。

### 未证明 / 边界

1. **一阶完全性未在工程内形式化**。当前只有一阶 Hilbert 系统的**可靠性**，没有 canonical/Henkin 完全性。命题层的完全性不能自动推广到一阶；一阶逻辑及带 Barcan/逆 Barcan 的常域量化模态逻辑的完备性是标准结果（Gödel 1929/1930；Kripke 1963；Hughes & Cresswell 1996；Fitting & Mendelsohn 1998），本项目按标准结果引用并明确它没有被 Lean 检查。注意本项目的 `QDerivable` 还含严肃现实论模式 `P(x) → E!x`，actualist 读法经 relativize 接入；针对这个具体系统的完全性对应没有逐条核对，因此这里是“作为标准背景并默认成立”，不是已完成核对。**这是“第一部分”中唯一没有闭合的主项**；后续决定不再补形式化证明，若将来要机器检查，则需要常元扩张、项模型、量词/替换的完备性等，是远大于本轮的工程。
2. **一阶语言较窄**：只有一元谓词、变量、存在谓词；没有函数符号、常元、等号、多元谓词。对 Plantinga 论证和 Barcan 对应足够，但不是完整的一阶模态逻辑。
3. **actualist 句法系统不是原生的**：Hilbert 系统是 possibilist 量词（常域）的；actualist 读法通过 `E!` 守卫的 relativization 接入。没有单独构造一个“actualist 量词 + 自由逻辑”的 Hilbert 系统。
4. **严肃现实论只作为原子谓词模式**：`P(x) → E!x`。原语义的 `SeriousActualism` 也是这个意思（对一元谓词 `MaxExc`）；没有对任意复合公式的强版本。
5. **论证前提未证明**：`◇∃x□E(x)` 仍是前提；S5 是否适合作为形而上学模态逻辑不在 Lean 证明范围内。Lean 证明的是条件性的形式有效性。

---

## 6. 复核方式

```powershell
cd C:\Users\hasee\Documents\deepseek-harness\default-workspace\plantinga-lean
lake build
.\verify.cmd
```

单独审计：

```powershell
lake env lean Audit.lean
```

或查看关键签名：

```powershell
lake env lean - <<'EOF'
import Plantinga
open Plantinga.Modal
open Plantinga.Modal.FO
#check complete_of_valid
#check validIn_iff_derivable
#check TValid_iff_reflexive
#check QDerivable.sound
#check S5_moaGuarded_derivable
#check S5_actualist_argument_valid
#check S4_moaActual_not_derivable
#check bf_valid_iff_decreasingDomains
EOF
```

（Windows 上直接运行 `Verify.ps1` 即可；它会 build、审计、扫描 `sorry`/`admit`、打印关键签名。）

---

## 7. 建议的下一步

按“把第一部分彻底闭合”的优先级：

1. **一阶完全性（已决定不做）**：原计划为 `QDerivable` 构造 Henkin/canonical 模型；后续决定把它作为标准结果引用，不在工程内形式化。若未来重启，仍需要扩展语言（常元或项）、处理量词规则与 `freeFor`、证明 `QDerivable` 与 `PSat` + `SeriousActualism` 的对应。详见 [REPORT.md](REPORT.md) §9.7。
2. **actualist 原生的句法系统**：把 `relativize` 从“翻译 + 语义桥”升级为两个系统之间的句法翻译/保守性定理；或直接用自由逻辑写 actualist Hilbert 系统。
3. **更忠实的 Plantinga 谓词（简单版已完成；富语义层部分完成）**：`Modal/Perfections.lean` 与 `FirstOrder/Perfections.lean` 已把 `MaxExc` 展开为全知/全能/道德完美三个原始谓词，并迁移旧结果（见 [REPORT.md](REPORT.md) §4.6）。`Modal/RichAttributes.lean` 进一步给出全知与道德完美的最小内部语义（§4.9）；全能选定核心 / 自由选择模型，实现于 `Modal/Omnipotence.lean`（见 `OMNIPOTENCE.md`），但它是独立的选定模型，完整的时间/历史/反事实语义与完整的知识/行动/道义分析仍开放；把“极大伟大”与“不可超越”区分开、加入模态实在论等假设也仍可继续。
4. **更多系统与对应**：S4.2、GL、K4、T5 等；把 BF/CBF 与模态系统组合成完整的 frame class 图景。
5. **翻译与语义选择**：前提的进一步解释、实际性/全局模态等读法、以及正/逆论证前提之间的取舍，均不在本工程形式化范围内。
