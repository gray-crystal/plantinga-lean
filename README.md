# Plantinga's Modal Ontological Argument in Lean 4

> **Overview:** [English](OVERVIEW.md) · [Chinese](OVERVIEW.zh-CN.md) — formal setup, translation choices, results, and boundaries.
>
> **Detailed report:** [REPORT.md](REPORT.md) (Chinese) · **Part 1:** [PART1.md](PART1.md) (Chinese) · **Part 3:** [PART3.md](PART3.md) (Chinese)
>
> **Chinese README:** [README.zh-CN.md](README.zh-CN.md)

> **Disclaimer:** This project is an attempt and may contain incomplete or imperfect parts. Readers are warmly invited to criticize and correct it.

**Abstract.** This project translates Alvin Plantinga's S5 modal ontological argument into Lean 4 and compares its formal validity across K, T, B, KB, S4, K5, KD45, S5, KB4, and ten further modal systems. It also develops Hilbert proof systems at the propositional and first-order levels, with corresponding soundness and completeness results.

**Scope.** This is a **translation and formalization** project. Its main goal is to express the argument's natural-language concepts, quantifiers, modalities, and unstated logical assumptions as completely and explicitly as possible in a formal language, and to make every step checkable by Lean. It does not aim to settle the philosophical merits of the argument; the deliverables are a translation specification, formal results, and a statement of boundaries. The documentation concentrates on logic.

**Current status.** Lean 4.36.0; `lake build` succeeds (82 jobs), and `.\verify.cmd` passes. There is no `sorry`/`admit` and no custom axiom; the audit shows only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The project depends only on Lean's core library and `Init`; the Lake manifest has no external packages.

The attribute layer now includes minimal semantic analyses of omniscience and moral perfection, together with the selected core / free-choice model of omnipotence. The main S5 results remain parametric in the attributes and do not depend on these independent semantic layers.

In chapter X of *The Nature of Necessity*, (43) identifies unsurpassable greatness with excellence in every world, and (44) entails the three attributes in one direction; the main definition and transfer theorem match this (42)–(45) combination. The earlier (34) uses a one-way condition on greatness. `TextualGreatness.lean` treats the weaker *God, Freedom, and Evil* reading with primitive greatness: it derives necessary excellence of the same witness and gives a countermodel for primitive greatness at the actual world. Its boxed attribute theorem also covers (31) of *God, Freedom, and Evil*. On a general S5 frame the boxes range over the accessible component.

`DivinePower.lean` interprets power, knowledge and morality on the same worlds. Its four-world model computes two agents’ abilities from their interventions and separates guarantee, weak actualization and possibility. The moral layer uses a Boolean language of action formulas: duties can require a disjunction of actions, prohibit a conjunction of actions, or be assigned propositional content. `DisjunctiveDuty.lean` tests a missed disjunctive duty; `DutyClosure.lean` tests a forbidden conjunction whose individual actions are each permitted. See [the joint semantics](OMNIPOTENCE.md).

## Quick start

From the project root:

```powershell
lake build
.\verify.cmd
```

`Verify.ps1` runs `lake build`; `lake env lean Audit.lean` (the `#print axioms` audit); a scan for `sorry`/`admit`; and prints key theorem signatures. On non-Windows platforms, `lake build` and `lake env lean Audit.lean` can be run directly.

There are no external package dependencies: the Lake manifest is empty apart from the local package, so a fresh clone needs only the Lean toolchain.

## Translation specification summary

The full natural-language-to-formal-language correspondence is in [OVERVIEW.md](OVERVIEW.md), [OVERVIEW.zh-CN.md](OVERVIEW.zh-CN.md), and [REPORT.md](REPORT.md) §1. The main correspondences are:

| Natural language | Lean representation | Note |
|---|---|---|
| maximal excellence | `MaxExc : World → Being → Prop` | A unary predicate parameter; the main results do not analyze its internal structure. Plantinga's explicit premise is that it entails omniscience, omnipotence, and moral perfection; the biconditional is a stronger optional reconstruction. |
| maximal greatness | `MaxGreat M w x := ∀ v, M.rel w v → MaxExc v x` | That is, `□MaxExc`; it is not the three attributes themselves, but maximal excellence combined with cross-world necessity. The quantifier ranges over worlds accessible from `w`. |
| God exists / a maximally great being exists | `GreatExists M w := ∃ x, Exists w x ∧ MaxGreat M w x` | A witness `x`; no proper name, uniqueness, personhood, etc. is encoded. |
| it is possible that a maximally great being exists | `PossibleGreat M w := ◇ (GreatExists M) w` | In the propositional skeleton this is the atom `G`. |
| a maximally excellent being actually exists | `ActualExcellent M w := ∃ x, Exists w x ∧ MaxExc w x` | The weaker form of the conclusion. |
| it is necessary that ... | `□`; the main reading is S5 | S5 is the equivalence-relation frame class; the comparison systems are in the tables below. |
| the necessity premise | `□(G → □G)` | A premise in the propositional skeleton; in the first-order definitional reading it is provable in S5/S4. |
| serious actualism | `SeriousActualism M := ∀ w x, MaxExc w x → Exists w x` | The three-attribute version imposes this componentwise. |
| omniscience, omnipotence, moral perfection | Simple layer: optional primitive predicates `Omniscient`, `Omnipotent`, `MorallyPerfect`; `RichAttributes`: internal semantics for omniscience and moral perfection, `Omnipotent` still a parameter; `Omnipotence`: the selected core / free-choice model | The text-near reading assumes `MaxExc → O ∧ P ∧ M`; the biconditional reading sets `MaxExc := O ∧ P ∧ M`. `RichAttributes` analyzes omniscience as "the epistemic relation includes the actual world + knowledge of every true proposition" (hence factive knowledge). Moral perfection fulfils every Boolean action formula obligatory in the ideal worlds plus explicitly assigned propositional duties; arbitrary non-action duties must be assigned. `Omnipotence` distinguishes `Omnipotent` from `CanGuarantee` and proves that the guarantee reading of I-omnipotence fails in a concrete model; see [OMNIPOTENCE.md](OMNIPOTENCE.md). |
| possible world | `World` and `rel` of a Kripke frame | A standard Kripke reconstruction of Plantinga's "possible worlds"; no claim of metaphysical identity is made. |

**Abstraction boundaries (important).**

- **"All possible worlds"** is read in the current semantics as all worlds accessible from the evaluation world. In a single universal S5 frame this is all worlds; in a general S5 frame it is the equivalence class of the evaluation world; in systems that do not require reflexivity it is not "all worlds". The project does not introduce a global modality or a separate actuality operator; "actual" is represented by the evaluation world `w`. `Plantinga/Modal/ActualInclusive.lean` studies one **local** variant: it adds the actual world to `MaxGreat` without changing `□`/`◇`. In reflexive frames the variant is pointwise equivalent; in `KB4` the possibility premise is equivalent and `◇G` makes the evaluation world locally reflexive, so the relevant results are unchanged. The constant-domain K5/KD45 positive result, however, fails in this variant. This variant is not a complete "all worlds" semantics and does not guarantee "actual existence ⇒ possibility" in non-reflexive frames (`QF_dead`); the K5/KD45 first-order comparison has accordingly moved to Appendix A of [REPORT.md](REPORT.md). A more thorough global reading would need to be recomputed and is not formalized here.
- **Attribute content.** The main results treat `MaxExc` as an uninterpreted predicate. Plantinga's explicit premise is one-way: maximal excellence entails omniscience, omnipotence, and moral perfection (*The Nature of Necessity*, (44)); the same passage also allows these conditions to be treated as consequences of a definition. The project therefore separates two simple readings: the text-near one-way reading (`Plantinga/Modal/AttributeEntailment.lean`, assuming only `MaxExc → O ∧ P ∧ M`) and the definitional/biconditional reading (`Plantinga/Modal/Perfections.lean`, taking `MaxExc := O ∧ P ∧ M`). Both simple readings treat the three attributes as primitive predicates. `Plantinga/Modal/RichAttributes.lean` further analyzes two of them without changing the main line: omniscience by "the epistemic relation includes the actual world + knowledge of every true proposition" (hence factive knowledge), and moral perfection through deontic action formulas plus assigned propositional duties. The closed action language includes disjunctions and conjunctions of actions, so it catches both missed disjunctive duties and forbidden conjunctions. The selected core / free-choice model of omnipotence is implemented in `Plantinga/Modal/Omnipotence.lean`: it distinguishes "possible" from "can guarantee", but `CanGuarantee` is not the definition of `Omnipotent`; in the main line `Omnipotent` remains a primitive parameter. The object language still has only one predicate symbol. Maximal greatness is not the three attributes themselves; even under the biconditional, the three attributes holding at the actual world do not yield `◇G` (`QF_iffAttrs`), so `◇G` remains an independent modal premise. For the Cantor-style limitation on omniscience, see REPORT §4.9 and the Plantinga–Grim exchange; for the rejection of I-omnipotence, see the same section and Plantinga's reply to the Basingers cited in [OMNIPOTENCE.md](OMNIPOTENCE.md).
- **The rest of the natural language.** The project does not formalize Plantinga's entire metaphysics, the free-will defense, other arguments for God's existence, or the proper-namehood, uniqueness, personhood, or agency of "God". It formalizes the modal argument skeleton in its standard reconstruction together with its explicit semantic assumptions.

## Results at a glance

Let `G` mean "a maximally great being exists", `P1 = ◇G`, and `P2 = □(G → □G)`.

### Propositional layer

| System | Frame condition | `◇□G→□G` | `◇□G→G` | `P1,P2→□G` | `P1,P2→G` |
|---|---|---|---|---|---|
| K | none | ✗ | ✗ | ✗ | ✗ |
| T | reflexive | ✗ | ✗ | ✗ | ✗ |
| KB | symmetric | ✗ | ✓ | ✗ | ✓ |
| B | reflexive + symmetric | ✗ | ✓ | ✓ | ✓ |
| S4 | reflexive + transitive | ✗ | ✗ | ✗ | ✗ |
| K5 | Euclidean | ✓ | ✗ | ✓ | ✗ |
| KD45 | serial + transitive + Euclidean | ✓ | ✗ | ✓ | ✗ |
| S5 | equivalence relation | ✓ | ✓ | ✓ | ✓ |
| KB4 | symmetric + transitive | ✓ | ✓ | ✓ | ✓ |

Every ✓ has a Lean theorem; every ✗ has a finite countermodel (`Countermodels.lean`).

### Equivalences under the necessity premise

With `P2 := □(G → □G)`:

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

Thus:

- In **S5 and B**, assuming `P2`, `◇G`, `G`, and `□G` are equivalent.
- In **T and S4**, assuming `P2`, only `G ↔ □G` holds; `◇G ↔ G` fails (`not_valid_S4_MOA`, `not_valid_T_MOA`).
- This does not mean `P2` can be omitted; it shows that once `P2` is accepted, the distance between the possibility premise and the conclusion has already been closed at the propositional level. The burden of the argument lies in the acceptability of `P2` and `◇G`.

### First-order layer

Under S5 frames and serious actualism:

```lean
theorem S5_PossibleGreat_imp_GreatExists :
    PossibleGreat M w₀ → GreatExists M w₀
theorem S5_PossibleGreat_imp_ActualExcellent :
    PossibleGreat M w₀ → ActualExcellent M w₀
```

`GreatExists` and `ActualExcellent` are defined in the table above. The necessity premise `□(GreatExists → □GreatExists)` is a theorem in both S5 and S4 (`S5_necessity_premise`, `S4_necessity_premise`).

First-order semantic comparison:

| Semantic assumptions | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | Basis |
|---|---|---|---|
| S5, constant or varying domains, + SA | ✓ | ✓ | main theorems |
| S5, varying domains, no SA | ✗ | ✗ | `QF_varyS5` |
| B, constant domains, + SA, bare premise | ✗ | ✓ | `QF_b` |
| B, with the necessity premise | ✓ | ✓ | `B_MOA_from_necessity`, etc. |
| S4/T/K, constant domains, + SA | ✗ | ✗ | `QF_rt` |

The K5/KD45 family (constant and varying domains) is not included in the main first-order table: its constant-domain positive result depends on the accessible-world reading, and the local actual-inclusive variant is not a complete alternative semantics. Models and limitations are in Appendix A of [REPORT.md](REPORT.md).

### First-order layer: equivalences and assumption redundancy

In S5 + SA, `P2` is a theorem for `GreatExists`; hence:

```lean
S5_PossibleGreat_iff_GreatExists : PossibleGreat ↔ GreatExists
S5_GreatExists_iff_box           : GreatExists ↔ □GreatExists
S5_PossibleGreat_iff_box         : PossibleGreat ↔ □GreatExists
```

In B, assuming `P2` explicitly, the same equivalences hold:

```lean
B_PossibleGreat_iff_GreatExists_of_necessity
B_GreatExists_iff_box_of_necessity
B_PossibleGreat_iff_box_of_necessity
```

In S4 + SA only `GreatExists ↔ □GreatExists` holds (`S4_GreatExists_iff_box`); `PossibleGreat → GreatExists` fails.

An assumption audit yields two sharper sufficient conditions:

```lean
KB4_PossibleGreat_imp_GreatExists    -- the proof does not invoke T; but ◇G makes the evaluation world locally reflexive (KB4_possible_world_refl)
KB_PossibleGreat_imp_ActualExcellent -- symmetry + SA suffice for actual excellence; no reflexivity of the evaluation world is needed here
```

In `KB4`, `◇G` gives `w R v`; symmetry and transitivity then give `w R w`. So "the proof does not use the T axiom" does not mean "the premise world may be non-reflexive". `KB`'s `ActualExcellent` is the genuinely symmetry-only weakening. This does not change the S5/B/S4 comparison table, but it makes precise which frame conditions each conclusion actually requires.

### Non-vacuity checks

`Plantinga/Modal/Nonvacuity.lean` supplies small concrete models showing that the frame classes and assumptions are not empty:

```lean
F_top_frameClass   -- a two-world universal frame satisfies all nine core systems
F_top_extFrameClass -- the same frame satisfies nine extensions (all except GL)
F_gl_GLFrame       -- a two-world transitive, irreflexive, ranked GL frame
S5_premises_satisfiable -- P1 and P2 hold together in one S5 model
QTop_frameClass    -- a two-world, nonempty-domain, everywhere-MaxExc QFrame satisfying all core systems
QTop_seriousActualism, QTop_possibleGreat, QTop_greatExists, QTop_actualExcellent
S5_firstOrder_assumptions_consistent -- the S5 hypotheses and PossibleGreat are jointly satisfiable (constant domain)
QVary_not_constantDomain           -- a two-world S5 model whose domain genuinely varies
S5_varyingDomain_assumptions_consistent -- the same hypotheses and positive conclusion are satisfiable in a varying-domain S5 model
```

`QTop` has a constant domain, so serious actualism holds automatically; `QVary` is the genuine varying-domain check. These checks establish only consistency/non-emptiness of the hypotheses, not that the natural-language concepts have been faithfully expressed; fidelity is the responsibility of the translation specification above.

### Reading sensitivity (non-main; see REPORT Appendix A)

`Plantinga/Modal/ActualInclusive.lean` tests only a local variant: it adds the evaluation world to `MaxGreat` while leaving `□`/`◇` **unchanged**. It shows that the constant-domain K5/KD45 positive result is reading-dependent, but it is **not** a complete "all worlds" semantics: in the non-reflexive dead-end `QF_dead`, `GreatExistsIncl` holds while `PossibleGreatIncl` fails (`greatExistsIncl_not_imp_possibleGreatIncl`), so it does not guarantee "actual existence ⇒ possibility". The K5/KD45 first-order comparison is therefore removed from the main table; full models, counterexamples, and limitations are in Appendix A of [REPORT.md](REPORT.md).

### Ten extension systems

`MOA = (◇G ∧ □(G→□G)) → G`, `MOABox = (◇G ∧ □(G→□G)) → □G`:

| System | Frame condition | `◇□G→□G` | `◇□G→G` | `MOABox` | `MOA` |
|---|---|---|---|---|---|
| S4.2 | reflexive, transitive, directed | ✗ | ✗ | ✗ | ✗ |
| S4.3 | reflexive, transitive, weakly connected | ✗ | ✗ | ✗ | ✗ |
| K4 | transitive | ✗ | ✗ | ✗ | ✗ |
| K4.2 | transitive, directed | ✗ | ✗ | ✗ | ✗ |
| K4.3 | transitive, weakly connected | ✗ | ✗ | ✗ | ✗ |
| KD | serial | ✗ | ✗ | ✗ | ✗ |
| KD4 | serial, transitive | ✗ | ✗ | ✗ | ✗ |
| KD5 | serial, Euclidean | ✓ | ✗ | ✓ | ✗ |
| K45 | transitive, Euclidean | ✓ | ✗ | ✓ | ✗ |
| GL | transitive, irreflexive, ranked | ✗ | ✗ | ✗ | ✗ |

The main point: convergence/linearity in S4.2/S4.3 cannot replace the symmetry layer; K45/KD5 yield necessity only; GL fails both. Adding symmetry to S4.2/S4.3, or reflexivity to K45/KD5, returns S5. Extensions are propositional only; countermodels and theorems are in [PART3.md](PART3.md).

### Reverse argument

Let `RMOA = (◇¬G ∧ □(G→□G)) → ¬G`, `RMOABox = (◇¬G ∧ □(G→□G)) → □¬G`.

- S5 validates both the positive argument and the reverse argument.
- The minimal asymmetry already appears in T: T validates `RMOA` (`valid_T_RMOA`) but not `MOA` (`not_valid_T_MOA`).
- S4 likewise validates `RMOA` but not `MOA`, and does not validate `RMOABox`.
- In S5, given `P2`, `◇G` and `◇¬G` cannot both hold (`S5_incompatible_possibilities`).

These are formal-logical facts; the project does not adjudicate which possibility premise should be accepted.

## Proof theory and completeness

- Nine core propositional systems: Hilbert soundness and completeness (`complete_of_valid`, `validIn_iff_derivable`, requiring `[Enumerable Atom]`).
- Nine of the ten extension systems (all except GL): Hilbert soundness and completeness (`complete_ext_of_valid`, `S ≠ GL`); K45 and KD5 have syntactic derivations of `MOABox`.
- First-order layer: `QDerivable` is sound; the S5 first-order argument has syntactic derivations (`S5_moaGuarded_derivable`, `S5_actualist_argument_translation_derivable`); S4 first-order non-derivability follows from countermodel + soundness.
- **First-order completeness** is a standard mathematical result (Gödel 1929/1930; Kripke 1963; Hughes & Cresswell 1996; Fitting & Mendelsohn 1998) but is **not formalized in Lean here**; it is cited as a standard result, not added as an axiom and not assumed through `sorry`.
- **GL**: the project proves soundness, finite countermodels, validity of Löb on `GLFrame`, and non-derivability; it does not prove GL completeness (GL is non-canonical, and the standard finite-model completeness argument is not developed here). This is a scope limitation.
- **GL frame class**: `GLFrame` uses a ranked subclass; its relationship to the standard "transitive, irreflexive, conversely well-founded" frame class is not proved here. The countermodel results hold on this subclass.

## Conventions and boundaries

- `B` means **reflexive + symmetric** frames; `KB` means symmetric only; `KB4` means symmetric + transitive. Naming varies in the literature; `FrameClass` is authoritative here.
- The first-order layer has two complementary tracks: semantic embedding in `Modal/Quantified.lean`, and deep-embedding syntax + Hilbert system in `FirstOrder/`. The latter uses possibilist quantifiers + `E!`, with the actualist reading connected through `relativize`; `Bridge.lean` connects the two tracks.
- The theorems are conditional: `frame conditions → semantic assumptions → premises → conclusion`. The project does not prove the possibility premise `◇∃x MaxGreat(x)`, nor that S5 is the unique or correct modal logic for metaphysical modality; these are not Lean theorems.
- Attribute formalization: the main results treat `MaxExc` as a predicate parameter; the three-attribute expansion has one-way (text-near) and biconditional (definitional) optional readings. `RichAttributes.lean` adds internal semantics for omniscience and moral perfection; the selected core / free-choice model of omnipotence is in `Omnipotence.lean`, while `Omnipotent` remains a parameter in the main line. See [OMNIPOTENCE.md](OMNIPOTENCE.md) and [REPORT.md](REPORT.md) §4.6, §4.9, §7.5.
- The first-order language has only unary predicates, variables, `E!`, quantifiers, and `□`; no function symbols, constants, equality, or n-ary predicates. This covers the target argument and Barcan correspondences but is not full first-order modal logic.
- There is no native actualist Hilbert system; the actualist reading is handled by translation into the possibilist system.
- There is no formalized "actual world operator"; the actual world is the evaluation point.

## File map

```text
Plantinga.lean                          -- imports all modules
Audit.lean                              -- #print axioms audit
Verify.ps1 / verify.cmd                 -- build + audit + sorry scan + key signatures
OMNIPOTENCE.md                          -- selected omnipotence route (core / free choice) and implementation notes
Plantinga/Modal/
  Syntax.lean                           -- propositional modal syntax
  Semantics.lean                        -- Kripke semantics and validity
  Frames.lean                           -- systems, frame conditions, axiom soundness
  Propositional.lean                    -- S5 main theorem, system comparison, P2 equivalences
  Countermodels.lean                    -- finite propositional countermodels
  Quantified.lean                       -- first-order semantic embedding, S5 main theorems, equivalences, KB/KB4 weakenings
  DeepQuantified.lean                   -- deep embedding of first-order modal formulas and formula-level S5 theorems
  QuantifiedCountermodels.lean          -- first-order countermodels
  ActualInclusive.lean                  -- non-main: actual-inclusive local diagnostic (REPORT Appendix A)
  Perfections.lean                      -- definitional/biconditional reading: three-attribute unpacking and transfer
  AttributeEntailment.lean              -- text-near one-way reading: MaxExc → O∧P∧M, countermodels, model separation
  RichAttributes.lean                   -- internal semantics for omniscience and moral perfection; S5 transfer, models, counterexamples
  Omnipotence.lean                      -- selected omnipotence model: core / free choice, Possible / CanGuarantee / I_Omnipotent
  DivinePower.lean                      -- joint S5 model interpreting power, knowledge, and morality on the same worlds
  DisjunctiveDuty.lean                  -- counterexample: a missed "do a or b" duty under single-action checks
  DutyClosure.lean                      -- closure test: each of two actions permitted, but doing both forbidden
  TextualGreatness.lean                 -- weak GF&E reading (primitive greatness) and its S5 consequences/countermodel
  Hilbert.lean                          -- Hilbert proof system, soundness, S5 syntactic derivation
  FrameCorrespondence.lean              -- axioms ↔ frame conditions (converse direction)
  Enumeration.lean                      -- formula enumeration (Enumerable)
  Canonical.lean                        -- maximal consistent sets, canonical model, truth lemma
  Completeness.lean                     -- completeness for the nine systems
  Reverse.lean                          -- reverse argument, symmetry/asymmetry
  Extensions.lean                       -- ten extension systems and their semantics
  ExtHilbert.lean                       -- Hilbert axioms and soundness for extensions
  ExtCanonical.lean                     -- canonical models and truth lemmas for extensions
  ExtCompleteness.lean                  -- completeness for nine canonical extensions
  Nonvacuity.lean                       -- inhabited frames and S5 assumption consistency models
Plantinga/FirstOrder/
  Syntax.lean                           -- first-order modal syntax (unary predicates, E!, ∀, ∃)
  Substitution.lean                     -- freeIn/freeFor/subst and syntactic lemmas
  Semantics.lean                        -- ASat/PSat, SeriousActualism, assignment update
  SubstitutionSemantics.lean            -- semantic substitution lemma Sat_subst
  Hilbert.lean                          -- first-order Hilbert system, soundness
  Translation.lean                      -- actualist → possibilist relativize translation
  Argument.lean                         -- first-order argument, S5 syntactic derivations, actualist corollaries
  Barcan.lean                           -- Barcan/converse Barcan and domain monotonicity correspondence
  Countermodel.lean                     -- S4 first-order countermodel and non-derivability
  Bridge.lean                           -- bridge to the original Quantified.lean semantics
  Perfections.lean                      -- object-language actualist argument under the rich three-attribute reading
  Alpha.lean                            -- unimported alpha-conversion experiment, kept for possible future completeness work
```

## Key theorems

### Propositional layer and equivalences

```lean
valid_S5_MOA, valid_S5_MOABox
valid_S5_P2_equivalences, valid_B_P2_equivalences
valid_S4_P2_g_iff_box, valid_T_P2_g_iff_box
```

### First-order layer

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
KB4_possible_world_refl                     -- in KB4, ◇G makes the evaluation world locally reflexive
S5_QPossibleGreat_imp_QGreatExists          -- DeepQuantified
```

### Hilbert systems, completeness, Barcan

```lean
complete_of_valid, validIn_iff_derivable
complete_ext_of_valid, extValid_iff_derivable
S5_MOA_derivable_formula, S4_MOA_not_derivable
QDerivable.sound
S5_moaGuarded_derivable, S5_actualist_argument_translation_derivable
bf_valid_iff_decreasingDomains, cbf_valid_iff_expandingDomains,
constantDomains_iff_bf_and_cbf
```

### Attribute expansion (optional technical variants)

```lean
Plantinga.Modal.Perfections.S5_PossibleGreat_imp_GreatExists
Plantinga.Modal.Attributes.S5_PossibleGreat_imp_actualAttributes
Plantinga.Modal.Attributes.S5_PossibleGreat_imp_boxAttributes
Plantinga.Modal.Attributes.QF_attrs_not_PossibleGreat
Plantinga.Modal.Attributes.QF_iffAttrs_not_PossibleGreat
Plantinga.Modal.FO.S5_rich_actualist_argument_valid
```

The distinction between the one-way and biconditional readings is in [REPORT.md](REPORT.md) §4.6; the simple/rich boundary is in §7.5.

### Internal attribute semantics (omniscience, moral perfection, omnipotence)

```lean
Plantinga.Modal.RichAttributes.omniscient_knows_iff_true
Plantinga.Modal.RichAttributes.omniscient_cell_eq          -- epistemic collapse
Plantinga.Modal.RichAttributes.morallyPerfect_no_forbidden_action
Plantinga.Modal.RichAttributes.morallyPerfect_iff_fulfilsObligations
Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_actualAttributes
Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_boxAttributes
Plantinga.Modal.RichAttributes.S5_rich_assumptions_consistent
Plantinga.Modal.RichAttributes.QF_notOmni_not_omniscient
Plantinga.Modal.RichAttributes.QF_notMoral_not_morallyPerfect
Plantinga.Modal.RichAttributes.DutyClosure.closure_catches_conjunctive_prohibition

-- selected core / free-choice model of omnipotence
Plantinga.Modal.Omnipotence.CoreChoiceModel.Omnipotent
Plantinga.Modal.Omnipotence.CoreChoiceModel.CanGuarantee
Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent
Plantinga.Modal.Omnipotence.CoreChoiceModel.canGuarantee_imp_possible
Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent_imp_Omnipotent
Plantinga.Modal.Omnipotence.boolModel_omnipotent_and_not_I_Omnipotent
Plantinga.Modal.Omnipotence.omnipotent_not_imp_I_Omnipotent
```

See [REPORT.md](REPORT.md) §4.9 and [OMNIPOTENCE.md](OMNIPOTENCE.md).

## References

- Alvin Plantinga, *The Nature of Necessity*, Oxford University Press, 1974.
- Alvin Plantinga, *God, Freedom, and Evil*, Harper & Row, 1974; reprint Eerdmans, 1977.
- Graham Oppy, "Ontological Arguments," *The Stanford Encyclopedia of Philosophy*, §8 (Modal), <https://plato.stanford.edu/entries/ontological-arguments/>.
- Kurt Gödel, "Die Vollständigkeit der Axiome des logischen Funktionenkalküls," *Monatshefte für Mathematik und Physik* 37 (1930), 349–360.
- Saul A. Kripke, "Semantical Analysis of Modal Logic I: Normal Modal Propositional Calculi," *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 9 (1963), 67–96.
- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996.
- Melvin Fitting and Richard L. Mendelsohn, *First-Order Modal Logic*, Kluwer, 1998.
- Patrick Blackburn, Maarten de Rijke, and Yde Venema, *Modal Logic*, Cambridge University Press, 2001.
- George Boolos, *The Logic of Provability*, Cambridge University Press, 1993.
- Christoph Benzmüller and Bruno Woltzenlogel Paleo, "Gödel's God in Isabelle/HOL," *Archive of Formal Proofs*, 2013, <https://www.isa-afp.org/entries/GoedelGod.shtml>.
- Christoph Benzmüller, Leon Weber, and Bruno Woltzenlogel Paleo, "Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy," *Logica Universalis* 11 (2017), 139–151, <https://doi.org/10.1007/s11787-017-0160-9>.
- John Rushby, "Mechanized Analysis of Anselm's Modal Ontological Argument," *International Journal for Philosophy of Religion* 89 (2021), 135–152, <https://doi.org/10.1007/s11153-020-09768-6>.
- Peter Fritz, Tien-Chun Lo, and Joseph C. Schmid, "Symmetry lost: A modal ontological argument for atheism?," *Noûs* 60(2) (2026), 313–327, <https://doi.org/10.1111/nous.70009>.
- Kenneth L. Pearce and Ted Poston, "Metaphysical symmetry and the modal ontological argument," *Religious Studies* (2026), 1–13, <https://doi.org/10.1017/S0034412526101905>.
- Peter van Inwagen, "Some Remarks on the Modal Ontological Argument," *Philo* 12(2) (2009), 217–227, <https://doi.org/10.5840/philo200912215>.
- Alvin Plantinga, "Reply to the Basingers on Divine Omnipotence," *Process Studies* 11(1) (1981), 25–29.
- Alvin Plantinga, "Divine Knowledge," in C. S. Evans and M. Westphal (eds.), *Christian Perspectives on Religious Knowledge*, Eerdmans, 1993, pp. 40–65.
- Alvin Plantinga and Patrick Grim, "Truth, Omniscience, and Cantorian Arguments: An Exchange," *Philosophical Studies* 71 (1993), 267–306.
- Edward R. Wierenga, *The Nature of God: An Inquiry into Divine Attributes*, Cornell University Press, 1989.
- Edward R. Wierenga, "Omniscience," *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/omniscience/>.
- Joshua Hoffman and Gary S. Rosenkrantz, "Omnipotence," *The Stanford Encyclopedia of Philosophy* (Summer 2026 Edition), <https://plato.stanford.edu/archives/sum2026/entries/omnipotence/>.
- Mark C. Murphy, "Perfect Goodness," *The Stanford Encyclopedia of Philosophy* (Summer 2025 Edition), <https://plato.stanford.edu/archives/sum2025/entries/perfect-goodness/>.
- jamesj64, `lean-modal-logic`, <https://github.com/jamesj64/lean-modal-logic>.
- Bulhwi Cha, `lean-notes`, <https://git.sr.ht/~chabulhwi/lean-notes>.
- Lean 4 documentation and theorem prover, <https://lean-lang.org/>.

For the fuller translation specification, technical details, and countermodel tables, see [REPORT.md](REPORT.md) (Chinese); for Part 1 (propositional completeness, frame correspondence, first-order Hilbert and Barcan), see [PART1.md](PART1.md); for Part 3 (further modal systems), see [PART3.md](PART3.md).
