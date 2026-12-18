# Plantinga's Modal Ontological Argument in Lean 4

**A formal translation: scope, translation choices, results, and boundaries**

> **Chinese version:** [OVERVIEW.zh-CN.md](OVERVIEW.zh-CN.md)

> **Disclaimer:** This project is an attempt and may contain incomplete or imperfect parts; readers are warmly invited to criticize and correct it.

In chapter X of *The Nature of Necessity*, (43) identifies unsurpassable greatness with excellence in every world, and (44) entails the three attributes in one direction. The main definition and transfer theorem match the (42)–(45) combination: greatness is unpacked by (43), while attribute entailment is one-way as in (44). The earlier (34) uses a one-way condition on greatness. `TextualGreatness.lean` treats the weaker *God, Freedom, and Evil* reading with primitive greatness: it derives necessary excellence of the same witness and gives a countermodel for primitive greatness at the actual world. Its boxed attribute theorem also covers (31) of *God, Freedom, and Evil*. On a general S5 frame the boxes range over the accessible component.

`DivinePower.lean` interprets power, knowledge and morality on the same worlds. Its four-world model computes two agents’ abilities from their interventions and separates guarantee, weak actualization and possibility. The moral layer uses a Boolean language of action formulas: it covers disjunctive duties, prohibitions of conjunctions, and propositional duties assigned to the agent. See [the joint semantics](OMNIPOTENCE.md), `DisjunctiveDuty.lean`, and `DutyClosure.lean`.

## 1. Scope and purpose

This project translates Alvin Plantinga's S5 modal ontological argument into Lean 4 and checks its formal validity in a family of normal modal systems. The primary goal is a **faithful formal translation**: making the natural-language concepts, quantifiers, modalities, and assumptions of the argument explicit, and checking the resulting reasoning step by step.

The project is not an attempt to settle the philosophical merits of the argument. Formal validity is a conditional matter: the Lean theorems state what follows from which frame conditions and semantic assumptions. The truth of the possibility premise, the choice of a modal logic for metaphysical modality, and the broader interpretation of the formal vocabulary are outside the mathematical claims proved here. The documentation therefore concentrates on logic, definitions, proofs, countermodels, and the adequacy of the translation.

The textual starting point is Plantinga's presentation in *The Nature of Necessity* (1974) and *God, Freedom, and Evil* (Harper & Row, 1974; Eerdmans reprint 1977). The formal skeleton follows the standard reconstruction in the *Stanford Encyclopedia of Philosophy* ("Ontological Arguments", §8). We will be explicit about what that reconstruction retains and what it abstracts away.

## 2. What is translated

### 2.1 Translation table

| Natural-language item | Lean representation | Translation note |
|---|---|---|
| maximally excellent | `MaxExc : World → Being → Prop` | A free unary predicate in the main development. Its internal analysis is not part of the core translation. Plantinga's explicit premise is that it entails omniscience, omnipotence, and moral perfection; the biconditional is a stronger optional reconstruction. |
| maximally great | `MaxGreat M w x := ∀ v, M.rel w v → MaxExc v x` | "maximally excellent in every possible world" is translated by `□MaxExc`; it is not the three attributes themselves, but maximal excellence plus cross-world necessity; the quantifier ranges over worlds accessible from `w`. |
| God exists / a maximally great being exists | `GreatExists M w := ∃ x, M.Exists w x ∧ MaxGreat M w x` | A witness `x` existing at `w`; no proper name, uniqueness, personhood, or definite description is encoded. |
| it is possible that a maximally great being exists | `PossibleGreat M w := ◇ (GreatExists M) w` | In the propositional skeleton this is the atom `G` under `◇`. |
| a maximally excellent being actually exists | `ActualExcellent M w := ∃ x, M.Exists w x ∧ MaxExc M w x` | The weaker actual-existence conclusion. |
| it is necessary that ... | `□` | Main reading: S5. Weaker and alternative systems are compared separately. |
| the necessity premise | `□(G → □G)` | An explicit premise in the atomic/propositional reading; in the first-order definitional reading it is derivable in S5 and S4 under serious actualism. |
| serious actualism | `SeriousActualism M := ∀ w x, M.MaxExc w x → M.Exists w x` | An object has a property only where it exists. The three-attribute variant imposes this componentwise. |
| possible world | `M.World` with accessibility `M.rel` | A Kripke world. Plantinga's possible worlds are maximal possible states of affairs; the Kripke frame is the standard modal-logic abstraction used for the argument's modal structure. |
| all possible worlds | worlds accessible from the evaluation world | In a universal one-cluster S5 frame this is all worlds; in a general S5 frame it is the equivalence class of `w`; in systems that do not require reflexivity it is not all worlds. See §2.2. |
| the actual world | the evaluation world `w` | There is no separate actuality operator or designated actual-world constant in the language. |
| omniscience, omnipotence, moral perfection | simple layer: primitive predicates `Omniscient`, `Omnipotent`, `MorallyPerfect`; `RichAttributes`: internal semantics for omniscience and moral perfection, `Omnipotent` still a parameter; `Omnipotence`: selected core / free-choice model | The text-near reading assumes only `MaxExc → O ∧ P ∧ M`; the definitional reading sets `MaxExc := O ∧ P ∧ M`. `RichAttributes.lean` separately gives a centred-knowledge/all-truths semantics for omniscience (hence factive knowledge) and deontic-action semantics for moral perfection; `Omnipotence` separates `Omnipotent` from `CanGuarantee`; see [OMNIPOTENCE.md](OMNIPOTENCE.md). |

### 2.2 Translation choices and idealizations

The following decisions are load-bearing and are therefore stated explicitly.

1. **Kripke semantics for possible worlds.** The project uses Kripke frames rather than Plantinga's possible worlds as maximal consistent states of affairs. The accessibility relation is kept as a parameter, and the modal systems are distinguished by frame conditions. This is a standard translation of the modal argument's structure, not a claim that possible worlds are literally Kripke worlds.
2. **Accessible worlds versus all worlds.** `MaxGreat` and `□` quantify over worlds accessible from the evaluation world. In S5, reflexivity, symmetry, and transitivity make the accessibility relation an equivalence relation, but a general S5 frame may have several equivalence classes. If "all possible worlds" is read as all worlds of a single universal cluster, that is a special case. `Modal/ActualInclusive.lean` studies one *local* diagnostic: maximal greatness also requires maximal excellence at the evaluation world (`MaxGreatIncl`), while `□` and `◇` keep their ordinary meaning. It agrees with the main reading for the relevant conclusions in reflexive systems and in `KB4`, but it is **not** a complete "all worlds" semantics: `◇` is unchanged, so a non-reflexive dead-end world can satisfy `GreatExistsIncl` while failing `PossibleGreatIncl` (`QF_dead`). It is used only to expose the reading-dependence of the constant-domain K5/KD45 positive result; those first-order rows have moved to Appendix A of [REPORT.md](REPORT.md). A full global/universal-modality semantics is not formalized and would require a separate construction.
3. **Actual existence and actualist quantification.** Quantifiers range over objects existing at the world of evaluation: `∃ x` in `GreatExists` and `ActualExcellent` is the actualist reading. The first-order Hilbert system uses possibilist quantifiers plus the existence predicate `E!`; actualist quantifiers are recovered through the translation `relativize`.
4. **Serious actualism.** The schema `MaxExc(w,x) → Exists(w,x)` is an explicit assumption, not a definitional consequence. Without it, even S5 can fail in varying-domain semantics (`QF_varyS5`). In the simple attribute version, serious actualism is imposed separately on each of the three predicates.
5. **Atomic `G` versus the definitional reading.** The propositional argument treats `G` as an atom, so `P2 := □(G → □G)` is an additional premise. In the first-order definitional reading, `G` is `GreatExists = ∃x(Exists(x) ∧ □MaxExc(x))`, and under serious actualism `GreatExists → □GreatExists` is already a theorem of S5 and S4. The two readings are formalized separately and not identified.
6. **Attribute content and the two attribute readings.** The main results are parametric in `MaxExc`: replacing the predicate by another unary predicate yields the same logical pattern. Plantinga's explicit premise is one-way, `MaxExc → O ∧ P ∧ M` (*The Nature of Necessity*, (44)), although the same passage allows these conditions to be treated as consequences of a definition. `AttributeEntailment.lean` formalizes the text-near one-way reading; `Perfections.lean` formalizes the stronger definitional/biconditional reading `MaxExc := O ∧ P ∧ M`. Neither simple layer analyzes the internal content of the attributes. `RichAttributes.lean` adds a separate layer with minimal factive-knowledge semantics for omniscience (and the resulting epistemic collapse) and deontic-action semantics for moral perfection; the selected core / free-choice model of omnipotence is implemented in `Omnipotence.lean`, see §4.9, while the main line still treats `Omnipotent` as a parameter. None introduces three predicates into the object language. **Maximal greatness is not the three attributes themselves**: `MaxGreat = □MaxExc`. Under the one-way reading, the perfections do not guarantee maximal excellence (`QF_attrs`); even under the biconditional, the perfections' actually holding at a world does not yield `◇G` (`QF_iffAttrs`). `◇G` remains an independent modal premise.
7. **What "God" is not.** The formalization quantifies over an object satisfying a predicate; it does not encode a proper name, necessary uniqueness, personhood, agency, or a definite description. Results should be read at this level of abstraction.

### 2.3 Adequacy criteria and non-vacuity checks

For this project, a translation is adequate at a given stage if:

- each premise and conclusion of the target argument is represented by an explicit formula;
- the semantic assumptions needed for each theorem (frame conditions, domain behaviour, serious actualism, existence predicate) appear as explicit Lean hypotheses rather than being hidden in notation;
- both positive results and negative results are supported by proofs or finite countermodels;
- the aspects of the natural language that are not represented are listed (see §2.2 and §6).

This is a specification-fidelity argument, not something that Lean can check automatically. In addition, the project provides **non-vacuity checks** in `Nonvacuity.lean`: a two-world universal frame satisfies all systems except GL; a two-world ranked frame satisfies GL; a two-world first-order model with a nonempty domain satisfies S5, serious actualism, possible greatness, great existence, and actual excellence. These checks establish that the hypotheses are consistent and the frame classes nonempty. They do not by themselves establish that the predicates express the intended natural-language notions; that remains the responsibility of the translation specification.

## 3. Formal architecture

### 3.1 Propositional layer

Formulas are a deep embedding with atoms, falsity, implication, and `□`; `◇`, conjunction, disjunction, and biconditional are defined. A frame is a type of worlds with an accessibility relation; a model assigns atoms to worlds. Satisfaction is standard Kripke satisfaction:

```lean
def Sat (M : Model F Atom) (w : F.World) : Formula Atom → Prop
  | .atom a => M.val a w
  | .falsum => False
  | .imp φ ψ => Sat M w φ → Sat M w ψ
  | .box φ => ∀ v, F.rel w v → Sat M v φ
```

The core systems are K, T, B, KB, S4, K5, KD45, S5, and KB4, with the frame conditions listed in §4. Note that `B` here means reflexive and symmetric frames, whereas `KB` means symmetric frames without reflexivity.

### 3.2 First-order layer: two complementary tracks

**Semantic embedding (`Modal/Quantified.lean`).** A `QFrame` contains worlds, accessibility, a type of beings, `Exists : World → Being → Prop`, and `MaxExc : World → Being → Prop`. `MaxGreat`, `GreatExists`, `PossibleGreat`, and `ActualExcellent` are ordinary Lean definitions. This exposes constant-domain versus varying-domain semantics, the existence predicate, and serious actualism as explicit hypotheses. A smaller deep embedding (`DeepQuantified.lean`) gives a formula-level version for a first-order modal language.

**Object-language proof theory (`FirstOrder/`).** A first-order modal language is defined with unary predicates, an existence predicate `E!`, variables, `∀`, `∃`, and `□`. The development contains:

- capture-avoiding substitution and free-variable conditions (`Substitution.lean`);
- a semantic substitution lemma, `Sat_subst`;
- a Hilbert system `QDerivable` with propositional, modal, quantifier, Barcan/converse-Barcan, and serious-actualism axioms; rules for modus ponens, necessitation, generalization with the usual side condition, and theorem import;
- soundness (`QAxiom.sound`, `QDerivable.sound`) for possibilist semantics plus serious actualism;
- the translation `relativize` guarding quantifiers by `E!`, with
  `ASat F M w σ φ ↔ PSat F M w σ (relativize φ)`;
- a syntactic S5 derivation of the guarded argument (`S5_moaGuarded_derivable`) and of its actualist translation (`S5_actualist_argument_translation_derivable`), with corresponding excellence corollaries;
- Barcan correspondences: Barcan ↔ decreasing domains, converse Barcan ↔ expanding domains, both ↔ constant domains;
- an S4 first-order countermodel and the resulting non-derivability results.

There is no separate native actualist Hilbert system; actualist quantifiers are handled by the translation. The object language has no function symbols, constants, equality, or n-ary predicates.

### 3.3 Hilbert systems, completeness, and the GL exception

For the nine core propositional systems, the Hilbert system is sound and complete for its frame class (countable atoms). The completeness proof constructs maximal consistent sets along an enumeration of formulas, builds a canonical model, proves the truth lemma, and verifies the frame condition for each system. No Mathlib, Zorn's lemma, or custom axiom is used.

Completeness is also proved for nine of the ten extension systems (`S4.2`, `S4.3`, `K4`, `K4.2`, `K4.3`, `KD`, `KD4`, `KD5`, `K45`) using the same canonical-model method. The extended Hilbert systems use the `.2`, `.3w`, and Löb axioms where appropriate.

**GL is deliberately not covered by the canonical argument.** GL is non-canonical: its canonical frame is not conversely well-founded. The project uses a ranked subclass (`GLFrame`: transitive, irreflexive, and equipped with a rank function decreasing along accessibility). It proves soundness, validity of Löb's axiom on this class, and a finite countermodel to the argument results, but it does not prove GL completeness or the standard finite-model theorem. The ranked class is narrower than the standard converse-well-founded class, and that relationship is not formalized. This is a scope boundary of the formalization, not a claim about the mathematical status of GL.

**First-order completeness is not formalized.** Soundness, the S5 syntactic derivations, the S4 countermodel, and the Barcan correspondences are machine-checked. Completeness of first-order logic, and of constant-domain quantified modal logic with Barcan and converse Barcan, is cited as a standard theorem (Gödel 1930; Kripke 1963; Hughes & Cresswell 1996; Fitting & Mendelsohn 1998) and is not claimed as a Lean result. It is not added as an axiom and no `sorry` is used.

## 4. Results

In the tables, every ✓ corresponds to a Lean theorem and every ✗ to a finite countermodel.

### 4.1 Propositional validity

Let `P1 = ◇G`, `P2 = □(G → □G)`, and

```text
MOA    := (◇G ∧ □(G → □G)) → G
MOABox := (◇G ∧ □(G → □G)) → □G
```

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

The S5 derivation has the expected shape:

```text
P1: ◇G
P2: □(G → □G)
----------------
    ◇□G   -- from P1, P2, diamond monotonicity
    □G    -- from ◇□G and 5′ / Euclideanity
    G     -- from □G and T / reflexivity
```

The comparison separates the steps: `◇□G → G` uses symmetry, `◇□G → □G` uses Euclideanity, and `□G → G` uses reflexivity. In S4, the finite frame `F_rt` (worlds `0,1`; `0` accesses `0` and `1`, `1` accesses only itself; `G` true only at `1`) is reflexive and transitive, makes `◇G` and `□(G → □G)` true at `0`, and makes `G` false at `0`. The same frame refutes `◇□G → □G`, `◇□G → G`, `MOA`, and `MOABox`. The failure is at the possibility-to-actuality step, not at the necessity premise.

### 4.2 Equivalences induced by the necessity premise

Under `P2`, the following equivalences are proved:

```lean
valid_S5_P2_equivalences : ValidIn .S5 (□(G → □G) → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_B_P2_equivalences  : ValidIn .B  (□(G → □G) → ((◇G ↔ G) ∧ (G ↔ □G)))
valid_S4_P2_g_iff_box    : ValidIn .S4 (□(G → □G) → (G ↔ □G))
valid_T_P2_g_iff_box     : ValidIn .T  (□(G → □G) → (G ↔ □G))
```

Thus, under `P2`:

- in **S5 and B**, `◇G`, `G`, and `□G` are equivalent;
- in **T and S4**, `G ↔ □G` holds, but `◇G ↔ G` does not (`not_valid_T_MOA`, `not_valid_S4_MOA`).

This does not eliminate the need for `P2`; it locates the argument's burden: once `P2` is assumed, the possibility premise and the conclusion are equivalent at the propositional level.

### 4.3 First-order results

Under S5 and serious actualism:

```lean
S5_PossibleGreat_imp_GreatExists :
    PossibleGreat M w₀ → GreatExists M w₀
S5_PossibleGreat_imp_ActualExcellent :
    PossibleGreat M w₀ → ActualExcellent M w₀
```

The witness from the possible world is used throughout. If `w₀ R v` and `x` is maximally great at `v`, symmetry gives `v R w₀`; maximal greatness at `v` gives maximal excellence at `w₀`; serious actualism gives existence at `w₀`. Transitivity makes `x` maximally excellent at every world accessible from `w₀`, hence maximally great at `w₀`. Reflexivity then gives maximal excellence at `w₀` and actual excellence. No separate assumption that the witness exists at `w₀` is inserted.

The necessity premise `□(GreatExists → □GreatExists)` is a theorem of S5 and of S4 under serious actualism (`S5_necessity_premise`, `S4_necessity_premise`). S4 fails the argument at the possibility-to-actuality step, not at the necessity premise.

The first-order comparison is:

| Semantics | `PossibleGreat → GreatExists` | `PossibleGreat → ActualExcellent` | Reason |
|---|---|---|---|
| S5, constant or varying domains, + serious actualism | ✓ | ✓ | Main theorem |
| S5, varying domains, no serious actualism | ✗ | ✗ | `QF_varyS5` |
| B, constant domains, + serious actualism, bare premise | ✗ | ✓ | actual excellence follows by symmetry, maximal greatness does not |
| B, with the necessity premise | ✓ | ✓ | `B_MOA_from_necessity`, `B_MOABox_from_necessity` |
| S4/T/K, constant domains, + serious actualism | ✗ | ✗ | `QF_rt` |

The picture shows three independent factors: the modal system, the domain semantics, and serious actualism. S5 with serious actualism is sufficient in both constant and varying domains. Without serious actualism, S5 fails in varying domains. The main table lists only S5/B/S4/T/K; the first-order K5/KD45 comparison is reading-dependent and has moved to Appendix A of [REPORT.md](REPORT.md), outside the main picture.

The actualist reading is connected to the syntactic derivation through `relativize` and soundness, yielding `S5_actualist_argument_valid` and `S5_actualist_excellence_valid`.

### 4.4 First-order equivalences and assumption redundancy

In S5 with serious actualism, the conditional is an equivalence chain:

```lean
S5_PossibleGreat_iff_GreatExists : PossibleGreat M w₀ ↔ GreatExists M w₀
S5_GreatExists_iff_box           : GreatExists M w₀ ↔ Box M (GreatExists M) w₀
S5_PossibleGreat_iff_box         : PossibleGreat M w₀ ↔ Box M (GreatExists M) w₀
```

In B, the same equivalences hold under the explicit necessity premise:

```lean
B_PossibleGreat_iff_GreatExists_of_necessity
B_GreatExists_iff_box_of_necessity
B_PossibleGreat_iff_box_of_necessity
```

In S4 with serious actualism, `GreatExists ↔ □GreatExists` holds (`S4_GreatExists_iff_box`), but `PossibleGreat → GreatExists` fails.

An assumption audit gives sharper sufficient conditions:

```lean
KB4_PossibleGreat_imp_GreatExists    -- symmetry + transitivity + SA suffice for GreatExists
KB_PossibleGreat_imp_ActualExcellent -- symmetry + SA suffice for ActualExcellent
```

So the `GreatExists` proof does not invoke the T axiom, and `KB4` suffices. This is a *local* omission of reflexivity, not a frame in which the premise world can be non-reflexive: in `KB4`, `◇G` gives `w₀ R v`; symmetry and transitivity then give `w₀ R w₀` (`KB4_possible_world_refl`). The `ActualExcellent` corollary uses only symmetry (`KB`); there the evaluation world need not be reflexive. The S5 theorems remain the main statements, but these weaker results make explicit which frame conditions do the work.

### 4.5 Non-vacuity

`Modal/Nonvacuity.lean` supplies the following concrete checks:

- `F_top`: a two-world frame with universal accessibility; `F_top_frameClass` proves it satisfies all nine core systems, and `F_top_extFrameClass` proves it satisfies all extension systems except GL. This includes the controls that do not require reflexivity.
- `F_gl`: a two-world frame `true → false` with rank `true ↦ 1`, `false ↦ 0`; `F_gl_GLFrame` proves it is a `GLFrame`. Hence the GL frame class is nonempty.
- `S5_premises_satisfiable`: in an S5 model both `◇G` and `□(G → □G)` are true at a world.
- `QTop`: a two-world first-order model with domain `Unit`, universal accessibility, `Exists` and `MaxExc` everywhere true. It satisfies every core system (`QTop_frameClass`), serious actualism, and all of `PossibleGreat`, `GreatExists`, `ActualExcellent`, and `□GreatExists`. Since the domain is constant, serious actualism is automatic; `QTop` is a consistency check, not a varying-domain test.
- `QVary`: a two-world S5 model with a genuinely varying domain: `false` exists only at the world `true`, and `true` exists at both worlds; `MaxExc` holds only of `true`. It fails `ConstantDomain` (`QVary_not_constantDomain`), satisfies serious actualism, `PossibleGreat`, `GreatExists`, `ActualExcellent`, and `□GreatExists`; `S5_varyingDomain_assumptions_consistent` records the joint consistency.
- `S5_firstOrder_assumptions_consistent`: the S5 hypotheses, serious actualism, and `PossibleGreat` are jointly satisfiable in a constant-domain model.

These are consistency and non-vacuity tests, not proofs of semantic adequacy.

The first-order K5/KD45 comparison and the actual-inclusive local variant are not part of the main line; they belong to the non-main reading-sensitivity material and have moved to Appendix A of [REPORT.md](REPORT.md). The variant strengthens only `MaxGreat` and leaves `◇` unchanged, so it is not a completed alternative semantics: `QF_dead` satisfies `GreatExistsIncl` but not `PossibleGreatIncl` (`greatExistsIncl_not_imp_possibleGreatIncl`).

### 4.6 The ten extension systems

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

No extension system validates `MOA`; only K45 and KD5 validate `MOABox`. S4.2/S4.3 do not repair the missing back edge; K45/KD5 yield necessity without actuality; GL fails both. The reductions `S4.2 + symmetry = S5`, `S4.3 + symmetry = S5`, `K45 + reflexivity = S5`, and `KD5 + reflexivity = S5` are also proved. The extension comparison is propositional only; it is not rerun at the first-order level.

### 4.7 Reverse argument

Define

```text
RMOA    := (◇¬G ∧ □(G → □G)) → ¬G
RMOABox := (◇¬G ∧ □(G → □G)) → □¬G
```

Formal facts:

- S5 validates the positive argument and `RMOABox`; in S5, given `P2`, `◇G` and `◇¬G` cannot both hold (`S5_incompatible_possibilities`).
- The minimal asymmetry is already in T: `valid_T_RMOA` validates the reverse argument to actual non-existence, while `not_valid_T_MOA` refutes the forward argument. T requires reflexivity but neither symmetry nor transitivity; the forward collapse fails once symmetry is absent. S4 is the same asymmetry strengthened with transitivity.
- S4 validates `RMOA` but not `MOA`; `RMOABox` also fails.
- S4.2 and S4.3 are like S4 on the actual/necessary reverse conclusions; K45 and KD5 validate both necessary conclusions but neither actual conclusion; S5 validates both in both directions.

These are logical relations among formulas; the project does not select between the possibility premises.

### 4.8 Proof theory

- Core propositional systems: sound and complete. `complete_of_valid`, `validIn_iff_derivable`.
- Extension propositional systems: sound; complete for the nine non-GL systems (`complete_ext_of_valid`); K45 and KD5 have syntactic `MOABox` derivations; non-derivability follows from countermodels plus soundness (`not_derivable_of_not_valid`).
- First-order: sound; S5 guarded argument and actualist translation are derivable; S4 non-derivability follows from the countermodel and soundness. First-order completeness is cited, not formalized.
- GL: sound on the ranked frames; finite countermodels; Löb validity; completeness not formalized.

### 4.9 Rich attribute semantics (omniscience, moral perfection, and omnipotence)

- `RichAttributes.lean` adds an epistemic relation, a deontic relation and an action predicate. `Omniscient` is "the epistemic relation includes the actual world, plus knowledge of every true proposition (hence factive knowledge)"; `omniscient_knows_iff_true` gives `Knows ↔ true`, and `omniscient_cell_eq` gives epistemic collapse (the epistemic cell is exactly the actual world). The full-proposition limitation is the one relevant to Grim's Cantor-style objection in the Plantinga–Grim exchange; see REPORT §4.9.
- `MorallyPerfect` fulfils every obligation belonging to the agent: every Boolean action formula that is obligatory in all ideal worlds and every explicitly assigned propositional duty. `morallyPerfect_iff_fulfilsObligations` states this as `∀ P, ObligationFor x w P → P w`. The action language is closed under negation, conjunction and disjunction, so it catches both a missed "do `a` or `b`" duty (`DisjunctiveDuty.lean`) and a forbidden "do both `a` and `b`" conjunction whose individual actions are each permitted (`DutyClosure.lean`). Arbitrary non-action duties must be listed in `Assigned`; unrestricted quantification over all world-propositions would force the actual world to coincide with every ideal world. In the consistency models the deontic relation is serial but not reflexive (the transfer theorem does not assume seriality); `DoesOnlyObligatory` is kept for comparison only. `QF_rich` is an S5 consistency model; `QF_notOmni` and `QF_notMoral` separate the two attributes.
- The selected core / free-choice model of omnipotence (`Omnipotence.lean`): `Omnipotent` can strongly actualize every viable core; `CanGuarantee` additionally requires a core such that all compatible free choices satisfy the proposition; `I_Omnipotent` is the guarantee reading of I-omnipotence. `boolModel_omnipotent_and_not_I_Omnipotent` proves `Possible(alwaysRight) ∧ Omnipotent ∧ ¬CanGuarantee` and `¬I_Omnipotent`; `I_Omnipotent_imp_Omnipotent` holds but the converse fails (`omnipotent_not_imp_I_Omnipotent`). The rejection of I-omnipotence follows Plantinga's reply to the Basingers; see [OMNIPOTENCE.md](OMNIPOTENCE.md).
- S5 transfer: `S5_PossibleGreat_imp_actualAttributes` and `S5_PossibleGreat_imp_boxAttributes`; the S4 countermodel `S4_bare_MOA_invalid` survives. `Omnipotent` remains a primitive parameter in the main line; the core / free-choice model is an independent selected semantic layer.

## 5. Verification, dependencies, and audit

Build and audit from the project root:

```powershell
lake build
.\verify.cmd
```

The current build has 82 jobs. `Verify.ps1` builds the project, runs `Audit.lean` with `#print axioms`, scans for `sorry`/`admit`, and prints key signatures. The audit shows only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`; several theorems depend on no axioms at all; no custom axioms are declared.

The project uses only Lean's core library and `Init`; the Lake manifest has no external packages. The practical advantages are a small dependency surface, offline reproducibility, and a self-contained development. This should not be confused with a difference in logical trust: importing Mathlib would not change Lean's kernel or the standard axioms used by a theorem. Likewise, "no `sorry`" and `#print axioms` establish proof completeness relative to the definitions; they do not establish that the definitions are adequate translations of the natural language. That is why the translation specification in §2 and the non-vacuity checks in §4.5 are kept separate.

## 6. Boundaries and deferred work

**Formal/technical boundaries**

1. **First-order completeness** is not formalized; it is cited as a standard result. The project does not add it as an axiom or use `sorry`.
2. **GL completeness** is not formalized. GL is handled only through the ranked subclass; the relationship between `GLFrame` and the standard conversely well-founded frame class is not proved.
3. **Extension systems are propositional only.** The main first-order analysis covers the core systems S4, S5, B, etc.; the first-order K5/KD45 comparison is kept as non-main Appendix A, and the ten extensions are not analysed at first order.
4. **Object-language expressivity.** The first-order language has unary predicates, variables, `E!`, quantifiers, and `□`; no function symbols, constants, equality, or n-ary predicates. It has no separate actuality operator, no global modality, and no definite descriptions.
5. **Native actualist proof system.** The Hilbert system is possibilist; actualist quantification is obtained by `relativize`.
6. **Adequacy of the translation.** The Kripke semantics, the accessible-world reading of "all possible worlds", and the abstraction from Plantinga's possible worlds as states of affairs are choices documented in §2. They are not derived from Lean or from a full formalization of Plantinga's metaphysics. The first-order K5/KD45 comparison and the actual-inclusive local variant have been demoted to Appendix A of [REPORT.md](REPORT.md) because of reading dependence; the variant is not a complete alternative semantics and does not secure actual existence ⇒ possibility in non-reflexive frames (`QF_dead`).

**Translation stages**

7. **Attribute internal semantics partly completed.** The main development still treats maximal excellence as a predicate parameter; `AttributeEntailment.lean` (one-way) and `Perfections.lean` (biconditional) are two simple attribute layers. `RichAttributes.lean` adds, without replacing the main development, minimal semantic analyses of omniscience and moral perfection; the selected core / free-choice model of omnipotence is implemented in `Omnipotence.lean`, and `DivinePower.lean` instantiates the abstract power parameter in a joint model. Moral perfection uses closed Boolean action formulas plus assigned propositional duties, not arbitrary world-propositions; non-action duties outside `Assigned` are not covered. The object language still has only one excellence predicate, not three independent predicate symbols. A full philosophical analysis (desire/character/agency, de se/de re knowledge, temporal and historical semantics of power) is not attempted.
8. **Further natural-language content.** The project does not formalize the free-will defense, the problem of evil, Plantinga's wider account of necessity, divine personhood or uniqueness, or other ontological arguments.

## 7. Project map and reading guide

```text
Plantinga.lean                     imports all modules
Audit.lean                         #print axioms audit
Verify.ps1 / verify.cmd            build + audit + scan
Plantinga/Modal/
  Syntax, Semantics, Frames        propositional syntax, Kripke semantics, systems
  Propositional, Countermodels     S5 results, system comparisons, finite countermodels, P2 equivalences
  Quantified, DeepQuantified       first-order semantic embedding and formula-level version
  QuantifiedCountermodels          first-order finite countermodels
  ActualInclusive                  non-main: actual-inclusive local diagnostic (REPORT Appendix A)
  Perfections                      definitional/biconditional reading: three-predicate unpacking and transfer
  AttributeEntailment              text-near one-way reading: MaxExc → O∧P∧M, countermodels
  RichAttributes                   omniscience and moral-perfection semantics, S5 transfer, models
  Omnipotence                      selected core / free-choice model: Possible / CanGuarantee / I_Omnipotent
  DivinePower                      joint S5 model of power, knowledge, and moral perfection
  DisjunctiveDuty                  missed disjunctive duty under single-action checks
  DutyClosure                      forbidden conjunction with each action individually permitted
  TextualGreatness                 weak GF&E reading with primitive greatness and its countermodel
  Hilbert, Enumeration, Canonical  Hilbert system, enumeration, maximal consistent sets
  Completeness                     completeness for the nine core systems
  FrameCorrespondence              axiom ↔ frame condition
  Reverse                          reverse argument and formal asymmetry
  Extensions                       ten additional systems and countermodels
  ExtHilbert, ExtCanonical         extension Hilbert systems and canonical models
  ExtCompleteness                  completeness for nine extension systems
  Nonvacuity                       inhabited frames/models and assumption consistency
Plantinga/FirstOrder/
  Syntax, Substitution             first-order formulas, free variables, substitution
  Semantics, SubstitutionSemantics actualist/possibilist satisfaction, substitution lemma
  Hilbert, Translation             first-order Hilbert system, soundness, relativization
  Argument, Bridge                 first-order argument and connection to the semantic layer
  Barcan, Countermodel             Barcan correspondences and S4 countermodel
  Perfections                      object-language argument under the three-predicate model
  Alpha                            unimported alpha-conversion experiment
OVERVIEW.md / OVERVIEW.zh-CN.md    overviews
REPORT.md                          full Chinese technical report
PART1.md, PART3.md                 detailed Chinese delivery notes
```

A reader looking for the main results can start with:

- `valid_S5_MOA`, `S5_PossibleGreat_imp_GreatExists`;
- `valid_S5_P2_equivalences`, `S5_PossibleGreat_iff_GreatExists` for the equivalence results;
- `KB4_PossibleGreat_imp_GreatExists`, `KB_PossibleGreat_imp_ActualExcellent`, `KB4_possible_world_refl` for the assumption audit;
- `S5_premises_satisfiable`, `S5_firstOrder_assumptions_consistent`, `S5_varyingDomain_assumptions_consistent` for non-vacuity;
- reading sensitivity (non-main, see Appendix A of [REPORT.md](REPORT.md)): `greatExistsIncl_not_imp_possibleGreatIncl`, `K5_actualInclusive_greatExists_invalid`;
- `not_valid_S4_MOA`, `S4_moaActual_not_derivable` for the negative results;
- `complete_of_valid`, `complete_ext_of_valid` for propositional completeness;
- `Audit.lean` for the axiom audit.
- attribute layer: `S5_PossibleGreat_imp_actualAttributes`, `QF_attrs_not_PossibleGreat`, `QF_iffAttrs_not_PossibleGreat`; see §4.6 of [REPORT.md](REPORT.md).
- selected omnipotence model: `boolModel_omnipotent_and_not_I_Omnipotent`, `omnipotent_not_imp_I_Omnipotent`; see §4.9 of [REPORT.md](REPORT.md) and [OMNIPOTENCE.md](OMNIPOTENCE.md).

## 8. Related work and references

### Related formalizations and logical background

The project is self-contained and does not import a modal logic library. Related machine-checked work includes:

- Benzmüller and Woltzenlogel Paleo's Isabelle/HOL formalization of Gödel's ontological argument and the subsequent Anderson–Hájek analysis. These concern the Gödel/Scott/Anderson line, not Plantinga's S5 argument, but they are the closest large-scale mechanized ontological arguments.
- Rushby's PVS analysis of Anselm's modal ontological argument, which analyzes the modal axioms needed for the argument (notably B and 5).
- The Lean projects `lean-modal-logic` (K/S5 soundness and completeness) and `lean-notes` (Anselm), listed below as related formal developments.

The modal logic background used here is standard: Kripke semantics, correspondence between axioms and frame conditions, canonical models, and Hilbert systems (Hughes & Cresswell; Fitting & Mendelsohn; Blackburn, de Rijke & Venema). GL is the provability logic of Boolos; its non-canonicity and finite-model completeness are standard facts not reproved here.

Recent philosophical work discusses the modal systems needed for the argument, including weaker systems such as S4 and B (for example Fritz, Lo & Schmid 2026; Pearce & Poston 2026; van Inwagen 2009 on symmetry and transitivity). This project does not survey that debate; its contribution is the machine-checked translation and comparison described above, including the S4/B/S5 distinctions and the explicit assumption audit.

### References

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

If a table or boundary statement here disagrees with the Lean sources, the code and a successful `lake build` are authoritative.
