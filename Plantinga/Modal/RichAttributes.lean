import Plantinga.Modal.AttributeEntailment

set_option autoImplicit false

/-!
# Rich attribute semantics: omniscience and moral perfection

The simple attribute layers (`Modal/AttributeEntailment.lean` and
`Modal/Perfections.lean`) treat omniscience, omnipotence, and moral
perfection as primitive semantic predicates.  This module opens omniscience and moral perfection while leaving omnipotence as a parameter for a separate stage.

## Omniscience

An epistemic relation `knows x w v` says that `v` is epistemically
accessible for `x` at `w`.  A proposition is a set of worlds
(`P : World → Prop`), and

```text
Knows x w P  :=  ∀ v, knows x w v → P v.
```

`Omniscient x w` says that `x`'s epistemic relation includes the actual
world (`knows x w w`) and that `x` knows every proposition true at `w`.
The first conjunct is reflexivity/centredness of the epistemic relation;
together with the second it makes `Knows` factive.  Thus it is a version
of Plantinga's "for every proposition p, God knows p iff p is true" with
centred knowledge:

```text
Omniscient M x w  :=  M.knows x w w ∧ ∀ P, P w → Knows M x w P.
```

Two consequences are recorded explicitly:

* `omniscient_knows_iff_true`: under omniscience, `Knows x w P ↔ P w`;
* `omniscient_cell_eq`: `knows x w v ↔ v = w`.

The second is the standard **epistemic collapse** for unrestricted
world-propositions.  Taking `P := (· = w)` already gives
`knows x w v → v = w`; factivity gives the converse.  This is not hidden:
with every subset of the worlds available as a proposition, an omniscient
knower can distinguish the actual world from every distinct world.
The result is a feature of the full-proposition model, not a theorem that
knowledge in general is trivial.  If one wants a non-collapsing knowledge
operator, one must restrict the proposition space or take knowledge as a
primitive operator; the optional ContentOmniscient interface makes this choice explicit.

## Moral perfection

A separate deontic relation `deon : World → World → Prop` is assumed
serial in the intended models (every world has at least one deontic
alternative).  It is **not** identified with the modal relation `rel`,
and it is **not** assumed reflexive.  A deontic operator is defined by

```text
Obligatory w P  :=  ∀ v, deon w v → P v
Permitted w P   :=  ¬ Obligatory w (¬P)
Forbidden w P   :=  Obligatory w (¬P)
```

Actions are an explicit type `Action`, with `Does x w a` saying that `x`
performs action `a` at `w`.  The deontic operator applies to the
proposition "`x` does `a`"; this avoids the type confusion in a direct
"`K` replaced by `O`" translation, where `O` is applied to an action
itself rather than to the proposition that the agent performs it.

The action language is closed under Boolean operations.  `ActFormula`
contains arbitrary action-set disjunctions `any A`, together with
negation, conjunction, and disjunction.  This is needed for duties such as
"do `a` or `b`" and "do not do both `a` and `b`": checking only single
actions or only action sets misses prohibitions of conjunctions.

For an agent `x`, a formula `φ` is obligatory when every deontic
alternative satisfies it:

```text
ObligatoryAct x w φ   :=  ∀ v, deon w v → Sat x v φ
ObligationFor x w P   :=  (∃ φ, P = Sat x · φ ∧ ObligatoryAct x w φ)
                          ∨ Assigned x w P
MorallyPerfect x w    :=  DoesAllObligations x w
```

`DoesAllObligations` checks every obligatory action formula and every
assigned propositional duty at `w`.  `morallyPerfect_iff_fulfilsObligations`
proves that this is equivalent to `∀ P, ObligationFor x w P → P w`: moral
perfection is literally the fulfilment of every obligation belonging to
`x` at `w`.  `morallyPerfect_no_forbidden_action` and
`morallyPerfect_actions_permitted` recover the "does nothing wrong"
condition for single actions as theorems; they are no longer separate
conjuncts.  `DisjunctiveDuty.lean` tests a missed disjunctive duty, and
`DutyClosure.lean` tests a forbidden conjunction whose individual actions
are each permitted.

Quantifying over all world-propositions would be too strong here: with
`P := (· = v)` for an ideal world `v ≠ w`, it would force the actual world
to be one of the ideal worlds and collapse the distinction between
fulfilling duties and occupying an ideal world.  Action formulas and
explicitly assigned duties avoid that collapse.  The price is explicit:
non-action duties are checked only when they are placed in `Assigned`.
This is still a deliberately minimal, action-centred reconstruction; it
does not analyze desires, character, or the full notion of morally
unsurpassable agency.  Supererogatory actions are allowed because the
definition does not require every performed action to be obligatory.
`DoesOnlyObligatory` is retained for comparison only.  `MoralIntegrity`
additionally requires existence and at least one action.

## Omnipotence

`Omnipotent` remains a primitive predicate in this module.  The project
does not replace this parameter by the selected analysis here: the chosen
core / free-choice model is implemented separately in
`Plantinga.Modal.Omnipotence` (see `OMNIPOTENCE.md`).  That module is an
optional semantic layer and does not change the main S5 transfer.

## Transfer to the modal argument

`Frame` extends the old one-predicate frame with knowledge, deontic and
action structure, but `MaxExc` is still primitive.  `AttributeEntailment`
is the one-way text-near assumption

```text
MaxExc w x → Omniscient x w ∧ Omnipotent w x ∧ MorallyPerfect x w.
```

The S5 transfer lemmas (`S5_PossibleGreat_imp_actualAttributes` and
`S5_PossibleGreat_imp_boxAttributes`) show that the main valid inference
survives these semantic refinements.  They do not prove that the rich
predicates are jointly satisfiable with `◇G`; the small models at the end
of this file do that, and `QF_notOmni` / `QF_notMoral` show that the
semantic clauses are not vacuous.
-/

namespace Plantinga.Modal.RichAttributes

universe u

/-- A first-order frame with a primitive maximal-excellence predicate,
an epistemic relation for each being, a deontic relation, and an action
relation.  `Omnipotent` is purposely left primitive in this module; the
selected core / free-choice model lives in `Plantinga.Modal.Omnipotence`. -/
structure Frame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop
  MaxExc : World → Being → Prop
  Omnipotent : World → Being → Prop
  knows : Being → World → World → Prop
  deon : World → World → Prop
  Action : Type
  Does : Being → World → Action → Prop
  /-- Additional duties assigned to this agent, expressed as propositions. -/
  Assigned : Being → World → (World → Prop) → Prop := fun _ _ _ => False

/-- Forget the rich attribute structure and recover the old one-predicate
`QFrame`. -/
def Frame.toQFrame {Being : Type u} (M : Frame Being) : QFrame Being where
  World := M.World
  rel := M.rel
  Exists := M.Exists
  MaxExc := M.MaxExc

/-- The frame class of a modal system, inherited from `rel`. -/
def FrameClass {Being : Type u} (S : System) (M : Frame Being) : Prop :=
  Plantinga.Modal.FrameClass S { World := M.World, rel := M.rel }

theorem frameClass_iff_qFrameClass {Being : Type u} (S : System)
    (M : Frame Being) : FrameClass S M ↔ QFrameClass S M.toQFrame := by
  unfold FrameClass QFrameClass Frame.toQFrame
  exact Iff.rfl

/-! ## Knowledge and omniscience -/

/-- `x` knows the proposition `P` at `w` iff `P` holds at every world
epistemically accessible for `x` from `w`. -/
def Knows {Being : Type u} (M : Frame Being) (x : Being) (w : M.World)
    (P : M.World → Prop) : Prop :=
  ∀ v, M.knows x w v → P v

/-- Every agent's epistemic relation is centred/reflexive at every world.
Together with the all-truths clause this yields factivity of `Knows`. -/
def KnowledgeFactive {Being : Type u} (M : Frame Being) : Prop :=
  ∀ x w, M.knows x w w

/-- Omniscience with a centred epistemic relation: `x`'s epistemic relation
includes the actual world (`knows x w w`), and `x` knows every proposition
true at `w`.  The first conjunct is reflexivity/centredness; together with
the second it makes `Knows` factive, as `omniscient_knows_iff_true` shows. -/
def Omniscient {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  M.knows x w w ∧ ∀ P : M.World → Prop, P w → Knows M x w P

/-- `Knows` is monotone in the proposition. -/
theorem knows_mono {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) {P Q : M.World → Prop} (hPQ : ∀ v, P v → Q v)
    (h : Knows M x w P) : Knows M x w Q := by
  intro v hv
  exact hPQ v (h v hv)

/-- An omniscient knower knows exactly the true propositions at its world. -/
theorem omniscient_knows_iff_true {Being : Type u} {M : Frame Being}
    {x : Being} {w : M.World} (hO : Omniscient M x w)
    (P : M.World → Prop) : Knows M x w P ↔ P w := by
  constructor
  · intro hK
    exact hK w hO.1
  · intro hP
    exact hO.2 P hP

/-- The omniscient knower's epistemic alternatives are contained in the
actual world. -/
theorem omniscient_cell_subset {Being : Type u} {M : Frame Being}
    {x : Being} {w : M.World} (hO : Omniscient M x w) {v : M.World}
    (h : M.knows x w v) : v = w := by
  have hw : (fun u : M.World => u = w) w := rfl
  exact hO.2 (fun u : M.World => u = w) hw v h

/-- With the centred epistemic relation, an omniscient knower's epistemic
alternatives are exactly the actual world.  This is the collapse theorem
for the full-proposition model. -/
theorem omniscient_cell_eq {Being : Type u} {M : Frame Being}
    {x : Being} {w : M.World} (hO : Omniscient M x w)
    {v : M.World} : M.knows x w v ↔ v = w := by
  constructor
  · exact omniscient_cell_subset hO
  · intro hv
    rw [hv]
    exact hO.1

/-- An omniscient agent's epistemic relation is centred at its world. -/
theorem omniscient_centred {Being : Type u} {M : Frame Being}
    {x : Being} {w : M.World} (hO : Omniscient M x w) :
    M.knows x w w :=
  hO.1

/-- Omniscience implies knowledge of every true proposition (the forward
direction, restated). -/
theorem omniscient_knows_true {Being : Type u} {M : Frame Being}
    {x : Being} {w : M.World} (hO : Omniscient M x w)
    {P : M.World → Prop} (hP : P w) : Knows M x w P :=
  hO.2 P hP

/-- If a frame is factive for all agents, then an agent is omniscient when
its knowledge coincides with truth at every world. -/
theorem omniscient_of_knows_all_true {Being : Type u} {M : Frame Being}
    (hF : KnowledgeFactive M) {x : Being} {w : M.World}
    (h : ∀ P : M.World → Prop, P w → Knows M x w P) :
    Omniscient M x w :=
  ⟨hF x w, h⟩

/-- Optional content-based reading. Content identity and the knowledge
relation may distinguish coextensive contents. -/
def ContentOmniscient {Being : Type u} {World Content : Type}
    (trueAt : World → Content → Prop) (knowsContent : Being → World → Content → Prop)
    (x : Being) (w : World) : Prop :=
  ∀ p, knowsContent x w p ↔ trueAt w p

theorem omniscient_iff_content {Being : Type u} (M : Frame Being)
    (x : Being) (w : M.World) :
    Omniscient M x w ↔ ContentOmniscient (fun v p => p v) (Knows M) x w := by
  constructor
  · exact fun h p => omniscient_knows_iff_true h p
  · intro h
    refine ⟨?_, fun p hp => (h p).2 hp⟩
    exact (h (fun v => M.knows x w v)).1 (fun _ hv => hv)

/-! ## Deontic operators and moral perfection -/

/-- `It is obligatory that P` at `w`: `P` holds at every deontic
alternative of `w`. -/
def Obligatory {Being : Type u} (M : Frame Being) (w : M.World)
    (P : M.World → Prop) : Prop :=
  ∀ v, M.deon w v → P v

/-- `P` is permitted at `w`: it is not obligatory that `¬P`. -/
def Permitted {Being : Type u} (M : Frame Being) (w : M.World)
    (P : M.World → Prop) : Prop :=
  ¬ Obligatory M w (fun v => ¬ P v)

/-- `P` is forbidden at `w`: it is obligatory that `¬P`. -/
def Forbidden {Being : Type u} (M : Frame Being) (w : M.World)
    (P : M.World → Prop) : Prop :=
  Obligatory M w (fun v => ¬ P v)

/-- Deontic seriality: every world has a deontic alternative.  This is the
standard `D` condition and is deliberately not reflexivity. -/
def DeonticSerial {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w, ∃ v, M.deon w v

/-- Deontic reflexivity, recorded for comparison only; it is not assumed. -/
def DeonticReflexive {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w, M.deon w w

/-- The agent performs at least one action in the specified set. -/
def DoesAny {Being : Type u} (M : Frame Being) (x : Being)
    (actions : M.Action → Prop) (w : M.World) : Prop :=
  ∃ a, actions a ∧ M.Does x w a

/-- Boolean formulas over the agent's actions.  `any A` is the disjunction
"the agent performs some action in `A`"; negation, conjunction, and
disjunction close the formula language.  Thus both a disjunctive duty
("do `a` or `b`") and a conjunctive prohibition ("do not do both `a` and
`b`") are represented. -/
inductive ActFormula (Action : Type) : Type where
  | any : (Action → Prop) → ActFormula Action
  | neg : ActFormula Action → ActFormula Action
  | conj : ActFormula Action → ActFormula Action → ActFormula Action
  | disj : ActFormula Action → ActFormula Action → ActFormula Action

/-- Satisfaction of an action formula by agent `x` at world `w`. -/
def ActFormula.Sat {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : ActFormula M.Action → Prop
  | .any A => DoesAny M x A w
  | .neg φ => ¬ ActFormula.Sat M x w φ
  | .conj φ ψ => ActFormula.Sat M x w φ ∧ ActFormula.Sat M x w ψ
  | .disj φ ψ => ActFormula.Sat M x w φ ∨ ActFormula.Sat M x w ψ

/-- Agent-indexed obligation to satisfy an action formula: every deontic
alternative of `w` satisfies the formula. -/
def ObligatoryAct {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) (φ : ActFormula M.Action) : Prop :=
  ∀ v, M.deon w v → ActFormula.Sat M x v φ

/-- Every obligation content belonging to `x` at `w`.  It is either
an action formula obligatory in the ideal worlds, or an explicitly
assigned propositional duty.  Unlike unrestricted `Obligatory` over all
propositions, this family does not make non-action facts obligatory and
therefore does not force the actual world to be identical with every
ideal world. -/
def ObligationFor {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) (P : M.World → Prop) : Prop :=
  (∃ φ : ActFormula M.Action,
      P = (fun v => ActFormula.Sat M x v φ) ∧ ObligatoryAct M x w φ) ∨
    M.Assigned x w P

/-- Duties include all obligatory Boolean combinations of the agent's
actions and the agent-specific propositional duties recorded in
`Assigned`. -/
def DoesAllObligations {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  (∀ φ : ActFormula M.Action,
      ObligatoryAct M x w φ → ActFormula.Sat M x w φ) ∧
  ∀ p, M.Assigned x w p → p w

theorem does_single_obligation {Being : Type u} {M : Frame Being} {x : Being}
    {w : M.World} (h : DoesAllObligations M x w) (a : M.Action)
    (ho : Obligatory M w (fun v => M.Does x v a)) : M.Does x w a := by
  have hObl : ObligatoryAct M x w (.any (fun b : M.Action => b = a)) := by
    intro v hv
    exact ⟨a, rfl, ho v hv⟩
  have hSat : ActFormula.Sat M x w (.any (fun b : M.Action => b = a)) :=
    h.1 _ hObl
  obtain ⟨b, hb, hDb⟩ := hSat
  rw [hb] at hDb
  exact hDb

/-- `x` does nothing wrong: every action it performs is permitted. -/
def DoesOnlyPermitted {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  ∀ a : M.Action, M.Does x w a → Permitted M w (fun v => M.Does x v a)

/-- The stronger "does only what is obligatory" reading.  It excludes
supererogation and is not used as the definition of moral perfection. -/
def DoesOnlyObligatory {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  ∀ a : M.Action, M.Does x w a → Obligatory M w (fun v => M.Does x v a)

/-- Minimal action-deontic reading of moral perfection: `x` does all its
duties and does nothing wrong.  Supererogatory actions are allowed.  The
first conjunct ranges over all Boolean combinations of actions, not only
single actions or arbitrary action sets; `morallyPerfect_no_forbidden_action`
and `morallyPerfect_actions_permitted` show that this includes the earlier
"does nothing wrong" clause. -/
def MorallyPerfect {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  DoesAllObligations M x w

/-- `MorallyPerfect` is exactly "every obligation belonging to `x` at `w`
is true at `w`", where the obligations are the agent-indexed action-formula
duties and the assigned propositional duties. -/
theorem morallyPerfect_iff_fulfilsObligations {Being : Type u}
    (M : Frame Being) (x : Being) (w : M.World) :
    MorallyPerfect M x w ↔
      ∀ P : M.World → Prop, ObligationFor M x w P → P w := by
  constructor
  · rintro ⟨hAct, hAss⟩ P hP
    rcases hP with ⟨φ, rfl, hObl⟩ | hA
    · exact hAct φ hObl
    · exact hAss P hA
  · intro h
    constructor
    · intro φ hObl
      exact h (fun v => ActFormula.Sat M x v φ)
        (Or.inl ⟨φ, rfl, hObl⟩)
    · intro P hA
      exact h P (Or.inr hA)

/-- A non-vacuous strengthening of `MorallyPerfect`: the agent exists at
the world and actually performs at least one action.  This is not built
into `MorallyPerfect` (and is not required by `AttributeEntailment`),
because "a perfect being does nothing" should not be excluded by a
definitional stipulation; it is offered as a stronger, non-vacuous
condition for models and future work. -/
def MoralIntegrity {Being : Type u} (M : Frame Being) (x : Being)
    (w : M.World) : Prop :=
  M.Exists w x ∧ (∃ a : M.Action, M.Does x w a) ∧ MorallyPerfect M x w

/-- `MoralIntegrity` implies the action-deontic condition. -/
theorem moralIntegrity_imp_morallyPerfect {Being : Type u}
    {M : Frame Being} {x : Being} {w : M.World}
    (h : MoralIntegrity M x w) : MorallyPerfect M x w :=
  h.2.2

/-- Under deontic seriality, an obligatory proposition is permitted. -/
theorem obligatory_imp_permitted {Being : Type u} {M : Frame Being}
    (hD : DeonticSerial M) {w : M.World} {P : M.World → Prop}
    (hO : Obligatory M w P) : Permitted M w P := by
  intro hNeg
  rcases hD w with ⟨v, hv⟩
  exact (hNeg v hv) (hO v hv)

/-- Under deontic seriality, "does only what is obligatory" implies "does
nothing wrong". -/
theorem doesOnlyObligatory_imp_doesNothingWrong {Being : Type u}
    {M : Frame Being} (hD : DeonticSerial M) {x : Being} {w : M.World}
    (h : DoesOnlyObligatory M x w) : DoesOnlyPermitted M x w := by
  intro a hDa
  exact obligatory_imp_permitted hD (h a hDa)

/-- A morally perfect agent performs every duty. -/
theorem morallyPerfect_does_all_obligations {Being : Type u}
    {M : Frame Being} {x : Being} {w : M.World}
    (h : MorallyPerfect M x w) : DoesAllObligations M x w :=
  h

/-- A morally perfect agent performs no forbidden action. -/
theorem morallyPerfect_no_forbidden_action {Being : Type u}
    {M : Frame Being} {x : Being} {w : M.World}
    (h : MorallyPerfect M x w) {a : M.Action} (hDa : M.Does x w a) :
    ¬ Forbidden M w (fun v => M.Does x v a) := by
  intro hForb
  have hObl : ObligatoryAct M x w
      (.neg (.any (fun b : M.Action => b = a))) := by
    intro v hv
    rintro ⟨b, rfl, hDb⟩
    exact hForb v hv hDb
  have hNo : ¬ DoesAny M x (fun b : M.Action => b = a) w := by
    simpa [ActFormula.Sat] using h.1 _ hObl
  exact hNo ⟨a, rfl, hDa⟩

/-- A morally perfect agent's actions are all permitted. -/
theorem morallyPerfect_actions_permitted {Being : Type u}
    {M : Frame Being} {x : Being} {w : M.World}
    (h : MorallyPerfect M x w) {a : M.Action} (hDa : M.Does x w a) :
    Permitted M w (fun v => M.Does x v a) :=
  morallyPerfect_no_forbidden_action h hDa

/-- If the agent's action profile is constant across worlds, every action
formula has the same truth value everywhere.  Together with seriality and
fulfilled assigned duties this gives moral perfection. -/
theorem morallyPerfect_of_constant_action_profile {Being : Type u}
    {M : Frame Being} (hD : DeonticSerial M) {x : Being} {w : M.World}
    (hConst : ∀ (φ : ActFormula M.Action) (v : M.World),
      ActFormula.Sat M x v φ ↔ ActFormula.Sat M x w φ)
    (hAssigned : ∀ p, M.Assigned x w p → p w) : MorallyPerfect M x w := by
  constructor
  · intro φ hObl
    rcases hD w with ⟨v, hv⟩
    exact (hConst φ v).1 (hObl v hv)
  · exact hAssigned

/-- If an agent performs every action at every world and the deontic
relation is serial and all assigned contents are fulfilled, then the agent is morally perfect everywhere.  This is
a useful non-vacuous existence pattern, not a claim that performing every
action is itself required. -/
theorem morallyPerfect_of_does_everything {Being : Type u}
    {M : Frame Being} (hD : DeonticSerial M) {x : Being}
    (hAll : ∀ w a, M.Does x w a)
    (hAssigned : ∀ w p, M.Assigned x w p → p w) : ∀ w, MorallyPerfect M x w := by
  intro w
  refine morallyPerfect_of_constant_action_profile hD (x := x) (w := w) ?_
    (hAssigned w)
  intro φ
  induction φ with
  | any A =>
      intro v
      simp [ActFormula.Sat, DoesAny, hAll]
  | neg φ ih =>
      intro v
      simp [ActFormula.Sat, ih v]
  | conj φ ψ ihφ ihψ =>
      intro v
      simp [ActFormula.Sat, ihφ v, ihψ v]
  | disj φ ψ ihφ ihψ =>
      intro v
      simp [ActFormula.Sat, ihφ v, ihψ v]

/-! ## Serious actualism, maximal greatness, and the old argument -/

/-- Serious actualism for maximal excellence and for each attribute. -/
def SeriousActualism {Being : Type u} (M : Frame Being) : Prop :=
  (∀ w x, M.MaxExc w x → M.Exists w x) ∧
  (∀ w x, Omniscient M x w → M.Exists w x) ∧
  (∀ w x, M.Omnipotent w x → M.Exists w x) ∧
  (∀ w x, MorallyPerfect M x w → M.Exists w x)

/-- The one-way attribute entailment, with `Omnipotent` still primitive. -/
def AttributeEntailment {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w x, M.MaxExc w x →
    Omniscient M x w ∧ M.Omnipotent w x ∧ MorallyPerfect M x w

/-- The biconditional/definitional reading, for comparison. -/
def AttributeEquivalence {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w x, M.MaxExc w x ↔
    Omniscient M x w ∧ M.Omnipotent w x ∧ MorallyPerfect M x w

/-- Maximal greatness at a world: maximal excellence at every accessible
world. -/
def MaxGreat {Being : Type u} (M : Frame Being) (w : M.World)
    (x : Being) : Prop :=
  ∀ v, M.rel w v → M.MaxExc v x

/-- A maximally great being exists at a world. -/
def GreatExists {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ MaxGreat M w x

/-- Possibly, a maximally great being exists at the evaluation world. -/
def PossibleGreat {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  ∃ v, M.rel w v ∧ GreatExists M v

/-- A maximally excellent being actually exists. -/
def ActualExcellent {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ M.MaxExc w x

theorem maxExc_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) (x : Being) :
    M.MaxExc w x ↔ M.toQFrame.MaxExc w x :=
  Iff.rfl

theorem maxGreat_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) (x : Being) :
    MaxGreat M w x ↔ Plantinga.Modal.MaxGreat M.toQFrame w x :=
  Iff.rfl

theorem greatExists_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) :
    GreatExists M w ↔ Plantinga.Modal.GreatExists M.toQFrame w :=
  Iff.rfl

theorem possibleGreat_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) :
    PossibleGreat M w ↔ Plantinga.Modal.PossibleGreat M.toQFrame w :=
  Iff.rfl

theorem actualExcellent_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) :
    ActualExcellent M w ↔ Plantinga.Modal.ActualExcellent M.toQFrame w :=
  Iff.rfl

/-- Serious actualism for the primitive maximal-excellence predicate gives
serious actualism for the old one-predicate frame. -/
theorem toQFrame_seriousActualism {Being : Type u} {M : Frame Being}
    (h : SeriousActualism M) : Plantinga.Modal.SeriousActualism M.toQFrame := by
  intro w x hx
  exact h.1 w x hx

/-- S5: possible maximal greatness entails actual maximal greatness. -/
theorem S5_PossibleGreat_imp_GreatExists {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  exact (greatExists_iff_toQFrame M w0).2
    (Plantinga.Modal.S5_PossibleGreat_imp_GreatExists
      ((frameClass_iff_qFrameClass .S5 M).1 hS5)
      (toQFrame_seriousActualism hSA) w0
      ((possibleGreat_iff_toQFrame M w0).1 h))

/-- S5: possible maximal greatness entails actual maximal excellence. -/
theorem S5_PossibleGreat_imp_ActualExcellent {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreat M w0 → ActualExcellent M w0 := by
  intro h
  exact (actualExcellent_iff_toQFrame M w0).2
    (Plantinga.Modal.S5_PossibleGreat_imp_ActualExcellent
      ((frameClass_iff_qFrameClass .S5 M).1 hS5)
      (toQFrame_seriousActualism hSA) w0
      ((possibleGreat_iff_toQFrame M w0).1 h))

/-- S5: possible maximal greatness entails the actual existence of an
object that is (factively) omniscient, omnipotent, and morally perfect.
The omniscience and moral-perfection clauses are now semantically
analyzed; `Omnipotent` is still the primitive parameter. -/
theorem S5_PossibleGreat_imp_actualAttributes {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (hAttr : AttributeEntailment M) (w0 : M.World) :
    PossibleGreat M w0 →
      ∃ x, M.Exists w0 x ∧ Omniscient M x w0 ∧
        M.Omnipotent w0 x ∧ MorallyPerfect M x w0 := by
  intro h
  rcases S5_PossibleGreat_imp_GreatExists hS5 hSA w0 h with
    ⟨x, hEx, hMG⟩
  have hMax : M.MaxExc w0 x := hMG w0 (hS5.1 w0)
  rcases hAttr w0 x hMax with ⟨hO, hP, hM⟩
  exact ⟨x, hEx, hO, hP, hM⟩

/-- S5: the witness is omniscient, omnipotent, and morally perfect at
every accessible world. -/
theorem S5_PossibleGreat_imp_boxAttributes {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (hAttr : AttributeEntailment M) (w0 : M.World) :
    PossibleGreat M w0 →
      ∃ x, M.Exists w0 x ∧ ∀ v, M.rel w0 v →
        Omniscient M x v ∧ M.Omnipotent v x ∧ MorallyPerfect M x v := by
  intro h
  rcases S5_PossibleGreat_imp_GreatExists hS5 hSA w0 h with
    ⟨x, hEx, hMG⟩
  exact ⟨x, hEx, fun v hv => hAttr v x (hMG v hv)⟩

/-- S5 with the biconditional reading: actual existence and actual
attributes also follow. -/
theorem S5_PossibleGreat_imp_actualAttributes_of_equiv {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (hAttr : AttributeEquivalence M) (w0 : M.World) :
    PossibleGreat M w0 →
      ∃ x, M.Exists w0 x ∧ Omniscient M x w0 ∧
        M.Omnipotent w0 x ∧ MorallyPerfect M x w0 := by
  intro h
  exact S5_PossibleGreat_imp_actualAttributes hS5 hSA
    (fun w x hMax => (hAttr w x).1 hMax) w0 h

/-! ## Non-vacuity and separation models -/

/-- A two-world rich model in which all attributes hold at every world.
The epistemic relation is the identity, the deontic relation is the
two-world cycle (serial and not reflexive), and the sole action is
performed everywhere. -/
def QF_rich : Frame Unit where
  World := Bool
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True
  Omnipotent := fun _ _ => True
  knows := fun _ w v => v = w
  deon := fun w v => w ≠ v
  Action := Unit
  Does := fun _ _ _ => True

theorem QF_rich_S5 : FrameClass .S5 QF_rich := by
  unfold FrameClass
  simp [Plantinga.Modal.FrameClass, QF_rich, Reflexive, Symmetric, Transitive]

theorem QF_rich_seriousActualism : SeriousActualism QF_rich := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w x h <;> simp [QF_rich]

theorem QF_rich_knowledgeFactive : KnowledgeFactive QF_rich := by
  intro x w
  rfl

theorem QF_rich_omniscient (w : QF_rich.World) :
    Omniscient QF_rich () w := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro P hP v hv
    have hvw : v = w := by simpa [QF_rich] using hv
    subst hvw
    exact hP

theorem QF_rich_deonticSerial : DeonticSerial QF_rich := by
  intro w
  cases w
  · exact ⟨true, by simp [QF_rich]⟩
  · exact ⟨false, by simp [QF_rich]⟩

theorem QF_rich_morallyPerfect (w : QF_rich.World) :
    MorallyPerfect QF_rich () w :=
  morallyPerfect_of_does_everything QF_rich_deonticSerial
    (fun _ _ => trivial) (fun _ _ h => h.elim) w

theorem QF_rich_moralIntegrity (w : QF_rich.World) :
    MoralIntegrity QF_rich () w :=
  ⟨trivial, ⟨(), trivial⟩, QF_rich_morallyPerfect w⟩

theorem QF_rich_attributeEntailment : AttributeEntailment QF_rich := by
  intro w x hMax
  exact ⟨QF_rich_omniscient w, trivial, QF_rich_morallyPerfect w⟩

theorem QF_rich_not_deonticReflexive : ¬ DeonticReflexive QF_rich := by
  intro h
  have h0 : QF_rich.deon false false := h false
  simp [QF_rich] at h0

theorem QF_rich_possibleGreat : PossibleGreat QF_rich false := by
  refine ⟨false, ?_, (), ?_, ?_⟩
  · simp [QF_rich]
  · trivial
  · intro v hv
    simp [QF_rich]

theorem QF_rich_actualAttributes :
    ∃ x, QF_rich.Exists false x ∧ Omniscient QF_rich x false ∧
      QF_rich.Omnipotent false x ∧ MorallyPerfect QF_rich x false :=
  ⟨(), trivial, QF_rich_omniscient false, trivial, QF_rich_morallyPerfect false⟩

/-- The rich assumptions (S5, serious actualism, attribute entailment,
and the possibility premise) are jointly satisfiable. -/
theorem S5_rich_assumptions_consistent :
    FrameClass .S5 QF_rich ∧ SeriousActualism QF_rich ∧
      AttributeEntailment QF_rich ∧ KnowledgeFactive QF_rich ∧
      DeonticSerial QF_rich ∧ PossibleGreat QF_rich false :=
  ⟨QF_rich_S5, QF_rich_seriousActualism, QF_rich_attributeEntailment,
    QF_rich_knowledgeFactive, QF_rich_deonticSerial, QF_rich_possibleGreat⟩

/-- A two-world model in which everything except omniscience holds:
knowledge is universal, so the actual world is not known in the
full-proposition sense. -/
def QF_notOmni : Frame Unit where
  World := Bool
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True
  Omnipotent := fun _ _ => True
  knows := fun _ _ _ => True
  deon := fun w v => w ≠ v
  Action := Unit
  Does := fun _ _ _ => True

theorem QF_notOmni_S5 : FrameClass .S5 QF_notOmni := by
  unfold FrameClass
  simp [Plantinga.Modal.FrameClass, QF_notOmni, Reflexive, Symmetric, Transitive]

theorem QF_notOmni_seriousActualism : SeriousActualism QF_notOmni := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w x h <;> simp [QF_notOmni]

theorem QF_notOmni_knowledgeFactive : KnowledgeFactive QF_notOmni := by
  intro x w
  simp [QF_notOmni]

theorem QF_notOmni_deonticSerial : DeonticSerial QF_notOmni := by
  intro w
  cases w
  · exact ⟨true, by simp [QF_notOmni]⟩
  · exact ⟨false, by simp [QF_notOmni]⟩

theorem QF_notOmni_morallyPerfect (w : QF_notOmni.World) :
    MorallyPerfect QF_notOmni () w :=
  morallyPerfect_of_does_everything QF_notOmni_deonticSerial
    (fun _ _ => trivial) (fun _ _ h => h.elim) w

theorem QF_notOmni_not_omniscient :
    ¬ Omniscient QF_notOmni () false := by
  intro hO
  have hEq : QF_notOmni.knows () false true ↔ true = false :=
    omniscient_cell_eq (M := QF_notOmni) (x := ()) (w := false)
      (v := true) hO
  exact absurd (hEq.1 trivial) (by decide)

theorem QF_notOmni_not_attributeEntailment :
    ¬ AttributeEntailment QF_notOmni := by
  intro hAttr
  exact QF_notOmni_not_omniscient
    (hAttr false () trivial).1

/-- A two-world model in which omniscience holds but moral perfection
fails: at world `false` the god performs its only action, while its sole
deontic alternative is world `true`, where that action is not performed. -/
def QF_notMoral : Frame Unit where
  World := Bool
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun w _ => w = false
  Omnipotent := fun _ _ => True
  knows := fun _ w v => v = w
  deon := fun w v => w ≠ v
  Action := Unit
  Does := fun _ w _ => w = false

theorem QF_notMoral_S5 : FrameClass .S5 QF_notMoral := by
  unfold FrameClass
  simp [Plantinga.Modal.FrameClass, QF_notMoral, Reflexive, Symmetric, Transitive]

theorem QF_notMoral_omniscient (w : QF_notMoral.World) :
    Omniscient QF_notMoral () w := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro P hP v hv
    have hvw : v = w := by simpa [QF_notMoral] using hv
    subst hvw
    exact hP

theorem QF_notMoral_not_morallyPerfect :
    ¬ MorallyPerfect QF_notMoral () false := by
  intro h
  have hObl : ObligatoryAct QF_notMoral () false
      (.neg (.any (fun a : Unit => a = ()))) := by
    intro v hv
    have hv' : v = true := by
      cases v
      · exact absurd rfl hv
      · rfl
    subst hv'
    simp [ActFormula.Sat, DoesAny, QF_notMoral]
  have hNo : ¬ DoesAny QF_notMoral () (fun a : Unit => a = ()) false := by
    simpa [ActFormula.Sat] using h.1 _ hObl
  exact hNo ⟨(), rfl, by simp [QF_notMoral]⟩

theorem QF_notMoral_attributeEntailment_fails :
    ¬ AttributeEntailment QF_notMoral := by
  intro hAttr
  exact QF_notMoral_not_morallyPerfect
    (hAttr false () (by simp [QF_notMoral])).2.2

/-- The S4 countermodel from the main development, now with the rich
semantic layer: `false` sees both worlds, `true` only itself; maximal
excellence holds only at `true`. -/
def QF_richS4 : Frame Unit where
  World := Bool
  rel := fun w v => w = false ∨ v = true
  Exists := fun _ _ => True
  MaxExc := fun w _ => w = true
  Omnipotent := fun w _ => w = true
  knows := fun _ w v => v = w
  deon := fun w v => w ≠ v
  Action := Unit
  Does := fun _ _ _ => True

theorem QF_richS4_S4 : FrameClass .S4 QF_richS4 := by
  unfold FrameClass
  simp [Plantinga.Modal.FrameClass, QF_richS4, Reflexive, Transitive]

theorem QF_richS4_seriousActualism : SeriousActualism QF_richS4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w x h <;> simp [QF_richS4]

theorem QF_richS4_deonticSerial : DeonticSerial QF_richS4 := by
  intro w
  cases w
  · exact ⟨true, by simp [QF_richS4]⟩
  · exact ⟨false, by simp [QF_richS4]⟩

theorem QF_richS4_attributeEntailment :
    AttributeEntailment QF_richS4 := by
  intro w x hMax
  have hw : w = true := by simpa [QF_richS4] using hMax
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rfl
    · intro P hP v hv
      have hvw : v = w := by simpa [QF_richS4] using hv
      subst hvw
      exact hP
  · simpa [QF_richS4] using hMax
  · exact morallyPerfect_of_does_everything QF_richS4_deonticSerial
      (fun _ _ => trivial) (fun _ _ h => h.elim) w

theorem QF_richS4_possibleGreat : PossibleGreat QF_richS4 false := by
  refine ⟨true, ?_, (), ?_, ?_⟩
  · simp [QF_richS4]
  · trivial
  · intro v hv
    have hv' : v = true := by simpa [QF_richS4] using hv
    subst hv'
    simp [QF_richS4]

theorem QF_richS4_not_greatExists : ¬ GreatExists QF_richS4 false := by
  rintro ⟨x, hEx, hMG⟩
  have h0 : QF_richS4.MaxExc false x := hMG false (by simp [QF_richS4])
  simp [QF_richS4] at h0

/-- The S4 countermodel survives the rich semantic layer. -/
theorem S4_bare_MOA_invalid :
    ¬ (∀ (M : Frame Unit), FrameClass .S4 M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_richS4_not_greatExists
    (h QF_richS4 QF_richS4_S4 QF_richS4_seriousActualism false
      QF_richS4_possibleGreat)

end Plantinga.Modal.RichAttributes
