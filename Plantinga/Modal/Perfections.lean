import Plantinga.Modal.QuantifiedCountermodels

set_option autoImplicit false

/-!
# The definitional reading of maximal excellence

The main development treats maximal excellence as one primitive predicate
`MaxExc`.  In this module we record the stronger, *definitional* reading
in which maximal excellence is literally the conjunction of omniscience,
omnipotence, and moral perfection:

```text
MaxExc(w, x)  :=  Omniscient(w, x) ∧ Omnipotent(w, x) ∧ MorallyPerfect(w, x)
```

This biconditional reading is a common reconstruction, and Plantinga
himself says that the relevant premises may be regarded as consequences
of a definition.  The explicit premises in his presentation, however, are
one-way; the weaker reading (maximal excellence entails the three
perfections, but is not identified with them) is formalized in
`Modal/AttributeEntailment.lean`.

The three perfections are still *primitive* predicates of the semantic
frame.  We do not define omniscience as knowledge of all truths,
omnipotence as the ability to bring about any possible state, or moral
perfection as always doing what is right.  Those are the "complex"
analyses; the modest formalization here only makes the conjunction
explicit.  Its purpose is to show that the logical results do not depend
on the internal structure of maximal excellence.

The construction is a semantic transfer for the named results; it is not
a general conservativity theorem, and the two maps are not inverses on
the three attributes (`Frame` is strictly richer than `QFrame`):

* `Frame.toQFrame` forgets the three perfections and returns the old
  `QFrame` with `MaxExc` interpreted as their conjunction;
* `Frame.ofQFrame` embeds every old `QFrame` by making all three
  perfections coincide with its `MaxExc`.

Serious actualism is imposed on **each** perfection, not only on their
conjunction.  This is Plantinga's own reading: a non-existent object has
no properties at all, so in particular it is not omniscient, omnipotent,
or morally perfect.  Componentwise serious actualism implies serious
actualism for the conjunction, which is all the old theorems need.

As a consequence the S5 validity theorem and the S4 countermodel both
transport without change.  The object-language proofs are reused through
`Plantinga.FirstOrder.Perfections`; the one object-language predicate is
interpreted as the conjunction of the three perfections.
-/

namespace Plantinga.Modal.Perfections

universe u

/-- A first-order Kripke frame whose maximal excellence is unpacked into
omniscience, omnipotence, and moral perfection. -/
structure Frame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop
  Omniscient : World → Being → Prop
  Omnipotent : World → Being → Prop
  MorallyPerfect : World → Being → Prop

/-- Forget the three perfections and recover the earlier one-predicate
semantic embedding. -/
def Frame.toQFrame {Being : Type u} (M : Frame Being) : QFrame Being where
  World := M.World
  rel := M.rel
  Exists := M.Exists
  MaxExc := fun w x =>
    M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x

/-- Embed a one-predicate frame by identifying all three perfections with
its maximal excellence. -/
def Frame.ofQFrame {Being : Type u} (Q : QFrame Being) : Frame Being where
  World := Q.World
  rel := Q.rel
  Exists := Q.Exists
  Omniscient := Q.MaxExc
  Omnipotent := Q.MaxExc
  MorallyPerfect := Q.MaxExc

/-- The frame class of a system, inherited from the propositional frame. -/
def FrameClass {Being : Type u} (S : System) (M : Frame Being) : Prop :=
  Plantinga.Modal.QFrameClass S M.toQFrame

/-- Serious actualism, component by component. -/
def SeriousActualism {Being : Type u} (M : Frame Being) : Prop :=
  (∀ w x, M.Omniscient w x → M.Exists w x) ∧
  (∀ w x, M.Omnipotent w x → M.Exists w x) ∧
  (∀ w x, M.MorallyPerfect w x → M.Exists w x)

/-- Componentwise serious actualism gives serious actualism for the
conjunction of the three perfections. -/
theorem toQFrame_seriousActualism {Being : Type u} {M : Frame Being}
    (h : SeriousActualism M) :
    Plantinga.Modal.SeriousActualism M.toQFrame := by
  rintro w x ⟨hO, _hP, _hM⟩
  exact h.1 w x hO

/-- If a one-predicate frame satisfies serious actualism, then so does its
three-perfection expansion. -/
theorem ofQFrame_seriousActualism {Being : Type u} {Q : QFrame Being}
    (h : Plantinga.Modal.SeriousActualism Q) :
    SeriousActualism (Frame.ofQFrame Q) :=
  ⟨h, h, h⟩

/-- The frame class of an embedded one-predicate frame is the original
frame class: the accessibility structure is unchanged. -/
theorem ofQFrame_frameClass {Being : Type u} (S : System) (Q : QFrame Being) :
    FrameClass S (Frame.ofQFrame Q) ↔ Plantinga.Modal.QFrameClass S Q := by
  unfold FrameClass Plantinga.Modal.QFrameClass
  rfl

/-- The conjunction of the three perfections. -/
def MaxExc {Being : Type u} (M : Frame Being) (w : M.World)
    (x : Being) : Prop :=
  M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x

/-- `MaxExc` is the interpretation of the one-predicate `MaxExc` under
`toQFrame`. -/
theorem toQFrame_maxExc {Being : Type u} (M : Frame Being)
    (w : M.World) (x : Being) :
    M.toQFrame.MaxExc w x ↔ MaxExc M w x :=
  Iff.rfl

/-- Necessarily omniscient, omnipotent, and morally perfect. -/
def MaxGreat {Being : Type u} (M : Frame Being) (w : M.World)
    (x : Being) : Prop :=
  Plantinga.Modal.MaxGreat M.toQFrame w x

/-- A maximally great being exists at a world. -/
def GreatExists {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.GreatExists M.toQFrame w

/-- Possibly, a maximally great being exists at the actual world. -/
def PossibleGreat {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.PossibleGreat M.toQFrame w

/-- A being that is actually omniscient, omnipotent, and morally perfect
exists at a world. -/
def ActualExcellent {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.ActualExcellent M.toQFrame w

/-! ## Explicit bridge to the one-predicate `QFrame`

`toQFrame` forgets the three primitive perfections by replacing maximal
excellence with their conjunction.  The following lemmas record that the
main predicates are preserved by this forgetful map. -/

theorem frameClass_iff_qFrameClass {Being : Type u} (S : System)
    (M : Frame Being) : FrameClass S M ↔ Plantinga.Modal.QFrameClass S M.toQFrame :=
  Iff.rfl

theorem maxExc_iff_toQFrame {Being : Type u} (M : Frame Being)
    (w : M.World) (x : Being) :
    MaxExc M w x ↔ M.toQFrame.MaxExc w x :=
  (toQFrame_maxExc M w x).symm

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

/-! ## Unpacking lemmas -/

/-- `□(O ∧ P ∧ M)` is equivalent to `□O ∧ □P ∧ □M`. -/
theorem maxGreat_iff_boxes {Being : Type u} (M : Frame Being)
    (w : M.World) (x : Being) :
    MaxGreat M w x ↔
      (∀ v, M.rel w v → M.Omniscient v x) ∧
      (∀ v, M.rel w v → M.Omnipotent v x) ∧
      (∀ v, M.rel w v → M.MorallyPerfect v x) := by
  constructor
  · intro h
    exact ⟨fun v hv => (h v hv).1,
      fun v hv => (h v hv).2.1,
      fun v hv => (h v hv).2.2⟩
  · rintro ⟨hO, hP, hM⟩ v hv
    exact ⟨hO v hv, hP v hv, hM v hv⟩

/-- Actual maximal excellence is actual omniscience, omnipotence, and
moral perfection. -/
theorem actualExcellent_iff_attributes {Being : Type u} (M : Frame Being)
    (w : M.World) :
    ActualExcellent M w ↔
      ∃ x, M.Exists w x ∧ M.Omniscient w x ∧ M.Omnipotent w x ∧
        M.MorallyPerfect w x := by
  constructor
  · rintro ⟨x, hEx, hO, hP, hM⟩
    exact ⟨x, hEx, hO, hP, hM⟩
  · rintro ⟨x, hEx, hO, hP, hM⟩
    exact ⟨x, hEx, hO, hP, hM⟩

/-- A maximally great being exists iff some existing object is omniscient,
omnipotent, and morally perfect at every accessible world. -/
theorem greatExists_iff_attributes {Being : Type u} (M : Frame Being)
    (w : M.World) :
    GreatExists M w ↔
      ∃ x, M.Exists w x ∧
        (∀ v, M.rel w v → M.Omniscient v x) ∧
        (∀ v, M.rel w v → M.Omnipotent v x) ∧
        (∀ v, M.rel w v → M.MorallyPerfect v x) := by
  constructor
  · rintro ⟨x, hEx, hMG⟩
    exact ⟨x, hEx, (maxGreat_iff_boxes M w x).1 hMG⟩
  · rintro ⟨x, hEx, hAttrs⟩
    exact ⟨x, hEx, (maxGreat_iff_boxes M w x).2 hAttrs⟩

/-! ## Transfer of the main results -/

/-- S5: possible maximal greatness entails actual maximal greatness, now
with maximal excellence unpacked into the three perfections. -/
theorem S5_PossibleGreat_imp_GreatExists {Being : Type u} {M : Frame Being}
    (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  exact Plantinga.Modal.S5_PossibleGreat_imp_GreatExists
    hS5 (toQFrame_seriousActualism hSA) w0 h

/-- S5: possible maximal greatness entails actual maximal excellence, now
with maximal excellence unpacked into the three perfections. -/
theorem S5_PossibleGreat_imp_ActualExcellent {Being : Type u} {M : Frame Being}
    (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → ActualExcellent M w0 := by
  intro h
  exact Plantinga.Modal.S5_PossibleGreat_imp_ActualExcellent
    hS5 (toQFrame_seriousActualism hSA) w0 h

/-- In an `ofQFrame` model the three perfections all coincide with the old
`MaxExc`; their conjunction is therefore equivalent to `MaxExc`. -/
theorem ofQFrame_maxExc {Being : Type u} (Q : QFrame Being)
    (w : Q.World) (x : Being) :
    MaxExc (Frame.ofQFrame Q) w x ↔ Q.MaxExc w x := by
  constructor
  · rintro ⟨h, _hP, _hM⟩
    exact h
  · intro h
    exact ⟨h, h, h⟩

/-- Every old model can be read as a three-perfection model in which the
three attributes coincide with maximal excellence. -/
theorem ofQFrame_greatExists_iff {Being : Type u} (Q : QFrame Being)
    (w : Q.World) :
    GreatExists (Frame.ofQFrame Q) w ↔ Plantinga.Modal.GreatExists Q w := by
  constructor
  · rintro ⟨x, hEx, hMG⟩
    refine ⟨x, hEx, ?_⟩
    intro v hv
    exact (ofQFrame_maxExc Q v x).1 (hMG v hv)
  · rintro ⟨x, hEx, hMG⟩
    refine ⟨x, hEx, ?_⟩
    intro v hv
    exact (ofQFrame_maxExc Q v x).2 (hMG v hv)

theorem ofQFrame_possibleGreat_iff {Being : Type u} (Q : QFrame Being)
    (w : Q.World) :
    PossibleGreat (Frame.ofQFrame Q) w ↔ Plantinga.Modal.PossibleGreat Q w := by
  constructor
  · rintro ⟨v, hwv, hG⟩
    exact ⟨v, hwv, (ofQFrame_greatExists_iff Q v).1 hG⟩
  · rintro ⟨v, hwv, hG⟩
    exact ⟨v, hwv, (ofQFrame_greatExists_iff Q v).2 hG⟩

theorem ofQFrame_actualExcellent_iff {Being : Type u} (Q : QFrame Being)
    (w : Q.World) :
    ActualExcellent (Frame.ofQFrame Q) w ↔ Plantinga.Modal.ActualExcellent Q w := by
  constructor
  · rintro ⟨x, hEx, hM⟩
    exact ⟨x, hEx, (ofQFrame_maxExc Q w x).1 hM⟩
  · rintro ⟨x, hEx, hM⟩
    exact ⟨x, hEx, (ofQFrame_maxExc Q w x).2 hM⟩

/-- The S4 countermodel remains a countermodel after the three perfections
are made explicit. -/
theorem S4_bare_MOA_invalid :
    ¬ (∀ (M : Frame Unit), FrameClass .S4 M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  have hClass : FrameClass .S4 (Frame.ofQFrame QF_rt) :=
    (ofQFrame_frameClass .S4 QF_rt).2 QF_rt_S4
  have hG := h (Frame.ofQFrame QF_rt)
    hClass
    (ofQFrame_seriousActualism QF_rt_SA)
    (0 : W2)
    ((ofQFrame_possibleGreat_iff QF_rt (0 : W2)).2 QF_rt_PossibleGreat)
  exact QF_rt_not_GreatExists
    ((ofQFrame_greatExists_iff QF_rt (0 : W2)).1 hG)

/-- Without serious actualism even S5 fails in the three-perfection
reading, just as in the one-predicate reading. -/
theorem S5_without_serious_actualism_invalid :
    ¬ (∀ (M : Frame Unit), FrameClass .S5 M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  have hClass : FrameClass .S5 (Frame.ofQFrame QF_varyS5) :=
    (ofQFrame_frameClass .S5 QF_varyS5).2 QF_varyS5_S5
  have hG := h (Frame.ofQFrame QF_varyS5)
    hClass
    (0 : W2)
    ((ofQFrame_possibleGreat_iff QF_varyS5 (0 : W2)).2
      QF_varyS5_PossibleGreat)
  exact QF_varyS5_not_GreatExists
    ((ofQFrame_greatExists_iff QF_varyS5 (0 : W2)).1 hG)

/-- The S5 countermodel without serious actualism still violates serious
actualism after the three perfections are made explicit. -/
theorem ofQFrame_varyS5_not_seriousActualism :
    ¬ SeriousActualism (Frame.ofQFrame QF_varyS5) := by
  intro h
  apply QF_varyS5_not_SA
  intro w x hx
  exact h.1 w x hx

end Plantinga.Modal.Perfections
