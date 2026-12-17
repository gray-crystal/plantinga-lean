import Plantinga.Modal.QuantifiedCountermodels

set_option autoImplicit false

/-!
# Maximal excellence entails the three perfections

The main development treats `MaxExc` as a primitive predicate.  In
`Modal/Perfections.lean` we also study the *definitional* reading in which
maximal excellence is literally the conjunction of omniscience,
omnipotence, and moral perfection.  That is a stronger assumption than
the explicit premises of Plantinga's argument, which say that maximal
excellence entails the three perfections.

This module records the weaker, text-near reading:

```text
AttributeEntailment M :
  ∀ w x, M.MaxExc w x → M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x
```

`MaxExc` is still primitive; only the displayed implication is assumed.
The S5 argument and its attribute consequences go through unchanged.  In
particular, `S5_PossibleGreat_imp_actualAttributes` yields actual
omniscience, omnipotence, and moral perfection, and
`S5_PossibleGreat_imp_boxAttributes` yields them at every accessible
world.

The converse is not part of the assumption, and it is not recoverable
from the argument: `QF_attrs` makes all three perfections true of an
existing object while `MaxExc` is false everywhere, so maximal greatness
is not even possible.  This formalizes the direction Plantinga actually
uses: if the three perfections cannot jointly hold, maximal greatness is
impossible; compatibility of the perfections does not by itself establish
maximal excellence.

Nor does the converse alone deliver possible maximal greatness.
`QF_iffAttrs` is a frame in which `MaxExc` and the conjunction of the
three perfections coincide at every world, the perfections actually hold
at the evaluation world, yet no being is maximally excellent at every
world; hence `PossibleGreat` fails.  The gap between possible actual
excellence and possible maximal greatness is a modal gap, not merely a
missing attribute entailment.
-/

namespace Plantinga.Modal.Attributes

universe u

/-- A first-order frame with a primitive maximal-excellence predicate and
three primitive attributes. -/
structure Frame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop
  MaxExc : World → Being → Prop
  Omniscient : World → Being → Prop
  Omnipotent : World → Being → Prop
  MorallyPerfect : World → Being → Prop

/-- Forget the attribute predicates and read the frame as a `QFrame`. -/
def Frame.toQFrame {Being : Type u} (M : Frame Being) : QFrame Being where
  World := M.World
  rel := M.rel
  Exists := M.Exists
  MaxExc := M.MaxExc

/-- The frame class of a system, inherited from its propositional frame. -/
def FrameClass {Being : Type u} (S : System) (M : Frame Being) : Prop :=
  QFrameClass S M.toQFrame

/-- The one-way attribute assumption: maximal excellence entails each of
the three perfections. -/
def AttributeEntailment {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w x, M.MaxExc w x →
    M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x

/-- The biconditional (definitional) attribute reading, used only to
compare with `Modal/Perfections.lean` and in the two-world countermodel
`QF_iffAttrs`. -/
def AttributeEquivalence {Being : Type u} (M : Frame Being) : Prop :=
  ∀ w x, M.MaxExc w x ↔
    M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x

/-- Serious actualism for maximal excellence and for each perfection. -/
def SeriousActualism {Being : Type u} (M : Frame Being) : Prop :=
  (∀ w x, M.MaxExc w x → M.Exists w x) ∧
  (∀ w x, M.Omniscient w x → M.Exists w x) ∧
  (∀ w x, M.Omnipotent w x → M.Exists w x) ∧
  (∀ w x, M.MorallyPerfect w x → M.Exists w x)

/-- The three perfections actually hold of some existing object. -/
def AttributesAt {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ M.Omniscient w x ∧ M.Omnipotent w x ∧
    M.MorallyPerfect w x

/-- Possibly, the three perfections jointly hold of some existing object. -/
def PossibleAttributes {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  ∃ v, M.rel w v ∧ AttributesAt M v

/-- Maximal greatness at a world: maximal excellence in every accessible
world. -/
def MaxGreat {Being : Type u} (M : Frame Being) (w : M.World) (x : Being) : Prop :=
  Plantinga.Modal.MaxGreat M.toQFrame w x

/-- A maximally great being exists at a world. -/
def GreatExists {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.GreatExists M.toQFrame w

/-- Possibly, a maximally great being exists at the evaluation world. -/
def PossibleGreat {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.PossibleGreat M.toQFrame w

/-- A maximally excellent being actually exists. -/
def ActualExcellent {Being : Type u} (M : Frame Being) (w : M.World) : Prop :=
  Plantinga.Modal.ActualExcellent M.toQFrame w

/-- Componentwise serious actualism implies serious actualism for
maximal excellence, which is all the main theorem needs. -/
theorem toQFrame_seriousActualism {Being : Type u} {M : Frame Being}
    (h : SeriousActualism M) :
    Plantinga.Modal.SeriousActualism M.toQFrame :=
  h.1

/-! ## Explicit bridge to the one-predicate `QFrame`

The attribute layer keeps the accessibility structure and maximal-excellence
predicate of `QFrame`; these lemmas record that forgetting the attribute
predicates preserves every predicate used by the main modal argument.  They
are definitional now, so any future change to either side will fail to
typecheck unless the bridge is updated as well. -/

theorem frameClass_iff_qFrameClass {Being : Type u} (S : System)
    (M : Frame Being) : FrameClass S M ↔ QFrameClass S M.toQFrame :=
  Iff.rfl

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

/-! ## Attribute consequences -/

/-- Actual maximal excellence entails the three perfections. -/
theorem actualExcellent_imp_attributes {Being : Type u} {M : Frame Being}
    (hAttr : AttributeEntailment M) {w : M.World}
    (h : ActualExcellent M w) : AttributesAt M w := by
  rcases h with ⟨x, hEx, hMax⟩
  exact ⟨x, hEx, hAttr w x hMax⟩

/-- In S5, possible maximal greatness entails that the three perfections
actually hold of some existing object. -/
theorem S5_PossibleGreat_imp_actualAttributes {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (hAttr : AttributeEntailment M) (w0 : M.World) :
    PossibleGreat M w0 → AttributesAt M w0 := by
  intro h
  exact actualExcellent_imp_attributes hAttr
    (Plantinga.Modal.S5_PossibleGreat_imp_ActualExcellent hS5
      (toQFrame_seriousActualism hSA) w0 h)

/-- In S5, possible maximal greatness entails that the three perfections
hold at every accessible world. -/
theorem S5_PossibleGreat_imp_boxAttributes {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (hAttr : AttributeEntailment M) (w0 : M.World) :
    PossibleGreat M w0 →
      ∃ x, M.Exists w0 x ∧
        ∀ v, M.rel w0 v →
          M.Omniscient v x ∧ M.Omnipotent v x ∧ M.MorallyPerfect v x := by
  intro h
  rcases Plantinga.Modal.S5_PossibleGreat_imp_GreatExists hS5
      (toQFrame_seriousActualism hSA) w0 h with ⟨x, hEx, hMG⟩
  exact ⟨x, hEx, fun v hv => hAttr v x (hMG v hv)⟩

/-! ## Transfer of the main S5/S4 results -/

/-- S5: possible maximal greatness entails actual maximal greatness. -/
theorem S5_PossibleGreat_imp_GreatExists {Being : Type u} {M : Frame Being}
    (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 :=
  Plantinga.Modal.S5_PossibleGreat_imp_GreatExists hS5
    (toQFrame_seriousActualism hSA) w0

/-- S5: possible maximal greatness entails actual maximal excellence. -/
theorem S5_PossibleGreat_imp_ActualExcellent {Being : Type u}
    {M : Frame Being} (hS5 : FrameClass .S5 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreat M w0 → ActualExcellent M w0 :=
  Plantinga.Modal.S5_PossibleGreat_imp_ActualExcellent hS5
    (toQFrame_seriousActualism hSA) w0

/-- Embedding a `QFrame` by making all three perfections coincide with its
maximal excellence.  This is an `iff` frame, so it also illustrates that
the one-way hypothesis is strictly weaker. -/
def ofQFrame {Being : Type u} (Q : QFrame Being) : Frame Being where
  World := Q.World
  rel := Q.rel
  Exists := Q.Exists
  MaxExc := Q.MaxExc
  Omniscient := Q.MaxExc
  Omnipotent := Q.MaxExc
  MorallyPerfect := Q.MaxExc

theorem ofQFrame_attributeEntailment {Being : Type u} (Q : QFrame Being) :
    AttributeEntailment (ofQFrame Q) := by
  intro w x h
  exact ⟨h, h, h⟩

theorem ofQFrame_seriousActualism {Being : Type u} {Q : QFrame Being}
    (h : Plantinga.Modal.SeriousActualism Q) :
    SeriousActualism (ofQFrame Q) :=
  ⟨h, h, h, h⟩

theorem ofQFrame_frameClass {Being : Type u} (S : System) (Q : QFrame Being) :
    FrameClass S (ofQFrame Q) ↔ QFrameClass S Q :=
  Iff.rfl

theorem ofQFrame_greatExists_iff {Being : Type u} (Q : QFrame Being)
    (w : Q.World) :
    GreatExists (ofQFrame Q) w ↔ Plantinga.Modal.GreatExists Q w :=
  Iff.rfl

theorem ofQFrame_possibleGreat_iff {Being : Type u} (Q : QFrame Being)
    (w : Q.World) :
    PossibleGreat (ofQFrame Q) w ↔ Plantinga.Modal.PossibleGreat Q w :=
  Iff.rfl

/-- The S4 countermodel survives the one-way attribute reading. -/
theorem S4_bare_MOA_invalid :
    ¬ (∀ (M : Frame Unit), FrameClass .S4 M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  have hClass : FrameClass .S4 (ofQFrame QF_rt) :=
    (ofQFrame_frameClass .S4 QF_rt).2 QF_rt_S4
  have hSA : SeriousActualism (ofQFrame QF_rt) :=
    ofQFrame_seriousActualism QF_rt_SA
  have hG := h (ofQFrame QF_rt) hClass hSA (0 : W2)
    ((ofQFrame_possibleGreat_iff QF_rt (0 : W2)).2 QF_rt_PossibleGreat)
  exact QF_rt_not_GreatExists
    ((ofQFrame_greatExists_iff QF_rt (0 : W2)).1 hG)

/-- Without serious actualism, S5 still fails in the one-way reading. -/
theorem S5_without_serious_actualism_invalid :
    ¬ (∀ (M : Frame Unit), FrameClass .S5 M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  have hClass : FrameClass .S5 (ofQFrame QF_varyS5) :=
    (ofQFrame_frameClass .S5 QF_varyS5).2 QF_varyS5_S5
  have hG := h (ofQFrame QF_varyS5) hClass (0 : W2)
    ((ofQFrame_possibleGreat_iff QF_varyS5 (0 : W2)).2
      QF_varyS5_PossibleGreat)
  exact QF_varyS5_not_GreatExists
    ((ofQFrame_greatExists_iff QF_varyS5 (0 : W2)).1 hG)

/-! ## Countermodels separating attributes, excellence, and greatness -/

/-- A one-world S5 frame in which all three perfections hold of an existing
object, but maximal excellence is false everywhere.  Hence the attributes
are (even necessarily) instantiated while maximal greatness is impossible. -/
def QF_attrs : Frame Unit where
  World := Unit
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => False
  Omniscient := fun _ _ => True
  Omnipotent := fun _ _ => True
  MorallyPerfect := fun _ _ => True

theorem QF_attrs_attributeEntailment : AttributeEntailment QF_attrs := by
  intro w x h
  exact False.elim h

theorem QF_attrs_seriousActualism : SeriousActualism QF_attrs := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w x h
  · exact False.elim h
  · trivial
  · trivial
  · trivial

theorem QF_attrs_S5 : FrameClass .S5 QF_attrs := by
  unfold FrameClass QFrameClass
  refine ⟨?_, ?_, ?_⟩
  · intro w
    trivial
  · intro w v hv
    trivial
  · intro w v u hv hvu
    trivial

theorem QF_attrs_possibleAttributes : PossibleAttributes QF_attrs () := by
  refine ⟨(), trivial, ?_⟩
  exact ⟨(), trivial, trivial, trivial, trivial⟩

theorem QF_attrs_not_PossibleGreat : ¬ PossibleGreat QF_attrs () := by
  rintro ⟨v, hv, x, hEx, hMG⟩
  exact hMG () trivial

/-- Under the one-way reading, possibility of the three perfections does
not imply possible maximal greatness. -/
theorem possibleAttributes_not_possibleGreat_under_entailment :
    ¬ (∀ (M : Frame Unit), FrameClass .S5 M → SeriousActualism M →
        AttributeEntailment M → ∀ w, PossibleAttributes M w →
          PossibleGreat M w) := by
  intro h
  exact QF_attrs_not_PossibleGreat
    (h QF_attrs QF_attrs_S5 QF_attrs_seriousActualism
      QF_attrs_attributeEntailment () QF_attrs_possibleAttributes)

/-- A two-world S5 frame in which maximal excellence and the conjunction of
the perfections coincide at every world.  The perfections are actually
instantiated at world `0`, but at world `1` they fail; no being is
maximally excellent at every world, so maximal greatness is not possible. -/
def QF_iffAttrs : Frame Unit where
  World := W2
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun w _ => w = (0 : W2)
  Omniscient := fun w _ => w = (0 : W2)
  Omnipotent := fun w _ => w = (0 : W2)
  MorallyPerfect := fun w _ => w = (0 : W2)

theorem QF_iffAttrs_attributeEquivalence :
    AttributeEquivalence QF_iffAttrs := by
  intro w x
  constructor
  · intro h
    exact ⟨h, h, h⟩
  · rintro ⟨h, _hP, _hM⟩
    exact h

theorem QF_iffAttrs_seriousActualism : SeriousActualism QF_iffAttrs := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w x h
  · trivial
  · trivial
  · trivial
  · trivial

theorem QF_iffAttrs_S5 : FrameClass .S5 QF_iffAttrs := by
  unfold FrameClass QFrameClass
  refine ⟨?_, ?_, ?_⟩
  · intro w
    trivial
  · intro w v hv
    trivial
  · intro w v u hv hvu
    trivial

theorem QF_iffAttrs_possibleAttributes :
    PossibleAttributes QF_iffAttrs (0 : W2) := by
  refine ⟨(0 : W2), trivial, ?_⟩
  exact ⟨(), trivial, rfl, rfl, rfl⟩

theorem QF_iffAttrs_ActualExcellent :
    ActualExcellent QF_iffAttrs (0 : W2) := by
  refine ⟨(), trivial, ?_⟩
  rfl

theorem QF_iffAttrs_not_PossibleGreat :
    ¬ PossibleGreat QF_iffAttrs (0 : W2) := by
  rintro ⟨v, hv, x, hEx, hMG⟩
  have hFalse : (1 : W2) = (0 : W2) := hMG (1 : W2) trivial
  exact absurd hFalse (by decide)

end Plantinga.Modal.Attributes
