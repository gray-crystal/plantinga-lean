import Plantinga.FirstOrder.Bridge
import Plantinga.Modal.Perfections

set_option autoImplicit false

/-!
# The first-order argument with the three perfections explicit

`Plantinga.Modal.Perfections` realizes the definitional (biconditional)
reading of maximal excellence as the conjunction of omniscience,
omnipotence, and moral perfection.  Here we connect that semantic
expansion to the object-language Hilbert development.  The weaker,
text-near one-way reading is developed at the semantic level in
`Modal/AttributeEntailment.lean`; it is not duplicated as a separate
object-language syntax with three predicate symbols.

The object language keeps its single excellence predicate `E`; the model
`richModel` interprets `E` as the conjunction of the three perfections.
This is enough for the **simple** version of the attribute
formalization: the attributes are explicit in the semantics, while the
existing syntactic derivation for the one-predicate language applies
without change.  We do not claim to have introduced three separate
predicate symbols into the syntax; that would require a separate
predicate-substitution theorem or new derivations.
-/

namespace Plantinga.Modal.FO

universe u

variable {Being : Type u}

/-- Forget the three perfections to get a first-order frame. -/
def richFrame (M : Perfections.Frame Being) : Frame Being :=
  ofQFrame M.toQFrame

/-- Interpret the object-language excellence predicate as the conjunction
of omniscience, omnipotence, and moral perfection. -/
def richModel (M : Perfections.Frame Being) : Model (richFrame M) Unit :=
  ofQModel M.toQFrame

/-- The object-language predicate `E` means the conjunction of the three
perfections in a `richModel`. -/
theorem richModel_interp (M : Perfections.Frame Being)
    (w : M.World) (x : Being) :
    (richModel M).interp () w x ↔
      M.Omniscient w x ∧ M.Omnipotent w x ∧ M.MorallyPerfect w x :=
  Iff.rfl

/-- The frame class is unchanged by forgetting the three perfections. -/
theorem richFrame_frameClass {S : System} (M : Perfections.Frame Being) :
    FrameClass S (richFrame M) ↔ Perfections.FrameClass S M := by
  exact ofQFrame_frameClass M.toQFrame

theorem richModel_seriousActualism {M : Perfections.Frame Being}
    (hSA : Perfections.SeriousActualism M) :
    SeriousActualism (richFrame M) (richModel M) :=
  (ofQModel_seriousActualism M.toQFrame).2
    (Perfections.toQFrame_seriousActualism hSA)

/-! ## The object-language formulas under the rich interpretation -/

theorem ASat_possibleGreatActual_iff_rich (M : Perfections.Frame Being)
    (w : M.World) (σ : Nat → Being) :
    ASat (richFrame M) (richModel M) w σ possibleGreatActual ↔
      Perfections.PossibleGreat M w := by
  simpa [richFrame, richModel, Perfections.PossibleGreat] using
    (ASat_possibleGreatActual_iff (Q := M.toQFrame) w σ)

theorem ASat_greatExistsActual_iff_rich (M : Perfections.Frame Being)
    (w : M.World) (σ : Nat → Being) :
    ASat (richFrame M) (richModel M) w σ greatExistsActual ↔
      Perfections.GreatExists M w := by
  simpa [richFrame, richModel, Perfections.GreatExists] using
    (ASat_greatExistsActual_iff (Q := M.toQFrame) w σ)

theorem ASat_actualExcellent_iff_rich (M : Perfections.Frame Being)
    (w : M.World) (σ : Nat → Being) :
    ASat (richFrame M) (richModel M) w σ actualExcellent ↔
      Perfections.ActualExcellent M w := by
  simpa [richFrame, richModel, Perfections.ActualExcellent] using
    (ASat_actualExcellent_iff (Q := M.toQFrame) w σ)

/-! ## Transfer of the syntactic results -/

/-- The actualist argument formula `◇∃x□E(x) → ∃x□E(x)` is valid under
actualist semantics when `E` is read as the conjunction of the three
perfections. -/
theorem S5_rich_actualist_argument_valid
    {M : Perfections.Frame Being} (hS5 : Perfections.FrameClass .S5 M)
    (hSA : Perfections.SeriousActualism M) :
    ∀ (w : M.World) (σ : Nat → Being),
      ASat (richFrame M) (richModel M) w σ moaActual := by
  have hF : FrameClass .S5 (richFrame M) :=
    (richFrame_frameClass M).2 hS5
  exact S5_actualist_argument_valid hF (richModel_seriousActualism hSA)

/-- Under the rich interpretation, possible maximal greatness entails
actual maximal greatness. -/
theorem S5_rich_actualist_possibleGreat_imp_greatExists
    {M : Perfections.Frame Being} (hS5 : Perfections.FrameClass .S5 M)
    (hSA : Perfections.SeriousActualism M) (w : M.World)
    (σ : Nat → Being) :
    ASat (richFrame M) (richModel M) w σ possibleGreatActual →
      ASat (richFrame M) (richModel M) w σ greatExistsActual :=
  S5_rich_actualist_argument_valid hS5 hSA w σ

/-- The actual-excellence corollary formula is also valid under the rich
interpretation of the single excellence predicate. -/
theorem S5_rich_actualist_excellence_valid
    {M : Perfections.Frame Being} (hS5 : Perfections.FrameClass .S5 M)
    (hSA : Perfections.SeriousActualism M) :
    ∀ (w : M.World) (σ : Nat → Being),
      ASat (richFrame M) (richModel M) w σ moaActualExcellent := by
  have hF : FrameClass .S5 (richFrame M) :=
    (richFrame_frameClass M).2 hS5
  exact S5_actualist_excellence_valid hF (richModel_seriousActualism hSA)

/-- Under the rich interpretation, possible maximal greatness entails the
actual existence of a maximally excellent being. -/
theorem S5_rich_actualist_possibleGreat_imp_actualExcellent
    {M : Perfections.Frame Being} (hS5 : Perfections.FrameClass .S5 M)
    (hSA : Perfections.SeriousActualism M) (w : M.World)
    (σ : Nat → Being) :
    ASat (richFrame M) (richModel M) w σ possibleGreatActual →
      ASat (richFrame M) (richModel M) w σ actualExcellent :=
  S5_rich_actualist_excellence_valid hS5 hSA w σ

end Plantinga.Modal.FO
