import Plantinga.FirstOrder.Argument
import Plantinga.Modal.Quantified

set_option autoImplicit false

/-!
# Bridge to the original semantic first-order development

`Quantified.lean` uses a semantic embedding with a `QFrame` carrying
`Exists` and `MaxExc`.  We show that its predicates `PossibleGreat`,
`GreatExists`, and `ActualExcellent` are the readings of the object
language formulas `possibleGreatActual`, `greatExistsActual`, and
`actualExcellent` under actualist semantics.  This connects the new
syntactic derivation with the earlier semantic results.
-/

namespace Plantinga.Modal.FO

universe u

variable {Being : Type u}

/-- Forget the predicate interpretation of a `QFrame` to get an `FO`
frame. -/
def ofQFrame (Q : Plantinga.Modal.QFrame Being) : Frame Being where
  World := Q.World
  rel := Q.rel
  Exists := Q.Exists

/-- The one-predicate model corresponding to a `QFrame`, with `E` read as
`MaxExc`. -/
def ofQModel (Q : Plantinga.Modal.QFrame Being) : Model (ofQFrame Q) Unit where
  interp := fun _ w x => Q.MaxExc w x

theorem ofQFrame_frameClass {S : System} (Q : Plantinga.Modal.QFrame Being) :
    FrameClass S (ofQFrame Q) ↔ Plantinga.Modal.QFrameClass S Q :=
  Iff.rfl

theorem ofQModel_seriousActualism (Q : Plantinga.Modal.QFrame Being) :
    SeriousActualism (ofQFrame Q) (ofQModel Q) ↔
      Plantinga.Modal.SeriousActualism Q := by
  constructor
  · intro h w x hx
    exact h () w x hx
  · intro h P w x hx
    cases P
    exact h w x hx

theorem ASat_possibleGreatActual_iff (Q : Plantinga.Modal.QFrame Being)
    (w : Q.World) (σ : Nat → Being) :
    ASat (ofQFrame Q) (ofQModel Q) w σ possibleGreatActual ↔
      Plantinga.Modal.PossibleGreat Q w := by
  simp [possibleGreatActual, ASat, Sat, ofQFrame, ofQModel,
    Plantinga.Modal.PossibleGreat, Plantinga.Modal.Dia,
    Plantinga.Modal.GreatExists, Plantinga.Modal.MaxGreat,
    Plantinga.Modal.Box]

theorem ASat_greatExistsActual_iff (Q : Plantinga.Modal.QFrame Being)
    (w : Q.World) (σ : Nat → Being) :
    ASat (ofQFrame Q) (ofQModel Q) w σ greatExistsActual ↔
      Plantinga.Modal.GreatExists Q w := by
  simp [greatExistsActual, ASat, Sat, ofQFrame, ofQModel,
    Plantinga.Modal.GreatExists, Plantinga.Modal.MaxGreat,
    Plantinga.Modal.Box]

theorem ASat_actualExcellent_iff (Q : Plantinga.Modal.QFrame Being)
    (w : Q.World) (σ : Nat → Being) :
    ASat (ofQFrame Q) (ofQModel Q) w σ actualExcellent ↔
      Plantinga.Modal.ActualExcellent Q w := by
  simp [actualExcellent, ASat, Sat, ofQFrame, ofQModel,
    Plantinga.Modal.ActualExcellent]

/-- The original semantic S5 theorem is recovered from the syntactic
derivation plus relativization and soundness. -/
theorem S5_possibleGreat_imp_greatExists_from_syntax
    [Inhabited Being]
    (Q : Plantinga.Modal.QFrame Being) (hS5 : Plantinga.Modal.QFrameClass .S5 Q)
    (hSA : Plantinga.Modal.SeriousActualism Q) (w : Q.World) :
    Plantinga.Modal.PossibleGreat Q w → Plantinga.Modal.GreatExists Q w := by
  intro hP
  let σ : Nat → Being := fun _ => default
  have hF : FrameClass .S5 (ofQFrame Q) := (ofQFrame_frameClass Q).2 hS5
  have hSA' : SeriousActualism (ofQFrame Q) (ofQModel Q) :=
    (ofQModel_seriousActualism Q).2 hSA
  have hPrem : ASat (ofQFrame Q) (ofQModel Q) w σ possibleGreatActual :=
    (ASat_possibleGreatActual_iff Q w σ).2 hP
  have hConc := S5_actualist_possibleGreat_imp_greatExists hF hSA' w σ hPrem
  exact (ASat_greatExistsActual_iff Q w σ).1 hConc

end Plantinga.Modal.FO
