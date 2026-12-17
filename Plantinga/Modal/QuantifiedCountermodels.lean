import Plantinga.Modal.Countermodels
import Plantinga.Modal.Quantified

set_option autoImplicit false

/-!
# Countermodels for the first-order argument

The models below complement the positive S5 results in
`Quantified.lean`.

* `QF_rt`: an `S4` (hence `T`, `K`) frame with a constant domain.  It
  refutes the bare implication `PossibleGreat → GreatExists`.
* `QF_b`: a `B` frame with a constant domain.  It refutes the bare
  implication, showing why the necessity premise is needed in `B`.
* `QF_k5`: a `K5`/`KD45` frame with a constant domain.  It satisfies
  `PossibleGreat → GreatExists` but refutes actual excellence.
* `QF_varyK5`: a varying-domain `K5`/`KD45` frame satisfying serious
  actualism; it refutes `PossibleGreat → GreatExists`.  This shows that
  S5 is not merely convenient here: domain variation really matters.
* `QF_varyS5`: an S5 frame with varying domains where serious actualism
  fails; it refutes the argument.  Thus serious actualism (or an
  existence clause in maximal greatness) is a genuine assumption.
-/

namespace Plantinga.Modal

/-! ## The `S4`/`T`/`K` model with constant domain -/

def QF_rt : QFrame Unit :=
  { World := W2
    rel := fun w v => w ≤ v
    Exists := fun _ _ => True
    MaxExc := fun w _ => w = (1 : W2) }

theorem QF_rt_K : QFrameClass .K QF_rt := by
  simp [QFrameClass, FrameClass]

theorem QF_rt_T : QFrameClass .T QF_rt := by
  simp [QFrameClass, FrameClass, Reflexive, QF_rt]

theorem QF_rt_S4 : QFrameClass .S4 QF_rt := by
  simp [QFrameClass, FrameClass, Reflexive, Transitive, QF_rt]

theorem QF_rt_SA : SeriousActualism QF_rt := by
  intro w x _
  trivial

theorem QF_rt_PossibleGreat : PossibleGreat QF_rt (0 : W2) := by
  simp [PossibleGreat, GreatExists, MaxGreat, Box, Dia, QF_rt]

theorem QF_rt_not_GreatExists : ¬ GreatExists QF_rt (0 : W2) := by
  simp [GreatExists, MaxGreat, Box, QF_rt]

theorem QF_rt_not_ActualExcellent : ¬ ActualExcellent QF_rt (0 : W2) := by
  simp [ActualExcellent, QF_rt]

/-! ## The `B` model with constant domain -/

def QF_b : QFrame Unit :=
  { World := W3
    rel := R_b
    Exists := fun _ _ => True
    MaxExc := fun w _ => w = (0 : W3) ∨ w = (1 : W3) }

theorem QF_b_B : QFrameClass .B QF_b := by
  unfold QFrameClass FrameClass Reflexive Symmetric QF_b
  decide

theorem QF_b_SA : SeriousActualism QF_b := by
  intro w x _
  trivial

theorem QF_b_PossibleGreat : PossibleGreat QF_b (0 : W3) := by
  simp [PossibleGreat, GreatExists, MaxGreat, Box, Dia, QF_b, R_b] <;> decide

theorem QF_b_not_GreatExists : ¬ GreatExists QF_b (0 : W3) := by
  simp [GreatExists, MaxGreat, Box, QF_b, R_b] <;> decide

/-! ## The `K5`/`KD45` model with constant domain -/

def QF_k5 : QFrame Unit :=
  { World := W2
    rel := R_k5
    Exists := fun _ _ => True
    MaxExc := fun w _ => w = (1 : W2) }

theorem QF_k5_K5 : QFrameClass .K5 QF_k5 := by
  unfold QFrameClass FrameClass Euclidean QF_k5
  decide

theorem QF_k5_KD45 : QFrameClass .KD45 QF_k5 := by
  unfold QFrameClass FrameClass Serial Transitive Euclidean QF_k5
  decide

theorem QF_k5_CD : ConstantDomain QF_k5 := by
  intro w x
  trivial

theorem QF_k5_SA : SeriousActualism QF_k5 := by
  intro w x _
  trivial

theorem QF_k5_PossibleGreat : PossibleGreat QF_k5 (0 : W2) := by
  simp [PossibleGreat, GreatExists, MaxGreat, Box, Dia, QF_k5, R_k5] <;> decide

theorem QF_k5_GreatExists : GreatExists QF_k5 (0 : W2) := by
  simp [GreatExists, MaxGreat, Box, QF_k5, R_k5] <;> decide

theorem QF_k5_not_ActualExcellent : ¬ ActualExcellent QF_k5 (0 : W2) := by
  simp [ActualExcellent, QF_k5]

/-! ## A varying-domain `K5`/`KD45` model with serious actualism -/

def QF_varyK5 : QFrame Unit :=
  { World := W2
    rel := R_k5
    Exists := fun w _ => w = (1 : W2)
    MaxExc := fun w _ => w = (1 : W2) }

theorem QF_varyK5_K5 : QFrameClass .K5 QF_varyK5 := by
  unfold QFrameClass FrameClass Euclidean QF_varyK5
  decide

theorem QF_varyK5_KD45 : QFrameClass .KD45 QF_varyK5 := by
  unfold QFrameClass FrameClass Serial Transitive Euclidean QF_varyK5
  decide

theorem QF_varyK5_SA : SeriousActualism QF_varyK5 := by
  intro w x h
  simpa [QF_varyK5] using h

theorem QF_varyK5_PossibleGreat : PossibleGreat QF_varyK5 (0 : W2) := by
  simp [PossibleGreat, GreatExists, MaxGreat, Box, Dia, QF_varyK5, R_k5] <;> decide

theorem QF_varyK5_not_GreatExists : ¬ GreatExists QF_varyK5 (0 : W2) := by
  simp [GreatExists, MaxGreat, Box, QF_varyK5, R_k5] <;> decide

/-! ## An S5 varying-domain model where serious actualism fails -/

def QF_varyS5 : QFrame Unit :=
  { World := W2
    rel := fun _ _ => True
    Exists := fun w _ => w = (1 : W2)
    MaxExc := fun _ _ => True }

theorem QF_varyS5_S5 : QFrameClass .S5 QF_varyS5 := by
  simp [QFrameClass, FrameClass, Reflexive, Symmetric, Transitive, QF_varyS5]

theorem QF_varyS5_not_SA : ¬ SeriousActualism QF_varyS5 := by
  intro h
  have h' := h (0 : W2) () trivial
  simp [QF_varyS5] at h'

theorem QF_varyS5_PossibleGreat : PossibleGreat QF_varyS5 (0 : W2) := by
  simp [PossibleGreat, GreatExists, MaxGreat, Box, Dia, QF_varyS5]

theorem QF_varyS5_not_GreatExists : ¬ GreatExists QF_varyS5 (0 : W2) := by
  simp [GreatExists, MaxGreat, Box, QF_varyS5]

/-! ## Non-validity statements -/

theorem S4_bare_MOA_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .S4 M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_rt_not_GreatExists (h QF_rt QF_rt_S4 QF_rt_SA (0 : W2)
    QF_rt_PossibleGreat)

theorem T_bare_MOA_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .T M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_rt_not_GreatExists (h QF_rt QF_rt_T QF_rt_SA (0 : W2)
    QF_rt_PossibleGreat)

theorem K_bare_MOA_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .K M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_rt_not_GreatExists (h QF_rt QF_rt_K QF_rt_SA (0 : W2)
    QF_rt_PossibleGreat)

theorem B_bare_MOA_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .B M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_b_not_GreatExists (h QF_b QF_b_B QF_b_SA (0 : W3)
    QF_b_PossibleGreat)

theorem K5_actual_excellence_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .K5 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreat M w → ActualExcellent M w) := by
  intro h
  exact QF_k5_not_ActualExcellent (h QF_k5 QF_k5_K5 QF_k5_CD QF_k5_SA
    (0 : W2) QF_k5_PossibleGreat)

theorem KD45_actual_excellence_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .KD45 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreat M w → ActualExcellent M w) := by
  intro h
  exact QF_k5_not_ActualExcellent (h QF_k5 QF_k5_KD45 QF_k5_CD QF_k5_SA
    (0 : W2) QF_k5_PossibleGreat)

theorem K5_varying_domains_bare_MOA_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .K5 M → SeriousActualism M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_varyK5_not_GreatExists (h QF_varyK5 QF_varyK5_K5 QF_varyK5_SA
    (0 : W2) QF_varyK5_PossibleGreat)

theorem S5_without_serious_actualism_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .S5 M →
        ∀ w, PossibleGreat M w → GreatExists M w) := by
  intro h
  exact QF_varyS5_not_GreatExists (h QF_varyS5 QF_varyS5_S5 (0 : W2)
    QF_varyS5_PossibleGreat)

end Plantinga.Modal
