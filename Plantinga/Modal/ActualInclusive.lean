import Plantinga.Modal.QuantifiedCountermodels
import Plantinga.Modal.Extensions

set_option autoImplicit false

/-!
# Sensitivity to the "all possible worlds" reading

The main semantics of `MaxGreat` uses only the worlds accessible from the
world of evaluation:

`MaxGreat M w x := ∀ v, w R v → MaxExc v x`.

This module records a second reading, in which "all possible worlds" also
includes the actual/evaluation world.  It is a *local* variant: only the
definition of maximal greatness is strengthened to include `MaxExc w x`;
the box modality and the possibility operator keep their original meaning.

* `MaxGreatIncl`, `GreatExistsIncl`, and `PossibleGreatIncl` are the
  actual-inclusive analogues of the main definitions.
* In every first-order system whose frames are reflexive (`T`, `B`, `S4`,
  `S5`) reflexivity makes the two readings pointwise equivalent, so the
  main S5 argument is unaffected.
* In `KB4`, the possibility premise itself makes the evaluation and
  accessible worlds locally reflexive; the two possibility predicates
  agree, and the argument's conclusions survive.
* In `K5`/`KD45` the readings come apart.  The finite model `QF_k5` from
  `QuantifiedCountermodels.lean` satisfies `PossibleGreatIncl` at world
  `0`, but not `GreatExistsIncl`; the current reading satisfies both.  The
  same underlying frame is also a `K45`/`KD5` frame.
* The variant is *not* a complete "all worlds" semantics.  It only changes
  `MaxGreat`; `Dia` still quantifies over accessible worlds.  In a
  non-reflexive frame without successors, `QF_dead` satisfies
  `GreatExistsIncl` vacuously but not `PossibleGreatIncl`
  (`greatExistsIncl_not_imp_possibleGreatIncl`).  The K5/KD45 material is a
  sensitivity diagnostic (REPORT appendix A), not a resolution of the
  reading issue and not part of the main comparison table.

This is a semantic-sensitivity result, not a replacement for the main
definitions and not a claim that one reading is the uniquely correct
translation of Plantinga.
-/

namespace Plantinga.Modal

open Plantinga.Modal.Ext

universe u

/-- Actual-inclusive maximal greatness: maximal excellence at the world of
evaluation and at every accessible world. -/
def MaxGreatIncl {Being : Type u} (M : QFrame Being) (w : M.World)
    (x : Being) : Prop :=
  M.MaxExc w x ∧ MaxGreat M w x

/-- A maximally great being exists at a world, under the actual-inclusive
reading of maximal greatness. -/
def GreatExistsIncl {Being : Type u} (M : QFrame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ MaxGreatIncl M w x

/-- Possibly, an actually-inclusively maximally great being exists. -/
def PossibleGreatIncl {Being : Type u} (M : QFrame Being) (w : M.World) : Prop :=
  Dia M (GreatExistsIncl M) w

/-! ## Local reflexivity and equivalence -/

/-- At a reflexive world, actual-inclusive maximal greatness coincides with
ordinary maximal greatness. -/
theorem maxGreatIncl_iff_maxGreat_of_refl {Being : Type u} {M : QFrame Being}
    {w : M.World} {x : Being} (hww : M.rel w w) :
    MaxGreatIncl M w x ↔ MaxGreat M w x := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨h w hww, h⟩

/-- At a reflexive world, the two existence predicates coincide. -/
theorem greatExistsIncl_iff_greatExists_of_refl {Being : Type u}
    {M : QFrame Being} {w : M.World} (hww : M.rel w w) :
    GreatExistsIncl M w ↔ GreatExists M w := by
  constructor
  · rintro ⟨x, hEx, hMG⟩
    exact ⟨x, hEx, hMG.2⟩
  · rintro ⟨x, hEx, hMG⟩
    exact ⟨x, hEx, (maxGreatIncl_iff_maxGreat_of_refl hww).2 hMG⟩

/-- If every world accessible from `w` is reflexive, the two possibility
predicates coincide at `w`. -/
theorem possibleGreatIncl_iff_possibleGreat_of_accessible_refl {Being : Type u}
    {M : QFrame Being}
    (hR : ∀ {w v : M.World}, M.rel w v → M.rel v v) (w : M.World) :
    PossibleGreatIncl M w ↔ PossibleGreat M w := by
  constructor
  · rintro ⟨v, hwv, hG⟩
    exact ⟨v, hwv, (greatExistsIncl_iff_greatExists_of_refl (hR hwv)).1 hG⟩
  · rintro ⟨v, hwv, hG⟩
    exact ⟨v, hwv, (greatExistsIncl_iff_greatExists_of_refl (hR hwv)).2 hG⟩

/-- Under global reflexivity, the two possibility predicates agree
everywhere. -/
theorem possibleGreatIncl_iff_possibleGreat_of_reflexive {Being : Type u}
    {M : QFrame Being} (hR : ∀ w, M.rel w w) (w : M.World) :
    PossibleGreatIncl M w ↔ PossibleGreat M w :=
  possibleGreatIncl_iff_possibleGreat_of_accessible_refl (fun _ => hR _) w

/-! ## S5 is unaffected -/

theorem S5_GreatExistsIncl_iff_GreatExists {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (w0 : M.World) :
    GreatExistsIncl M w0 ↔ GreatExists M w0 :=
  greatExistsIncl_iff_greatExists_of_refl (hS5.1 w0)

theorem S5_PossibleGreatIncl_iff_PossibleGreat {Being : Type u}
    {M : QFrame Being} (hS5 : QFrameClass .S5 M) (w0 : M.World) :
    PossibleGreatIncl M w0 ↔ PossibleGreat M w0 :=
  possibleGreatIncl_iff_possibleGreat_of_accessible_refl
    (fun {_w _v} _ => hS5.1 _v) w0

/-- The S5 first-order conclusion survives the actual-inclusive reading of
maximal greatness. -/
theorem S5_PossibleGreatIncl_imp_GreatExistsIncl {Being : Type u}
    {M : QFrame Being} (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreatIncl M w0 → GreatExistsIncl M w0 := by
  intro h
  have hP : PossibleGreat M w0 :=
    (S5_PossibleGreatIncl_iff_PossibleGreat hS5 w0).1 h
  have hG : GreatExists M w0 :=
    S5_PossibleGreat_imp_GreatExists hS5 hSA w0 hP
  exact (S5_GreatExistsIncl_iff_GreatExists hS5 w0).2 hG

/-- The S5 actual-excellence conclusion also survives the actual-inclusive
reading. -/
theorem S5_PossibleGreatIncl_imp_ActualExcellent {Being : Type u}
    {M : QFrame Being} (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreatIncl M w0 → ActualExcellent M w0 := by
  intro h
  have hP : PossibleGreat M w0 :=
    (S5_PossibleGreatIncl_iff_PossibleGreat hS5 w0).1 h
  exact S5_PossibleGreat_imp_ActualExcellent hS5 hSA w0 hP

/-! ## KB4 is also unaffected, because possibility supplies local reflexivity -/

theorem KB4_PossibleGreatIncl_iff_PossibleGreat {Being : Type u}
    {M : QFrame Being} (hKB4 : QFrameClass .KB4 M) (w0 : M.World) :
    PossibleGreatIncl M w0 ↔ PossibleGreat M w0 :=
  possibleGreatIncl_iff_possibleGreat_of_accessible_refl
    (fun {_w _v} hwv => KB4_accessible_world_refl hKB4 hwv) w0

theorem KB4_PossibleGreatIncl_imp_GreatExistsIncl {Being : Type u}
    {M : QFrame Being} (hKB4 : QFrameClass .KB4 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreatIncl M w0 → GreatExistsIncl M w0 := by
  intro h
  rcases h with ⟨v, hwv, hGv⟩
  have hP : PossibleGreat M w0 :=
    ⟨v, hwv,
      (greatExistsIncl_iff_greatExists_of_refl
        (KB4_accessible_world_refl hKB4 hwv)).1 hGv⟩
  have hG : GreatExists M w0 :=
    KB4_PossibleGreat_imp_GreatExists hKB4 hSA w0 hP
  exact (greatExistsIncl_iff_greatExists_of_refl
    (KB4_possible_world_refl hKB4 hwv)).2 hG

/-- Under the actual-inclusive reading, the `KB4` actual-excellence
corollary also survives: symmetry alone suffices. -/
theorem KB4_PossibleGreatIncl_imp_ActualExcellent {Being : Type u}
    {M : QFrame Being} (hKB4 : QFrameClass .KB4 M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreatIncl M w0 → ActualExcellent M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hMaxExc : M.MaxExc w0 x := hMGv.2 w0 (hKB4.1 hwv)
  exact ⟨x, hSA w0 x hMaxExc, hMaxExc⟩

/-- Under the actual-inclusive reading, the `KB` actual-excellence
corollary also survives. -/
theorem KB_PossibleGreatIncl_imp_ActualExcellent {Being : Type u}
    {M : QFrame Being} (hKB : QFrameClass .KB M) (hSA : SeriousActualism M)
    (w0 : M.World) : PossibleGreatIncl M w0 → ActualExcellent M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hMaxExc : M.MaxExc w0 x := hMGv.2 w0 (hKB hwv)
  exact ⟨x, hSA w0 x hMaxExc, hMaxExc⟩

/-! ## The K5 / KD45 countermodel -/

/-- Under the main reading, `QF_k5` satisfies `□GreatExists` at world `0`
(every accessible world is `1`). -/
theorem QF_k5_BoxGreatExists :
    Box QF_k5 (GreatExists QF_k5) (0 : W2) := by
  intro v hv
  have hv1 : v = (1 : W2) := by
    simpa [QF_k5, R_k5] using hv
  subst hv1
  refine ⟨(), trivial, ?_⟩
  intro u hu
  have hu1 : u = (1 : W2) := by
    simpa [QF_k5, R_k5] using hu
  subst hu1
  simp [QF_k5]

/-- Under the actual-inclusive reading, `QF_k5` still satisfies the
possibility premise at world `0`. -/
theorem QF_k5_actualInclusive_possibleGreat :
    PossibleGreatIncl QF_k5 (0 : W2) := by
  simp [PossibleGreatIncl, GreatExistsIncl, MaxGreatIncl,
    MaxGreat, Box, Dia, QF_k5, R_k5] <;> decide

/-- Under the actual-inclusive reading, `QF_k5` does not satisfy great
existence at world `0`: the actual world is not among its own successors. -/
theorem QF_k5_actualInclusive_not_greatExists :
    ¬ GreatExistsIncl QF_k5 (0 : W2) := by
  simp [GreatExistsIncl, MaxGreatIncl, MaxGreat, Box, QF_k5, R_k5] <;> decide

theorem QF_k5_actualInclusive_not_actualExcellent :
    ¬ ActualExcellent QF_k5 (0 : W2) :=
  QF_k5_not_ActualExcellent

/-- The same model still satisfies `□GreatExistsIncl` at world `0`, so
"necessary existence without actual existence" remains visible in this
model even under the actual-inclusive reading. -/
theorem QF_k5_actualInclusive_boxGreatExists :
    Box QF_k5 (GreatExistsIncl QF_k5) (0 : W2) := by
  intro v hv
  have hv1 : v = (1 : W2) := by
    simpa [QF_k5, R_k5] using hv
  subst hv1
  refine ⟨(), trivial, ?_⟩
  constructor
  · simp [QF_k5]
  · intro u hu
    have hu1 : u = (1 : W2) := by
      simpa [QF_k5, R_k5] using hu
    subst hu1
    simp [QF_k5]

/-- The underlying frame of `QF_k5` is also a `K45` frame. -/
theorem QF_k5_underlying_K45 :
    ExtFrameClass .K45 { World := QF_k5.World, rel := QF_k5.rel } := by
  simpa [QF_k5, F_k5] using F_k5_K45

/-- The underlying frame of `QF_k5` is also a `KD5` frame. -/
theorem QF_k5_underlying_KD5 :
    ExtFrameClass .KD5 { World := QF_k5.World, rel := QF_k5.rel } := by
  simpa [QF_k5, F_k5] using F_k5_KD5

/-- Under the actual-inclusive reading, constant-domain `K5` no longer
validates the implication `PossibleGreat → GreatExists`. -/
theorem K5_actualInclusive_greatExists_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .K5 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreatIncl M w → GreatExistsIncl M w) := by
  intro h
  exact QF_k5_actualInclusive_not_greatExists
    (h QF_k5 QF_k5_K5 QF_k5_CD QF_k5_SA (0 : W2)
      QF_k5_actualInclusive_possibleGreat)

/-- The same for constant-domain `KD45`. -/
theorem KD45_actualInclusive_greatExists_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .KD45 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreatIncl M w → GreatExistsIncl M w) := by
  intro h
  exact QF_k5_actualInclusive_not_greatExists
    (h QF_k5 QF_k5_KD45 QF_k5_CD QF_k5_SA (0 : W2)
      QF_k5_actualInclusive_possibleGreat)

/-- Under the actual-inclusive reading, constant-domain `K5` still does not
validate `PossibleGreat → ActualExcellent`. -/
theorem K5_actualInclusive_actualExcellent_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .K5 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreatIncl M w → ActualExcellent M w) := by
  intro h
  exact QF_k5_actualInclusive_not_actualExcellent
    (h QF_k5 QF_k5_K5 QF_k5_CD QF_k5_SA (0 : W2)
      QF_k5_actualInclusive_possibleGreat)

/-- The same for constant-domain `KD45`. -/
theorem KD45_actualInclusive_actualExcellent_invalid :
    ¬ (∀ (M : QFrame Unit), QFrameClass .KD45 M → ConstantDomain M →
        SeriousActualism M → ∀ w, PossibleGreatIncl M w → ActualExcellent M w) := by
  intro h
  exact QF_k5_actualInclusive_not_actualExcellent
    (h QF_k5 QF_k5_KD45 QF_k5_CD QF_k5_SA (0 : W2)
      QF_k5_actualInclusive_possibleGreat)

/-! ## The local variant is not a complete "all worlds" semantics -/

/-- A one-world frame with no accessible worlds.  It is a `K5` frame
(the Euclidean condition is vacuous) and is not reflexive. -/
def QF_dead : QFrame Unit :=
  { World := Unit
    rel := fun _ _ => False
    Exists := fun _ _ => True
    MaxExc := fun _ _ => True }

theorem QF_dead_K5 : QFrameClass .K5 QF_dead := by
  intro w v u hwv _hwu
  exact False.elim hwv

theorem QF_dead_not_reflexive :
    ¬ Reflexive { World := QF_dead.World, rel := QF_dead.rel } := by
  intro h
  exact h ()

theorem QF_dead_constantDomain : ConstantDomain QF_dead := by
  intro w x
  trivial

theorem QF_dead_seriousActualism : SeriousActualism QF_dead := by
  intro w x _h
  trivial

/-- At the dead-end world, actual-inclusive great existence holds
vacuously: every accessible world (there are none) is maximally excellent,
and the object exists at the evaluation world. -/
theorem QF_dead_GreatExistsIncl : GreatExistsIncl QF_dead () := by
  refine ⟨(), trivial, trivial, ?_⟩
  intro v hv
  exact False.elim hv

/-- The same holds under the main reading; the dead end is not a defect
introduced by the local variant. -/
theorem QF_dead_GreatExists : GreatExists QF_dead () := by
  refine ⟨(), trivial, ?_⟩
  intro v hv
  exact False.elim hv

/-- Yet the ordinary possibility operator sees no accessible world, so
possible actual-inclusive great existence fails. -/
theorem QF_dead_not_PossibleGreatIncl : ¬ PossibleGreatIncl QF_dead () := by
  rintro ⟨v, hv, _⟩
  exact hv

/-- The same failure under the main reading. -/
theorem QF_dead_not_PossibleGreat : ¬ PossibleGreat QF_dead () := by
  rintro ⟨v, hv, _⟩
  exact hv

/-- The local actual-inclusive variant does not validate "actual existence
implies possibility" in non-reflexive frames: `Dia` still quantifies only
over accessible worlds. -/
theorem greatExistsIncl_not_imp_possibleGreatIncl :
    ¬ (∀ (M : QFrame Unit) (w : M.World),
        GreatExistsIncl M w → PossibleGreatIncl M w) := by
  intro h
  exact QF_dead_not_PossibleGreatIncl
    (h QF_dead () QF_dead_GreatExistsIncl)

end Plantinga.Modal
