import Plantinga.Modal.Extensions
import Plantinga.Modal.Quantified

set_option autoImplicit false

/-!
# Non-vacuity checks for the frame classes and the first-order assumptions

The completeness and validity theorems are universally quantified over
all frames, models, and worlds.  A theorem of that form can be true
vacuously if the relevant class of frames or the hypotheses are empty
or inconsistent.  This module records small, explicitly inhabited
models:

* `F_top` is a two-world frame with the universal accessibility relation.
  It satisfies every system in `System` and every system in `ExtSystem`
  except `GL`.
* `F_gl` is a two-world transitive irreflexive frame with a decreasing
  rank function, witnessing that `ExtFrameClass .GL` is nonempty.
* `QTop` is a two-world first-order model with a nonempty domain, in
  which all three perfections are universal.  It satisfies
  `SeriousActualism`, `PossibleGreat`, `GreatExists`, and `ActualExcellent`,
  so the assumptions of the S5 theorem are jointly satisfiable.
* `QVary` is a two-world S5 model with a genuinely varying domain: one
  object exists at both worlds and one exists only at `true`.  It satisfies
  `SeriousActualism`, `PossibleGreat`, `GreatExists`, and `ActualExcellent`,
  while failing `ConstantDomain`.  This checks that the S5 theorem is not
  merely a constant-domain phenomenon.
* `M_top` is a propositional model in which both premises of the
  propositional argument are true at a world.

These checks are consistency and non-vacuity tests, not a proof of
semantic adequacy: they do not by themselves show that the predicates
in the Lean model express the intended natural-language notions.
-/

namespace Plantinga.Modal.Nonvacuity

open Plantinga.Modal
open Plantinga.Modal.Ext

/-! ## Propositional frames -/

/-- A two-world frame in which every world is accessible from every world. -/
def F_top : Frame := ⟨Bool, fun _ _ => True⟩

theorem F_top_reflexive : Reflexive F_top := by
  intro w
  trivial

theorem F_top_symmetric : Symmetric F_top := by
  intro w v _
  trivial

theorem F_top_transitive : Transitive F_top := by
  intro w v u _ _
  trivial

theorem F_top_serial : Serial F_top := by
  intro w
  exact ⟨false, trivial⟩

theorem F_top_euclidean : Euclidean F_top := by
  intro w v u _ _
  trivial

theorem F_top_directed : Directed F_top := by
  intro w v u _ _
  exact ⟨false, trivial, trivial⟩

theorem F_top_weaklyConnected : WeaklyConnected F_top := by
  intro w v u _ _
  exact Or.inr (Or.inl trivial)

/-- The universal two-world frame satisfies every system of the original
nine, including the non-reflexive controls. -/
theorem F_top_frameClass : ∀ S : System, FrameClass S F_top
  | .K => by trivial
  | .T => F_top_reflexive
  | .B => ⟨F_top_reflexive, F_top_symmetric⟩
  | .KB => F_top_symmetric
  | .S4 => ⟨F_top_reflexive, F_top_transitive⟩
  | .K5 => F_top_euclidean
  | .KD45 => ⟨F_top_serial, F_top_transitive, F_top_euclidean⟩
  | .S5 => ⟨F_top_reflexive, F_top_symmetric, F_top_transitive⟩
  | .KB4 => ⟨F_top_symmetric, F_top_transitive⟩

/-- The same frame satisfies every extended system except `GL`. -/
theorem F_top_extFrameClass :
    ∀ S : ExtSystem, S ≠ .GL → ExtFrameClass S F_top
  | .K4, _ => F_top_transitive
  | .K42, _ => ⟨F_top_transitive, F_top_directed⟩
  | .K43, _ => ⟨F_top_transitive, F_top_weaklyConnected⟩
  | .KD, _ => F_top_serial
  | .KD4, _ => ⟨F_top_serial, F_top_transitive⟩
  | .KD5, _ => ⟨F_top_serial, F_top_euclidean⟩
  | .K45, _ => ⟨F_top_transitive, F_top_euclidean⟩
  | .S42, _ => ⟨F_top_reflexive, F_top_transitive, F_top_directed⟩
  | .S43, _ => ⟨F_top_reflexive, F_top_transitive, F_top_weaklyConnected⟩
  | .GL, h => (h rfl).elim

/-- A two-world `GL` frame: `true` sees `false`, and nothing else. -/
def F_gl : Frame := ⟨Bool, fun w v => w = true ∧ v = false⟩

/-- Rank function for `F_gl`: the root has rank 1 and the leaf rank 0. -/
def glRank : F_gl.World → Nat
  | true => 1
  | false => 0

theorem F_gl_GLFrame : ExtFrameClass .GL F_gl := by
  refine ⟨?_, ?_, ⟨glRank, ?_⟩⟩
  · intro w v u hwv hvu
    rcases hwv with ⟨rfl, rfl⟩
    rcases hvu with ⟨h, _⟩
    cases h
  · intro w hw
    rcases hw with ⟨h1, h2⟩
    rw [h1] at h2
    cases h2
  · intro w v hwv
    rcases hwv with ⟨rfl, rfl⟩
    simp [glRank]

/-- The `GL` frame class is nonempty. -/
theorem GLFrame_nonempty : ∃ F : Frame, ExtFrameClass .GL F :=
  ⟨F_gl, F_gl_GLFrame⟩

/-! ## Propositional premises are satisfiable -/

/-- A model on `F_top` in which the single atom is true everywhere. -/
def M_top : Model F_top Unit := ⟨fun _ _ => True⟩

/-- Both premises of the propositional argument are true at a world in an
S5 model. -/
theorem S5_premises_satisfiable :
    ∃ (M : Model F_top Unit) (w : F_top.World),
      FrameClass .S5 F_top ∧
        Sat M w (◇ (Plantinga.Modal.G0)) ∧
        Sat M w (□ ((Plantinga.Modal.G0) ⟶ □ (Plantinga.Modal.G0))) := by
  refine ⟨M_top, false, F_top_frameClass .S5, ?_, ?_⟩
  · simp [M_top, F_top, Sat]
  · simp [M_top, F_top, Sat]

/-! ## A non-vacuous first-order S5 model -/

/-- A two-world first-order model with a nonempty domain in which maximally
excellent existence holds at every world. -/
def QTop : QFrame Unit where
  World := Bool
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True

/-- `QTop` satisfies every original modal system, in particular `S5`. -/
theorem QTop_frameClass (S : System) : QFrameClass S QTop :=
  F_top_frameClass S

/-- The domain of `QTop` is nonempty. -/
theorem QTop_domain_nonempty : Nonempty Unit := ⟨()⟩

theorem QTop_seriousActualism : SeriousActualism QTop := by
  intro w x _
  trivial

theorem QTop_possibleGreat : PossibleGreat QTop false := by
  refine ⟨true, trivial, (), trivial, ?_⟩
  intro v _
  trivial

theorem QTop_greatExists : GreatExists QTop false := by
  refine ⟨(), trivial, ?_⟩
  intro v _
  trivial

theorem QTop_actualExcellent : ActualExcellent QTop false :=
  ⟨(), trivial, trivial⟩

theorem QTop_boxGreatExists : Box QTop (GreatExists QTop) false := by
  intro v _
  refine ⟨(), trivial, ?_⟩
  intro u _
  trivial

/-- The assumptions of the first-order S5 theorem, together with
`PossibleGreat`, are jointly satisfied by `QTop`. -/
theorem S5_firstOrder_assumptions_consistent :
    QFrameClass .S5 QTop ∧ SeriousActualism QTop ∧
      PossibleGreat QTop false ∧ GreatExists QTop false ∧
      ActualExcellent QTop false :=
  ⟨QTop_frameClass .S5, QTop_seriousActualism, QTop_possibleGreat,
    QTop_greatExists, QTop_actualExcellent⟩

/-! ## A genuinely varying-domain S5 model -/

/-- A two-world S5 model whose domain changes between worlds: at `false`
only `true` exists; at `true` both `true` and `false` exist.  `MaxExc`
holds exactly of `true`, and every world is accessible from every world. -/
def QVary : QFrame Bool where
  World := Bool
  rel := fun _ _ => True
  Exists := fun w b => b = true ∨ w = true
  MaxExc := fun _ b => b = true

/-- `QVary` satisfies every core modal system, in particular `S5`. -/
theorem QVary_frameClass (S : System) : QFrameClass S QVary :=
  F_top_frameClass S

/-- The domain of `QVary` is not constant: `false` does not exist at the
world `false`. -/
theorem QVary_not_constantDomain : ¬ ConstantDomain QVary := by
  intro h
  have h' : QVary.Exists false false := h false false
  simp [QVary] at h'

theorem QVary_seriousActualism : SeriousActualism QVary := by
  intro w b h
  have hb : b = true := by simpa [QVary] using h
  simp [QVary, hb]

theorem QVary_possibleGreat : PossibleGreat QVary false := by
  refine ⟨true, trivial, true, ?_, ?_⟩
  · simp [QVary]
  · intro v _
    simp [QVary]

theorem QVary_greatExists : GreatExists QVary false := by
  refine ⟨true, ?_, ?_⟩
  · simp [QVary]
  · intro v _
    simp [QVary]

theorem QVary_actualExcellent : ActualExcellent QVary false :=
  ⟨true, by simp [QVary], by simp [QVary]⟩

theorem QVary_boxGreatExists : Box QVary (GreatExists QVary) false := by
  intro v _
  refine ⟨true, ?_, ?_⟩
  · simp [QVary]
  · intro u _
    simp [QVary]

/-- The S5 main-theorem assumptions and the key positive claims are jointly
satisfied in a model where the object domain genuinely varies. -/
theorem S5_varyingDomain_assumptions_consistent :
    QFrameClass .S5 QVary ∧ SeriousActualism QVary ∧ ¬ ConstantDomain QVary ∧
      PossibleGreat QVary false ∧ GreatExists QVary false ∧
      ActualExcellent QVary false :=
  ⟨QVary_frameClass .S5, QVary_seriousActualism, QVary_not_constantDomain,
    QVary_possibleGreat, QVary_greatExists, QVary_actualExcellent⟩

end Plantinga.Modal.Nonvacuity
