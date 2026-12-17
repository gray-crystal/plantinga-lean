import Plantinga.Modal.Semantics

set_option autoImplicit false

/-!
# Normal modal systems and frame conditions

We fix a small menu of normal modal logics.  The frame conditions are
the standard ones:

* `T`  : reflexivity
* `B`  : symmetry
* `4`  : transitivity
* `5`  : euclideanness
* `D`  : seriality

The system `B` below is `K + T + B` (reflexive and symmetric frames);
`KB` is `K + B` (symmetric frames only).  We include `KB`, `K5` and
`KB4` as useful control systems.
-/

namespace Plantinga.Modal

universe u

/-- Reflexivity of a frame. -/
def Reflexive (F : Frame) : Prop := ∀ w, F.rel w w

/-- Symmetry of a frame. -/
def Symmetric (F : Frame) : Prop := ∀ {w v}, F.rel w v → F.rel v w

/-- Transitivity of a frame. -/
def Transitive (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel v u → F.rel w u

/-- Euclideanness (`5`): every two successors of a world are related. -/
def Euclidean (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel w u → F.rel v u

/-- Seriality (`D`): every world has a successor. -/
def Serial (F : Frame) : Prop := ∀ w, ∃ v, F.rel w v

/-- The normal modal systems under comparison. -/
inductive System where
  | K
  | T
  | B
  | KB
  | S4
  | K5
  | KD45
  | S5
  | KB4
  deriving DecidableEq, Repr

/-- The frame class of a system. -/
def FrameClass : System → Frame → Prop
  | .K => fun _ => True
  | .T => Reflexive
  | .B => fun F => Reflexive F ∧ Symmetric F
  | .KB => Symmetric
  | .S4 => fun F => Reflexive F ∧ Transitive F
  | .K5 => Euclidean
  | .KD45 => fun F => Serial F ∧ Transitive F ∧ Euclidean F
  | .S5 => fun F => Reflexive F ∧ Symmetric F ∧ Transitive F
  | .KB4 => fun F => Symmetric F ∧ Transitive F

/-- Semantic validity in a modal system. -/
def ValidIn (S : System) {Atom : Type u} (φ : Formula Atom) : Prop :=
  ValidOn (FrameClass S) φ

/-- Monotonicity of validity with respect to frame classes. -/
theorem validOn_mono {Atom : Type u} (P Q : Frame → Prop) {φ : Formula Atom}
    (hPQ : ∀ F, P F → Q F) (h : ValidOn Q φ) : ValidOn P φ :=
  fun F hF => h F (hPQ F hF)

/-! ## Frame-condition lemmas -/

theorem euclidean_of_symmetric_transitive {F : Frame}
    (hs : Symmetric F) (ht : Transitive F) : Euclidean F := by
  intro w v u hwv hwu
  exact ht (hs hwv) hwu

theorem symmetric_of_reflexive_euclidean {F : Frame}
    (hr : Reflexive F) (he : Euclidean F) : Symmetric F := by
  intro w v hwv
  exact he hwv (hr w)

theorem transitive_of_reflexive_euclidean {F : Frame}
    (hr : Reflexive F) (he : Euclidean F) : Transitive F := by
  intro w v u hwv hvu
  have hvw : F.rel v w := he hwv (hr w)
  exact he hvw hvu

/-- `S5` can equivalently be axiomatized by reflexivity and euclideanness. -/
theorem s5_iff_reflexive_euclidean (F : Frame) :
    (Reflexive F ∧ Euclidean F) ↔ FrameClass .S5 F := by
  constructor
  · rintro ⟨hr, he⟩
    exact ⟨hr, symmetric_of_reflexive_euclidean hr he,
      transitive_of_reflexive_euclidean hr he⟩
  · rintro ⟨hr, hs, ht⟩
    exact ⟨hr, euclidean_of_symmetric_transitive hs ht⟩

/-- `KB4` frames are euclidean. -/
theorem kb4_euclidean {F : Frame} (h : FrameClass .KB4 F) : Euclidean F :=
  euclidean_of_symmetric_transitive h.1 h.2

/-! ## Soundness of the characteristic axioms -/

theorem valid_K {Atom : Type u} (φ ψ : Formula Atom) :
    Valid (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ)) := by
  intro F _ M w h hφ v hv
  exact h v hv (hφ v hv)

theorem valid_T {Atom : Type u} (φ : Formula Atom) :
    ValidOn Reflexive (□φ ⟶ φ) := by
  intro F hF M w h
  exact h w (hF w)

theorem valid_four {Atom : Type u} (φ : Formula Atom) :
    ValidOn Transitive (□φ ⟶ □□φ) := by
  intro F hF M w h v hv u hu
  exact h u (hF hv hu)

theorem valid_five {Atom : Type u} (φ : Formula Atom) :
    ValidOn Euclidean (◇φ ⟶ □◇φ) := by
  intro F hF M w h u hwu
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := φ)).1 h with ⟨v, hwv, hv⟩
  exact (Sat.diamond (F := F) (M := M) (w := u) (φ := φ)).2 ⟨v, hF hwu hwv, hv⟩

/-- The dual form of axiom 5, valid on euclidean frames. -/
theorem valid_five_dual {Atom : Type u} (φ : Formula Atom) :
    ValidOn Euclidean (◇□φ ⟶ □φ) := by
  intro F hF M w h u hwu
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := □φ)).1 h with ⟨v, hwv, hv⟩
  exact hv u (hF hwv hwu)

theorem valid_B {Atom : Type u} (φ : Formula Atom) :
    ValidOn Symmetric (φ ⟶ □◇φ) := by
  intro F hF M w hφ v hv
  exact (Sat.diamond (F := F) (M := M) (w := v) (φ := φ)).2 ⟨w, hF hv, hφ⟩

/-- The dual form of axiom B, valid on symmetric frames. -/
theorem valid_B_dual {Atom : Type u} (φ : Formula Atom) :
    ValidOn Symmetric (◇□φ ⟶ φ) := by
  intro F hF M w h
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := □φ)).1 h with ⟨v, hwv, hv⟩
  exact hv w (hF hwv)

theorem valid_D {Atom : Type u} (φ : Formula Atom) :
    ValidOn Serial (□φ ⟶ ◇φ) := by
  intro F hF M w h
  rcases hF w with ⟨v, hwv⟩
  exact (Sat.diamond (F := F) (M := M) (w := w) (φ := φ)).2 ⟨v, hwv, h v hwv⟩

/-- Modal monotonicity: `□(φ → ψ) → (◇φ → ◇ψ)`, valid on all frames. -/
theorem valid_dia_mono {Atom : Type u} (φ ψ : Formula Atom) :
    Valid (□(φ ⟶ ψ) ⟶ (◇φ ⟶ ◇ψ)) := by
  intro F _ M w h hdia
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := φ)).1 hdia with ⟨v, hwv, hv⟩
  exact (Sat.diamond (F := F) (M := M) (w := w) (φ := ψ)).2
    ⟨v, hwv, h v hwv hv⟩

end Plantinga.Modal
