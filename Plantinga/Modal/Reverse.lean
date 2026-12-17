import Plantinga.Modal.Propositional
import Plantinga.Modal.Countermodels

set_option autoImplicit false

/-!
# The reverse argument and the symmetry problem

The reverse modal ontological argument (RMOA) takes the same necessity
premise `□(G → □G)` but starts from the possibility of God's
non-existence:

* `◇¬G`
* `□(G → □G)`
* therefore `¬G`, and in S5 even `□¬G`.

We formalize both the actual and the necessary conclusion.  The main
philosophical point is that S5 validates both the forward argument
(from `◇G` to `G`) and the reverse argument (from `◇¬G` to `¬G`), so
the choice between the two possibility premises is not settled by the
modal logic alone.  In S4 there is an asymmetry: the forward argument
to actual existence is invalid, while the reverse argument to actual
non-existence is valid.
-/

namespace Plantinga.Modal

universe u

/-- The reverse argument, concluding actual non-existence. -/
def RMOA {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  ((◇¬ₘ G) ∧ₘ (□(G ⟶ □G))) ⟶ (¬ₘ G)

/-- The reverse argument, concluding necessary non-existence. -/
def RMOABox {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  ((◇¬ₘ G) ∧ₘ (□(G ⟶ □G))) ⟶ (□(¬ₘ G))

/-! ## Positive results -/

/-- On euclidean frames, the reverse argument yields necessary
non-existence. -/
theorem valid_RMOABox_of_euclidean {Atom : Type u} (G : Formula Atom) :
    ValidOn Euclidean (RMOABox G) := by
  intro F hE M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := ¬ₘ G)).1 hP1 with
    ⟨u, hwu, hnu⟩
  intro v hwv
  intro hvG
  have hvBox : Sat M v (□G) := hP2 v hwv hvG
  exact hnu (hvBox u (hE hwv hwu))

/-- On reflexive frames, the reverse argument yields actual
non-existence. -/
theorem valid_RMOA_of_reflexive {Atom : Type u} (G : Formula Atom) :
    ValidOn Reflexive (RMOA G) := by
  intro F hR M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := ¬ₘ G)).1 hP1 with
    ⟨u, hwu, hnu⟩
  intro hGw
  have hwBox : Sat M w (□G) := hP2 w (hR w) hGw
  exact hnu (hwBox u hwu)

theorem valid_S4_RMOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .S4 (RMOA G) :=
  validOn_mono (FrameClass .S4) Reflexive (fun _ h => h.1)
    (valid_RMOA_of_reflexive G)

theorem valid_T_RMOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .T (RMOA G) :=
  validOn_mono (FrameClass .T) Reflexive (fun _ h => h)
    (valid_RMOA_of_reflexive G)

theorem valid_S5_RMOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (RMOA G) :=
  validOn_mono (FrameClass .S5) Reflexive (fun _ h => h.1)
    (valid_RMOA_of_reflexive G)

theorem valid_K5_RMOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .K5 (RMOABox G) :=
  validOn_mono (FrameClass .K5) Euclidean (fun _ h => h)
    (valid_RMOABox_of_euclidean G)

theorem valid_KD45_RMOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KD45 (RMOABox G) :=
  validOn_mono (FrameClass .KD45) Euclidean (fun _ h => h.2.2)
    (valid_RMOABox_of_euclidean G)

theorem valid_S5_RMOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (RMOABox G) :=
  validOn_mono (FrameClass .S5) Euclidean
    (fun _ h => euclidean_of_symmetric_transitive h.2.1 h.2.2)
    (valid_RMOABox_of_euclidean G)

theorem valid_KB4_RMOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (RMOABox G) :=
  validOn_mono (FrameClass .KB4) Euclidean (fun _ h => kb4_euclidean h)
    (valid_RMOABox_of_euclidean G)

/-- In `B`, the reverse argument yields necessary non-existence. -/
theorem valid_B_RMOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .B (RMOABox G) := by
  intro F hB M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := ¬ₘ G)).1 hP1 with
    ⟨u, hwu, hnu⟩
  intro v hwv
  intro hvG
  have hvBox : Sat M v (□G) := hP2 v hwv hvG
  have hwG : Sat M w G := hvBox w (hB.2 hwv)
  have hwBox : Sat M w (□G) := hP2 w (hB.1 w) hwG
  exact hnu (hwBox u hwu)

theorem valid_B_RMOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .B (RMOA G) :=
  validOn_mono (FrameClass .B) Reflexive (fun _ h => h.1)
    (valid_RMOA_of_reflexive G)

/-- In `KB4`, the reverse argument yields actual non-existence.  The
possibility premise gives an edge `wRu`; symmetry and transitivity then
make `w` accessible from itself, which is enough for `T`-style
reasoning. -/
theorem valid_KB4_RMOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (RMOA G) := by
  intro F hKB4 M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := ¬ₘ G)).1 hP1 with
    ⟨u, hwu, hnu⟩
  intro hGw
  have huw : F.rel u w := hKB4.1 hwu
  have hww : F.rel w w := hKB4.2 hwu huw
  have hwBox : Sat M w (□G) := hP2 w hww hGw
  exact hnu (hwBox u hwu)

theorem M_kb_refutes_RMOA :
    ¬ Sat M_kb (0 : W3) (RMOA (G0 : Formula Unit)) := by
  simp [RMOA, Sat, M_kb, F_kb, R_kb] <;> decide

theorem M_kb_refutes_RMOABox :
    ¬ Sat M_kb (0 : W3) (RMOABox (G0 : Formula Unit)) := by
  simp [RMOABox, Sat, M_kb, F_kb, R_kb] <;> decide

/-- A two-world `K` countermodel to `RMOA`: world `0` sees only `1`,
`G` is true at `0` and false at `1`. -/
def F_k_rmoa : Frame := ⟨W2, fun w v => w = (0 : W2) ∧ v = (1 : W2)⟩

def M_k_rmoa : Model F_k_rmoa Unit := ⟨fun _ w => w = (0 : W2)⟩

theorem F_k_rmoa_K : FrameClass .K F_k_rmoa := by
  trivial

theorem M_k_rmoa_refutes_RMOA :
    ¬ Sat M_k_rmoa (0 : W2) (RMOA (G0 : Formula Unit)) := by
  simp [RMOA, Sat, M_k_rmoa, F_k_rmoa] <;> decide

/-- A `K5`/`KD45` countermodel to `RMOA`: `0` sees only `1`, `G` is
true at `0` and false at `1`. -/
def M_k5_rmoa : Model F_k5 Unit := ⟨fun _ w => w = (0 : W2)⟩

theorem M_k5_rmoa_refutes_RMOA :
    ¬ Sat M_k5_rmoa (0 : W2) (RMOA (G0 : Formula Unit)) := by
  simp [RMOA, Sat, M_k5_rmoa, F_k5, R_k5] <;> decide

theorem not_valid_K_RMOA :
    ¬ ValidIn .K (RMOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_k_rmoa) (M := M_k_rmoa) (w := (0 : W2))
    F_k_rmoa_K M_k_rmoa_refutes_RMOA

theorem not_valid_KB_RMOA :
    ¬ ValidIn .KB (RMOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KB) (F := F_kb) (M := M_kb) (w := (0 : W3))
    F_kb_KB M_kb_refutes_RMOA

theorem not_valid_K5_RMOA :
    ¬ ValidIn .K5 (RMOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K5) (F := F_k5) (M := M_k5_rmoa) (w := (0 : W2))
    F_k5_K5 M_k5_rmoa_refutes_RMOA

theorem not_valid_KD45_RMOA :
    ¬ ValidIn .KD45 (RMOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KD45) (F := F_k5) (M := M_k5_rmoa) (w := (0 : W2))
    F_k5_KD45 M_k5_rmoa_refutes_RMOA

theorem not_valid_KB_RMOABox :
    ¬ ValidIn .KB (RMOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KB) (F := F_kb) (M := M_kb) (w := (0 : W3))
    F_kb_KB M_kb_refutes_RMOABox

/-! ## Symmetry and asymmetry -/

/-- S5 validates both the forward argument and the reverse argument. -/
theorem S5_symmetry :
    ValidIn .S5 (MOA (G0 : Formula Unit)) ∧
      ValidIn .S5 (RMOABox (G0 : Formula Unit)) :=
  ⟨valid_S5_MOA G0, valid_S5_RMOABox G0⟩

/-- In S4 the forward argument to actual existence fails, while the
reverse argument to actual non-existence succeeds.  This is a formal
asymmetry between the two directions. -/
theorem S4_asymmetry :
    ValidIn .S4 (RMOA (G0 : Formula Unit)) ∧
      ¬ ValidIn .S4 (MOA (G0 : Formula Unit)) :=
  ⟨valid_S4_RMOA G0, not_valid_S4_MOA⟩

/-- S4 does not validate the necessary conclusion of the reverse
argument.  The same countermodel that refutes `MOA` also refutes
`RMOABox`. -/
theorem M_rt_refutes_RMOABox :
    ¬ Sat M_rt (0 : W2) (RMOABox (G0 : Formula Unit)) := by
  simp [RMOABox, Sat, M_rt, F_rt] <;> decide

theorem not_valid_S4_RMOABox :
    ¬ ValidIn .S4 (RMOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .S4) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S4 M_rt_refutes_RMOABox

theorem not_valid_T_RMOABox :
    ¬ ValidIn .T (RMOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .T) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_T M_rt_refutes_RMOABox

theorem not_valid_K_RMOABox :
    ¬ ValidIn .K (RMOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_K M_rt_refutes_RMOABox

/-- If the necessity premise holds, the two possibility premises
`◇G` and `◇¬G` cannot both hold in an S5 frame.  The symmetry problem
is therefore a debate about which possibility premise to accept, not a
debate about the modal logic alone. -/
theorem S5_incompatible_possibilities {Atom : Type u} {G : Formula Atom}
    {F : Frame} (hS5 : FrameClass .S5 F) (M : Model F Atom) (w : F.World)
    (hP2 : Sat M w (□(G ⟶ □G)))
    (hPossG : Sat M w (◇G))
    (hPossNotG : Sat M w (◇¬ₘ G)) : False := by
  have hpre : Sat M w ((◇G) ∧ₘ (□(G ⟶ □G))) := by
    rw [Sat.and]
    exact ⟨hPossG, hP2⟩
  have hBox : Sat M w (□G) :=
    valid_S5_MOABox G F hS5 M w hpre
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := ¬ₘ G)).1 hPossNotG with
    ⟨v, hwv, hnv⟩
  exact hnv (hBox v hwv)

end Plantinga.Modal
