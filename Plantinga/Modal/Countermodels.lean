import Plantinga.Modal.Propositional

set_option autoImplicit false

/-!
# Finite countermodels

Each negative entry in the comparison table is backed by an explicit
finite Kripke model.  The worlds are `Fin 2` or `Fin 3`; the valuations
and frame conditions are checked by `simp`/`decide`.

The models are:

* `F_rt`, `M_rt`: two worlds `0, 1` with `0` seeing both `0` and `1`,
  and `1` seeing only itself; `G` is true only at `1`.  This is a
  reflexive and transitive frame (so a `T` and an `S4` frame), and it
  refutes all four claims.
* `F_kb`, `M_kb`: three worlds with `0` symmetric to `1` and `2`, no
  loops; `G` is true at `0, 1`.  This is a `KB` frame.  It satisfies
  `MOA` but refutes `MOABox` and `◇□G → □G`.
* `F_b`, `M_b`: `0` symmetric to `1` and `2` with all loops; `G` true at
  `0, 1`.  This is a `B` frame.  It refutes the bare collapse
  `◇□G → □G`.  At world `0` the necessity premise is false (since `G`
  holds at `0` while `□G` fails), which is exactly why `B` needs the
  necessity premise as an explicit assumption.
* `F_k5`, `M_k5`: `0` sees only `1`, and `1` sees only itself; `G` is
  true only at `1`.  This is a `K5` and `KD45` frame.  It satisfies
  `MOABox` and `◇□G → □G` but refutes `MOA` and `◇□G → G`.
-/

namespace Plantinga.Modal

universe u

/-- The proposition used in the countermodels: "God exists". -/
abbrev G0 : Formula Unit := Formula.atom ()

abbrev W2 := Fin 2
abbrev W3 := Fin 3

/-! ## The `T`/`S4` countermodel -/

/-- Reflexive and transitive frame on two worlds, with `0` seeing both
worlds and `1` seeing only itself. -/
def F_rt : Frame := ⟨W2, fun w v => w ≤ v⟩

/-- `G` is true only at world `1`. -/
def M_rt : Model F_rt Unit := ⟨fun _ w => w = (1 : W2)⟩

theorem F_rt_T : FrameClass .T F_rt := by
  simp [FrameClass, Reflexive, F_rt]

theorem F_rt_S4 : FrameClass .S4 F_rt := by
  simp [FrameClass, Reflexive, Transitive, F_rt]

theorem F_rt_K : FrameClass .K F_rt := by
  trivial

theorem M_rt_refutes_DiaBoxImpBox :
    ¬ Sat M_rt (0 : W2) (DiaBoxImpBox G0) := by
  simp [DiaBoxImpBox, Sat, M_rt, F_rt] <;> decide

theorem M_rt_refutes_DiaBoxImpG :
    ¬ Sat M_rt (0 : W2) (DiaBoxImpG G0) := by
  simp [DiaBoxImpG, Sat, M_rt, F_rt] <;> decide

theorem M_rt_refutes_MOA : ¬ Sat M_rt (0 : W2) (MOA G0) := by
  simp [MOA, Sat, M_rt, F_rt] <;> decide

theorem M_rt_refutes_MOABox : ¬ Sat M_rt (0 : W2) (MOABox G0) := by
  simp [MOABox, Sat, M_rt, F_rt] <;> decide

/-! ## The `KB` countermodel -/

abbrev R_kb (w v : W3) : Prop :=
  (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 0) ∨ (w = 0 ∧ v = 2) ∨ (w = 2 ∧ v = 0)

def F_kb : Frame := ⟨W3, R_kb⟩

def M_kb : Model F_kb Unit := ⟨fun _ w => w = (0 : W3) ∨ w = (1 : W3)⟩

theorem F_kb_KB : FrameClass .KB F_kb := by
  unfold FrameClass Symmetric F_kb
  decide

theorem M_kb_refutes_DiaBoxImpBox :
    ¬ Sat M_kb (0 : W3) (DiaBoxImpBox G0) := by
  simp [DiaBoxImpBox, Sat, M_kb, F_kb, R_kb] <;> decide

theorem M_kb_refutes_MOABox : ¬ Sat M_kb (0 : W3) (MOABox G0) := by
  simp [MOABox, Sat, M_kb, F_kb, R_kb] <;> decide

theorem M_kb_satisfies_MOA : Sat M_kb (0 : W3) (MOA G0) := by
  simp [MOA, Sat, M_kb, F_kb, R_kb] <;> decide

/-! ## The `B` countermodel -/

abbrev R_b (w v : W3) : Prop :=
  w = v ∨ (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 0) ∨ (w = 0 ∧ v = 2) ∨
    (w = 2 ∧ v = 0)

def F_b : Frame := ⟨W3, R_b⟩

def M_b : Model F_b Unit := ⟨fun _ w => w = (0 : W3) ∨ w = (1 : W3)⟩

theorem F_b_B : FrameClass .B F_b := by
  unfold FrameClass Reflexive Symmetric F_b
  decide

theorem M_b_refutes_DiaBoxImpBox :
    ¬ Sat M_b (0 : W3) (DiaBoxImpBox G0) := by
  simp [DiaBoxImpBox, Sat, M_b, F_b, R_b] <;> decide

theorem M_b_satisfies_MOABox : Sat M_b (0 : W3) (MOABox G0) := by
  simp [MOABox, Sat, M_b, F_b, R_b] <;> decide

/-! ## The `K5`/`KD45` countermodel -/

abbrev R_k5 (w v : W2) : Prop := (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 1)

def F_k5 : Frame := ⟨W2, R_k5⟩

def M_k5 : Model F_k5 Unit := ⟨fun _ w => w = (1 : W2)⟩

theorem F_k5_K5 : FrameClass .K5 F_k5 := by
  unfold FrameClass Euclidean F_k5
  decide

theorem F_k5_KD45 : FrameClass .KD45 F_k5 := by
  unfold FrameClass Serial Transitive Euclidean F_k5
  decide

theorem M_k5_refutes_DiaBoxImpG :
    ¬ Sat M_k5 (0 : W2) (DiaBoxImpG G0) := by
  simp [DiaBoxImpG, Sat, M_k5, F_k5, R_k5] <;> decide

theorem M_k5_refutes_MOA : ¬ Sat M_k5 (0 : W2) (MOA G0) := by
  simp [MOA, Sat, M_k5, F_k5, R_k5] <;> decide

theorem M_k5_satisfies_MOABox : Sat M_k5 (0 : W2) (MOABox G0) := by
  simp [MOABox, Sat, M_k5, F_k5, R_k5] <;> decide

/-! ## Turning countermodels into non-validity -/

theorem not_valid_of_counter {Atom : Type u} {S : System} {φ : Formula Atom}
    {F : Frame} (hF : FrameClass S F) {M : Model F Atom} {w : F.World}
    (h : ¬ Sat M w φ) : ¬ ValidIn S φ :=
  fun hv => h (hv F hF M w)

theorem not_valid_K_DiaBoxImpBox :
    ¬ ValidIn .K (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_K M_rt_refutes_DiaBoxImpBox

theorem not_valid_K_DiaBoxImpG :
    ¬ ValidIn .K (DiaBoxImpG (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_K M_rt_refutes_DiaBoxImpG

theorem not_valid_K_MOA :
    ¬ ValidIn .K (MOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_K M_rt_refutes_MOA

theorem not_valid_K_MOABox :
    ¬ ValidIn .K (MOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_K M_rt_refutes_MOABox

theorem not_valid_T_DiaBoxImpBox :
    ¬ ValidIn .T (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .T) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_T M_rt_refutes_DiaBoxImpBox

theorem not_valid_T_DiaBoxImpG :
    ¬ ValidIn .T (DiaBoxImpG (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .T) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_T M_rt_refutes_DiaBoxImpG

theorem not_valid_T_MOA :
    ¬ ValidIn .T (MOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .T) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_T M_rt_refutes_MOA

theorem not_valid_T_MOABox :
    ¬ ValidIn .T (MOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .T) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_T M_rt_refutes_MOABox

theorem not_valid_S4_DiaBoxImpBox :
    ¬ ValidIn .S4 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .S4) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S4 M_rt_refutes_DiaBoxImpBox

theorem not_valid_S4_DiaBoxImpG :
    ¬ ValidIn .S4 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .S4) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S4 M_rt_refutes_DiaBoxImpG

theorem not_valid_S4_MOA :
    ¬ ValidIn .S4 (MOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .S4) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S4 M_rt_refutes_MOA

theorem not_valid_S4_MOABox :
    ¬ ValidIn .S4 (MOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .S4) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S4 M_rt_refutes_MOABox

theorem not_valid_KB_DiaBoxImpBox :
    ¬ ValidIn .KB (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KB) (F := F_kb) (M := M_kb) (w := (0 : W3))
    F_kb_KB M_kb_refutes_DiaBoxImpBox

theorem not_valid_KB_MOABox :
    ¬ ValidIn .KB (MOABox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KB) (F := F_kb) (M := M_kb) (w := (0 : W3))
    F_kb_KB M_kb_refutes_MOABox

theorem not_valid_B_DiaBoxImpBox :
    ¬ ValidIn .B (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .B) (F := F_b) (M := M_b) (w := (0 : W3))
    F_b_B M_b_refutes_DiaBoxImpBox

theorem not_valid_K5_DiaBoxImpG :
    ¬ ValidIn .K5 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K5) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_K5 M_k5_refutes_DiaBoxImpG

theorem not_valid_K5_MOA :
    ¬ ValidIn .K5 (MOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .K5) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_K5 M_k5_refutes_MOA

theorem not_valid_KD45_DiaBoxImpG :
    ¬ ValidIn .KD45 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KD45) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_KD45 M_k5_refutes_DiaBoxImpG

theorem not_valid_KD45_MOA :
    ¬ ValidIn .KD45 (MOA (G0 : Formula Unit)) :=
  not_valid_of_counter (S := .KD45) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_KD45 M_k5_refutes_MOA

end Plantinga.Modal
