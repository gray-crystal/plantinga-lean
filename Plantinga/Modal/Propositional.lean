import Plantinga.Modal.Frames

set_option autoImplicit false

/-!
# The propositional modal core of Plantinga's argument

Let `G` be the proposition "there is a maximally great being" (or, in
the SEP formulation, "God exists").  The standard modal ontological
argument has the form

* `P1 : ◇G`
* `P2 : □(G → □G)`
* therefore `□G`, and hence `G`.

The key S5 step is `◇□G → □G`; the final `□G → G` is the `T` axiom.
This file isolates that propositional skeleton and records which
systems validate which conclusion.  Countermodels for the negative
entries live in `Countermodels.lean`.
-/

namespace Plantinga.Modal

universe u

/-- `◇□G` implies `□G`: the characteristic S5 collapse step. -/
def DiaBoxImpBox {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  (◇□G) ⟶ (□G)

/-- `◇□G` implies `G`: the weaker symmetry-based step. -/
def DiaBoxImpG {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  (◇□G) ⟶ G

/-- The standard modal ontological argument, concluding actual existence. -/
def MOA {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  ((◇G) ∧ₘ (□(G ⟶ □G))) ⟶ G

/-- The same argument, concluding necessary existence. -/
def MOABox {Atom : Type u} (G : Formula Atom) : Formula Atom :=
  ((◇G) ∧ₘ (□(G ⟶ □G))) ⟶ (□G)

/-! ## General lemmas relating the premises to `◇□G` -/

/-- The two premises entail `◇□G`. -/
theorem premises_entail_diaBox {Atom : Type u} (G : Formula Atom) :
    ValidOn (fun _ => True) (((◇G) ∧ₘ (□(G ⟶ □G))) ⟶ (◇□G)) := by
  intro F _ M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := G)).1 hP1 with
    ⟨v, hwv, hv⟩
  have hBox : Sat M v (□G) := hP2 v hwv hv
  exact (Sat.diamond (F := F) (M := M) (w := w) (φ := □G)).2
    ⟨v, hwv, hBox⟩

/-- If `◇□G → G` is valid on a frame class, then so is the MOA. -/
theorem valid_MOA_of_diaBoxImpG {Atom : Type u} {P : Frame → Prop}
    (G : Formula Atom) (h : ValidOn P (DiaBoxImpG G)) :
    ValidOn P (MOA G) := by
  intro F hF M w hpre
  have hDiaBox : Sat M w (◇□G) :=
    (premises_entail_diaBox G) F (by trivial) M w hpre
  exact h F hF M w hDiaBox

/-- If `◇□G → □G` is valid on a frame class, then the MOA entails `□G`. -/
theorem valid_MOABox_of_diaBoxImpBox {Atom : Type u} {P : Frame → Prop}
    (G : Formula Atom) (h : ValidOn P (DiaBoxImpBox G)) :
    ValidOn P (MOABox G) := by
  intro F hF M w hpre
  have hDiaBox : Sat M w (◇□G) :=
    (premises_entail_diaBox G) F (by trivial) M w hpre
  exact h F hF M w hDiaBox

/-! ## S5 -/

theorem valid_S5_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (DiaBoxImpBox G) :=
  validOn_mono (FrameClass .S5) Euclidean
    (fun _ h => euclidean_of_symmetric_transitive h.2.1 h.2.2)
    (valid_five_dual G)

theorem valid_S5_diaBoxImpG {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (DiaBoxImpG G) :=
  validOn_mono (FrameClass .S5) Symmetric (fun _ h => h.2.1) (valid_B_dual G)

theorem valid_S5_MOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (MOA G) :=
  valid_MOA_of_diaBoxImpG G (valid_S5_diaBoxImpG G)

theorem valid_S5_MOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_S5_diaBoxImpBox G)

/-! ## KB: symmetric frames -/

theorem valid_KB_diaBoxImpG {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB (DiaBoxImpG G) :=
  validOn_mono (FrameClass .KB) Symmetric (fun _ h => h) (valid_B_dual G)

theorem valid_KB_MOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB (MOA G) :=
  valid_MOA_of_diaBoxImpG G (valid_KB_diaBoxImpG G)

/-! ## B: reflexive and symmetric frames -/

/-- In `B`, the necessity premise plus reflexivity upgrades actual
existence to necessary existence. -/
theorem valid_B_MOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .B (MOABox G) := by
  intro F hF M w hpre
  rw [Sat.and] at hpre
  rcases hpre with ⟨hP1, hP2⟩
  rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := G)).1 hP1 with
    ⟨v, hwv, hv⟩
  have hvBox : Sat M v (□G) := hP2 v hwv hv
  have hG : Sat M w G := hvBox w (hF.2 hwv)
  exact hP2 w (hF.1 w) hG

theorem valid_B_diaBoxImpG {Atom : Type u} (G : Formula Atom) :
    ValidIn .B (DiaBoxImpG G) :=
  validOn_mono (FrameClass .B) Symmetric (fun _ h => h.2) (valid_B_dual G)

theorem valid_B_MOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .B (MOA G) :=
  valid_MOA_of_diaBoxImpG G (valid_B_diaBoxImpG G)

/-! ## K5 and KD45: euclidean frames -/

theorem valid_K5_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ValidIn .K5 (DiaBoxImpBox G) :=
  validOn_mono (FrameClass .K5) Euclidean (fun _ h => h) (valid_five_dual G)

theorem valid_K5_MOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .K5 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_K5_diaBoxImpBox G)

theorem valid_KD45_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KD45 (DiaBoxImpBox G) :=
  validOn_mono (FrameClass .KD45) Euclidean (fun _ h => h.2.2)
    (valid_five_dual G)

theorem valid_KD45_MOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KD45 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_KD45_diaBoxImpBox G)

/-! ## KB4: symmetric and transitive frames -/

theorem valid_KB4_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (DiaBoxImpBox G) :=
  validOn_mono (FrameClass .KB4) Euclidean (fun _ h => kb4_euclidean h)
    (valid_five_dual G)

theorem valid_KB4_diaBoxImpG {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (DiaBoxImpG G) :=
  validOn_mono (FrameClass .KB4) Symmetric (fun _ h => h.1) (valid_B_dual G)

theorem valid_KB4_MOA {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (MOA G) :=
  valid_MOA_of_diaBoxImpG G (valid_KB4_diaBoxImpG G)

theorem valid_KB4_MOABox {Atom : Type u} (G : Formula Atom) :
    ValidIn .KB4 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_KB4_diaBoxImpBox G)

/-! ## Equivalences induced by the necessity premise

The necessity premise `P2 := □(G → □G)` yields two distinct
equivalences, which are recorded separately below:

* `G ↔ □G` only needs reflexivity (it holds in `T`, `S4`, `B`, `S5`);
* `◇G ↔ G` needs reflexivity and symmetry (it holds in `B` and `S5`).

In particular, in `S5` and `B` the premise `◇G` is not weaker than the
conclusion `G` once `P2` is assumed: they are equivalent.
-/

/-- Under `P2`, `G` and `□G` are equivalent in every reflexive frame. -/
theorem valid_P2_g_iff_box_of_reflexive {Atom : Type u} (G : Formula Atom) :
    ValidOn Reflexive ((□(G ⟶ □G)) ⟶ (G ↔ₘ □G)) := by
  intro F hR M w hP2
  rw [Sat.iff]
  constructor
  · intro hG
    exact hP2 w (hR w) hG
  · intro hBox
    exact hBox w (hR w)

/-- Under `P2`, `◇G` and `G` are equivalent in every reflexive and
symmetric frame. -/
theorem valid_P2_dia_iff_g_of_reflexive_symmetric {Atom : Type u}
    (G : Formula Atom) :
    ValidOn (fun F => Reflexive F ∧ Symmetric F)
      ((□(G ⟶ □G)) ⟶ (◇G ↔ₘ G)) := by
  intro F hTR M w hP2
  rw [Sat.iff]
  constructor
  · intro hDia
    rcases (Sat.diamond (F := F) (M := M) (w := w) (φ := G)).1 hDia with
      ⟨v, hwv, hvG⟩
    have hvBox : Sat M v (□G) := hP2 v hwv hvG
    exact hvBox w (hTR.2 hwv)
  · intro hG
    exact (Sat.diamond (F := F) (M := M) (w := w) (φ := G)).2
      ⟨w, hTR.1 w, hG⟩

theorem valid_T_P2_g_iff_box {Atom : Type u} (G : Formula Atom) :
    ValidIn .T ((□(G ⟶ □G)) ⟶ (G ↔ₘ □G)) :=
  valid_P2_g_iff_box_of_reflexive G

theorem valid_S4_P2_g_iff_box {Atom : Type u} (G : Formula Atom) :
    ValidIn .S4 ((□(G ⟶ □G)) ⟶ (G ↔ₘ □G)) :=
  validOn_mono (FrameClass .S4) Reflexive (fun _ h => h.1)
    (valid_P2_g_iff_box_of_reflexive G)

theorem valid_B_P2_dia_iff_g {Atom : Type u} (G : Formula Atom) :
    ValidIn .B ((□(G ⟶ □G)) ⟶ (◇G ↔ₘ G)) :=
  validOn_mono (FrameClass .B) (fun F => Reflexive F ∧ Symmetric F)
    (fun _ h => h) (valid_P2_dia_iff_g_of_reflexive_symmetric G)

theorem valid_S5_P2_dia_iff_g {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 ((□(G ⟶ □G)) ⟶ (◇G ↔ₘ G)) :=
  validOn_mono (FrameClass .S5) (fun F => Reflexive F ∧ Symmetric F)
    (fun _ h => ⟨h.1, h.2.1⟩)
    (valid_P2_dia_iff_g_of_reflexive_symmetric G)

theorem valid_B_P2_equivalences {Atom : Type u} (G : Formula Atom) :
    ValidIn .B ((□(G ⟶ □G)) ⟶ ((◇G ↔ₘ G) ∧ₘ (G ↔ₘ □G))) := by
  intro F hB M w hP2
  rw [Sat.and]
  exact ⟨valid_B_P2_dia_iff_g G F hB M w hP2,
    valid_P2_g_iff_box_of_reflexive G F hB.1 M w hP2⟩

theorem valid_S5_P2_equivalences {Atom : Type u} (G : Formula Atom) :
    ValidIn .S5 ((□(G ⟶ □G)) ⟶ ((◇G ↔ₘ G) ∧ₘ (G ↔ₘ □G))) := by
  intro F hS5 M w hP2
  rw [Sat.and]
  exact ⟨valid_S5_P2_dia_iff_g G F hS5 M w hP2,
    valid_P2_g_iff_box_of_reflexive G F hS5.1 M w hP2⟩

end Plantinga.Modal
