import Plantinga.Modal.Extensions
import Plantinga.Modal.Enumeration

set_option autoImplicit false

/-!
# Hilbert systems for the extended modal logics

This file is the proof-theoretic counterpart of `Extensions.lean`.  It adds
Hilbert-style calculi for the ten systems studied in Part 3:

* `S4.2`, `S4.3`, `K4`, `K4.2`, `K4.3`, `KD`, `KD4`, `KD5`, `K45`, `GL`.

The axiom schemes are the standard ones:

* `T`  : `□φ → φ`;
* `4`  : `□φ → □□φ`;
* `5′` : `◇□φ → □φ` (dual form of `5`);
* `D`  : `□φ → ◇φ`;
* `.2` : `◇□φ → □◇φ` (directedness/convergence);
* `.3w`: `◇φ ∧ ◇ψ → ◇(φ ∧ ◇ψ) ∨ ◇(φ ∧ ψ) ∨ ◇(ψ ∧ ◇φ)`;
* `L`  : `□(□φ → φ) → □φ` (Löb's axiom).

For `K4.3` we use the `.3w` form of the third axiom, which is the form that
works without reflexivity; `S4.3` can use the same form because `T` makes
`.3w` and the familiar `.3` interderivable.  The corresponding frame
condition for `.3w` is the weak connectedness (width one) condition
`WeaklyConnected` of `Extensions.lean`.

The file proves soundness of all ten systems.  Semantic completeness is
proved in `ExtCompleteness.lean` for the nine canonical systems; `GL` is
discussed separately there (it is not canonical).
-/

namespace Plantinga.Modal.Ext

universe u

/-! ## Axiom flags -/

def extHasT : ExtSystem → Bool
  | .S42 | .S43 => true
  | _ => false

def extHas4 : ExtSystem → Bool
  | .K4 | .K42 | .K43 | .KD4 | .K45 | .S42 | .S43 | .GL => true
  | _ => false

def extHas5 : ExtSystem → Bool
  | .KD5 | .K45 => true
  | _ => false

def extHasD : ExtSystem → Bool
  | .KD | .KD4 | .KD5 => true
  | _ => false

def extHasDot2 : ExtSystem → Bool
  | .K42 | .S42 => true
  | _ => false

def extHasDot3 : ExtSystem → Bool
  | .K43 | .S43 => true
  | _ => false

def extHasLob : ExtSystem → Bool
  | .GL => true
  | _ => false

/-! ## Extracting frame conditions from flags -/

theorem extFrame_hasT {S : ExtSystem} {F : Frame} (hS : extHasT S = true)
    (hF : ExtFrameClass S F) : Reflexive F := by
  cases S with
  | S42 => exact hF.1
  | S43 => exact hF.1
  | _ => simp [extHasT] at hS

theorem extFrame_has4 {S : ExtSystem} {F : Frame} (hS : extHas4 S = true)
    (hF : ExtFrameClass S F) : Transitive F := by
  cases S with
  | K4 => exact hF
  | K42 => exact hF.1
  | K43 => exact hF.1
  | KD4 => exact hF.2
  | K45 => exact hF.1
  | S42 => exact hF.2.1
  | S43 => exact hF.2.1
  | GL => exact hF.1
  | _ => simp [extHas4] at hS

theorem extFrame_has5 {S : ExtSystem} {F : Frame} (hS : extHas5 S = true)
    (hF : ExtFrameClass S F) : Euclidean F := by
  cases S with
  | KD5 => exact hF.2
  | K45 => exact hF.2
  | _ => simp [extHas5] at hS

theorem extFrame_hasD {S : ExtSystem} {F : Frame} (hS : extHasD S = true)
    (hF : ExtFrameClass S F) : Serial F := by
  cases S with
  | KD => exact hF
  | KD4 => exact hF.1
  | KD5 => exact hF.1
  | _ => simp [extHasD] at hS

theorem extFrame_hasDot2 {S : ExtSystem} {F : Frame}
    (hS : extHasDot2 S = true) (hF : ExtFrameClass S F) : Directed F := by
  cases S with
  | K42 => exact hF.2
  | S42 => exact hF.2.2
  | _ => simp [extHasDot2] at hS

theorem extFrame_hasDot3 {S : ExtSystem} {F : Frame}
    (hS : extHasDot3 S = true) (hF : ExtFrameClass S F) : WeaklyConnected F := by
  cases S with
  | K43 => exact hF.2
  | S43 => exact hF.2.2
  | _ => simp [extHasDot3] at hS

theorem extFrame_hasLob {S : ExtSystem} {F : Frame}
    (hS : extHasLob S = true) (hF : ExtFrameClass S F) : GLFrame F := by
  cases S with
  | GL => exact hF
  | _ => simp [extHasLob] at hS

/-! ## The `.2`, `.3w`, and Löb formulas -/

/-- `.2`: convergence / directedness. -/
def Dot2 {Atom : Type u} (φ : Formula Atom) : Formula Atom :=
  (◇□φ) ⟶ (□◇φ)

/-- `.3w`: the weakly connected (width one) form of the `.3` axiom. -/
def Dot3 {Atom : Type u} (φ ψ : Formula Atom) : Formula Atom :=
  ((◇φ) ∧ₘ (◇ψ)) ⟶
    ((◇(φ ∧ₘ (◇ψ))) ∨ₘ ((◇(φ ∧ₘ ψ)) ∨ₘ (◇(ψ ∧ₘ (◇φ)))))

/-- Löb's axiom. -/
def Lob {Atom : Type u} (φ : Formula Atom) : Formula Atom :=
  (□(□φ ⟶ φ)) ⟶ (□φ)

/-! ## Soundness of the new axiom schemes -/

theorem valid_dot2 {Atom : Type u} (φ : Formula Atom) :
    ValidOn Directed (Dot2 φ) := by
  intro F hF M w h v hwv
  rw [Sat.diamond] at h ⊢
  rcases h with ⟨x, hwx, hx⟩
  rcases hF hwv hwx with ⟨z, hvz, hxz⟩
  exact ⟨z, hvz, hx z hxz⟩

theorem valid_dot3 {Atom : Type u} (φ ψ : Formula Atom) :
    ValidOn WeaklyConnected (Dot3 φ ψ) := by
  intro F hF M w h
  rw [Sat.and] at h
  rcases h with ⟨hφ, hψ⟩
  rw [Sat.diamond] at hφ hψ
  rcases hφ with ⟨v, hwv, hv⟩
  rcases hψ with ⟨u, hwu, hu⟩
  simp only [Sat.or]
  rcases hF hwv hwu with rfl | hvu | huv
  · right; left
    refine (Sat.diamond (F := F) (M := M) (w := w)
      (φ := φ ∧ₘ ψ)).2 ⟨v, hwv, ?_⟩
    rw [Sat.and]
    exact ⟨hv, hu⟩
  · left
    refine (Sat.diamond (F := F) (M := M) (w := w)
      (φ := φ ∧ₘ (◇ψ))).2 ⟨v, hwv, ?_⟩
    rw [Sat.and]
    exact ⟨hv, (Sat.diamond (F := F) (M := M) (w := v)
      (φ := ψ)).2 ⟨u, hvu, hu⟩⟩
  · right; right
    refine (Sat.diamond (F := F) (M := M) (w := w)
      (φ := ψ ∧ₘ (◇φ))).2 ⟨u, hwu, ?_⟩
    rw [Sat.and]
    exact ⟨hu, (Sat.diamond (F := F) (M := M) (w := u)
      (φ := φ)).2 ⟨v, huv, hv⟩⟩

/-- Löb's axiom is valid on ranked (conversely well-founded) transitive
frames.  The proof is by strong induction on the rank of a hypothetical
counterexample: a successor where `φ` fails would have to have a strictly
smaller rank and still falsify `φ`. -/
theorem valid_lob {Atom : Type u} (φ : Formula Atom) :
    ValidOn GLFrame (Lob φ) := by
  intro F hF M w hLob
  rcases hF with ⟨hT, _hI, rank, hrank⟩
  have no_counter : ∀ n (v : F.World), rank v = n → F.rel w v →
      ¬ Sat M v φ → False := by
    intro n
    refine Nat.strongRecOn (motive := fun k => ∀ v : F.World, rank v = k →
      F.rel w v → ¬ Sat M v φ → False) n ?_
    intro m ih v hv hwv hnot
    have hboximp : Sat M v (□φ ⟶ φ) := hLob v hwv
    have hnotbox : ¬ Sat M v (□φ) := fun hb => hnot (hboximp hb)
    have hex : ∃ u, F.rel v u ∧ ¬ Sat M u φ := by
      apply Classical.byContradiction
      intro hnex
      apply hnotbox
      intro u hvu
      apply Classical.byContradiction
      intro hu
      exact hnex ⟨u, hvu, hu⟩
    rcases hex with ⟨u, hvu, hnotu⟩
    have hwv' : F.rel w u := hT hwv hvu
    have hlt : rank u < rank v := hrank hvu
    have hlt' : rank u < m := by rwa [hv] at hlt
    exact ih (rank u) hlt' u rfl hwv' hnotu
  intro v hwv
  apply Classical.byContradiction
  intro hnot
  exact no_counter (rank v) v rfl hwv hnot

/-! ## Axioms and derivability -/

inductive ExtAxiom {Atom : Type u} (S : ExtSystem) : Formula Atom → Prop
  | K (φ ψ : Formula Atom) :
      ExtAxiom S (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ))
  | T (φ : Formula Atom) : extHasT S = true →
      ExtAxiom S (□φ ⟶ φ)
  | Four (φ : Formula Atom) : extHas4 S = true →
      ExtAxiom S (□φ ⟶ □□φ)
  | Five (φ : Formula Atom) : extHas5 S = true →
      ExtAxiom S (◇□φ ⟶ □φ)
  | D (φ : Formula Atom) : extHasD S = true →
      ExtAxiom S (□φ ⟶ ◇φ)
  | Dot2 (φ : Formula Atom) : extHasDot2 S = true →
      ExtAxiom S (Dot2 φ)
  | Dot3 (φ ψ : Formula Atom) : extHasDot3 S = true →
      ExtAxiom S (Dot3 φ ψ)
  | Lob (φ : Formula Atom) : extHasLob S = true →
      ExtAxiom S (Lob φ)
  | diaMono (φ ψ : Formula Atom) :
      ExtAxiom S (□(φ ⟶ ψ) ⟶ (◇φ ⟶ ◇ψ))
  | efq (φ : Formula Atom) :
      ExtAxiom S (Formula.falsum ⟶ φ)
  | peirce (φ ψ : Formula Atom) :
      ExtAxiom S (((φ ⟶ ψ) ⟶ φ) ⟶ φ)

inductive ExtDerivable {Atom : Type u} (S : ExtSystem) :
    List (Formula Atom) → Formula Atom → Prop
  | hyp {Γ : List (Formula Atom)} {φ : Formula Atom} :
      φ ∈ Γ → ExtDerivable S Γ φ
  | ax {Γ : List (Formula Atom)} {φ : Formula Atom} :
      ExtAxiom S φ → ExtDerivable S Γ φ
  | mp {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      ExtDerivable S Γ (φ ⟶ ψ) → ExtDerivable S Γ φ → ExtDerivable S Γ ψ
  | nec {Γ : List (Formula Atom)} {φ : Formula Atom} :
      ExtDerivable S [] φ → ExtDerivable S Γ (□φ)
  | imp_intro {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      ExtDerivable S (φ :: Γ) ψ → ExtDerivable S Γ (φ ⟶ ψ)

theorem ExtAxiom.sound {Atom : Type u} {S : ExtSystem} {φ : Formula Atom}
    (h : ExtAxiom S φ) : ExtValid S φ := by
  cases h with
  | K φ ψ => exact fun F _ => valid_K φ ψ F (by trivial)
  | T φ hT => exact fun F hF => valid_T φ F (extFrame_hasT hT hF)
  | Four φ h4 => exact fun F hF => valid_four φ F (extFrame_has4 h4 hF)
  | Five φ h5 => exact fun F hF => valid_five_dual φ F (extFrame_has5 h5 hF)
  | D φ hD => exact fun F hF => valid_D φ F (extFrame_hasD hD hF)
  | Dot2 φ h2 => exact fun F hF => valid_dot2 φ F (extFrame_hasDot2 h2 hF)
  | Dot3 φ ψ h3 => exact fun F hF => valid_dot3 φ ψ F (extFrame_hasDot3 h3 hF)
  | Lob φ hL => exact fun F hF => valid_lob φ F (extFrame_hasLob hL hF)
  | diaMono φ ψ => exact fun F _ => valid_dia_mono φ ψ F (by trivial)
  | efq φ => exact fun F _ M w h => h.elim
  | peirce φ ψ =>
      intro F _ M w h
      by_cases hφ : Sat M w φ
      · exact hφ
      · exact False.elim (hφ (h (fun hφ' => False.elim (hφ hφ'))))

theorem ExtDerivable.sound {Atom : Type u} {S : ExtSystem}
    {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h : ExtDerivable S Γ φ) :
    ∀ (F : Frame), ExtFrameClass S F → ∀ (M : Model F Atom) (w : F.World),
      (∀ ψ ∈ Γ, Sat M w ψ) → Sat M w φ := by
  induction h with
  | hyp hmem =>
      intro F _ M w hΓ
      exact hΓ _ hmem
  | ax hAx =>
      intro F hF M w _
      exact hAx.sound F hF M w
  | mp _ _ ih1 ih2 =>
      intro F hF M w hΓ
      exact ih1 F hF M w hΓ (ih2 F hF M w hΓ)
  | nec _ ih =>
      intro F hF M w _ v _
      exact ih F hF M v (by intro ψ hψ; simp at hψ)
  | imp_intro _ ih =>
      intro F hF M w hΓ hφw
      apply ih F hF M w
      intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hmem
      · exact hφw
      · exact hΓ ψ hmem

/-! ## Structural proof theory -/

namespace ExtDerivable

variable {Atom : Type u}

theorem mono {S : ExtSystem} {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h : ExtDerivable S Γ φ) :
    ∀ {Δ : List (Formula Atom)}, (∀ ψ ∈ Γ, ψ ∈ Δ) → ExtDerivable S Δ φ := by
  induction h with
  | hyp hmem =>
      intro Δ hsub
      exact ExtDerivable.hyp (hsub _ hmem)
  | ax hAx =>
      intro Δ _
      exact ExtDerivable.ax hAx
  | mp _ _ ih1 ih2 =>
      intro Δ hsub
      exact ExtDerivable.mp (ih1 hsub) (ih2 hsub)
  | nec hφ _ =>
      intro Δ _
      exact ExtDerivable.nec hφ
  | imp_intro _ ih =>
      intro Δ hsub
      apply ExtDerivable.imp_intro
      apply ih
      intro χ hχ
      rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ hχ)

theorem lift {S : ExtSystem} {φ : Formula Atom} (h : ExtDerivable S [] φ)
    (Γ : List (Formula Atom)) : ExtDerivable S Γ φ :=
  ExtDerivable.mono h (fun ψ hψ => by simp at hψ)

theorem weaken {S : ExtSystem} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : ExtDerivable S Γ φ) : ExtDerivable S (ψ :: Γ) φ :=
  ExtDerivable.mono h (fun _ hχ => List.mem_cons_of_mem _ hχ)

theorem imp_K {S : ExtSystem} (φ ψ : Formula Atom) :
    ExtDerivable S [] (φ ⟶ (ψ ⟶ φ)) := by
  apply ExtDerivable.imp_intro
  apply ExtDerivable.imp_intro
  exact ExtDerivable.hyp (by simp)

theorem imp_S {S : ExtSystem} (φ ψ χ : Formula Atom) :
    ExtDerivable S [] ((φ ⟶ (ψ ⟶ χ)) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))) := by
  apply ExtDerivable.imp_intro
  apply ExtDerivable.imp_intro
  apply ExtDerivable.imp_intro
  have h1 : ExtDerivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] φ := ExtDerivable.hyp (by simp)
  have h2 : ExtDerivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] (φ ⟶ ψ) :=
    ExtDerivable.hyp (by simp)
  have h3 : ExtDerivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] (φ ⟶ (ψ ⟶ χ)) :=
    ExtDerivable.hyp (by simp)
  exact ExtDerivable.mp (ExtDerivable.mp h3 h1) (ExtDerivable.mp h2 h1)

theorem of_deduction {S : ExtSystem} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : ExtDerivable S Γ (φ ⟶ ψ)) : ExtDerivable S (φ :: Γ) ψ :=
  ExtDerivable.mp (ExtDerivable.weaken h) (ExtDerivable.hyp (List.mem_cons_self ..))

def impClosure (Γ : List (Formula Atom)) (ψ : Formula Atom) : Formula Atom :=
  Γ.foldl (fun acc φ => φ ⟶ acc) ψ

@[simp] theorem impClosure_nil (ψ : Formula Atom) :
    impClosure [] ψ = ψ := rfl

theorem impClosure_cons (φ : Formula Atom)
    (Γ : List (Formula Atom)) (ψ : Formula Atom) :
    impClosure (φ :: Γ) ψ = impClosure Γ (φ ⟶ ψ) := rfl

theorem impClosure_append (Γ₁ Γ₂ : List (Formula Atom)) (ψ : Formula Atom) :
    impClosure (Γ₁ ++ Γ₂) ψ = impClosure Γ₂ (impClosure Γ₁ ψ) := by
  simp [impClosure, List.foldl_append]

theorem impClosure_of {S : ExtSystem} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      ExtDerivable S Γ ψ → ExtDerivable S [] (impClosure Γ ψ)
  | [], _, h => h
  | φ :: Γ, ψ, h => by
      have h' : ExtDerivable S Γ (φ ⟶ ψ) := ExtDerivable.imp_intro h
      have hrec := impClosure_of (S := S) Γ h'
      rwa [impClosure_cons]

theorem of_impClosure {S : ExtSystem} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      ExtDerivable S [] (impClosure Γ ψ) → ExtDerivable S Γ ψ
  | [], _, h => h
  | φ :: Γ, ψ, h => by
      have h' : ExtDerivable S [] (impClosure Γ (φ ⟶ ψ)) := by
        rwa [impClosure_cons] at h
      have h'' : ExtDerivable S Γ (φ ⟶ ψ) := of_impClosure (S := S) Γ h'
      exact ExtDerivable.of_deduction h''

theorem iff_impClosure {S : ExtSystem} {Γ : List (Formula Atom)} {ψ : Formula Atom} :
    ExtDerivable S Γ ψ ↔ ExtDerivable S [] (impClosure Γ ψ) :=
  ⟨impClosure_of Γ, of_impClosure Γ⟩

theorem box_impClosure {S : ExtSystem} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      ExtDerivable S [] (impClosure Γ ψ) →
      ExtDerivable S (Γ.map (fun φ => Formula.box φ)) (Formula.box ψ)
  | [], _, h => ExtDerivable.nec h
  | φ :: Γ, ψ, h => by
      have h' : ExtDerivable S [] (impClosure Γ (φ ⟶ ψ)) := by
        rwa [impClosure_cons] at h
      have ih : ExtDerivable S (Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ)) :=
        box_impClosure (S := S) Γ h'
      have hw : ExtDerivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ)) := ExtDerivable.weaken ih
      have hK : ExtDerivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ) ⟶ (Formula.box φ ⟶ Formula.box ψ)) :=
        ExtDerivable.ax (ExtAxiom.K φ ψ)
      have h2 : ExtDerivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box φ ⟶ Formula.box ψ) := ExtDerivable.mp hK hw
      have h3 : ExtDerivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box φ) := ExtDerivable.hyp (List.mem_cons_self ..)
      exact ExtDerivable.mp h2 h3

theorem necessitation {S : ExtSystem} {Γ : List (Formula Atom)} {ψ : Formula Atom}
    (h : ExtDerivable S Γ ψ) :
    ExtDerivable S (Γ.map (fun φ => Formula.box φ)) (Formula.box ψ) :=
  box_impClosure Γ (impClosure_of Γ h)

theorem falsum_elim {S : ExtSystem} {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h : ExtDerivable S Γ Formula.falsum) : ExtDerivable S Γ φ :=
  ExtDerivable.mp (ExtDerivable.ax (ExtAxiom.efq φ)) h

theorem dne {S : ExtSystem} (φ : Formula Atom) :
    ExtDerivable S [] (Formula.neg (Formula.neg φ) ⟶ φ) := by
  apply ExtDerivable.imp_intro
  have hPeirce : ExtDerivable S [Formula.neg (Formula.neg φ)]
      (((φ ⟶ Formula.falsum) ⟶ φ) ⟶ φ) :=
    ExtDerivable.ax (ExtAxiom.peirce φ Formula.falsum)
  apply ExtDerivable.mp hPeirce
  apply ExtDerivable.imp_intro
  have h1 : ExtDerivable S ((φ ⟶ Formula.falsum) :: [Formula.neg (Formula.neg φ)])
      (φ ⟶ Formula.falsum) := ExtDerivable.hyp (by simp)
  have h2 : ExtDerivable S ((φ ⟶ Formula.falsum) :: [Formula.neg (Formula.neg φ)])
      (Formula.neg (Formula.neg φ)) := ExtDerivable.hyp (by simp)
  exact ExtDerivable.falsum_elim (ExtDerivable.mp h2 h1)

theorem imp_of_neg {S : ExtSystem} (φ ψ : Formula Atom) :
    ExtDerivable S [Formula.neg φ] (φ ⟶ ψ) := by
  apply ExtDerivable.imp_intro
  have h1 : ExtDerivable S (φ :: [Formula.neg φ]) φ := ExtDerivable.hyp (by simp)
  have h2 : ExtDerivable S (φ :: [Formula.neg φ]) (Formula.neg φ) :=
    ExtDerivable.hyp (by simp)
  exact ExtDerivable.falsum_elim (ExtDerivable.mp h2 h1)

theorem imp_of_derivable {S : ExtSystem} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : ExtDerivable S Γ ψ) : ExtDerivable S Γ (φ ⟶ ψ) :=
  ExtDerivable.imp_intro (ExtDerivable.weaken h)

theorem append_singleton {S : ExtSystem} :
    ∀ (Γ : List (Formula Atom)) {φ ψ : Formula Atom},
      ExtDerivable S (Γ ++ [φ]) ψ → ExtDerivable S Γ (φ ⟶ ψ)
  | [], φ, ψ, h => ExtDerivable.imp_intro h
  | χ :: Γ, φ, ψ, h => by
      have h1 : ExtDerivable S (Γ ++ [φ]) (χ ⟶ ψ) := ExtDerivable.imp_intro h
      have h2 : ExtDerivable S Γ (φ ⟶ (χ ⟶ ψ)) := append_singleton Γ h1
      apply ExtDerivable.imp_intro
      have hw : ExtDerivable S (φ :: χ :: Γ) (φ ⟶ (χ ⟶ ψ)) :=
        ExtDerivable.mono h2 (fun a ha =>
          List.mem_cons_of_mem φ (List.mem_cons_of_mem χ ha))
      have hφ : ExtDerivable S (φ :: χ :: Γ) φ := ExtDerivable.hyp (List.mem_cons_self ..)
      have hχ : ExtDerivable S (φ :: χ :: Γ) χ :=
        ExtDerivable.hyp (List.mem_cons_of_mem φ (List.mem_cons_self ..))
      exact ExtDerivable.mp (ExtDerivable.mp hw hφ) hχ

/-- From `impClosure Γ ψ` together with all members of `Γ`, one derives
`ψ`.  This is the proof-theoretic counterpart of applying an implication
closure. -/
theorem derivable_impClosure_self {S : ExtSystem} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      ExtDerivable S (impClosure Γ ψ :: Γ) ψ
  | [], ψ => ExtDerivable.hyp (List.mem_cons_self ..)
  | φ :: Γ, ψ => by
      have ih : ExtDerivable S (impClosure Γ (φ ⟶ ψ) :: Γ) (φ ⟶ ψ) :=
        derivable_impClosure_self Γ
      have hstep : ExtDerivable S (impClosure (φ :: Γ) ψ :: φ :: Γ) (φ ⟶ ψ) := by
        apply ExtDerivable.mono ih
        intro χ hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)
      have hφ : ExtDerivable S (impClosure (φ :: Γ) ψ :: φ :: Γ) φ :=
        ExtDerivable.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simpa [impClosure_cons] using ExtDerivable.mp hstep hφ

end ExtDerivable

end Plantinga.Modal.Ext
