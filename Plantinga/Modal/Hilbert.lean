import Plantinga.Modal.Propositional
import Plantinga.Modal.Countermodels

set_option autoImplicit false

/-!
# A Hilbert-style proof system and its soundness

We use a small Hilbert system with assumptions, modus ponens,
necessitation (only for theorems), and an implication-introduction rule.
The system is parameterized by a modal system `S`; its axioms are
selected by flags (`hasT`, `has4`, `has5`, `hasB`, `hasD`).

For the modal axioms we use the following equivalent dual forms:

* `5′ : ◇□φ → □φ` (equivalent to `5 : ◇φ → □◇φ` over euclidean frames);
* `B′ : ◇□φ → φ` (equivalent to `B : φ → □◇φ` over symmetric frames);
* `T`, `4`, `D` in their standard forms.

The modal monotonicity schema `□(φ → ψ) → (◇φ → ◇ψ)` is also included;
it is valid on all frames.

The propositional basis is classical.  Implication introduction together
with assumptions and modus ponens already gives the positive implicational
fragment of intuitionistic logic (in particular `φ → (ψ → φ)` and
`(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))` are derivable).  We add two
classical schemes, valid on every frame:

* `efq : ⊥ → φ` (ex falso quodlibet);
* `peirce : ((φ → ψ) → φ) → φ` (Peirce's law).

From these one derives double negation elimination (`Derivable.dne`), which
is needed both for the truth lemma and for the completeness proof.

The main syntactic result is `S5_MOA_derivable`: from `◇G` and
`□(G → □G)` we derive `G` in S5.  Soundness (`Derivable.sound`) shows
that every derivable formula is semantically valid in the corresponding
frame class.  The converse, semantic completeness, is proved in
`Plantinga.Modal.Completeness` for all nine systems (under an enumerable
atom type).
-/

namespace Plantinga.Modal

universe u

/-! ## Which axioms belong to which system -/

def hasT : System → Bool
  | .T | .B | .S4 | .S5 => true
  | _ => false

def has4 : System → Bool
  | .S4 | .S5 | .KD45 | .KB4 => true
  | _ => false

def has5 : System → Bool
  | .K5 | .KD45 | .S5 => true
  | _ => false

def hasB : System → Bool
  | .KB | .B | .KB4 => true
  | _ => false

def hasD : System → Bool
  | .KD45 => true
  | _ => false

/-! ## From flags to frame conditions -/

theorem frameClass_hasT {S : System} {F : Frame} (hS : hasT S = true)
    (hF : FrameClass S F) : Reflexive F := by
  cases S with
  | K => simp [hasT] at hS
  | T => unfold FrameClass at hF; exact hF
  | B => unfold FrameClass at hF; exact hF.1
  | KB => simp [hasT] at hS
  | S4 => unfold FrameClass at hF; exact hF.1
  | K5 => simp [hasT] at hS
  | KD45 => simp [hasT] at hS
  | S5 => unfold FrameClass at hF; exact hF.1
  | KB4 => simp [hasT] at hS

theorem frameClass_has4 {S : System} {F : Frame} (hS : has4 S = true)
    (hF : FrameClass S F) : Transitive F := by
  cases S with
  | K => simp [has4] at hS
  | T => simp [has4] at hS
  | B => simp [has4] at hS
  | KB => simp [has4] at hS
  | S4 =>
      unfold FrameClass at hF
      intro w v u hwv hvu
      exact hF.2 hwv hvu
  | K5 => simp [has4] at hS
  | KD45 =>
      unfold FrameClass at hF
      intro w v u hwv hvu
      exact hF.2.1 hwv hvu
  | S5 =>
      unfold FrameClass at hF
      intro w v u hwv hvu
      exact hF.2.2 hwv hvu
  | KB4 =>
      unfold FrameClass at hF
      intro w v u hwv hvu
      exact hF.2 hwv hvu

theorem frameClass_has5 {S : System} {F : Frame} (hS : has5 S = true)
    (hF : FrameClass S F) : Euclidean F := by
  cases S with
  | K => simp [has5] at hS
  | T => simp [has5] at hS
  | B => simp [has5] at hS
  | KB => simp [has5] at hS
  | S4 => simp [has5] at hS
  | K5 =>
      unfold FrameClass at hF
      intro w v u hwv hwu
      exact hF hwv hwu
  | KD45 =>
      unfold FrameClass at hF
      intro w v u hwv hwu
      exact hF.2.2 hwv hwu
  | S5 =>
      unfold FrameClass at hF
      intro w v u hwv hwu
      exact euclidean_of_symmetric_transitive hF.2.1 hF.2.2 hwv hwu
  | KB4 => simp [has5] at hS

theorem frameClass_hasB {S : System} {F : Frame} (hS : hasB S = true)
    (hF : FrameClass S F) : Symmetric F := by
  cases S with
  | K => simp [hasB] at hS
  | T => simp [hasB] at hS
  | B =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF.2 hwv
  | KB =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF hwv
  | S4 => simp [hasB] at hS
  | K5 => simp [hasB] at hS
  | KD45 => simp [hasB] at hS
  | S5 => simp [hasB] at hS
  | KB4 =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF.1 hwv

theorem frameClass_hasD {S : System} {F : Frame} (hS : hasD S = true)
    (hF : FrameClass S F) : Serial F := by
  cases S with
  | K => simp [hasD] at hS
  | T => simp [hasD] at hS
  | B => simp [hasD] at hS
  | KB => simp [hasD] at hS
  | S4 => simp [hasD] at hS
  | K5 => simp [hasD] at hS
  | KD45 =>
      unfold FrameClass at hF
      intro w
      exact hF.1 w
  | S5 => simp [hasD] at hS
  | KB4 => simp [hasD] at hS

/-! ## Axioms and derivability -/

/-- Axiom schemes, selected by the system flags. -/
inductive Axiom {Atom : Type u} (S : System) : Formula Atom → Prop
  | K (φ ψ : Formula Atom) : Axiom S (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ))
  | T (φ : Formula Atom) : hasT S = true → Axiom S (□φ ⟶ φ)
  | Four (φ : Formula Atom) : has4 S = true → Axiom S (□φ ⟶ □□φ)
  | Five (φ : Formula Atom) : has5 S = true → Axiom S (◇□φ ⟶ □φ)
  | B (φ : Formula Atom) : hasB S = true → Axiom S (◇□φ ⟶ φ)
  | D (φ : Formula Atom) : hasD S = true → Axiom S (□φ ⟶ ◇φ)
  | diaMono (φ ψ : Formula Atom) :
      Axiom S (□(φ ⟶ ψ) ⟶ (◇φ ⟶ ◇ψ))
  /-- Ex falso quodlibet, part of the classical propositional basis. -/
  | efq (φ : Formula Atom) : Axiom S (Formula.falsum ⟶ φ)
  /-- Peirce's law, the classical propositional basis. -/
  | peirce (φ ψ : Formula Atom) : Axiom S (((φ ⟶ ψ) ⟶ φ) ⟶ φ)

/-- Derivability from a list of assumptions. -/
inductive Derivable {Atom : Type u} (S : System) :
    List (Formula Atom) → Formula Atom → Prop
  | hyp {Γ : List (Formula Atom)} {φ : Formula Atom} :
      φ ∈ Γ → Derivable S Γ φ
  | ax {Γ : List (Formula Atom)} {φ : Formula Atom} :
      Axiom S φ → Derivable S Γ φ
  | mp {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      Derivable S Γ (φ ⟶ ψ) → Derivable S Γ φ → Derivable S Γ ψ
  | nec {Γ : List (Formula Atom)} {φ : Formula Atom} :
      Derivable S [] φ → Derivable S Γ (□φ)
  | imp_intro {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      Derivable S (φ :: Γ) ψ → Derivable S Γ (φ ⟶ ψ)

/-! ## Soundness -/

theorem Axiom.valid {Atom : Type u} {S : System} {φ : Formula Atom}
    (h : Axiom S φ) :
    ValidIn S φ := by
  cases h with
  | K φ ψ => exact fun F _ => valid_K φ ψ F (by trivial)
  | T φ hT => exact fun F hF => valid_T φ F (frameClass_hasT hT hF)
  | Four φ h4 => exact fun F hF => valid_four φ F (frameClass_has4 h4 hF)
  | Five φ h5 => exact fun F hF => valid_five_dual φ F (frameClass_has5 h5 hF)
  | B φ hB => exact fun F hF => valid_B_dual φ F (frameClass_hasB hB hF)
  | D φ hD => exact fun F hF => valid_D φ F (frameClass_hasD hD hF)
  | diaMono φ ψ => exact fun F _ => valid_dia_mono φ ψ F (by trivial)
  | efq φ => exact fun F _ M w h => h.elim
  | peirce φ ψ =>
      intro F _ M w h
      by_cases hφ : Sat M w φ
      · exact hφ
      · exact False.elim (hφ (h (fun hφ' => False.elim (hφ hφ'))))

theorem Derivable.sound {Atom : Type u} {S : System} {Γ : List (Formula Atom)}
    {φ : Formula Atom} (h : Derivable S Γ φ) :
    ∀ (F : Frame), FrameClass S F → ∀ (M : Model F Atom) (w : F.World),
      (∀ ψ ∈ Γ, Sat M w ψ) → Sat M w φ := by
  induction h with
  | hyp hmem =>
      intro F _ M w hΓ
      exact hΓ _ hmem
  | ax hAx =>
      intro F hF M w _
      exact hAx.valid F hF M w
  | mp _ _ ih1 ih2 =>
      intro F hF M w hΓ
      exact ih1 F hF M w hΓ (ih2 F hF M w hΓ)
  | nec hφ ih =>
      intro F hF M w _
      intro v hv
      exact ih F hF M v (by
        intro ψ hψ
        simp at hψ)
  | imp_intro hφ ih =>
      intro F hF M w hΓ
      intro hφw
      apply ih F hF M w
      intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hmem
      · exact hφw
      · exact hΓ ψ hmem

/-! ## Proof-theoretic basics

These lemmas are independent of the modal axioms: they only use the
structural rules of `Derivable` and the classical propositional axioms
`efq` and `peirce`. -/

namespace Derivable

variable {Atom : Type u}

/-- Monotonicity of derivability with respect to the assumption list:
every hypothesis used by a derivation can be replaced by a member of a
larger context. -/
theorem mono {S : System} {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h : Derivable S Γ φ) :
    ∀ {Δ : List (Formula Atom)}, (∀ ψ ∈ Γ, ψ ∈ Δ) → Derivable S Δ φ := by
  induction h with
  | hyp hmem =>
      intro Δ hsub
      exact Derivable.hyp (hsub _ hmem)
  | ax hAx =>
      intro Δ _
      exact Derivable.ax hAx
  | mp _ _ ih1 ih2 =>
      intro Δ hsub
      exact Derivable.mp (ih1 hsub) (ih2 hsub)
  | nec hφ _ =>
      intro Δ _
      exact Derivable.nec hφ
  | imp_intro _ ih =>
      intro Δ hsub
      apply Derivable.imp_intro
      apply ih
      intro χ hχ
      rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ hχ)

/-- Weakening: a theorem in the empty context is a theorem in every context. -/
theorem lift {S : System} {φ : Formula Atom} (h : Derivable S [] φ)
    (Γ : List (Formula Atom)) : Derivable S Γ φ :=
  Derivable.mono h (fun ψ hψ => by simp at hψ)

/-- Weakening by one extra hypothesis on the left. -/
theorem weaken {S : System} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : Derivable S Γ φ) : Derivable S (ψ :: Γ) φ :=
  Derivable.mono h (fun _ hχ => List.mem_cons_of_mem _ hχ)

/-- The `K` combinator of the positive implicational fragment:
`φ → (ψ → φ)` is derivable from assumptions, implication introduction, and
modus ponens alone. -/
theorem imp_K {S : System} (φ ψ : Formula Atom) :
    Derivable S [] (φ ⟶ (ψ ⟶ φ)) := by
  apply Derivable.imp_intro
  apply Derivable.imp_intro
  exact Derivable.hyp (by simp)

/-- The `S` combinator of the positive implicational fragment:
`(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))` is derivable from assumptions,
implication introduction, and modus ponens alone. -/
theorem imp_S {S : System} (φ ψ χ : Formula Atom) :
    Derivable S [] ((φ ⟶ (ψ ⟶ χ)) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))) := by
  apply Derivable.imp_intro
  apply Derivable.imp_intro
  apply Derivable.imp_intro
  have h1 : Derivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] φ := Derivable.hyp (by simp)
  have h2 : Derivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] (φ ⟶ ψ) := Derivable.hyp (by simp)
  have h3 : Derivable S [φ, φ ⟶ ψ, φ ⟶ (ψ ⟶ χ)] (φ ⟶ (ψ ⟶ χ)) :=
    Derivable.hyp (by simp)
  exact Derivable.mp (Derivable.mp h3 h1) (Derivable.mp h2 h1)

/-- Deduction theorem (as the rule `imp_intro`), in the form of modus
ponens against a hypothesis. -/
theorem of_deduction {S : System} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : Derivable S Γ (φ ⟶ ψ)) : Derivable S (φ :: Γ) ψ :=
  Derivable.mp (Derivable.weaken h) (Derivable.hyp (List.mem_cons_self ..))

/-- The implication closure of a context:
`impClosure [φ₁, …, φₙ] ψ = φₙ → ⋯ → φ₁ → ψ`.  This is the right normal
form for "deducing a theorem from assumptions": `Γ ⊢ ψ` iff `⊢ impClosure Γ ψ`. -/
def impClosure (Γ : List (Formula Atom)) (ψ : Formula Atom) :
    Formula Atom :=
  Γ.foldl (fun acc φ => φ ⟶ acc) ψ

@[simp] theorem impClosure_nil (ψ : Formula Atom) :
    impClosure [] ψ = ψ := rfl

theorem impClosure_cons (φ : Formula Atom)
    (Γ : List (Formula Atom)) (ψ : Formula Atom) :
    impClosure (φ :: Γ) ψ = impClosure Γ (φ ⟶ ψ) := rfl

/-- From `Γ ⊢ ψ` one obtains the theorem `⊢ impClosure Γ ψ`. -/
theorem impClosure_of {S : System} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      Derivable S Γ ψ → Derivable S [] (impClosure Γ ψ)
  | [], _, h => h
  | φ :: Γ, ψ, h => by
      have h' : Derivable S Γ (φ ⟶ ψ) := Derivable.imp_intro h
      have hrec := impClosure_of (S := S) Γ h'
      rwa [impClosure_cons]

/-- Conversely, the implication closure of `Γ` yields `Γ ⊢ ψ`. -/
theorem of_impClosure {S : System} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      Derivable S [] (impClosure Γ ψ) → Derivable S Γ ψ
  | [], _, h => h
  | φ :: Γ, ψ, h => by
      have h' : Derivable S [] (impClosure Γ (φ ⟶ ψ)) := by rwa [impClosure_cons] at h
      have h'' : Derivable S Γ (φ ⟶ ψ) := of_impClosure (S := S) Γ h'
      exact Derivable.of_deduction h''

theorem iff_impClosure {S : System} {Γ : List (Formula Atom)} {ψ : Formula Atom} :
    Derivable S Γ ψ ↔ Derivable S [] (impClosure Γ ψ) :=
  ⟨impClosure_of Γ, of_impClosure Γ⟩

/-- Necessitation for assumptions: if `Γ ⊢ ψ`, then `□Γ ⊢ □ψ`.  This is
derived from the theorem form `⊢ impClosure Γ ψ`, necessitation, and the
`K` axiom. -/
theorem box_impClosure {S : System} :
    ∀ (Γ : List (Formula Atom)) {ψ : Formula Atom},
      Derivable S [] (impClosure Γ ψ) →
      Derivable S (Γ.map (fun φ => Formula.box φ)) (Formula.box ψ)
  | [], _, h => Derivable.nec h
  | φ :: Γ, ψ, h => by
      have h' : Derivable S [] (impClosure Γ (φ ⟶ ψ)) := by rwa [impClosure_cons] at h
      have ih : Derivable S (Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ)) :=
        box_impClosure (S := S) Γ h'
      -- The context is `□φ :: □Γ`, matching `(φ :: Γ).map □`.
      have hw : Derivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ)) := Derivable.weaken ih
      have hK : Derivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box (φ ⟶ ψ) ⟶ (Formula.box φ ⟶ Formula.box ψ)) :=
        Derivable.ax (Axiom.K φ ψ)
      have h2 : Derivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box φ ⟶ Formula.box ψ) := Derivable.mp hK hw
      have h3 : Derivable S (Formula.box φ :: Γ.map (fun χ => Formula.box χ))
          (Formula.box φ) := Derivable.hyp (List.mem_cons_self ..)
      exact Derivable.mp h2 h3

/-- Necessitation for assumptions, in context form. -/
theorem necessitation {S : System} {Γ : List (Formula Atom)} {ψ : Formula Atom}
    (h : Derivable S Γ ψ) :
    Derivable S (Γ.map (fun φ => Formula.box φ)) (Formula.box ψ) :=
  box_impClosure Γ (impClosure_of Γ h)

/-- `⊥` elimination in any context. -/
theorem falsum_elim {S : System} {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h : Derivable S Γ Formula.falsum) : Derivable S Γ φ :=
  Derivable.mp (Derivable.ax (Axiom.efq φ)) h

/-- Double negation elimination, derived from Peirce's law and `efq`. -/
theorem dne {S : System} (φ : Formula Atom) :
    Derivable S [] (Formula.neg (Formula.neg φ) ⟶ φ) := by
  apply Derivable.imp_intro
  -- Context: `¬¬φ`; goal: `φ`.  Use Peirce with `ψ = ⊥` and show `¬φ → φ`.
  have hPeirce : Derivable S [Formula.neg (Formula.neg φ)]
      (((φ ⟶ Formula.falsum) ⟶ φ) ⟶ φ) :=
    Derivable.ax (Axiom.peirce φ Formula.falsum)
  apply Derivable.mp hPeirce
  apply Derivable.imp_intro
  -- Context: `¬φ, ¬¬φ`; goal: `φ`.
  have h1 : Derivable S ((φ ⟶ Formula.falsum) :: [Formula.neg (Formula.neg φ)])
      (φ ⟶ Formula.falsum) := Derivable.hyp (by simp)
  have h2 : Derivable S ((φ ⟶ Formula.falsum) :: [Formula.neg (Formula.neg φ)])
      (Formula.neg (Formula.neg φ)) := Derivable.hyp (by simp)
  exact Derivable.falsum_elim (Derivable.mp h2 h1)

/-- Inconsistent consequences: from `¬φ` and `efq` one gets `φ → ψ`. -/
theorem imp_of_neg {S : System} (φ ψ : Formula Atom) :
    Derivable S [Formula.neg φ] (φ ⟶ ψ) := by
  apply Derivable.imp_intro
  have h1 : Derivable S (φ :: [Formula.neg φ]) φ := Derivable.hyp (by simp)
  have h2 : Derivable S (φ :: [Formula.neg φ]) (Formula.neg φ) := Derivable.hyp (by simp)
  exact Derivable.falsum_elim (Derivable.mp h2 h1)

/-- From a derivation of `ψ` one gets a derivation of `φ → ψ` in the same
context (weakening followed by implication introduction). -/
theorem imp_of_derivable {S : System} {Γ : List (Formula Atom)} {φ ψ : Formula Atom}
    (h : Derivable S Γ ψ) : Derivable S Γ (φ ⟶ ψ) :=
  Derivable.imp_intro (Derivable.weaken h)

/-- Deduction for a final hypothesis: from `Γ ++ [φ] ⊢ ψ` one gets
`Γ ⊢ φ → ψ`. -/
theorem append_singleton {S : System} :
    ∀ (Γ : List (Formula Atom)) {φ ψ : Formula Atom},
      Derivable S (Γ ++ [φ]) ψ → Derivable S Γ (φ ⟶ ψ)
  | [], φ, ψ, h => Derivable.imp_intro h
  | χ :: Γ, φ, ψ, h => by
      have h1 : Derivable S (Γ ++ [φ]) (χ ⟶ ψ) := Derivable.imp_intro h
      have h2 : Derivable S Γ (φ ⟶ (χ ⟶ ψ)) := append_singleton Γ h1
      apply Derivable.imp_intro
      -- Goal: `φ :: χ :: Γ ⊢ ψ`.
      have hw : Derivable S (φ :: χ :: Γ) (φ ⟶ (χ ⟶ ψ)) :=
        Derivable.mono h2 (fun a ha =>
          List.mem_cons_of_mem φ (List.mem_cons_of_mem χ ha))
      have hφ : Derivable S (φ :: χ :: Γ) φ := Derivable.hyp (List.mem_cons_self ..)
      have hχ : Derivable S (φ :: χ :: Γ) χ :=
        Derivable.hyp (List.mem_cons_of_mem φ (List.mem_cons_self ..))
      exact Derivable.mp (Derivable.mp hw hφ) hχ

end Derivable

/-! ## S5 derivations -/

/-- The characteristic S5 collapse `◇□G → □G` is an axiom (5′). -/
theorem S5_diaBoxImpBox_derivable {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [] (◇□G ⟶ □G) :=
  Derivable.ax (Axiom.Five G (by rfl))

/-- In S5, `◇□G → G` is derivable (5′ followed by T). -/
theorem S5_diaBoxImpG_derivable {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [] (◇□G ⟶ G) := by
  apply Derivable.imp_intro
  exact Derivable.mp
    (Derivable.ax (Axiom.T G (by rfl)))
    (Derivable.mp
      (Derivable.ax (Axiom.Five G (by rfl)))
      (Derivable.hyp (by simp)))

/-- From `◇G` and `□(G → □G)` we derive `◇□G` (modal monotonicity). -/
private theorem S5_premises_derive_diaBox {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [□(G ⟶ □G), ◇G] (◇□G) := by
  have hmono : Derivable .S5 [□(G ⟶ □G), ◇G]
      (□(G ⟶ □G) ⟶ (◇G ⟶ ◇□G)) :=
    Derivable.ax (Axiom.diaMono G (□G))
  have hP2 : Derivable .S5 [□(G ⟶ □G), ◇G] (□(G ⟶ □G)) :=
    Derivable.hyp (by simp)
  have hP1 : Derivable .S5 [□(G ⟶ □G), ◇G] (◇G) :=
    Derivable.hyp (by simp)
  exact Derivable.mp (Derivable.mp hmono hP2) hP1

/-- The modal core: in S5, `◇G` and `□(G → □G)` derive `□G`. -/
theorem S5_MOABox_derivable {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [□(G ⟶ □G), ◇G] (□G) :=
  Derivable.mp
    (Derivable.ax (Axiom.Five G (by rfl)))
    (S5_premises_derive_diaBox G)

/-- Plantinga's argument in S5: from `◇G` and `□(G → □G)` derive `G`. -/
theorem S5_MOA_derivable {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [□(G ⟶ □G), ◇G] G :=
  Derivable.mp
    (Derivable.ax (Axiom.T G (by rfl)))
    (S5_MOABox_derivable G)

/-- The same result as a single theorem (implication form). -/
theorem S5_MOA_derivable_formula {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [] (◇G ⟶ (□(G ⟶ □G) ⟶ G)) := by
  apply Derivable.imp_intro
  apply Derivable.imp_intro
  exact S5_MOA_derivable G

/-- The necessity conclusion as a single theorem. -/
theorem S5_MOABox_derivable_formula {Atom : Type u} (G : Formula Atom) :
    Derivable .S5 [] (◇G ⟶ (□(G ⟶ □G) ⟶ □G)) := by
  apply Derivable.imp_intro
  apply Derivable.imp_intro
  exact S5_MOABox_derivable G

/-! ## A non-derivability result for S4 -/

theorem M_rt_refutes_nested_MOA :
    ¬ Sat M_rt (0 : W2) (◇G0 ⟶ (□(G0 ⟶ □G0) ⟶ G0)) := by
  simp [Sat, M_rt, F_rt] <;> decide

/-- S4 cannot prove even the implication form of the argument.  This
follows from soundness plus the finite S4 countermodel. -/
theorem S4_MOA_not_derivable :
    ¬ Derivable .S4 [] (◇G0 ⟶ (□(G0 ⟶ □G0) ⟶ G0)) := by
  intro h
  have hvalid := Derivable.sound h
  have hsat := hvalid F_rt F_rt_S4 M_rt (0 : W2) (by
    intro ψ hψ
    simp at hψ)
  exact M_rt_refutes_nested_MOA hsat

end Plantinga.Modal
