import Plantinga.FirstOrder.SubstitutionSemantics

set_option autoImplicit false

/-!
# A first-order Hilbert system and its soundness

The proof system is a Hilbert-style calculus for **quantified modal
logic with constant domains** (equivalently, possibilist quantifiers).
It has

* a classical propositional basis (`propK`, `propS`, `peirce`, `efq`,
  plus conjunction introduction/elimination for the defined `∧`);
* the usual normal modal axiom schemes, selected by the flags from
  `Plantinga.Modal.Hilbert`;
* quantifier axioms `∀-elimination`, `∀-distribution`, `∃-introduction`,
  and `∃-elimination`, with the standard `freeFor` side condition;
* the Barcan formula and its converse (valid for constant domains);
* the serious-actualism schema `P(x) → E!x` for atomic predicates.

The soundness theorem is for `PSat`, where quantifiers range over all
objects.  `Translation.lean` relativizes actualist quantifiers to `E!`
and transfers the syntactic results to the actualist reading.
-/

namespace Plantinga.Modal.FO

universe u v

variable {Pred : Type u}

/-! ## Which modal axioms belong to which system

These local flags mirror those of the propositional Hilbert system.  They
are repeated here so that the first-order development does not depend on
the classical-propositional completeness layer. -/

def qHasT : System → Bool
  | .T | .B | .S4 | .S5 => true
  | _ => false

def qHas4 : System → Bool
  | .S4 | .S5 | .KD45 | .KB4 => true
  | _ => false

def qHas5 : System → Bool
  | .K5 | .KD45 | .S5 => true
  | _ => false

def qHasB : System → Bool
  | .KB | .B | .KB4 => true
  | _ => false

def qHasD : System → Bool
  | .KD45 => true
  | _ => false

/-! ## Frame conditions from flags -/

private theorem qframe_reflexive {S : System} {Being : Type v} {F : Frame Being}
    (hS : qHasT S = true) (hF : FrameClass S F) :
    ∀ w, F.rel w w := by
  cases S with
  | K => simp [qHasT] at hS
  | T => unfold FrameClass at hF; exact hF
  | B => unfold FrameClass at hF; exact hF.1
  | KB => simp [qHasT] at hS
  | S4 => unfold FrameClass at hF; exact hF.1
  | K5 => simp [qHasT] at hS
  | KD45 => simp [qHasT] at hS
  | S5 => unfold FrameClass at hF; exact hF.1
  | KB4 => simp [qHasT] at hS

private theorem qframe_transitive {S : System} {Being : Type v} {F : Frame Being}
    (hS : qHas4 S = true) (hF : FrameClass S F) :
    ∀ {w v u}, F.rel w v → F.rel v u → F.rel w u := by
  cases S with
  | K => simp [qHas4] at hS
  | T => simp [qHas4] at hS
  | B => simp [qHas4] at hS
  | KB => simp [qHas4] at hS
  | S4 =>
      unfold FrameClass at hF
      intro w v u hwv hvu
      exact hF.2 hwv hvu
  | K5 => simp [qHas4] at hS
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

private theorem qframe_euclidean {S : System} {Being : Type v} {F : Frame Being}
    (hS : qHas5 S = true) (hF : FrameClass S F) :
    ∀ {w v u}, F.rel w v → F.rel w u → F.rel v u := by
  cases S with
  | K => simp [qHas5] at hS
  | T => simp [qHas5] at hS
  | B => simp [qHas5] at hS
  | KB => simp [qHas5] at hS
  | S4 => simp [qHas5] at hS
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
      exact Plantinga.Modal.euclidean_of_symmetric_transitive hF.2.1 hF.2.2 hwv hwu
  | KB4 => simp [qHas5] at hS

private theorem qframe_symmetric {S : System} {Being : Type v} {F : Frame Being}
    (hS : qHasB S = true) (hF : FrameClass S F) :
    ∀ {w v}, F.rel w v → F.rel v w := by
  cases S with
  | K => simp [qHasB] at hS
  | T => simp [qHasB] at hS
  | B =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF.2 hwv
  | KB =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF hwv
  | S4 => simp [qHasB] at hS
  | K5 => simp [qHasB] at hS
  | KD45 => simp [qHasB] at hS
  | S5 => simp [qHasB] at hS
  | KB4 =>
      unfold FrameClass at hF
      intro w v hwv
      exact hF.1 hwv

private theorem qframe_serial {S : System} {Being : Type v} {F : Frame Being}
    (hS : qHasD S = true) (hF : FrameClass S F) :
    ∀ w, ∃ v, F.rel w v := by
  cases S with
  | K => simp [qHasD] at hS
  | T => simp [qHasD] at hS
  | B => simp [qHasD] at hS
  | KB => simp [qHasD] at hS
  | S4 => simp [qHasD] at hS
  | K5 => simp [qHasD] at hS
  | KD45 =>
      unfold FrameClass at hF
      intro w
      exact hF.1 w
  | S5 => simp [qHasD] at hS
  | KB4 => simp [qHasD] at hS

/-! ## The axiom schemata -/

/-- Axiom schemata of the first-order Hilbert system. -/
inductive QAxiom (S : System) : Formula Pred → Prop
  | propK (φ ψ : Formula Pred) :
      QAxiom S (.imp φ (.imp ψ φ))
  | propS (φ ψ χ : Formula Pred) :
      QAxiom S (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | peirce (φ ψ : Formula Pred) :
      QAxiom S (.imp (.imp (.imp φ ψ) φ) φ)
  | efq (φ : Formula Pred) :
      QAxiom S (.imp .falsum φ)
  | andIntro (φ ψ : Formula Pred) :
      QAxiom S (.imp φ (.imp ψ (Formula.and φ ψ)))
  | andElimLeft (φ ψ : Formula Pred) :
      QAxiom S (.imp (Formula.and φ ψ) φ)
  | andElimRight (φ ψ : Formula Pred) :
      QAxiom S (.imp (Formula.and φ ψ) ψ)
  | K (φ ψ : Formula Pred) :
      QAxiom S (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | T (φ : Formula Pred) : qHasT S = true →
      QAxiom S (.imp (.box φ) φ)
  | Four (φ : Formula Pred) : qHas4 S = true →
      QAxiom S (.imp (.box φ) (.box (.box φ)))
  | Five (φ : Formula Pred) : qHas5 S = true →
      QAxiom S (.imp (.diamond (.box φ)) (.box φ))
  | B (φ : Formula Pred) : qHasB S = true →
      QAxiom S (.imp (.diamond (.box φ)) φ)
  | D (φ : Formula Pred) : qHasD S = true →
      QAxiom S (.imp (.box φ) (.diamond φ))
  | diaMono (φ ψ : Formula Pred) :
      QAxiom S (.imp (.box (.imp φ ψ)) (.imp (.diamond φ) (.diamond ψ)))
  | allElim (φ : Formula Pred) (x y : Nat) (h : freeFor y x φ = true) :
      QAxiom S (.imp (.all x φ) (subst y x φ))
  | allDist (φ ψ : Formula Pred) (x : Nat) :
      QAxiom S (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | exIntro (φ : Formula Pred) (x y : Nat) (h : freeFor y x φ = true) :
      QAxiom S (.imp (subst y x φ) (.ex x φ))
  | exElim (φ ψ : Formula Pred) (x : Nat) (h : freeIn x ψ = false) :
      QAxiom S (.imp (.all x (.imp φ ψ)) (.imp (.ex x φ) ψ))
  | barcan (φ : Formula Pred) (x : Nat) :
      QAxiom S (.imp (.diamond (.ex x φ)) (.ex x (.diamond φ)))
  | converseBarcan (φ : Formula Pred) (x : Nat) :
      QAxiom S (.imp (.box (.all x φ)) (.all x (.box φ)))
  | seriousActualism (P : Pred) (x : Nat) :
      QAxiom S (.imp (.atom P x) (.existsAt x))

/-! ## Derivability -/

/-- First-order derivability from a list of assumptions. -/
inductive QDerivable {Pred : Type u} (S : System) :
    List (Formula Pred) → Formula Pred → Prop
  | hyp {Γ : List (Formula Pred)} {φ : Formula Pred} :
      φ ∈ Γ → QDerivable S Γ φ
  | ax {Γ : List (Formula Pred)} {φ : Formula Pred} :
      QAxiom S φ → QDerivable S Γ φ
  | const {Γ : List (Formula Pred)} {φ : Formula Pred} :
      QDerivable S [] φ → QDerivable S Γ φ
  | mp {Γ : List (Formula Pred)} {φ ψ : Formula Pred} :
      QDerivable S Γ (.imp φ ψ) → QDerivable S Γ φ → QDerivable S Γ ψ
  | nec {Γ : List (Formula Pred)} {φ : Formula Pred} :
      QDerivable S [] φ → QDerivable S Γ (.box φ)
  | imp_intro {Γ : List (Formula Pred)} {φ ψ : Formula Pred} :
      QDerivable S (φ :: Γ) ψ → QDerivable S Γ (.imp φ ψ)
  | gen {Γ : List (Formula Pred)} {φ : Formula Pred} (x : Nat) :
      (∀ ψ ∈ Γ, freeIn x ψ = false) →
      QDerivable S Γ φ → QDerivable S Γ (.all x φ)

/-! ## Soundness of the modal and quantifier axioms -/

private theorem qvalid_T {S : System} {Being : Type v} {F : Frame Being}
    (hT : qHasT S = true) (hF : FrameClass S F)
    (φ : Formula Pred) (M : Model F Pred) (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.box φ) φ) := by
  intro h
  exact h w (qframe_reflexive hT hF w)

private theorem qvalid_four {S : System} {Being : Type v} {F : Frame Being}
    (h4 : qHas4 S = true) (hF : FrameClass S F)
    (φ : Formula Pred) (M : Model F Pred) (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.box φ) (.box (.box φ))) := by
  intro h v hv u hvu
  exact h u (qframe_transitive h4 hF hv hvu)

private theorem qvalid_five {S : System} {Being : Type v} {F : Frame Being}
    (h5 : qHas5 S = true) (hF : FrameClass S F)
    (φ : Formula Pred) (M : Model F Pred) (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.diamond (.box φ)) (.box φ)) := by
  intro h v hwv
  rw [Sat.diamond] at h
  rcases h with ⟨u, hwu, hu⟩
  exact hu v (qframe_euclidean h5 hF hwu hwv)

private theorem qvalid_B {S : System} {Being : Type v} {F : Frame Being}
    (hB : qHasB S = true) (hF : FrameClass S F)
    (φ : Formula Pred) (M : Model F Pred) (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.diamond (.box φ)) φ) := by
  intro h
  rw [Sat.diamond] at h
  rcases h with ⟨u, hwu, hu⟩
  exact hu w (qframe_symmetric hB hF hwu)

private theorem qvalid_D {S : System} {Being : Type v} {F : Frame Being}
    (hD : qHasD S = true) (hF : FrameClass S F)
    (φ : Formula Pred) (M : Model F Pred) (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.box φ) (.diamond φ)) := by
  intro h
  rw [Sat.diamond]
  rcases qframe_serial hD hF w with ⟨v, hwv⟩
  exact ⟨v, hwv, h v hwv⟩

private theorem qvalid_K {Being : Type v} {F : Frame Being}
    (φ ψ : Formula Pred) (M : Model F Pred)
    (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) := by
  intro h hφ v hv
  exact h v hv (hφ v hv)

private theorem qvalid_diaMono {Being : Type v} {F : Frame Being}
    (φ ψ : Formula Pred) (M : Model F Pred)
    (w : F.World) (σ : Nat → Being) :
    PSat F M w σ (.imp (.box (.imp φ ψ)) (.imp (.diamond φ) (.diamond ψ))) := by
  intro h hdia
  rw [Sat.diamond] at hdia
  rw [Sat.diamond]
  rcases hdia with ⟨v, hwv, hv⟩
  exact ⟨v, hwv, h v hwv hv⟩

/-- Soundness of the first-order axiom schemata, for possibilist
quantification and models satisfying serious actualism. -/
theorem QAxiom.sound {S : System} {Being : Type v} {F : Frame Being}
    {M : Model F Pred} (hF : FrameClass S F) (hSA : SeriousActualism F M)
    {φ : Formula Pred} (h : QAxiom S φ) :
    ∀ (w : F.World) (σ : Nat → Being), PSat F M w σ φ := by
  cases h with
  | propK φ ψ =>
      intro w σ hφ hψ
      exact hφ
  | propS φ ψ χ =>
      intro w σ h1 h2 h3
      exact h1 h3 (h2 h3)
  | peirce φ ψ =>
      intro w σ h
      apply Classical.byContradiction
      intro hφ
      have hpq : PSat F M w σ φ → PSat F M w σ ψ :=
        fun hp => (hφ hp).elim
      exact hφ (h hpq)
  | efq φ =>
      intro w σ h
      exact h.elim
  | andIntro φ ψ =>
      intro w σ hφ hψ h
      exact h hφ hψ
  | andElimLeft φ ψ =>
      intro w σ h
      apply Classical.byContradiction
      intro hφ
      apply h
      intro hp
      exact (hφ hp).elim
  | andElimRight φ ψ =>
      intro w σ h
      apply Classical.byContradiction
      intro hψ
      apply h
      intro _
      exact hψ
  | K φ ψ =>
      exact qvalid_K φ ψ M
  | T φ hT =>
      exact qvalid_T hT hF φ M
  | Four φ h4 =>
      exact qvalid_four h4 hF φ M
  | Five φ h5 =>
      exact qvalid_five h5 hF φ M
  | B φ hB =>
      exact qvalid_B hB hF φ M
  | D φ hD =>
      exact qvalid_D hD hF φ M
  | diaMono φ ψ =>
      exact qvalid_diaMono φ ψ M
  | allElim φ x y hff =>
      intro w σ hAll
      have hAt : PSat F M w (update σ x (σ y)) φ :=
        hAll (σ y) trivial
      have hsub := (Sat_subst (F := F) (M := M)
        (D := fun _ _ => True) (y := y) (x := x) (w := w) (σ := σ) φ) hff
      exact hsub.2 hAt
  | allDist φ ψ x =>
      intro w σ hAll hφ a ha
      exact hAll a ha (hφ a ha)
  | exIntro φ x y hff =>
      intro w σ h
      have hAt := ((Sat_subst (F := F) (M := M)
        (D := fun _ _ => True) (y := y) (x := x) (w := w) (σ := σ) φ) hff).1 h
      exact ⟨σ y, trivial, hAt⟩
  | exElim φ ψ x hx =>
      intro w σ hAll hEx
      rcases hEx with ⟨a, _, ha⟩
      have hψa : PSat F M w (update σ x a) ψ :=
        hAll a trivial ha
      have hrel := Sat_update_irrel (F := F) (M := M)
        (D := fun _ _ => True) (w := w) (σ := σ) (x := x) (a := a) hx
      exact hrel.2 hψa
  | barcan φ x =>
      intro w σ h
      rw [Sat.diamond] at h
      rcases h with ⟨v, hwv, hEx⟩
      rw [Sat.ex] at hEx
      rcases hEx with ⟨a, _, ha⟩
      rw [Sat.ex]
      refine ⟨a, trivial, ?_⟩
      rw [Sat.diamond]
      exact ⟨v, hwv, ha⟩
  | converseBarcan φ x =>
      intro w σ hAll a _ v hv
      exact hAll v hv a trivial
  | seriousActualism P x =>
      intro w σ h
      exact hSA P w (σ x) h

/-! ## Soundness of derivability -/

/-- Soundness of `QDerivable` for possibilist semantics.  The hypothesis
`SeriousActualism` is used only for the serious-actualism axiom. -/
theorem QDerivable.sound {S : System} {Being : Type v} {F : Frame Being}
    {M : Model F Pred} (hF : FrameClass S F) (hSA : SeriousActualism F M) :
    ∀ {Γ : List (Formula Pred)} {φ : Formula Pred},
      QDerivable S Γ φ → ∀ (w : F.World) (σ : Nat → Being),
        (∀ ψ ∈ Γ, PSat F M w σ ψ) → PSat F M w σ φ := by
  intro Γ φ h
  induction h with
  | hyp hmem =>
      intro w σ hΓ
      exact hΓ _ hmem
  | ax hAx =>
      intro w σ _
      exact hAx.sound hF hSA w σ
  | const hφ ih =>
      intro w σ _
      exact ih w σ (by intro ψ hψ; simp at hψ)
  | mp _ _ ih1 ih2 =>
      intro w σ hΓ
      exact ih1 w σ hΓ (ih2 w σ hΓ)
  | nec hφ ih =>
      intro w σ _
      intro v hv
      exact ih v σ (by intro ψ hψ; simp at hψ)
  | imp_intro _ ih =>
      intro w σ hΓ hφw
      apply ih w σ
      intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hmem
      · exact hφw
      · exact hΓ ψ hmem
  | gen x hx _ ih =>
      intro w σ hΓ a _
      refine ih w (update σ x a) ?_
      intro ψ hψ
      exact (Sat_update_irrel (F := F) (M := M)
        (D := fun _ _ => True) (w := w) (σ := σ) (x := x) (a := a)
        (hx ψ hψ)).1 (hΓ ψ hψ)

end Plantinga.Modal.FO
