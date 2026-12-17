import Plantinga.FirstOrder.Semantics

set_option autoImplicit false

/-!
# Barcan formulas and domain monotonicity

The Barcan formula

```text
BF :  ◇∃x φ  →  ∃x ◇φ
```

and its converse

```text
CBF : □∀x φ → ∀x □φ
```

are not valid on arbitrary varying-domain frames.  This module proves
the standard correspondences under actualist quantifiers:

* `BF` is valid on a frame iff domains **decrease** along accessibility
  (`D(v) ⊆ D(w)` whenever `w R v`);
* `CBF` is valid on a frame iff domains **expand** along accessibility
  (`D(w) ⊆ D(v)` whenever `w R v`);
* both together hold iff the domains are constant along accessibility.

The countermodels use a single predicate symbol, so we assume an
inhabited predicate type for the forward directions.  All statements
are for the actualist reading `ASat`.
-/

namespace Plantinga.Modal.FO

universe u v

variable {Being : Type u} {Pred : Type v} {F : Frame Being}

/-- Domains decrease along accessibility: future objects already exist
now. -/
def DecreasingDomains (F : Frame Being) : Prop :=
  ∀ {w v : F.World}, F.rel w v → ∀ x : Being, F.Exists v x → F.Exists w x

/-- Domains expand along accessibility: present objects continue to
exist at accessible worlds. -/
def ExpandingDomains (F : Frame Being) : Prop :=
  ∀ {w v : F.World}, F.rel w v → ∀ x : Being, F.Exists w x → F.Exists v x

/-- Domains are constant along accessibility. -/
def ConstantDomains (F : Frame Being) : Prop :=
  DecreasingDomains F ∧ ExpandingDomains F

/-- The Barcan formula with free variable `0`. -/
def bf (φ : Formula Pred) : Formula Pred :=
  .imp (.diamond (.ex 0 φ)) (.ex 0 (.diamond φ))

/-- The converse Barcan formula with free variable `0`. -/
def cbf (φ : Formula Pred) : Formula Pred :=
  .imp (.box (.all 0 φ)) (.all 0 (.box φ))

/-- Frame validity of the Barcan formula (for all models and formulas). -/
def BFValid (F : Frame Being) (Pred : Type v) : Prop :=
  ∀ (M : Model F Pred) (φ : Formula Pred) (w : F.World) (σ : Nat → Being),
    ASat F M w σ (bf φ)

/-- Frame validity of the converse Barcan formula. -/
def CBFValid (F : Frame Being) (Pred : Type v) : Prop :=
  ∀ (M : Model F Pred) (φ : Formula Pred) (w : F.World) (σ : Nat → Being),
    ASat F M w σ (cbf φ)

/-! ## Barcan formula ↔ decreasing domains -/

theorem bf_valid_of_decreasingDomains (h : DecreasingDomains F) :
    BFValid F Pred := by
  intro M φ w σ hDia
  rw [Sat.diamond] at hDia
  rcases hDia with ⟨v, hwv, hEx⟩
  rw [Sat.ex] at hEx
  rcases hEx with ⟨a, ha, hφ⟩
  rw [Sat.ex]
  refine ⟨a, h hwv a ha, ?_⟩
  rw [Sat.diamond]
  exact ⟨v, hwv, hφ⟩

theorem decreasingDomains_of_bf_valid [Inhabited Pred] (h : BFValid F Pred) :
    DecreasingDomains F := by
  intro w v hwv a ha
  apply Classical.byContradiction
  intro hnot
  let P : Pred := default
  let M : Model F Pred :=
    { interp := fun _ u x => u = v ∧ x = a }
  let σ : Nat → Being := fun _ => a
  have hAnti : ASat F M w σ (.diamond (.ex 0 (.atom P 0))) := by
    change Sat F M F.Exists w σ (.diamond (.ex 0 (.atom P 0)))
    rw [Sat.diamond]
    refine ⟨v, hwv, ?_⟩
    rw [Sat.ex]
    refine ⟨a, ha, ?_⟩
    simp [M, update]
  have hCon : ¬ ASat F M w σ (.ex 0 (.diamond (.atom P 0))) := by
    intro hc
    change Sat F M F.Exists w σ (.ex 0 (.diamond (.atom P 0))) at hc
    rw [Sat.ex] at hc
    rcases hc with ⟨x, hx, hdia⟩
    rw [Sat.diamond] at hdia
    rcases hdia with ⟨u, hwu, hu⟩
    simp [M, update] at hu
    rcases hu with ⟨huv, hxa⟩
    subst huv
    subst hxa
    exact hnot hx
  have hB : ASat F M w σ (.ex 0 (.diamond (.atom P 0))) :=
    h M (.atom P 0) w σ hAnti
  exact hCon hB

theorem bf_valid_iff_decreasingDomains [Inhabited Pred] :
    BFValid F Pred ↔ DecreasingDomains F :=
  ⟨decreasingDomains_of_bf_valid, bf_valid_of_decreasingDomains⟩

/-! ## Converse Barcan formula ↔ expanding domains -/

theorem cbf_valid_of_expandingDomains (h : ExpandingDomains F) :
    CBFValid F Pred := by
  intro M φ w σ hBox
  change Sat F M F.Exists w σ (.all 0 (.box φ))
  rw [Sat.all]
  intro a ha
  change Sat F M F.Exists w (update σ 0 a) (.box φ)
  rw [Sat.box]
  intro v hv
  have hva : F.Exists v a := h hv a ha
  have hAt : Sat F M F.Exists v σ (.all 0 φ) := by
    rw [Sat.box] at hBox
    exact hBox v hv
  rw [Sat.all] at hAt
  exact hAt a hva

theorem expandingDomains_of_cbf_valid [Inhabited Pred] (h : CBFValid F Pred) :
    ExpandingDomains F := by
  intro w v hwv a ha
  apply Classical.byContradiction
  intro hnot
  let P : Pred := default
  let M : Model F Pred :=
    { interp := fun _ u x => F.Exists u x ∧ ¬ (u = v ∧ x = a) }
  let σ : Nat → Being := fun _ => a
  have hPrem : ASat F M w σ (.box (.all 0 (.atom P 0))) := by
    change Sat F M F.Exists w σ (.box (.all 0 (.atom P 0)))
    rw [Sat.box]
    intro u hwu
    rw [Sat.all]
    intro x hx
    simp [M, update]
    refine ⟨hx, ?_⟩
    intro huv hxa
    subst huv
    subst hxa
    exact hnot hx
  have hConcl : ASat F M w σ (.all 0 (.box (.atom P 0))) :=
    h M (.atom P 0) w σ hPrem
  change Sat F M F.Exists w σ (.all 0 (.box (.atom P 0))) at hConcl
  rw [Sat.all] at hConcl
  have hAt : Sat F M F.Exists w (update σ 0 a) (.box (.atom P 0)) :=
    hConcl a ha
  rw [Sat.box] at hAt
  have hAtv : Sat F M F.Exists v (update σ 0 a) (.atom P 0) :=
    hAt v hwv
  simp [M, update] at hAtv

theorem cbf_valid_iff_expandingDomains [Inhabited Pred] :
    CBFValid F Pred ↔ ExpandingDomains F :=
  ⟨expandingDomains_of_cbf_valid, cbf_valid_of_expandingDomains⟩

/-! ## Both together: constant domains -/

theorem constantDomains_iff_bf_and_cbf [Inhabited Pred] :
    ConstantDomains F ↔ BFValid F Pred ∧ CBFValid F Pred := by
  constructor
  · rintro ⟨hdec, hexp⟩
    exact ⟨bf_valid_of_decreasingDomains hdec, cbf_valid_of_expandingDomains hexp⟩
  · rintro ⟨hbf, hcbf⟩
    exact ⟨decreasingDomains_of_bf_valid hbf, expandingDomains_of_cbf_valid hcbf⟩

end Plantinga.Modal.FO
