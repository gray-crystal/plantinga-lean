import Plantinga.FirstOrder.Hilbert

set_option autoImplicit false

/-!
# Alpha conversion for the first-order Hilbert system

The quantifier axioms use the usual `freeFor` side condition.  A
Henkin completeness construction would need to rename bound variables;
this file proves the two alpha-conversion principles

```lean
QDerivable S [] (∀y φ[y/x] → ∀x φ)
QDerivable S [] (∃x φ → ∃y φ[y/x])
```

for a variable `y` that does not occur in `φ` (and `y ≠ x`).  The proofs
are elementary applications of `allElim`, `exIntro`, `exElim`, and `gen`;
the only syntactic work is the substitution calculation
`subst x y (subst y x φ) = φ` and the `freeFor` side conditions.

This is an experimental, unimported module retained for a possible
future mechanization of first-order completeness.  The current project
does not formalize first-order completeness; see `REPORT.md` §9.7.
-/

namespace Plantinga.Modal.FO

universe u

variable {Pred : Type u}

/-- `x` occurs anywhere in `φ` (free or bound). -/
def occursIn (x : Nat) : Formula Pred → Bool
  | .atom _ z => decide (z = x)
  | .existsAt z => decide (z = x)
  | .falsum => false
  | .imp φ ψ => occursIn x φ || occursIn x ψ
  | .box φ => occursIn x φ
  | .all z φ => decide (z = x) || occursIn x φ
  | .ex z φ => decide (z = x) || occursIn x φ

@[simp] theorem occursIn_atom (x : Nat) (P : Pred) (z : Nat) :
    occursIn x (.atom P z) = decide (z = x) := rfl

@[simp] theorem occursIn_existsAt (x z : Nat) :
    occursIn x (.existsAt z : Formula Pred) = decide (z = x) := rfl

@[simp] theorem occursIn_falsum (x : Nat) :
    occursIn x (.falsum : Formula Pred) = false := rfl

@[simp] theorem occursIn_imp (x : Nat) (φ ψ : Formula Pred) :
    occursIn x (.imp φ ψ) = (occursIn x φ || occursIn x ψ) := rfl

@[simp] theorem occursIn_box (x : Nat) (φ : Formula Pred) :
    occursIn x (.box φ) = occursIn x φ := rfl

@[simp] theorem occursIn_all (x z : Nat) (φ : Formula Pred) :
    occursIn x (.all z φ) = (decide (z = x) || occursIn x φ) := rfl

@[simp] theorem occursIn_ex (x z : Nat) (φ : Formula Pred) :
    occursIn x (.ex z φ) = (decide (z = x) || occursIn x φ) := rfl

/-- A free occurrence is an occurrence. -/
theorem freeIn_imp_occursIn {x : Nat} {φ : Formula Pred}
    (h : freeIn x φ = true) : occursIn x φ = true := by
  induction φ with
  | atom P z =>
      simpa [freeIn, occursIn] using h
  | existsAt z =>
      simpa [freeIn, occursIn] using h
  | falsum => simp at h
  | imp φ ψ ihφ ihψ =>
      simp only [freeIn_imp, Bool.or_eq_true] at h
      simp only [occursIn_imp, Bool.or_eq_true]
      rcases h with hφ | hψ
      · exact Or.inl (ihφ hφ)
      · exact Or.inr (ihψ hψ)
  | box φ ih =>
      simp only [freeIn_box] at h
      simp only [occursIn_box]
      exact ih h
  | all z φ ih =>
      by_cases hzx : z = x
      · simp [freeIn_all, hzx] at h
      · simp only [freeIn_all, hzx, ite_false] at h
        simp only [occursIn_all, hzx, decide_false, Bool.false_or]
        exact ih h
  | ex z φ ih =>
      by_cases hzx : z = x
      · simp [freeIn_ex, hzx] at h
      · simp only [freeIn_ex, hzx, ite_false] at h
        simp only [occursIn_ex, hzx, decide_false, Bool.false_or]
        exact ih h

/-- If a variable occurs nowhere in a formula, it is not free. -/
theorem freeIn_eq_false_of_occursIn_false {x : Nat} {φ : Formula Pred}
    (h : occursIn x φ = false) : freeIn x φ = false := by
  cases hf : freeIn x φ with
  | false => rfl
  | true => exact absurd (freeIn_imp_occursIn hf) (by simp [h])

/-- If `y` does not occur in `φ`, it is free for every variable in `φ`. -/
theorem freeFor_of_not_occursIn {y x : Nat} {φ : Formula Pred}
    (h : occursIn y φ = false) : freeFor y x φ = true := by
  induction φ with
  | atom => rfl
  | existsAt => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [occursIn_imp, Bool.or_eq_false_iff] at h
      simp [freeFor, ihφ h.1, ihψ h.2]
  | box φ ih =>
      simp only [occursIn_box] at h
      simp [freeFor, ih h]
  | all z φ ih =>
      simp only [occursIn_all, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      have hzy : z ≠ y := by intro hzy; exact h.1 hzy
      have hψ : occursIn y φ = false := h.2
      have hfree : freeIn y φ = false := freeIn_eq_false_of_occursIn_false hψ
      by_cases hzx : z = x
      · subst hzx
        -- binder equals the substituted variable: `freeFor` is automatic
        simp [freeFor]
      · by_cases hzy' : z = y
        · exact absurd hzy' hzy
        · simp [freeFor, hzx, hzy', ih hψ]
  | ex z φ ih =>
      simp only [occursIn_ex, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      have hzy : z ≠ y := by intro hzy; exact h.1 hzy
      have hψ : occursIn y φ = false := h.2
      by_cases hzx : z = x
      · subst hzx
        simp [freeFor]
      · by_cases hzy' : z = y
        · exact absurd hzy' hzy
        · simp [freeFor, hzx, hzy', ih hψ]

/-- Substitution of `y` for `x` makes `x` non-free, when `y ≠ x`. -/
theorem freeIn_subst_self_false {y x : Nat} (hyx : y ≠ x) (φ : Formula Pred) :
    freeIn x (subst y x φ) = false := by
  induction φ with
  | atom P z =>
      by_cases hzx : z = x
      · subst hzx; simp [hyx]
      · simp [hzx]
  | existsAt z =>
      by_cases hzx : z = x
      · subst hzx; simp [hyx]
      · simp [hzx]
  | falsum => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box φ ih => simp [ih]
  | all z φ ih =>
      by_cases hzx : z = x
      · simp [hzx]
      · by_cases hzy : z = y
        · subst hzy
          -- binder `y`; `x` occurs freely only in the body
          simp [hzx, ih]
        · simp [hzx, hzy, ih]
  | ex z φ ih =>
      by_cases hzx : z = x
      · simp [hzx]
      · by_cases hzy : z = y
        · subst hzy
          simp [hzx, ih]
        · simp [hzx, hzy, ih]

/-- Undoing the substitution of `y` for `x`, when `y` does not occur in `φ`. -/
theorem subst_subst_cancel {x y : Nat} (hyx : y ≠ x) {φ : Formula Pred}
    (h : occursIn y φ = false) : subst x y (subst y x φ) = φ := by
  induction φ with
  | atom P z =>
      simp only [occursIn_atom, decide_eq_false_iff_not] at h
      by_cases hzx : z = x
      · subst hzx
        simp [h]
      · simp [hzx, h]
  | existsAt z =>
      simp only [occursIn_existsAt, decide_eq_false_iff_not] at h
      by_cases hzx : z = x
      · subst hzx
        simp [h]
      · simp [hzx, h]
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [occursIn_imp, Bool.or_eq_false_iff] at h
      simp [ihφ h.1, ihψ h.2]
  | box φ ih =>
      simp only [occursIn_box] at h
      simp [ih h]
  | all z φ ih =>
      simp only [occursIn_all, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      have hzy : z ≠ y := by intro hzy; exact h.1 hzy
      have hψ : occursIn y φ = false := h.2
      by_cases hzx : z = x
      · subst hzx
        -- `y` is not free in `φ`, so the inner substitution does nothing
        simp only [subst_all, if_pos rfl, hzy, ite_false, ih hψ]
        have hfree : freeIn y φ = false := freeIn_eq_false_of_occursIn_false hψ
        simp [subst_irrel_free hfree]
      · simp [subst_all, hzx, hzy, ih hψ]
  | ex z φ ih =>
      simp only [occursIn_ex, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      have hzy : z ≠ y := by intro hzy; exact h.1 hzy
      have hψ : occursIn y φ = false := h.2
      by_cases hzx : z = x
      · subst hzx
        simp only [subst_ex, if_pos rfl, hzy, ite_false, ih hψ]
        have hfree : freeIn y φ = false := freeIn_eq_false_of_occursIn_false hψ
        simp [subst_irrel_free hfree]
      · simp [subst_ex, hzx, hzy, ih hψ]

/-- The `allElim` side condition for the alpha-renamed formula. -/
theorem freeFor_alpha_all {x y : Nat} {φ : Formula Pred}
    (hy : occursIn y φ = false) (hyx : y ≠ x) :
    freeFor x y (subst y x φ) = true := by
  induction φ with
  | atom => rfl
  | existsAt => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [occursIn_imp, Bool.or_eq_false_iff] at hy
      simp [freeFor, ihφ hy.1, ihψ hy.2]
  | box φ ih =>
      simp only [occursIn_box] at hy
      simp [freeFor, ih hy]
  | all z φ ih =>
      simp only [occursIn_all, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hy
      have hzy : z ≠ y := by intro hzy; exact hy.1 hzy
      have hψ : occursIn y φ = false := hy.2
      by_cases hzx : z = x
      · subst hzx
        -- binder `x`: `subst` leaves the formula unchanged; no free `y` occurs
        have hfree : freeIn y φ = false := freeIn_eq_false_of_occursIn_false hψ
        simp [subst_all, freeFor, hzy, hfree]
      · simp [subst_all, hzx, hzy, freeFor, ih hψ]
  | ex z φ ih =>
      simp only [occursIn_ex, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hy
      have hzy : z ≠ y := by intro hzy; exact hy.1 hzy
      have hψ : occursIn y φ = false := hy.2
      by_cases hzx : z = x
      · subst hzx
        have hfree : freeIn y φ = false := freeIn_eq_false_of_occursIn_false hψ
        simp [subst_ex, freeFor, hzy, hfree]
      · simp [subst_ex, hzx, hzy, freeFor, ih hψ]

/-- `x` is not free in `∀y φ[y/x]` when `y ≠ x`. -/
theorem freeIn_alpha_all_false {x y : Nat} (hyx : y ≠ x) (φ : Formula Pred) :
    freeIn x (.all y (subst y x φ)) = false := by
  simp [freeIn_all, hyx, freeIn_subst_self_false hyx φ]

/-- `x` is not free in `∃y φ[y/x]` when `y ≠ x`. -/
theorem freeIn_alpha_ex_false {x y : Nat} (hyx : y ≠ x) (φ : Formula Pred) :
    freeIn x (.ex y (subst y x φ)) = false := by
  simp [freeIn_ex, hyx, freeIn_subst_self_false hyx φ]

/-- Alpha conversion for the universal quantifier:
`∀y φ[y/x] → ∀x φ`, for a fresh `y`. -/
theorem alpha_all_derivable {S : System} {x y : Nat} {φ : Formula Pred}
    (hy : occursIn y φ = false) (hyx : y ≠ x) :
    QDerivable S [] (.imp (.all y (subst y x φ)) (.all x φ)) := by
  apply QDerivable.imp_intro
  let α := subst y x φ
  have hff : freeFor x y α = true := freeFor_alpha_all hy hyx
  have hcancel : subst x y α = φ := subst_subst_cancel hyx hy
  have h1 : QDerivable S [.all y α] (.imp (.all y α) (subst x y α)) :=
    QDerivable.ax (QAxiom.allElim α y x hff)
  have h2 : QDerivable S [.all y α] (subst x y α) :=
    QDerivable.mp h1 (QDerivable.hyp (by simp))
  have h3 : QDerivable S [.all y α] φ := by
    simpa [hcancel] using h2
  have hxnot : freeIn x (.all y α) = false := freeIn_alpha_all_false hyx φ
  exact QDerivable.gen x (by intro ψ hψ; simp at hψ; subst hψ; exact hxnot) h3

/-- Alpha conversion for the existential quantifier:
`∃x φ → ∃y φ[y/x]`, for a fresh `y`. -/
theorem alpha_ex_derivable {S : System} {x y : Nat} {φ : Formula Pred}
    (hy : occursIn y φ = false) (hyx : y ≠ x) :
    QDerivable S [] (.imp (.ex x φ) (.ex y (subst y x φ))) := by
  let α := subst y x φ
  have hff : freeFor x y α = true := freeFor_alpha_all hy hyx
  have hcancel : subst x y α = φ := subst_subst_cancel hyx hy
  have hprem : QDerivable S [] (.imp φ (.ex y α)) := by
    have h : QDerivable S [] (.imp (subst x y α) (.ex y α)) :=
      QDerivable.ax (S := S) (Γ := []) (QAxiom.exIntro (S := S) α y x hff)
    simpa [hcancel] using h
  have hforall : QDerivable S [] (.all x (.imp φ (.ex y α))) := by
    apply QDerivable.gen x ?_ hprem
    intro ψ hψ
    simp at hψ
  have hxnot : freeIn x (.ex y α) = false := freeIn_alpha_ex_false hyx φ
  have hexelim : QDerivable S []
      (.imp (.all x (.imp φ (.ex y α))) (.imp (.ex x φ) (.ex y α))) :=
    QDerivable.ax (S := S) (Γ := [])
      (QAxiom.exElim (S := S) φ (.ex y α) x hxnot)
  have hmain : QDerivable S [] (.imp (.ex x φ) (.ex y α)) :=
    QDerivable.mp hexelim hforall
  simpa [α] using hmain

end Plantinga.Modal.FO
