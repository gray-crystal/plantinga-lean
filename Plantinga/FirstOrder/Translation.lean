import Plantinga.FirstOrder.Hilbert

set_option autoImplicit false

/-!
# Relativizing actualist quantifiers to the existence predicate

The first-order Hilbert system is sound for possibilist quantifiers
(quantifiers range over the whole `Being` type).  The actualist reading
of Plantinga's argument has quantifiers ranging only over objects that
exist at the world of evaluation.

The map `relativize` interprets every actualist quantifier by a guard:

* `∀x φ  ↦  ∀x (E!x → φ)`
* `∃x φ  ↦  ∃x (E!x ∧ φ)`

It leaves atoms, `E!`, falsum, implication, and `□` unchanged.  The main
theorem `ASat_iff_PSat_relativize` says that this translation preserves
truth at every world and assignment.  Hence a possibilist derivation of
the translation yields validity under the actualist reading.
-/

namespace Plantinga.Modal.FO

universe u v

variable {Being : Type v} {Pred : Type u}

/-- Relativize all quantifiers to the existence predicate. -/
def relativize : Formula Pred → Formula Pred
  | .atom P x => .atom P x
  | .existsAt x => .existsAt x
  | .falsum => .falsum
  | .imp φ ψ => .imp (relativize φ) (relativize ψ)
  | .box φ => .box (relativize φ)
  | .all x φ => .all x (.imp (.existsAt x) (relativize φ))
  | .ex x φ => .ex x (.and (.existsAt x) (relativize φ))

/-- The relativization translation preserves actualist truth. -/
theorem ASat_iff_PSat_relativize {F : Frame Being} {M : Model F Pred}
    (φ : Formula Pred) :
    ∀ {w : F.World} {σ : Nat → Being},
      ASat F M w σ φ ↔ PSat F M w σ (relativize φ) := by
  induction φ with
  | atom P x =>
      intro w σ
      rfl
  | existsAt x =>
      intro w σ
      rfl
  | falsum =>
      intro w σ
      rfl
  | imp φ ψ ihφ ihψ =>
      intro w σ
      change (ASat F M w σ φ → ASat F M w σ ψ) ↔
        (PSat F M w σ (relativize φ) → PSat F M w σ (relativize ψ))
      exact imp_congr (ihφ (w := w) (σ := σ)) (ihψ (w := w) (σ := σ))
  | box φ ih =>
      intro w σ
      change (∀ v, F.rel w v → ASat F M v σ φ) ↔
        (∀ v, F.rel w v → PSat F M v σ (relativize φ))
      apply forall_congr'
      intro v
      apply imp_congr_right
      intro _
      exact ih (w := v)
  | all x φ ih =>
      intro w σ
      simp only [relativize, ASat, PSat, Sat.all, Sat.imp, Sat.existsAt,
        update_same]
      constructor
      · intro h a _ ha
        exact (ih (w := w) (σ := update σ x a)).1 (h a ha)
      · intro h a ha
        exact (ih (w := w) (σ := update σ x a)).2 (h a trivial ha)
  | ex x φ ih =>
      intro w σ
      simp only [relativize, ASat, PSat, Sat.ex, Sat.and, Sat.existsAt,
        update_same]
      constructor
      · intro h
        rcases h with ⟨a, ha, hφ⟩
        exact ⟨a, trivial, ha, (ih (w := w) (σ := update σ x a)).1 hφ⟩
      · intro h
        rcases h with ⟨a, _, ha, hφ⟩
        exact ⟨a, ha, (ih (w := w) (σ := update σ x a)).2 hφ⟩

/-- The actualist version of the argument is literally the
relativization of the ordinary object-language argument. -/
theorem relativize_actualist_argument :
    relativize (Formula.diamond
        (Formula.ex 0 (Formula.box (.atom (() : Unit) 0))) ⟶ᶠ
      Formula.ex 0 (Formula.box (.atom (() : Unit) 0))) =
    (Formula.diamond
        (Formula.ex 0 (Formula.and (.existsAt 0)
          (Formula.box (.atom (() : Unit) 0)))) ⟶ᶠ
      Formula.ex 0 (Formula.and (.existsAt 0)
        (Formula.box (.atom (() : Unit) 0)))) := by
  rfl

end Plantinga.Modal.FO
