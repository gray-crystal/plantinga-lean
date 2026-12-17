import Plantinga.FirstOrder.Semantics

set_option autoImplicit false

/-!
# The semantic substitution lemma

If `y` is free for `x` in `φ`, then substituting `y` for `x` and
evaluating at `σ` is the same as evaluating `φ` at the assignment that
sends `x` to `σ y` (and leaves everything else alone).  The proof is by
induction on `φ`; the `freeFor` condition is exactly what rules out
capture when passing under a binder for `y`.
-/

namespace Plantinga.Modal.FO

universe u v

variable {Being : Type u} {Pred : Type v} {F : Frame Being}
  {M : Model F Pred} {D : F.World → Being → Prop}

/-- Semantic substitution lemma, uniformly for any quantifier domain
`D` (so both actualist and possibilist readings are covered). -/
theorem Sat_subst {y x : Nat} (φ : Formula Pred) :
    ∀ {w : F.World} {σ : Nat → Being}, freeFor y x φ = true →
      (Sat F M D w σ (subst y x φ) ↔
        Sat F M D w (update σ x (σ y)) φ) := by
  induction φ with
  | atom P z =>
      intro w σ h
      simp only [subst_atom, Sat.atom]
      by_cases hzx : z = x <;> simp [update, hzx]
  | existsAt z =>
      intro w σ h
      simp only [subst_existsAt, Sat.existsAt]
      by_cases hzx : z = x <;> simp [update, hzx]
  | falsum =>
      intro w σ h
      simp [Sat]
  | imp φ ψ ihφ ihψ =>
      intro w σ h
      simp only [freeFor, Bool.and_eq_true] at h
      have hφ := ihφ (w := w) (σ := σ) h.1
      have hψ := ihψ (w := w) (σ := σ) h.2
      simp only [subst_imp, Sat.imp]
      rw [hφ, hψ]
  | box φ ih =>
      intro w σ h
      have hφ := ih (w := w) (σ := σ) h
      simp only [subst_box, Sat.box]
      apply forall_congr'
      intro v
      apply imp_congr_right
      intro _
      exact ih (w := v) (σ := σ) h
  | all z ψ ih =>
      intro w σ h
      by_cases hzx : z = x
      · subst hzx
        simp only [subst_all, Sat.all]
        apply forall_congr'
        intro a
        apply imp_congr_right
        intro _
        rw [update_update_same]
      · simp only [subst_all, hzx]
        have hz : (if z = y then !freeIn x ψ else freeFor y x ψ) = true := by
          simpa [freeFor, hzx] using h
        by_cases hzy : z = y
        · simp [hzy] at hz
          have hxnot : freeIn x ψ = false := by
            cases hx : freeIn x ψ <;> simp [hx] at hz ⊢
          subst z
          simp only [Sat.all]
          apply forall_congr'
          intro a
          apply imp_congr_right
          intro _
          rw [subst_irrel_free hxnot]
          apply Sat_congr ψ
          intro t ht
          by_cases hty : t = y
          · subst hty
            simp [update]
          · by_cases htx : t = x
            · subst htx
              simp [hxnot] at ht
            · simp [update, hty, htx]
        · simp [hzy] at hz
          simp only [Sat.all]
          apply forall_congr'
          intro a
          apply imp_congr_right
          intro _
          rw [ih (w := w) (σ := update σ z a) hz]
          rw [update_neq (σ := σ) (x := z) (z := y) a (by omega)]
          rw [update_update_comm (σ := σ) (x := z) (y := x) (a := a)
            (b := σ y) hzx]
  | ex z ψ ih =>
      intro w σ h
      by_cases hzx : z = x
      · subst hzx
        simp only [subst_ex, Sat.ex]
        apply exists_congr
        intro a
        apply and_congr_right
        intro _
        rw [update_update_same]
      · simp only [subst_ex, hzx]
        have hz : (if z = y then !freeIn x ψ else freeFor y x ψ) = true := by
          simpa [freeFor, hzx] using h
        by_cases hzy : z = y
        · simp [hzy] at hz
          have hxnot : freeIn x ψ = false := by
            cases hx : freeIn x ψ <;> simp [hx] at hz ⊢
          subst z
          simp only [Sat.ex]
          apply exists_congr
          intro a
          apply and_congr_right
          intro _
          rw [subst_irrel_free hxnot]
          apply Sat_congr ψ
          intro t ht
          by_cases hty : t = y
          · subst hty
            simp [update]
          · by_cases htx : t = x
            · subst htx
              simp [hxnot] at ht
            · simp [update, hty, htx]
        · simp [hzy] at hz
          simp only [Sat.ex]
          apply exists_congr
          intro a
          apply and_congr_right
          intro _
          rw [ih (w := w) (σ := update σ z a) hz]
          rw [update_neq (σ := σ) (x := z) (z := y) a (by omega)]
          rw [update_update_comm (σ := σ) (x := z) (y := x) (a := a)
            (b := σ y) hzx]

end Plantinga.Modal.FO
