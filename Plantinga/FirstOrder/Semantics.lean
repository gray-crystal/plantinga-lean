import Plantinga.FirstOrder.Substitution
import Plantinga.Modal.Frames

set_option autoImplicit false

/-!
# Semantics of first-order modal logic

A frame supplies worlds, accessibility, and a world-relative existence
predicate.  A model additionally interprets each unary predicate.

The satisfaction relation `Sat` is parameterized by a *quantifier
domain* `D : World → Being → Prop`.  This lets us use the same
recursion for two readings:

* `ASat`: actualist quantifiers, `D w = F.Exists w`;
* `PSat`: possibilist quantifiers, `D w = True` (the whole `Being`
  type is the domain at every world).

`existsAt x` is always interpreted by `F.Exists`, even under `PSat`;
this is what lets `PSat` serve as the target of the relativization
translation in `Translation.lean`.
-/

namespace Plantinga.Modal.FO

universe u v

/-- A first-order Kripke frame with a world-relative existence predicate. -/
structure Frame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop

/-- A model: a frame together with interpretations of unary predicates. -/
structure Model {Being : Type u} (F : Frame Being) (Pred : Type v) where
  interp : Pred → F.World → Being → Prop

/-- Serious actualism: an object only has properties at worlds where it
exists.  This is Plantinga's own assumption. -/
def SeriousActualism {Being : Type u} {Pred : Type v} (F : Frame Being)
    (M : Model F Pred) : Prop :=
  ∀ (P : Pred) (w : F.World) (x : Being), M.interp P w x → F.Exists w x

/-- Lift a propositional modal frame condition to a first-order frame. -/
def FrameClass {Being : Type u} (S : System) (F : Frame Being) : Prop :=
  Plantinga.Modal.FrameClass S { World := F.World, rel := F.rel }

/-- Update an assignment at one variable. -/
def update {Being : Type u} (σ : Nat → Being) (x : Nat) (a : Being) :
    Nat → Being :=
  fun z => if z = x then a else σ z

@[simp] theorem update_same {Being : Type u} (σ : Nat → Being) (x : Nat)
    (a : Being) : update σ x a x = a := by
  simp [update]

@[simp] theorem update_neq {Being : Type u} (σ : Nat → Being) {x z : Nat}
    (a : Being) (h : z ≠ x) : update σ x a z = σ z := by
  simp [update, h]

theorem update_update_same {Being : Type u} (σ : Nat → Being) (x : Nat)
    (a b : Being) : update (update σ x a) x b = update σ x b := by
  funext z
  by_cases h : z = x <;> simp [update, h]

theorem update_update_comm {Being : Type u} (σ : Nat → Being) {x y : Nat}
    (a b : Being) (hxy : x ≠ y) :
    update (update σ x a) y b = update (update σ y b) x a := by
  funext z
  by_cases hzx : z = x
  · subst hzx
    simp [update, hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [update, Ne.symm hxy]
    · simp [update, hzx, hzy]

/-- Kripke satisfaction for first-order modal formulas, with quantifier
domain `D`. -/
def Sat {Being : Type u} {Pred : Type v} (F : Frame Being)
    (M : Model F Pred) (D : F.World → Being → Prop) (w : F.World)
    (σ : Nat → Being) : Formula Pred → Prop
  | .atom P x => M.interp P w (σ x)
  | .existsAt x => F.Exists w (σ x)
  | .falsum => False
  | .imp φ ψ => Sat F M D w σ φ → Sat F M D w σ ψ
  | .box φ => ∀ v, F.rel w v → Sat F M D v σ φ
  | .all x φ => ∀ a, D w a → Sat F M D w (update σ x a) φ
  | .ex x φ => ∃ a, D w a ∧ Sat F M D w (update σ x a) φ

/-- Actualist satisfaction: quantifiers range over existing objects. -/
abbrev ASat {Being : Type u} {Pred : Type v} (F : Frame Being)
    (M : Model F Pred) (w : F.World) (σ : Nat → Being)
    (φ : Formula Pred) : Prop :=
  Sat F M F.Exists w σ φ

/-- Possibilist satisfaction: quantifiers range over all possible objects. -/
abbrev PSat {Being : Type u} {Pred : Type v} (F : Frame Being)
    (M : Model F Pred) (w : F.World) (σ : Nat → Being)
    (φ : Formula Pred) : Prop :=
  Sat F M (fun _ _ => True) w σ φ

namespace Sat

variable {Being : Type u} {Pred : Type v} {F : Frame Being}
  {M : Model F Pred} {D : F.World → Being → Prop} {w : F.World}
  {σ : Nat → Being}

@[simp] theorem atom (P : Pred) (x : Nat) :
    Sat F M D w σ (.atom P x) ↔ M.interp P w (σ x) := Iff.rfl

@[simp] theorem existsAt (x : Nat) :
    Sat F M D w σ (.existsAt x) ↔ F.Exists w (σ x) := Iff.rfl

@[simp] theorem falsum : ¬ Sat F M D w σ (.falsum) := id

@[simp] theorem imp (φ ψ : Formula Pred) :
    Sat F M D w σ (.imp φ ψ) ↔ (Sat F M D w σ φ → Sat F M D w σ ψ) :=
  Iff.rfl

@[simp] theorem box (φ : Formula Pred) :
    Sat F M D w σ (.box φ) ↔ ∀ v, F.rel w v → Sat F M D v σ φ :=
  Iff.rfl

@[simp] theorem all (x : Nat) (φ : Formula Pred) :
    Sat F M D w σ (.all x φ) ↔
      ∀ a, D w a → Sat F M D w (update σ x a) φ := Iff.rfl

@[simp] theorem ex (x : Nat) (φ : Formula Pred) :
    Sat F M D w σ (.ex x φ) ↔
      ∃ a, D w a ∧ Sat F M D w (update σ x a) φ := Iff.rfl

@[simp] theorem neg (φ : Formula Pred) :
    Sat F M D w σ (Formula.neg φ) ↔ ¬ Sat F M D w σ φ := by
  simp [Formula.neg]

@[simp] theorem top : Sat F M D w σ (Formula.top : Formula Pred) := by
  simp [Formula.top, Formula.neg]

@[simp] theorem and (φ ψ : Formula Pred) :
    Sat F M D w σ (Formula.and φ ψ) ↔
      Sat F M D w σ φ ∧ Sat F M D w σ ψ := by
  classical
  simp [Formula.and, Formula.neg]

@[simp] theorem or (φ ψ : Formula Pred) :
    Sat F M D w σ (Formula.or φ ψ) ↔
      Sat F M D w σ φ ∨ Sat F M D w σ ψ := by
  classical
  by_cases h : Sat F M D w σ φ
  · simp [Formula.or, Formula.neg, h]
  · by_cases h2 : Sat F M D w σ ψ
    · simp [Formula.or, Formula.neg, h, h2]
    · simp [Formula.or, Formula.neg, h, h2]

@[simp] theorem diamond (φ : Formula Pred) :
    Sat F M D w σ (Formula.diamond φ) ↔
      ∃ v, F.rel w v ∧ Sat F M D v σ φ := by
  classical
  simp [Formula.diamond, Formula.neg]

end Sat

/-! ## Assignment invariance -/

/-- Satisfaction depends only on the values of the free variables. -/
theorem Sat_congr {Being : Type u} {Pred : Type v} {F : Frame Being}
    {M : Model F Pred} {D : F.World → Being → Prop} (φ : Formula Pred) :
    ∀ {w : F.World} {σ τ : Nat → Being},
      (∀ z, freeIn z φ = true → σ z = τ z) →
      (Sat F M D w σ φ ↔ Sat F M D w τ φ) := by
  induction φ with
  | atom P z =>
      intro w σ τ h
      have hz : σ z = τ z := h z (by simp)
      simp [hz]
  | existsAt z =>
      intro w σ τ h
      have hz : σ z = τ z := h z (by simp)
      simp [hz]
  | falsum =>
      intro w σ τ _
      rfl
  | imp φ ψ ihφ ihψ =>
      intro w σ τ h
      have hφ := ihφ (w := w) (fun z hz => h z (by simp [hz]))
      have hψ := ihψ (w := w) (fun z hz => h z (by simp [hz]))
      simp [hφ, hψ]
  | box φ ih =>
      intro w σ τ h
      have h' : ∀ z, freeIn z φ = true → σ z = τ z :=
        fun z hz => h z (by simpa using hz)
      apply forall_congr'
      intro v
      apply imp_congr_right
      intro _
      exact ih h'
  | all x φ ih =>
      intro w σ τ h
      apply forall_congr'
      intro a
      apply imp_congr_right
      intro _
      apply ih
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        simp [update]
      · have hz' : freeIn z (.all x φ) = true := by
          simpa [freeIn_all, Ne.symm hzx] using hz
        have hEq := h z hz'
        simp [update, hzx, hEq]
  | ex x φ ih =>
      intro w σ τ h
      apply exists_congr
      intro a
      apply and_congr_right
      intro _
      apply ih
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        simp [update]
      · have hz' : freeIn z (.ex x φ) = true := by
          simpa [freeIn_ex, Ne.symm hzx] using hz
        have hEq := h z hz'
        simp [update, hzx, hEq]

/-- Assignments differing at a variable that is not free give the same
truth value. -/
theorem Sat_update_irrel {Being : Type u} {Pred : Type v} {F : Frame Being}
    {M : Model F Pred} {D : F.World → Being → Prop} {w : F.World}
    {σ : Nat → Being} {x : Nat} {a : Being} {φ : Formula Pred}
    (h : freeIn x φ = false) :
    Sat F M D w σ φ ↔ Sat F M D w (update σ x a) φ := by
  apply Sat_congr φ
  intro z hz
  by_cases hzx : z = x
  · subst hzx
    simp [h] at hz
  · simp [update, hzx]

end Plantinga.Modal.FO
