import Plantinga.FirstOrder.Syntax

set_option autoImplicit false

/-!
# Free variables, free-for substitution, and substitution

We use variables `Nat`.  `freeIn x φ` is a Boolean occurrence check and
`freeFor y x φ` is the standard "`y` is free for `x` in `φ`" condition.
`subst y x φ` replaces every free occurrence of `x` by `y`; it is the
usual naive substitution.  Whenever a quantifier axiom or a semantic
substitution lemma uses it, the side condition `freeFor y x φ = true`
rules out variable capture.
-/

namespace Plantinga.Modal.FO

universe u

variable {Pred : Type u}

/-- `x` occurs free in `φ`. -/
def freeIn (x : Nat) : Formula Pred → Bool
  | .atom _ z => decide (z = x)
  | .existsAt z => decide (z = x)
  | .falsum => false
  | .imp φ ψ => freeIn x φ || freeIn x ψ
  | .box φ => freeIn x φ
  | .all z φ => if z = x then false else freeIn x φ
  | .ex z φ => if z = x then false else freeIn x φ

/-- `y` is free for `x` in `φ`: no free occurrence of `x` lies under a
binder for `y`. -/
def freeFor (y x : Nat) : Formula Pred → Bool
  | .atom _ _ => true
  | .existsAt _ => true
  | .falsum => true
  | .imp φ ψ => freeFor y x φ && freeFor y x ψ
  | .box φ => freeFor y x φ
  | .all z φ =>
      if z = x then true
      else if z = y then !freeIn x φ
      else freeFor y x φ
  | .ex z φ =>
      if z = x then true
      else if z = y then !freeIn x φ
      else freeFor y x φ

/-- Naive substitution of `y` for the free occurrences of `x`. -/
def subst (y x : Nat) : Formula Pred → Formula Pred
  | .atom P z => .atom P (if z = x then y else z)
  | .existsAt z => .existsAt (if z = x then y else z)
  | .falsum => .falsum
  | .imp φ ψ => .imp (subst y x φ) (subst y x ψ)
  | .box φ => .box (subst y x φ)
  | .all z φ => if z = x then .all z φ else .all z (subst y x φ)
  | .ex z φ => if z = x then .ex z φ else .ex z (subst y x φ)

@[simp] theorem freeIn_atom (x : Nat) (P : Pred) (z : Nat) :
    freeIn x (.atom P z) = decide (z = x) := rfl

@[simp] theorem freeIn_existsAt (x z : Nat) :
    freeIn x (.existsAt z : Formula Pred) = decide (z = x) := rfl

@[simp] theorem freeIn_falsum (x : Nat) :
    freeIn x (.falsum : Formula Pred) = false := rfl

@[simp] theorem freeIn_imp (x : Nat) (φ ψ : Formula Pred) :
    freeIn x (.imp φ ψ) = (freeIn x φ || freeIn x ψ) := rfl

@[simp] theorem freeIn_box (x : Nat) (φ : Formula Pred) :
    freeIn x (.box φ) = freeIn x φ := rfl

@[simp] theorem freeIn_all (x z : Nat) (φ : Formula Pred) :
    freeIn x (.all z φ) = (if z = x then false else freeIn x φ) := rfl

@[simp] theorem freeIn_ex (x z : Nat) (φ : Formula Pred) :
    freeIn x (.ex z φ) = (if z = x then false else freeIn x φ) := rfl

@[simp] theorem freeIn_all_self (x : Nat) (φ : Formula Pred) :
    freeIn x (.all x φ) = false := by simp

@[simp] theorem freeIn_ex_self (x : Nat) (φ : Formula Pred) :
    freeIn x (.ex x φ) = false := by simp

@[simp] theorem freeIn_neg (x : Nat) (φ : Formula Pred) :
    freeIn x (Formula.neg φ) = freeIn x φ := by
  simp [Formula.neg]

@[simp] theorem freeIn_and (x : Nat) (φ ψ : Formula Pred) :
    freeIn x (Formula.and φ ψ) = (freeIn x φ || freeIn x ψ) := by
  simp [Formula.and]

@[simp] theorem freeIn_diamond (x : Nat) (φ : Formula Pred) :
    freeIn x (Formula.diamond φ) = freeIn x φ := by
  simp [Formula.diamond]

/-- If `x` does not occur free in `φ`, then `y` is free for `x` in `φ`. -/
theorem freeFor_of_not_freeIn {y x : Nat} {φ : Formula Pred}
    (h : freeIn x φ = false) : freeFor y x φ = true := by
  induction φ with
  | atom => rfl
  | existsAt => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [freeIn_imp, Bool.or_eq_false_iff] at h
      simp [freeFor, ihφ h.1, ihψ h.2]
  | box φ ih => simp [freeFor, ih h]
  | all z φ ih =>
      by_cases hzx : z = x
      · simp [freeFor, hzx]
      · simp [freeIn_all, hzx] at h
        by_cases hzy : z = y
        · simp [freeFor, hzy, h]
        · simp [freeFor, hzx, hzy, ih h]
  | ex z φ ih =>
      by_cases hzx : z = x
      · simp [freeFor, hzx]
      · simp [freeIn_ex, hzx] at h
        by_cases hzy : z = y
        · simp [freeFor, hzy, h]
        · simp [freeFor, hzx, hzy, ih h]

/-- `x` is always free for itself. -/
theorem freeFor_self (x : Nat) (φ : Formula Pred) : freeFor x x φ = true := by
  induction φ with
  | atom => rfl
  | existsAt => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ => simp [freeFor, ihφ, ihψ]
  | box φ ih => simp [freeFor, ih]
  | all z φ ih =>
      by_cases h : z = x
      · simp [freeFor, h]
      · simp [freeFor, h, ih]
  | ex z φ ih =>
      by_cases h : z = x
      · simp [freeFor, h]
      · simp [freeFor, h, ih]

@[simp] theorem subst_atom (y x : Nat) (P : Pred) (z : Nat) :
    subst y x (.atom P z) = .atom P (if z = x then y else z) := rfl

@[simp] theorem subst_existsAt (y x z : Nat) :
    subst y x (.existsAt z : Formula Pred) =
      .existsAt (if z = x then y else z) := rfl

@[simp] theorem subst_falsum (y x : Nat) :
    subst y x (.falsum : Formula Pred) = .falsum := rfl

@[simp] theorem subst_imp (y x : Nat) (φ ψ : Formula Pred) :
    subst y x (.imp φ ψ) = .imp (subst y x φ) (subst y x ψ) := rfl

@[simp] theorem subst_box (y x : Nat) (φ : Formula Pred) :
    subst y x (.box φ) = .box (subst y x φ) := rfl

@[simp] theorem subst_all (y x z : Nat) (φ : Formula Pred) :
    subst y x (.all z φ) = (if z = x then .all z φ else .all z (subst y x φ)) := rfl

@[simp] theorem subst_ex (y x z : Nat) (φ : Formula Pred) :
    subst y x (.ex z φ) = (if z = x then .ex z φ else .ex z (subst y x φ)) := rfl

/-- Substituting a variable for itself changes nothing. -/
@[simp] theorem subst_self (x : Nat) (φ : Formula Pred) : subst x x φ = φ := by
  induction φ with
  | atom P z => by_cases h : z = x <;> simp [h]
  | existsAt z => by_cases h : z = x <;> simp [h]
  | falsum => rfl
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box φ ih => simp [ih]
  | all z φ ih =>
      by_cases h : z = x
      · simp [h]
      · simp [h, ih]
  | ex z φ ih =>
      by_cases h : z = x
      · simp [h]
      · simp [h, ih]

/-- If `x` is not free in `φ`, substitution of anything for `x` has no effect. -/
theorem subst_irrel_free {y x : Nat} {φ : Formula Pred}
    (h : freeIn x φ = false) : subst y x φ = φ := by
  induction φ with
  | atom P z =>
      simp only [freeIn_atom] at h
      have hne : z ≠ x := by
        intro hzx
        simp [hzx] at h
      simp [hne]
  | existsAt z =>
      simp only [freeIn_existsAt] at h
      have hne : z ≠ x := by
        intro hzx
        simp [hzx] at h
      simp [hne]
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [freeIn_imp, Bool.or_eq_false_iff] at h
      simp [ihφ h.1, ihψ h.2]
  | box φ ih => simp [ih h]
  | all z φ ih =>
      by_cases hzx : z = x
      · simp [hzx]
      · simp [freeIn_all, hzx] at h
        simp [hzx, ih h]
  | ex z φ ih =>
      by_cases hzx : z = x
      · simp [hzx]
      · simp [freeIn_ex, hzx] at h
        simp [hzx, ih h]

end Plantinga.Modal.FO
