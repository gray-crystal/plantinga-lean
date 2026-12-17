import Plantinga.Modal.Syntax

set_option autoImplicit false

/-!
# Enumerations of formulas

To extend a consistent set of formulas to a maximal consistent set without
Zorn's lemma (there is no Mathlib in this project), we need an explicit
enumeration of the formulas.  This file provides:

* an injective pairing function `pair : Nat → Nat → Nat`, `pair a b = 2^a * (2b+1)`,
  with a short proof of injectivity (`pair_inj`) that avoids unique
  factorisation (an even/odd argument suffices);
* the typeclass `Enumerable α` carrying an injection `encode : α → Nat`
  and a partial inverse `decode : Nat → Option α` satisfying
  `decode (encode a) = some a`;
* `Enumerable.ofInjective`, which turns any injection `α → Nat` into an
  `Enumerable` instance using classical choice for `decode` (we never need
  `decode` to be computable);
* instances for `Unit`, `Nat`, `Bool`, and a structural encoding of
  `Formula Atom` whenever `Atom` is enumerable.

The only requirement on `decode` is `decode_encode`; every formula `φ` is
therefore enumerated at index `encode φ`.  This is all the maximal-consistent-
set construction in `Canonical.lean` needs.
-/

namespace Plantinga.Modal

universe u

/-! ## A simple injective pairing on `Nat` -/

/-- An injective map `Nat × Nat → Nat`: `pair a b = 2^a * (2b + 1)`.
Injectivity follows from the parity of the odd factor, so no unique
factorisation theorem is needed. -/
def pair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

/-- `2^a * (2b+1)` determines both `a` and `b`. -/
theorem two_pow_mul_odd_inj {a b c d : Nat}
    (h : 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1)) :
    a = c ∧ b = d := by
  rcases Nat.lt_trichotomy a c with hlt | heq | hgt
  · -- `a < c`: the right-hand side is even, the left-hand side is odd.
    exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpow : 2 ^ (a + k + 1) = 2 ^ a * 2 ^ (k + 1) := by
      rw [show a + k + 1 = a + (k + 1) by omega, Nat.pow_add]
    rw [hpow] at h
    have h1 : 2 * b + 1 = 2 ^ (k + 1) * (2 * d + 1) := by
      rw [Nat.mul_assoc] at h
      exact Nat.mul_left_cancel (Nat.two_pow_pos a) h
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    rw [h2] at h1
    have h3 : 2 ^ k * 2 * (2 * d + 1) = 2 * (2 ^ k * (2 * d + 1)) := by
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h3] at h1
    omega
  · -- `a = c`: cancel the positive power of two.
    subst heq
    have h1 : 2 * b + 1 = 2 * d + 1 := Nat.mul_left_cancel (Nat.two_pow_pos a) h
    exact ⟨rfl, by omega⟩
  · -- `c < a`: symmetric to the first case.
    exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hpow : 2 ^ (c + k + 1) = 2 ^ c * 2 ^ (k + 1) := by
      rw [show c + k + 1 = c + (k + 1) by omega, Nat.pow_add]
    rw [hpow] at h
    have h1 : 2 ^ (k + 1) * (2 * b + 1) = 2 * d + 1 := by
      rw [Nat.mul_assoc] at h
      exact Nat.mul_left_cancel (Nat.two_pow_pos c) h
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    rw [h2] at h1
    have h3 : 2 ^ k * 2 * (2 * b + 1) = 2 * (2 ^ k * (2 * b + 1)) := by
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h3] at h1
    omega

/-- Injectivity of `pair`. -/
theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d :=
  two_pow_mul_odd_inj h

/-! ## The `Enumerable` typeclass -/

/-- A type is enumerable if it injects into `Nat`; `decode` is a partial
inverse of `encode` (it need not be computable).  `decode_encode` is the
only property used by the maximal-consistent-set construction. -/
class Enumerable (α : Type u) where
  /-- An injection from `α` into `Nat`. -/
  encode : α → Nat
  /-- A partial inverse of `encode`. -/
  decode : Nat → Option α
  /-- Every element is enumerated at its own code. -/
  decode_encode : ∀ a : α, decode (encode a) = some a

/-- `encode` is injective, even though this is not a separate field. -/
theorem Enumerable.encode_injective {α : Type u} [Enumerable α] :
    Function.Injective (Enumerable.encode (α := α)) := by
  intro a b h
  have ha := Enumerable.decode_encode a
  have hb := Enumerable.decode_encode b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-- Any injection into `Nat` yields an `Enumerable` instance.  The partial
inverse uses classical choice, which is fine: we only ever need the
correspondence `decode (encode a) = some a` propositionally. -/
@[instance_reducible]
noncomputable def Enumerable.ofInjective {α : Type u} (f : α → Nat)
    (hf : Function.Injective f) : Enumerable α := by
  classical
  exact
    { encode := f
      decode := fun n => if h : ∃ a, f a = n then some (Classical.choose h) else none
      decode_encode := by
        intro a
        have h : ∃ b, f b = f a := ⟨a, rfl⟩
        have hdec : (if h : ∃ b, f b = f a then some (Classical.choose h) else none)
            = some (Classical.choose h) := by
          simp only [h, ↓reduceDIte]
        rw [hdec]
        congr 1
        exact hf (Classical.choose_spec h) }

/-! ## Basic instances -/

instance Enumerable.nat : Enumerable Nat where
  encode := id
  decode := some
  decode_encode := fun _ => rfl

instance Enumerable.unit : Enumerable Unit where
  encode := fun _ => 0
  decode := fun n => if n = 0 then some () else none
  decode_encode := by
    intro a
    cases a
    simp

instance Enumerable.bool : Enumerable Bool where
  encode := fun b => if b then 1 else 0
  decode := fun n =>
    if n = 0 then some false
    else if n = 1 then some true
    else none
  decode_encode := by
    intro b
    cases b <;> simp

instance Enumerable.empty : Enumerable Empty where
  encode := fun a => a.elim
  decode := fun _ => none
  decode_encode := fun a => a.elim

/-! ## Enumerating formulas -/

namespace Formula

/-- Structural encoding of formulas into `Nat`, using the pairing function.
The tag distinguishes the four constructors:
`atom ↦ pair 0 (encode a)`, `falsum ↦ pair 1 0`,
`imp ↦ pair 2 (pair (encode φ) (encode ψ))`, `box ↦ pair 3 (encode φ)`. -/
def encode {Atom : Type u} [Enumerable Atom] : Formula Atom → Nat
  | .atom a => pair 0 (Enumerable.encode a)
  | .falsum => pair 1 0
  | .imp φ ψ => pair 2 (pair (encode φ) (encode ψ))
  | .box φ => pair 3 (encode φ)

/-- The structural encoding is injective. -/
theorem encode_injective {Atom : Type u} [Enumerable Atom] :
    Function.Injective (encode (Atom := Atom)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom a =>
      cases ψ with
      | atom b =>
          simp only [encode] at h
          rcases pair_inj h with ⟨_, h1⟩
          rw [Enumerable.encode_injective h1]
      | falsum =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | imp φ ψ =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | box φ =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
  | falsum =>
      cases ψ with
      | atom b =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | falsum => rfl
      | imp φ ψ =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | box φ =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
  | imp α β ihα ihβ =>
      cases ψ with
      | atom b =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | falsum =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | imp α' β' =>
          simp only [encode] at h
          rcases pair_inj h with ⟨_, h1⟩
          rcases pair_inj h1 with ⟨hφ, hψ⟩
          rw [ihα hφ, ihβ hψ]
      | box φ' =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
  | box φ ih =>
      cases ψ with
      | atom b =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | falsum =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | imp φ' ψ' =>
          simp only [encode] at h
          rcases pair_inj h with ⟨h0, _⟩
          exact absurd h0 (by decide)
      | box φ' =>
          simp only [encode] at h
          rcases pair_inj h with ⟨_, h1⟩
          rw [ih h1]

/-- Formulas over an enumerable atom type are enumerable. -/
noncomputable instance instEnumerable {Atom : Type u} [Enumerable Atom] :
    Enumerable (Formula Atom) :=
  Enumerable.ofInjective (encode (Atom := Atom)) (encode_injective (Atom := Atom))

end Formula

end Plantinga.Modal
