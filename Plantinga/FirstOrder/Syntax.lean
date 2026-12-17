set_option autoImplicit false

/-!
# Syntax of first-order modal logic

This is the object language used in the first-order part of the project.
It has

* unary predicate symbols `P : Pred` applied to variables (`atom P x`);
* a distinguished existence predicate `existsAt x`;
* falsum, implication, the necessity operator, and both quantifiers
  `∀x` and `∃x`.

Variables are natural numbers.  We use a deep embedding so that
substitution and derivability can be studied syntactically.  Terms are
variables only; there are no function symbols or constants.  This is
enough for Plantinga's argument and for the Barcan correspondence.
-/

namespace Plantinga.Modal.FO

universe u v

/-- Formulas of first-order modal logic with unary predicates `Pred`. -/
inductive Formula (Pred : Type u) : Type u where
  | atom : Pred → Nat → Formula Pred
  | existsAt : Nat → Formula Pred
  | falsum : Formula Pred
  | imp : Formula Pred → Formula Pred → Formula Pred
  | box : Formula Pred → Formula Pred
  | all : Nat → Formula Pred → Formula Pred
  | ex : Nat → Formula Pred → Formula Pred
  deriving DecidableEq, Repr

namespace Formula

variable {Pred : Type u}

/-- Object-language negation. -/
def neg (φ : Formula Pred) : Formula Pred := .imp φ .falsum

/-- Object-language truth. -/
def top : Formula Pred := .neg .falsum

/-- Object-language conjunction. -/
def and (φ ψ : Formula Pred) : Formula Pred := .neg (.imp φ (.neg ψ))

/-- Object-language disjunction. -/
def or (φ ψ : Formula Pred) : Formula Pred := .imp (.neg φ) ψ

/-- Object-language biconditional. -/
def iff (φ ψ : Formula Pred) : Formula Pred := .and (.imp φ ψ) (.imp ψ φ)

/-- Object-language possibility. -/
def diamond (φ : Formula Pred) : Formula Pred := .neg (.box (.neg φ))

end Formula

scoped prefix:75 "□ᶠ" => Formula.box
scoped prefix:75 "◇ᶠ" => Formula.diamond
scoped prefix:75 "¬ᶠ" => Formula.neg
scoped infixr:60 " ⟶ᶠ " => Formula.imp
scoped infixr:65 " ∧ᶠ " => Formula.and
scoped infixr:65 " ∨ᶠ " => Formula.or
scoped infixr:70 " ↔ᶠ " => Formula.iff

/-- The predicate "maximal excellence" for the Plantinga argument. -/
abbrev excellencePred : Unit := ()

end Plantinga.Modal.FO
