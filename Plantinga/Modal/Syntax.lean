set_option autoImplicit false

/-!
# Syntax of propositional modal logic

We use a small, self-contained deep embedding of the language of
propositional modal logic.  The only primitive modalities are `box`
and its dual `diamond = not box not`; the connectives `and`, `or`,
`iff`, `top` are defined from `imp` and `falsum`.
-/

namespace Plantinga.Modal

universe u

/-- Formulas of propositional modal logic, with propositional atoms
of type `Atom`. -/
inductive Formula (Atom : Type u) : Type u where
  | atom : Atom → Formula Atom
  | falsum : Formula Atom
  | imp : Formula Atom → Formula Atom → Formula Atom
  | box : Formula Atom → Formula Atom
  deriving DecidableEq, Repr

namespace Formula

variable {Atom : Type u}

/-- Object-language negation. -/
def neg (φ : Formula Atom) : Formula Atom := .imp φ .falsum

/-- Object-language truth. -/
def top : Formula Atom := .neg .falsum

/-- Object-language conjunction. -/
def and (φ ψ : Formula Atom) : Formula Atom := .neg (.imp φ (.neg ψ))

/-- Object-language disjunction. -/
def or (φ ψ : Formula Atom) : Formula Atom := .imp (.neg φ) ψ

/-- Object-language biconditional. -/
def iff (φ ψ : Formula Atom) : Formula Atom := .and (.imp φ ψ) (.imp ψ φ)

/-- Object-language possibility: `◇φ` is `¬□¬φ`. -/
def diamond (φ : Formula Atom) : Formula Atom := .neg (.box (.neg φ))

end Formula

scoped prefix:75 "□" => Formula.box
scoped prefix:75 "◇" => Formula.diamond
scoped prefix:75 "¬ₘ" => Formula.neg
scoped infixr:60 " ⟶ " => Formula.imp
scoped infixr:65 " ∧ₘ " => Formula.and
scoped infixr:65 " ∨ₘ " => Formula.or
scoped infixr:70 " ↔ₘ " => Formula.iff

end Plantinga.Modal
