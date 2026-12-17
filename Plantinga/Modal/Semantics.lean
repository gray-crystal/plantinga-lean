import Plantinga.Modal.Syntax

set_option autoImplicit false

/-!
# Kripke semantics for propositional modal logic

A frame is a type of worlds together with an accessibility relation.
A model adds a valuation for the propositional atoms.  `Sat M w φ` is
the usual Kripke satisfaction relation.  We use classical logic for
the derived connectives (in particular `◇φ = ¬□¬φ`).
-/

namespace Plantinga.Modal

universe u

/-- A Kripke frame: a type of worlds and an accessibility relation. -/
structure Frame where
  World : Type
  rel : World → World → Prop

/-- A Kripke model: a frame together with a valuation of atoms. -/
structure Model (F : Frame) (Atom : Type u) where
  val : Atom → F.World → Prop

/-- Kripke satisfaction. -/
def Sat {Atom : Type u} {F : Frame} (M : Model F Atom) (w : F.World) :
    Formula Atom → Prop
  | .atom a => M.val a w
  | .falsum => False
  | .imp φ ψ => Sat M w φ → Sat M w ψ
  | .box φ => ∀ v, F.rel w v → Sat M v φ

namespace Sat

variable {Atom : Type u} {F : Frame} {M : Model F Atom} {w : F.World}

@[simp] theorem falsum : ¬ Sat M w (.falsum) := by
  simp [Sat]

@[simp] theorem imp (φ ψ : Formula Atom) :
    Sat M w (φ ⟶ ψ) ↔ (Sat M w φ → Sat M w ψ) := Iff.rfl

@[simp] theorem box (φ : Formula Atom) :
    Sat M w (□φ) ↔ ∀ v, F.rel w v → Sat M v φ := Iff.rfl

@[simp] theorem neg (φ : Formula Atom) :
    Sat M w (¬ₘ φ) ↔ ¬ Sat M w φ := by
  simp [Formula.neg, Sat]

@[simp] theorem top : Sat M w (Formula.top) := by
  simp [Formula.top, Formula.neg, Sat]

@[simp] theorem and (φ ψ : Formula Atom) :
    Sat M w (φ ∧ₘ ψ) ↔ Sat M w φ ∧ Sat M w ψ := by
  classical
  simp [Formula.and, Formula.neg, Sat]

@[simp] theorem or (φ ψ : Formula Atom) :
    Sat M w (φ ∨ₘ ψ) ↔ Sat M w φ ∨ Sat M w ψ := by
  classical
  by_cases h : Sat M w φ
  · simp [Formula.or, Formula.neg, Sat, h]
  · by_cases h2 : Sat M w ψ
    · simp [Formula.or, Formula.neg, Sat, h, h2]
    · simp [Formula.or, Formula.neg, Sat, h, h2]

@[simp] theorem iff (φ ψ : Formula Atom) :
    Sat M w (φ ↔ₘ ψ) ↔ (Sat M w φ ↔ Sat M w ψ) := by
  classical
  simp [Formula.iff, Formula.and, Formula.neg, Sat]
  constructor <;> intro h
  · exact ⟨h.1, h.2⟩
  · exact ⟨h.1, h.2⟩

@[simp] theorem diamond (φ : Formula Atom) :
    Sat M w (◇φ) ↔ ∃ v, F.rel w v ∧ Sat M v φ := by
  classical
  simp [Formula.diamond, Formula.neg, Sat]

end Sat

/-- Validity on a class of frames. -/
def ValidOn {Atom : Type u} (P : Frame → Prop) (φ : Formula Atom) : Prop :=
  ∀ (F : Frame), P F → ∀ (M : Model F Atom) (w : F.World), Sat M w φ

/-- Validity in all frames. -/
def Valid {Atom : Type u} (φ : Formula Atom) : Prop :=
  ValidOn (fun _ => True) φ

end Plantinga.Modal
