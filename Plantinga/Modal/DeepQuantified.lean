import Plantinga.Modal.Quantified

set_option autoImplicit false

/-!
# A deep embedding of quantified modal formulas

This module adds a small object language for first-order modal formulas
(one unary predicate, quantifiers, and `□`) and proves the formula-level
version of the S5 argument:

```text
◇∃x □E(x)  →  ∃x □E(x)
```

The semantics is the same as in `Quantified.lean`: `E` is interpreted as
`MaxExc`, and quantifiers range over objects existing at the world of
evaluation.  The bridge lemmas `QSat_qGreatExists` and
`QSat_qPossibleGreat` identify the object-language formulas with the
semantic predicates used in the main development.
-/

namespace Plantinga.Modal

universe u v

/-- First-order modal formulas with one unary predicate. -/
inductive QFormula (Var : Type u) : Type u where
  | atom : Var → QFormula Var
  | falsum : QFormula Var
  | imp : QFormula Var → QFormula Var → QFormula Var
  | box : QFormula Var → QFormula Var
  | all : Var → QFormula Var → QFormula Var
  | ex : Var → QFormula Var → QFormula Var

namespace QFormula

variable {Var : Type u}

def neg (φ : QFormula Var) : QFormula Var := .imp φ .falsum

def diamond (φ : QFormula Var) : QFormula Var := .neg (.box (.neg φ))

end QFormula

/-- Update an assignment at one variable. -/
def qUpdate {Var : Type v} {Being : Type u} [DecidableEq Var]
    (σ : Var → Being) (x : Var) (a : Being) : Var → Being :=
  fun y => if y = x then a else σ y

/-- Satisfaction for quantified modal formulas.  Quantifiers range over
objects that exist at the world of evaluation. -/
def QSat {Var : Type v} [DecidableEq Var] {Being : Type u}
    (M : QFrame Being) (w : M.World) (σ : Var → Being) :
    QFormula Var → Prop
  | .atom x => M.MaxExc w (σ x)
  | .falsum => False
  | .imp φ ψ => QSat M w σ φ → QSat M w σ ψ
  | .box φ => ∀ v, M.rel w v → QSat M v σ φ
  | .all x φ => ∀ a, M.Exists w a → QSat M w (qUpdate σ x a) φ
  | .ex x φ => ∃ a, M.Exists w a ∧ QSat M w (qUpdate σ x a) φ

theorem QSat_diamond {Var : Type v} [DecidableEq Var] {Being : Type u}
    (M : QFrame Being) (w : M.World) (σ : Var → Being)
    (φ : QFormula Var) :
    QSat M w σ (QFormula.diamond φ) ↔
      ∃ v, M.rel w v ∧ QSat M v σ φ := by
  classical
  simp [QFormula.diamond, QFormula.neg, QSat]

/-! ## The formulas of Plantinga's argument -/

/-- `E(x)`: `x` is maximally excellent. -/
abbrev qAtom : QFormula Unit := QFormula.atom ()

/-- `□E(x)`: `x` is maximally great. -/
abbrev qMaxGreat : QFormula Unit := QFormula.box qAtom

/-- `∃x □E(x)`: a maximally great being exists. -/
abbrev qGreatExists : QFormula Unit := QFormula.ex () qMaxGreat

/-- `◇∃x □E(x)`: possibly a maximally great being exists. -/
abbrev qPossibleGreat : QFormula Unit := QFormula.diamond qGreatExists

/-- `∃x E(x)`: a maximally excellent being actually exists. -/
abbrev qActualExcellent : QFormula Unit := QFormula.ex () qAtom

/-! ## Bridge lemmas -/

theorem QSat_qGreatExists {Being : Type u} {M : QFrame Being}
    (w : M.World) (σ : Unit → Being) :
    QSat M w σ qGreatExists ↔ GreatExists M w := by
  simp [QSat, GreatExists, MaxGreat, Box, qUpdate]

theorem QSat_qPossibleGreat {Being : Type u} {M : QFrame Being}
    (w : M.World) (σ : Unit → Being) :
    QSat M w σ qPossibleGreat ↔ PossibleGreat M w := by
  classical
  rw [qPossibleGreat, QSat_diamond]
  simp [QSat_qGreatExists, PossibleGreat, Dia]

theorem QSat_qActualExcellent {Being : Type u} {M : QFrame Being}
    (w : M.World) (σ : Unit → Being) :
    QSat M w σ qActualExcellent ↔ ActualExcellent M w := by
  simp [QSat, ActualExcellent, qUpdate]

/-! ## Formula-level S5 theorems -/

/-- The formula-level version of the first-order main theorem. -/
theorem S5_QPossibleGreat_imp_QGreatExists {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w₀ : M.World) (σ : Unit → Being) :
    QSat M w₀ σ qPossibleGreat → QSat M w₀ σ qGreatExists := by
  intro h
  have hP : PossibleGreat M w₀ :=
    (QSat_qPossibleGreat (M := M) (w := w₀) (σ := σ)).1 h
  exact (QSat_qGreatExists (M := M) (w := w₀) (σ := σ)).2
    (S5_PossibleGreat_imp_GreatExists hS5 hSA w₀ hP)

/-- The formula-level version of the actual-excellence corollary. -/
theorem S5_QPossibleGreat_imp_QActualExcellent {Being : Type u}
    {M : QFrame Being} (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w₀ : M.World) (σ : Unit → Being) :
    QSat M w₀ σ qPossibleGreat → QSat M w₀ σ qActualExcellent := by
  intro h
  have hP : PossibleGreat M w₀ :=
    (QSat_qPossibleGreat (M := M) (w := w₀) (σ := σ)).1 h
  exact (QSat_qActualExcellent (M := M) (w := w₀) (σ := σ)).2
    (S5_PossibleGreat_imp_ActualExcellent hS5 hSA w₀ hP)

end Plantinga.Modal
