import Plantinga.FirstOrder.Translation

set_option autoImplicit false

/-!
# The first-order argument in the Hilbert system

We instantiate the language with one unary predicate `E` (maximal
excellence) and the existence predicate `E!`.  In the possibilist
calculus `great x` is `E!x ∧ □E(x)`.

The guarded formula

```text
◇∃x (E!x ∧ □E(x))  →  ∃x (E!x ∧ □E(x))
```

is the relativization of the actualist object-language argument
`◇∃x □E(x) → ∃x□E(x)`.  We derive the guarded formula in S5 from the
Barcan formula, the modal axioms, the quantifier rules, and serious
actualism.  The derivation is purely syntactic; soundness and the
relativization theorem then give actualist validity.
-/

namespace Plantinga.Modal.FO

universe u

/-! ## Formulas -/

/-- The single excellence predicate. -/
abbrev excellence (x : Nat) : Formula Unit := .atom () x

/-- `E!x ∧ □E(x)`: the existence-entailing guarded form of maximal
greatness. -/
def great (x : Nat) : Formula Unit :=
  .and (.existsAt x) (.box (excellence x))

/-- The actualist formula `◇∃x □E(x)`. -/
def possibleGreatActual : Formula Unit :=
  .diamond (.ex 0 (.box (excellence 0)))

/-- The actualist conclusion `∃x □E(x)`. -/
def greatExistsActual : Formula Unit :=
  .ex 0 (.box (excellence 0))

/-- A maximally excellent being actually exists. -/
def actualExcellent : Formula Unit :=
  .ex 0 (excellence 0)

/-- The actualist object-language argument `◇∃x□E(x) → ∃x□E(x)`. -/
def moaActual : Formula Unit :=
  .imp possibleGreatActual greatExistsActual

/-- The relativized (guarded) premise `◇∃x(E!x ∧ □E(x))`. -/
def possibleGreatGuarded : Formula Unit :=
  .diamond (.ex 0 (great 0))

/-- The relativized (guarded) conclusion `∃x(E!x ∧ □E(x))`. -/
def greatExistsGuarded : Formula Unit :=
  .ex 0 (great 0)

/-- The guarded argument. -/
def moaGuarded : Formula Unit :=
  .imp possibleGreatGuarded greatExistsGuarded

/-- The relativized (guarded) conclusion "a maximally excellent being
actually exists". -/
def guardedExcellent : Formula Unit :=
  .ex 0 (.and (.existsAt 0) (excellence 0))

/-- The actualist argument's excellence corollary. -/
def moaActualExcellent : Formula Unit :=
  .imp possibleGreatActual (.ex 0 (excellence 0))

/-- The guarded excellence corollary. -/
def moaGuardedExcellent : Formula Unit :=
  .imp possibleGreatGuarded guardedExcellent

/-- The translation of the actualist argument is the guarded argument. -/
theorem relativize_moaActual : relativize moaActual = moaGuarded := rfl

/-- The translation of the actualist excellence corollary is its guarded
version. -/
theorem relativize_moaActualExcellent :
    relativize moaActualExcellent = moaGuardedExcellent := rfl

/-! ## Small proof-construction helpers -/

private theorem qmp {S : System} {Γ : List (Formula Unit)} {A B : Formula Unit}
    (h : QDerivable S Γ (.imp A B)) (ha : QDerivable S Γ A) :
    QDerivable S Γ B :=
  QDerivable.mp h ha

private theorem qhyp {S : System} {Γ : List (Formula Unit)} {A : Formula Unit}
    (h : A ∈ Γ) : QDerivable S Γ A :=
  QDerivable.hyp h

private theorem qconst {S : System} {Γ : List (Formula Unit)} {A : Formula Unit}
    (h : QDerivable S [] A) : QDerivable S Γ A :=
  QDerivable.const h

/-! ## The derivation -/

/-- In S5, `◇□E(x) → □E(x)`. -/
theorem S5_diaBox_imp_box (x : Nat) :
    QDerivable .S5 [] (.imp (.diamond (.box (excellence x))) (.box (excellence x))) :=
  QDerivable.ax (QAxiom.Five (excellence x) (by rfl))

/-- In S5 with serious actualism, `◇(E!x ∧ □E(x)) → E!x ∧ □E(x)`. -/
theorem S5_possible_great_imp_great (x : Nat) :
    QDerivable .S5 [] (.imp (.diamond (great x)) (great x)) := by
  -- `great x` implies `□E(x)`.
  have hAndR : QDerivable .S5 [] (.imp (great x) (.box (excellence x))) :=
    QDerivable.ax (QAxiom.andElimRight (.existsAt x) (.box (excellence x)))
  -- Necessitate it and use modal monotonicity to move `◇` inside.
  have hNec : QDerivable .S5 [] (.box (.imp (great x) (.box (excellence x)))) :=
    QDerivable.nec hAndR
  have hDiaMono : QDerivable .S5 []
      (.imp (.box (.imp (great x) (.box (excellence x))))
        (.imp (.diamond (great x)) (.diamond (.box (excellence x))))) :=
    QDerivable.ax (QAxiom.diaMono (great x) (.box (excellence x)))
  have hDiaBox : QDerivable .S5 []
      (.imp (.diamond (great x)) (.diamond (.box (excellence x)))) :=
    qmp hDiaMono hNec
  -- `◇□E(x) → □E(x)` (5), `□E(x) → E(x)` (T), `E(x) → E!x` (SA).
  have hFive := S5_diaBox_imp_box x
  have hT : QDerivable .S5 [] (.imp (.box (excellence x)) (excellence x)) :=
    QDerivable.ax (QAxiom.T (excellence x) (by rfl))
  have hSA : QDerivable .S5 [] (.imp (excellence x) (.existsAt x)) :=
    QDerivable.ax (QAxiom.seriousActualism () x)
  -- `E!x → (□E(x) → E!x ∧ □E(x))`.
  have hAndI : QDerivable .S5 []
      (.imp (.existsAt x) (.imp (.box (excellence x)) (great x))) :=
    QDerivable.ax (QAxiom.andIntro (.existsAt x) (.box (excellence x)))
  apply QDerivable.imp_intro
  have hAsm : QDerivable .S5 [.diamond (great x)] (.diamond (great x)) :=
    qhyp (by simp)
  have h1 : QDerivable .S5 [.diamond (great x)] (.diamond (.box (excellence x))) :=
    qmp (qconst hDiaBox) hAsm
  have h2 : QDerivable .S5 [.diamond (great x)] (.box (excellence x)) :=
    qmp (qconst hFive) h1
  have h3 : QDerivable .S5 [.diamond (great x)] (excellence x) :=
    qmp (qconst hT) h2
  have h4 : QDerivable .S5 [.diamond (great x)] (.existsAt x) :=
    qmp (qconst hSA) h3
  have h5 : QDerivable .S5 [.diamond (great x)]
      (.imp (.box (excellence x)) (great x)) :=
    qmp (qconst hAndI) h4
  exact qmp h5 h2

/-- The guarded argument is derivable in S5. -/
theorem S5_moaGuarded_derivable : QDerivable .S5 [] moaGuarded := by
  -- Generalize the pointwise argument to `∀x`.
  have hPoint : QDerivable .S5 []
      (.imp (.diamond (great 0)) (great 0)) :=
    S5_possible_great_imp_great 0
  have hAllPoint : QDerivable .S5 []
      (.all 0 (.imp (.diamond (great 0)) (great 0))) :=
    QDerivable.gen 0 (by intro ψ hψ; simp at hψ) hPoint
  -- `great(x) → ∃x great(x)`.
  have hExIntro : QDerivable .S5 [] (.imp (great 0) (.ex 0 (great 0))) := by
    have h : QDerivable .S5 []
        (.imp (subst 0 0 (great 0)) (.ex 0 (great 0))) :=
      QDerivable.ax (S := .S5) (Γ := [])
        (QAxiom.exIntro (S := .S5) (great 0) 0 0 (by rw [freeFor_self]))
    simpa using h
  -- Hence `◇great(x) → ∃x great(x)` for arbitrary `x`.
  have hStepImp : QDerivable .S5 []
      (.imp (.diamond (great 0)) (.ex 0 (great 0))) := by
    apply QDerivable.imp_intro
    have hAsm : QDerivable .S5 [.diamond (great 0)] (.diamond (great 0)) :=
      qhyp (by simp)
    have hG : QDerivable .S5 [.diamond (great 0)] (great 0) :=
      qmp (qconst hPoint) hAsm
    exact qmp (qconst hExIntro) hG
  have hAllStep : QDerivable .S5 []
      (.all 0 (.imp (.diamond (great 0)) (.ex 0 (great 0)))) :=
    QDerivable.gen 0 (by intro ψ hψ; simp at hψ) hStepImp
  -- `∃x◇great(x) → ∃xgreat(x)`.
  have hExElim : QDerivable .S5 []
      (.imp (.all 0 (.imp (.diamond (great 0)) (.ex 0 (great 0))))
        (.imp (.ex 0 (.diamond (great 0))) (.ex 0 (great 0)))) :=
    QDerivable.ax (QAxiom.exElim (.diamond (great 0)) (.ex 0 (great 0)) 0 (by simp))
  have hExMono : QDerivable .S5 []
      (.imp (.ex 0 (.diamond (great 0))) (.ex 0 (great 0))) :=
    qmp hExElim hAllStep
  -- The Barcan formula moves `◇` past the existential.
  have hBF : QDerivable .S5 []
      (.imp (.diamond (.ex 0 (great 0))) (.ex 0 (.diamond (great 0)))) :=
    QDerivable.ax (QAxiom.barcan (great 0) 0)
  -- Assemble `◇∃x great(x) → ∃x great(x)`.
  apply QDerivable.imp_intro
  have hAsm : QDerivable .S5 [.diamond (.ex 0 (great 0))]
      (.diamond (.ex 0 (great 0))) :=
    qhyp (by simp)
  have h1 : QDerivable .S5 [.diamond (.ex 0 (great 0))]
      (.ex 0 (.diamond (great 0))) :=
    qmp (qconst hBF) hAsm
  exact qmp (qconst hExMono) h1

/-- The actualist argument's relativization is derivable in S5. -/
theorem S5_actualist_argument_translation_derivable :
    QDerivable .S5 [] (relativize moaActual) := by
  simpa [relativize_moaActual] using S5_moaGuarded_derivable

/-- In S5, `great(x) = E!x ∧ □E(x)` implies `E!x ∧ E(x)`. -/
theorem S5_great_imp_excellent (x : Nat) :
    QDerivable .S5 [] (.imp (great x) (.and (.existsAt x) (excellence x))) := by
  have hAndL : QDerivable .S5 [] (.imp (great x) (.existsAt x)) :=
    QDerivable.ax (QAxiom.andElimLeft (.existsAt x) (.box (excellence x)))
  have hAndR : QDerivable .S5 [] (.imp (great x) (.box (excellence x))) :=
    QDerivable.ax (QAxiom.andElimRight (.existsAt x) (.box (excellence x)))
  have hT : QDerivable .S5 [] (.imp (.box (excellence x)) (excellence x)) :=
    QDerivable.ax (QAxiom.T (excellence x) (by rfl))
  have hAndI : QDerivable .S5 []
      (.imp (.existsAt x) (.imp (excellence x)
        (.and (.existsAt x) (excellence x)))) :=
    QDerivable.ax (QAxiom.andIntro (.existsAt x) (excellence x))
  apply QDerivable.imp_intro
  have hAsm : QDerivable .S5 [great x] (great x) := qhyp (by simp)
  have hE! : QDerivable .S5 [great x] (.existsAt x) :=
    qmp (qconst hAndL) hAsm
  have hBox : QDerivable .S5 [great x] (.box (excellence x)) :=
    qmp (qconst hAndR) hAsm
  have hE : QDerivable .S5 [great x] (excellence x) :=
    qmp (qconst hT) hBox
  exact qmp (qmp (qconst hAndI) hE!) hE

/-- The guarded excellence corollary is derivable in S5. -/
theorem S5_moaGuardedExcellent_derivable :
    QDerivable .S5 [] moaGuardedExcellent := by
  have hGreatPair : QDerivable .S5 []
      (.imp (great 0) (.and (.existsAt 0) (excellence 0))) :=
    S5_great_imp_excellent 0
  have hExIntro : QDerivable .S5 []
      (.imp (.and (.existsAt 0) (excellence 0))
        (.ex 0 (.and (.existsAt 0) (excellence 0)))) := by
    have h : QDerivable .S5 []
        (.imp (subst 0 0 (.and (.existsAt 0) (excellence 0)))
          (.ex 0 (.and (.existsAt 0) (excellence 0)))) :=
      QDerivable.ax (S := .S5) (Γ := [])
        (QAxiom.exIntro (S := .S5) (.and (.existsAt 0) (excellence 0)) 0 0
          (by rw [freeFor_self]))
    simpa using h
  have hStepImp : QDerivable .S5 []
      (.imp (great 0) (.ex 0 (.and (.existsAt 0) (excellence 0)))) := by
    apply QDerivable.imp_intro
    have hAsm : QDerivable .S5 [great 0] (great 0) := qhyp (by simp)
    have hPair : QDerivable .S5 [great 0] (.and (.existsAt 0) (excellence 0)) :=
      qmp (qconst hGreatPair) hAsm
    exact qmp (qconst hExIntro) hPair
  have hAllStep : QDerivable .S5 []
      (.all 0 (.imp (great 0) (.ex 0 (.and (.existsAt 0) (excellence 0))))) :=
    QDerivable.gen 0 (by intro ψ hψ; simp at hψ) hStepImp
  have hExElim : QDerivable .S5 []
      (.imp (.all 0 (.imp (great 0) guardedExcellent))
        (.imp (.ex 0 (great 0)) guardedExcellent)) :=
    QDerivable.ax (QAxiom.exElim (great 0) guardedExcellent 0
      (by simp [guardedExcellent]))
  have hExMono : QDerivable .S5 []
      (.imp (.ex 0 (great 0)) guardedExcellent) :=
    qmp hExElim hAllStep
  apply QDerivable.imp_intro
  have hAsm : QDerivable .S5 [possibleGreatGuarded] possibleGreatGuarded :=
    qhyp (by simp)
  have hExGreat : QDerivable .S5 [possibleGreatGuarded] (.ex 0 (great 0)) :=
    qmp (qconst S5_moaGuarded_derivable) hAsm
  exact qmp (qconst hExMono) hExGreat

/-- The actualist excellence corollary's relativization is derivable in S5. -/
theorem S5_actualist_excellence_translation_derivable :
    QDerivable .S5 [] (relativize moaActualExcellent) := by
  simpa [relativize_moaActualExcellent] using S5_moaGuardedExcellent_derivable

/-! ## Actualist soundness via the translation -/

/-- The actualist argument is validated by the syntactic derivation:
the guarded theorem in the possibilist calculus, transported across
the relativization translation, holds under actualist quantifiers in
every S5 frame satisfying serious actualism. -/
theorem S5_actualist_argument_valid {Being : Type u} {F : Frame Being}
    {M : Model F Unit} (hF : FrameClass .S5 F) (hSA : SeriousActualism F M) :
    ∀ (w : F.World) (σ : Nat → Being), ASat F M w σ moaActual := by
  have hs := QDerivable.sound (S := .S5) (F := F) (M := M) hF hSA
    S5_actualist_argument_translation_derivable
  intro w σ
  exact (ASat_iff_PSat_relativize moaActual).2
    (hs w σ (by intro ψ hψ; simp at hψ))

/-- The excellence corollary is also validated by a syntactic derivation
(through relativization and soundness). -/
theorem S5_actualist_excellence_valid {Being : Type u} {F : Frame Being}
    {M : Model F Unit} (hF : FrameClass .S5 F) (hSA : SeriousActualism F M) :
    ∀ (w : F.World) (σ : Nat → Being), ASat F M w σ moaActualExcellent := by
  have hs := QDerivable.sound (S := .S5) (F := F) (M := M) hF hSA
    S5_actualist_excellence_translation_derivable
  intro w σ
  exact (ASat_iff_PSat_relativize moaActualExcellent).2
    (hs w σ (by intro ψ hψ; simp at hψ))

/-- Actualist reading: possibly a maximally great being exists entails
that a maximally great being actually exists. -/
theorem S5_actualist_possibleGreat_imp_greatExists {Being : Type u}
    {F : Frame Being} {M : Model F Unit} (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) (w : F.World) (σ : Nat → Being) :
    ASat F M w σ possibleGreatActual → ASat F M w σ greatExistsActual :=
  S5_actualist_argument_valid hF hSA w σ

/-- Hence a maximally excellent being actually exists. -/
theorem S5_actualist_possibleGreat_imp_actualExcellent {Being : Type u}
    {F : Frame Being} {M : Model F Unit} (hF : FrameClass .S5 F)
    (hSA : SeriousActualism F M) (w : F.World) (σ : Nat → Being) :
    ASat F M w σ possibleGreatActual → ASat F M w σ actualExcellent := by
  exact S5_actualist_excellence_valid hF hSA w σ

end Plantinga.Modal.FO
