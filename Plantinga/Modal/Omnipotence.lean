import Plantinga.Modal.RichAttributes

set_option autoImplicit false

/-!
# Omnipotence as core/choice actualization

This module implements route 3 of `OMNIPOTENCE.md`: the two-tier
**core / free-choice** model of divine power, selected for the project's
formal treatment of omnipotence.  It is deliberately an *optional model*,
not a replacement for the primitive `RichAttributes.Omnipotent` parameter
used by the main S5 transfer theorem.

## The model

A `CoreChoiceModel` has a type of cores (`Core`), a type of free-choice
profiles (`Choice`), a compatibility relation `Compat c s`, and a primitive
ability relation `CanStrongCore x c`: `x` can strongly actualize core `c`.
A core is viable when at least one free-choice profile is compatible with
it.  A *world* in this model is a viable core together with one compatible
choice profile (`World`).

The two key notions are:

```text
Omnipotent(x)  :=  ∀ c, (∃ s, Compat c s) → CanStrongCore x c
CanGuarantee(x, P)  :=
  ∃ c, CanStrongCore x c ∧ (∃ s, Compat c s) ∧
       ∀ s, Compat c s → P c s
Possible(P)  :=  ∃ c s, Compat c s ∧ P c s
```

`CanGuarantee` is "there is a core x can strongly actualize such that every
compatible free choice makes P true".  It is **not** a definition of
`Omnipotent`; it is the guarantee reading of the I-omnipotence schema
("can bring about every possible state") formalized in this model as:

```text
I_Omnipotent(x)  :=  ∀ P, Possible P → CanGuarantee x P.
```

## Results

The module proves:

* `CanGuarantee` implies `Possible` (`canGuarantee_imp_possible`);
* `I_Omnipotent` implies `Omnipotent` (`I_Omnipotent_imp_Omnipotent`);
* if `Omnipotent` holds and `P` is possible and choice-independent, then
  `CanGuarantee` holds (`canGuarantee_of_possible_of_choice_independent`);
* if every viable core has a compatible choice making `P` false, then
  `CanGuarantee x P` fails (`not_canGuarantee_of_bad_choices`), so any
  possible such `P` is a witness against `I_Omnipotent`;
* in the two-choice model `boolModel`, `Omnipotent ()` holds, but
  `CanGuarantee () alwaysRight` and `I_Omnipotent ()` fail
  (`boolModel_omnipotent_and_not_I_Omnipotent`).

The last result is the exact separation used by Plantinga's free-will
defence: a world in which every free creature always chooses rightly is
possible, while God cannot guarantee that it obtains by strongly actualizing
a core alone.  This is a formal model of that structure.  It does not claim
that `CanGuarantee` is the unique reading of "can bring about", nor that the
model is a complete analysis of omnipotence.  The main S5 theorem remains
parametric in `Omnipotent`; see `RichAttributes.S5_PossibleGreat_*
imp_actualAttributes`.

The model is non-temporal and does not formalize histories or counterfactual
dependence; those remain documented boundaries in `OMNIPOTENCE.md`.
-/

namespace Plantinga.Modal.Omnipotence

universe u v

/-- A core/choice model of divine power: an agent type, a type of "cores"
that God can strongly actualize, a type of free-choice profiles, a
compatibility relation, and the primitive ability relation for strongly
actualizing a core. -/
structure CoreChoiceModel where
  Being : Type u
  Core : Type v
  Choice : Type
  Compat : Core → Choice → Prop
  CanStrongCore : Being → Core → Prop

namespace CoreChoiceModel

variable (M : CoreChoiceModel)

/-- A core is viable if at least one free-choice profile is compatible
with it. -/
def Viable (c : M.Core) : Prop :=
  ∃ s : M.Choice, M.Compat c s

/-- A world is a viable core together with one compatible choice profile. -/
def World : Type :=
  Σ c : M.Core, { s : M.Choice // M.Compat c s }

/-- A proposition is possible when some compatible core/choice pair makes
it true. -/
def Possible (P : M.Core → M.Choice → Prop) : Prop :=
  ∃ c s, M.Compat c s ∧ P c s

/-- `CanGuarantee x P` says that there is a core `x` can strongly actualize
such that all compatible free choices make `P` true.  The viability
conjunct prevents the guarantee from being vacuous. -/
def CanGuarantee (x : M.Being) (P : M.Core → M.Choice → Prop) : Prop :=
  ∃ c, M.CanStrongCore x c ∧ M.Viable c ∧
    ∀ s, M.Compat c s → P c s

/-- Omnipotence: the agent can strongly actualize every viable core. -/
def Omnipotent (x : M.Being) : Prop :=
  ∀ c, M.Viable c → M.CanStrongCore x c

/-- The guarantee reading of I-omnipotence: every possible proposition can
be guaranteed by the agent.  This is a formal counterpart of "can bring
about every possible state"; it is not claimed to be the only such
formalization. -/
def I_Omnipotent (x : M.Being) : Prop :=
  ∀ P : M.Core → M.Choice → Prop, M.Possible P → M.CanGuarantee x P

/-- A possible proposition can be witnessed by a world of the core/choice
model.  This is a definitional bridge between the `Possible` spelling and
the `World` type. -/
theorem possible_iff_exists_world (P : M.Core → M.Choice → Prop) :
    M.Possible P ↔ ∃ w : M.World, P w.1 w.2.1 := by
  constructor
  · rintro ⟨c, s, hcs, hP⟩
    exact ⟨⟨c, s, hcs⟩, hP⟩
  · rintro ⟨⟨c, s, hcs⟩, hP⟩
    exact ⟨c, s, hcs, hP⟩

/-- Every guaranteed proposition is possible. -/
theorem canGuarantee_imp_possible {x : M.Being}
    {P : M.Core → M.Choice → Prop} (h : M.CanGuarantee x P) :
    M.Possible P := by
  rcases h with ⟨c, _hStrong, hV, hAll⟩
  rcases hV with ⟨s, hs⟩
  exact ⟨c, s, hs, hAll s hs⟩

/-- If a proposition is possible and does not depend on the free-choice
coordinate, then an omnipotent agent can guarantee it.  This isolates the
role of free choice in the possibility/guarantee gap. -/
theorem canGuarantee_of_possible_of_choice_independent {x : M.Being}
    {P : M.Core → M.Choice → Prop} (hOmn : M.Omnipotent x)
    (hInd : ∀ c s s', M.Compat c s → M.Compat c s' → (P c s ↔ P c s'))
    (hPoss : M.Possible P) : M.CanGuarantee x P := by
  rcases hPoss with ⟨c, s, hcs, hP⟩
  refine ⟨c, hOmn c ⟨s, hcs⟩, ⟨s, hcs⟩, ?_⟩
  intro s' hs'
  exact (hInd c s s' hcs hs').1 hP

/-- If every viable core has a compatible free choice that makes `P` false,
then no agent can guarantee `P`. -/
theorem not_canGuarantee_of_bad_choices {x : M.Being}
    {P : M.Core → M.Choice → Prop}
    (hBad : ∀ c, M.Viable c → ∃ s, M.Compat c s ∧ ¬ P c s) :
    ¬ M.CanGuarantee x P := by
  rintro ⟨c, _hStrong, hV, hAll⟩
  rcases hBad c hV with ⟨s, hs, hnot⟩
  exact hnot (hAll s hs)

/-- A possible proposition whose every viable core admits a bad compatible
choice witnesses the failure of the guarantee reading of I-omnipotence. -/
theorem not_I_Omnipotent_of_bad_choices {x : M.Being}
    {P : M.Core → M.Choice → Prop} (hPoss : M.Possible P)
    (hBad : ∀ c, M.Viable c → ∃ s, M.Compat c s ∧ ¬ P c s) :
    ¬ M.I_Omnipotent x := by
  intro hI
  exact not_canGuarantee_of_bad_choices M hBad (hI P hPoss)

/-- The guarantee reading of I-omnipotence implies omnipotence.  The
converse fails in `boolModel` below: free-choice dependence is exactly the
extra strength of I-omnipotence. -/
theorem I_Omnipotent_imp_Omnipotent {x : M.Being} (hI : M.I_Omnipotent x) :
    M.Omnipotent x := by
  intro c hV
  let P : M.Core → M.Choice → Prop := fun c' _ => c' = c
  have hP : M.Possible P := by
    rcases hV with ⟨s, hs⟩
    exact ⟨c, s, hs, rfl⟩
  rcases hI P hP with ⟨c', hStrong, hV', hAll⟩
  rcases hV' with ⟨s', hs'⟩
  have hc' : c' = c := hAll s' hs'
  simpa [hc'] using hStrong

end CoreChoiceModel

/-! ## The two-choice separation model -/

/-- One core, two free choices: `true` means every free creature always
chooses rightly; `false` means at least one chooses wrongly.  The unique
core is viable and can be strongly actualized by the unique agent. -/
def boolModel : CoreChoiceModel where
  Being := Unit
  Core := Unit
  Choice := Bool
  Compat := fun _ _ => True
  CanStrongCore := fun _ _ => True

/-- "Every free creature always chooses rightly" in `boolModel`. -/
def alwaysRight : boolModel.Core → boolModel.Choice → Prop :=
  fun _ s => s = true

theorem boolModel_viable : boolModel.Viable () :=
  ⟨true, trivial⟩

theorem boolModel_omnipotent : boolModel.Omnipotent () := by
  intro c _hV
  trivial

theorem boolModel_possibleAlwaysRight :
    boolModel.Possible alwaysRight :=
  ⟨(), true, trivial, rfl⟩

theorem boolModel_not_canGuaranteeAlwaysRight :
    ¬ boolModel.CanGuarantee () alwaysRight := by
  intro h
  rcases h with ⟨c, _hStrong, _hV, hAll⟩
  have hFalse : alwaysRight c false := hAll false trivial
  simp [alwaysRight] at hFalse

theorem boolModel_not_I_Omnipotent :
    ¬ boolModel.I_Omnipotent () := by
  intro hI
  exact boolModel_not_canGuaranteeAlwaysRight
    (hI alwaysRight boolModel_possibleAlwaysRight)

/-- The selected model's key consistency/separation result:
`Possible(alwaysRight)`, `Omnipotent(())`, and
`¬CanGuarantee((), alwaysRight)` hold together; consequently the guarantee
reading of I-omnipotence is strictly stronger than omnipotence here. -/
theorem boolModel_omnipotent_and_not_I_Omnipotent :
    boolModel.Omnipotent () ∧
      boolModel.Possible alwaysRight ∧
      ¬ boolModel.CanGuarantee () alwaysRight ∧
      ¬ boolModel.I_Omnipotent () :=
  ⟨boolModel_omnipotent, boolModel_possibleAlwaysRight,
    boolModel_not_canGuaranteeAlwaysRight, boolModel_not_I_Omnipotent⟩

/-- Omnipotence does not in general imply the guarantee reading of
I-omnipotence; `boolModel` is a counterexample. -/
theorem omnipotent_not_imp_I_Omnipotent :
    ¬ (∀ (M : CoreChoiceModel.{0, 0}) (x : M.Being),
        M.Omnipotent x → M.I_Omnipotent x) := by
  intro h
  exact boolModel_not_I_Omnipotent (h boolModel () boolModel_omnipotent)

end Plantinga.Modal.Omnipotence
