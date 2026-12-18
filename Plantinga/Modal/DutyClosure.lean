import Plantinga.Modal.DisjunctiveDuty

set_option autoImplicit false

/-!
# Closure of duties under conjunction

The older action-set definition of `DoesAllObligations` only checked
disjunctions `DoesAny x A`.  A prohibition of a conjunction ("do not do
both `call` and `fetch`") could therefore be true while `MorallyPerfect`
still held, provided the conjunction was not explicitly placed in
`Assigned`.

`ActFormula` closes the action language under negation, conjunction and
disjunction.  The model below is the previous counterexample: `call` and
`fetch` are each individually permitted (witnessed by the two ideal
worlds), yet doing both is forbidden at the actual world.  Under the
closed definition, the corresponding negated conjunction is an obligatory
formula, so the actual world cannot be morally perfect.
-/

namespace Plantinga.Modal.RichAttributes.DutyClosure

inductive Scene | actual | call | fetch
  deriving DecidableEq
inductive Act | call | fetch
  deriving DecidableEq

/-- `actual` performs both actions, `call` only the first, `fetch` only the
second.  The deontic alternatives of `actual` are the two single-action
worlds. -/
def model : RichAttributes.Frame Unit where
  World := Scene
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True
  Omnipotent := fun _ _ => True
  knows := fun _ w v => v = w
  deon := fun w v =>
    if w = Scene.actual then v = Scene.call ∨ v = Scene.fetch else v = w
  Action := Act
  Does := fun _ w a => match a with
    | .call => w = Scene.actual ∨ w = Scene.call
    | .fetch => w = Scene.actual ∨ w = Scene.fetch

theorem serial : DeonticSerial model := by
  intro w
  cases w with
  | actual => exact ⟨Scene.call, by simp [model]⟩
  | call => exact ⟨Scene.call, by simp [model]⟩
  | fetch => exact ⟨Scene.fetch, by simp [model]⟩

/-- "Do not do both `call` and `fetch`" is obligatory at `actual`: neither
ideal world does both. -/
theorem forbidden_both :
    Forbidden model Scene.actual
      (fun v => model.Does () v Act.call ∧ model.Does () v Act.fetch) := by
  intro v hv
  simp [model] at hv
  rcases hv with rfl | rfl <;> simp [model]

/-- Each action actually performed at `actual` is individually permitted:
`call` is witnessed by the `call` world and `fetch` by the `fetch` world.
Thus the old per-action permission check alone would not catch the
violation. -/
theorem call_permitted :
    Permitted model Scene.actual (fun v => model.Does () v Act.call) := by
  intro h
  exact h Scene.call (by simp [model]) (by simp [model])

theorem fetch_permitted :
    Permitted model Scene.actual (fun v => model.Does () v Act.fetch) := by
  intro h
  exact h Scene.fetch (by simp [model]) (by simp [model])

theorem actual_both :
    model.Does () Scene.actual Act.call ∧
      model.Does () Scene.actual Act.fetch := by
  simp [model]

/-- The negated conjunction is an obligatory action formula, and the actual
world satisfies the conjunction.  Hence no world with this profile is
morally perfect under the closed definition. -/
theorem not_morallyPerfect :
    ¬ MorallyPerfect model () Scene.actual := by
  intro h
  let φ : ActFormula model.Action :=
    .neg (.conj (.any (fun a : Act => a = Act.call))
                (.any (fun a : Act => a = Act.fetch)))
  have hObl : ObligatoryAct model () Scene.actual φ := by
    intro v hv
    simp [model] at hv
    rcases hv with rfl | rfl <;> simp [φ, ActFormula.Sat, DoesAny, model]
  have hSat : ActFormula.Sat model () Scene.actual φ := h.1 φ hObl
  simp [φ, ActFormula.Sat, DoesAny, model] at hSat

theorem closure_catches_conjunctive_prohibition :
    DeonticSerial model ∧
      Forbidden model Scene.actual
        (fun v => model.Does () v Act.call ∧ model.Does () v Act.fetch) ∧
      Permitted model Scene.actual (fun v => model.Does () v Act.call) ∧
      Permitted model Scene.actual (fun v => model.Does () v Act.fetch) ∧
      ¬ MorallyPerfect model () Scene.actual :=
  ⟨serial, forbidden_both, call_permitted, fetch_permitted, not_morallyPerfect⟩

end Plantinga.Modal.RichAttributes.DutyClosure
