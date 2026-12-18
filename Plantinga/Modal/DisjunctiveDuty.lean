import Plantinga.Modal.RichAttributes

set_option autoImplicit false

namespace Plantinga.Modal.RichAttributes.DisjunctiveDuty

inductive Scene | actual | call | fetch
  deriving DecidableEq
inductive Act | routine | call | fetch
  deriving DecidableEq

/-- At both ideal alternatives the agent obtains help, by different means.
At the actual world it performs only a routine action. -/
def model : RichAttributes.Frame Unit where
  World := Scene
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True
  Omnipotent := fun _ _ => True
  knows := fun _ w v => v = w
  deon := fun w v => v ≠ Scene.actual ∧ v ≠ w
  Action := Act
  Does := fun _ w a => match a with
    | .routine => True
    | .call => w = .call
    | .fetch => w = .fetch

def getsHelp (w : model.World) : Prop :=
  model.Does () w Act.call ∨ model.Does () w Act.fetch

theorem serial : DeonticSerial model := by
  intro w
  cases w with
  | actual => exact ⟨Scene.call, by simp [model]⟩
  | call => exact ⟨Scene.fetch, by simp [model]⟩
  | fetch => exact ⟨Scene.call, by simp [model]⟩

theorem obligatoryHelp : Obligatory model Scene.actual getsHelp := by
  intro v hv
  cases v with
  | actual => exact False.elim (hv.1 rfl)
  | call => exact Or.inl rfl
  | fetch => exact Or.inr rfl

/-- Single-action duties permit the omission; the disjunctive duty rules it out. -/
theorem missed_disjunctive_duty :
    (∀ a, Obligatory model Scene.actual (fun v => model.Does () v a) →
      model.Does () Scene.actual a) ∧
    Obligatory model Scene.actual getsHelp ∧ ¬ MorallyPerfect model () Scene.actual := by
  refine ⟨?_, obligatoryHelp, ?_⟩
  · intro a ho
    cases a with
    | routine => trivial
    | call => exact False.elim (Scene.noConfusion (ho Scene.fetch (by simp [model])))
    | fetch => exact False.elim (Scene.noConfusion (ho Scene.call (by simp [model])))
  · intro h
    let rescue : Act → Prop := fun a => a = .call ∨ a = .fetch
    have ho : ObligatoryAct model () Scene.actual (.any rescue) := by
      intro v hv
      rcases obligatoryHelp v hv with hc | hf
      · exact ⟨Act.call, Or.inl rfl, hc⟩
      · exact ⟨Act.fetch, Or.inr rfl, hf⟩
    have hSat : DoesAny model () rescue Scene.actual := by
      simpa [ActFormula.Sat] using h.1 (.any rescue) ho
    obtain ⟨a, ha, hd⟩ := hSat
    rcases ha with rfl | rfl <;> exact Scene.noConfusion hd

end Plantinga.Modal.RichAttributes.DisjunctiveDuty
