import Plantinga.Modal.Omnipotence

set_option autoImplicit false

namespace Plantinga.Modal.Omnipotence
namespace CoreChoiceModel

universe u
variable (M : CoreChoiceModel.{u,0})

/-- Change the ability relation at the evaluation world, keeping exactly
the same cores, compatible responses, and possible worlds. -/
def atWorld (ability : M.World → M.Being → M.Core → Prop) (w : M.World) :
    CoreChoiceModel.{u,0} := { M with CanStrongCore := ability w }

/-- The power definition can be tested without mentioning strong ability:
the agent can guarantee the occurrence of each viable core. -/
theorem omnipotent_iff_guarantees_cores (x : M.Being) :
    M.Omnipotent x ↔ ∀ c, M.Viable c → M.CanGuarantee x (fun d _ => d = c) := by
  constructor
  · intro h c hc
    exact ⟨c, h c hc, hc, fun _ _ => rfl⟩
  · intro h c hc
    obtain ⟨d, hd, ⟨s, hs⟩, hall⟩ := h c hc
    exact (hall s hs) ▸ hd

/-- A determinate counterfactual response for each viable intervention,
relative to an evaluation world. Centering fixes the factual response when
the antecedent is the actual core. Compatibility may still allow others. -/
structure Responses where
  would : M.World → (c : M.Core) → M.Viable c → M.Choice
  compatible : ∀ w c hc, M.Compat c (would w c hc)
  centered : ∀ w, would w w.1 ⟨w.2.val, w.2.property⟩ = w.2.val

/-- Updating an agent's ability preserves creaturely counterfactuals. -/
def Responses.atWorld {M : CoreChoiceModel.{u,0}} (F : M.Responses)
    (ability : M.World → M.Being → M.Core → Prop) (w : M.World) :
    (M.atWorld ability w).Responses where
  would := F.would
  compatible := F.compatible
  centered := F.centered

/-- The subject can set a core under which P would obtain, given the
counterfactual responses at w. P can depend on the creature's choice. -/
def CanWeaklyActualize (F : M.Responses) (w : M.World) (x : M.Being)
    (P : M.Core → M.Choice → Prop) : Prop :=
  ∃ c, M.CanStrongCore x c ∧ ∃ hc : M.Viable c, P c (F.would w c hc)

theorem guarantee_implies_weak (F : M.Responses) (w : M.World) (x : M.Being)
    (P : M.Core → M.Choice → Prop) (h : M.CanGuarantee x P) :
    M.CanWeaklyActualize F w x P := by
  obtain ⟨c, hs, hc, hall⟩ := h
  exact ⟨c, hs, hc, hall _ (F.compatible w c hc)⟩

theorem weak_implies_possible (F : M.Responses) (w : M.World) (x : M.Being)
    (P : M.Core → M.Choice → Prop) (h : M.CanWeaklyActualize F w x P) :
    M.Possible P := by
  obtain ⟨c, _, hc, hp⟩ := h
  exact ⟨c, _, F.compatible w c hc, hp⟩

/-- A complete world is feasible exactly when its core is in reach and the
counterfactual response at that core matches its free-choice profile. -/
theorem weak_world_iff (F : M.Responses) (w t : M.World) (x : M.Being) :
    M.CanWeaklyActualize F w x (fun c s => c = t.1 ∧ s = t.2.val) ↔
      M.CanStrongCore x t.1 ∧ F.would w t.1 ⟨_, t.2.property⟩ = t.2.val := by
  constructor
  · rintro ⟨c, hs, hc, heq, hr⟩
    subst c
    exact ⟨hs, hr⟩
  · rintro ⟨hs, hr⟩
    exact ⟨t.1, hs, ⟨_, t.2.property⟩, rfl, hr⟩

end CoreChoiceModel

open RichAttributes

/-- Rich attribute data on the actual core/choice world type. The ability
relation can vary by world; the power predicate is computed from it. -/
structure AttributeData (M : CoreChoiceModel.{0,0}) where
  rel : M.World → M.World → Prop
  Exists : M.World → M.Being → Prop
  MaxExc : M.World → M.Being → Prop
  ability : M.World → M.Being → M.Core → Prop
  knows : M.Being → M.World → M.World → Prop
  deon : M.World → M.World → Prop
  Action : Type
  Does : M.Being → M.World → Action → Prop
  Assigned : M.Being → M.World → (M.World → Prop) → Prop := fun _ _ _ => False

variable {M : CoreChoiceModel.{0,0}}

def AttributeData.frame (D : AttributeData M) : RichAttributes.Frame M.Being where
  World := M.World
  rel := D.rel
  Exists := D.Exists
  MaxExc := D.MaxExc
  Omnipotent := fun w x => (M.atWorld D.ability w).Omnipotent x
  knows := D.knows
  deon := D.deon
  Action := D.Action
  Does := D.Does
  Assigned := D.Assigned

/-- Evaluate weak power with the same local ability as the rich frame. -/
def AttributeData.weakAt (D : AttributeData M) (F : M.Responses)
    (w : M.World) (x : M.Being) (P : M.Core → M.Choice → Prop) : Prop :=
  (M.atWorld D.ability w).CanWeaklyActualize (F.atWorld D.ability w) w x P

/-- Compatibility ranges over all worlds of the intervention model. At a
world that sees them all, this agrees with the modal diamond. -/
theorem possible_iff_diamond (D : AttributeData M) (w : M.World)
    (hAll : ∀ v, D.rel w v) (P : M.Core → M.Choice → Prop) :
    M.Possible P ↔ Dia D.frame.toQFrame (fun v => P v.1 v.2.val) w := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (M.possible_iff_exists_world P).1 h
    exact ⟨v, hAll v, hv⟩
  · rintro ⟨v, _, hv⟩
    exact (M.possible_iff_exists_world P).2 ⟨v, hv⟩

/-- One and the same being has the three interpreted attributes at every
accessible world. Only the textual one-way excellence premise is used. -/
theorem S5_possibleGreat_to_joint_attributes (D : AttributeData M)
    (hS : RichAttributes.FrameClass .S5 D.frame)
    (hSA : RichAttributes.SeriousActualism D.frame)
    (hA : AttributeEntailment D.frame) (w : M.World)
    (hp : RichAttributes.PossibleGreat D.frame w) :
    ∃ x, D.Exists w x ∧ ∀ v, D.rel w v →
      D.Exists v x ∧ Omniscient D.frame x v ∧
      (∀ c, M.Viable c → D.ability v x c) ∧ MorallyPerfect D.frame x v := by
  obtain ⟨x, hx, hg⟩ := RichAttributes.S5_PossibleGreat_imp_GreatExists hS hSA w hp
  exact ⟨x, hx, fun v hv => ⟨hSA.1 v x (hg v hv), hA v x (hg v hv)⟩⟩

namespace Example

/-- Two agents and two interventions, each admitting both responses. The
limited agent can strongly actualize only the first intervention. -/
private def setCore (agent lever : Bool) : Bool := agent && lever

def powers : CoreChoiceModel where
  Being := Bool
  Core := Bool
  Choice := Bool
  Compat := fun _ _ => True
  CanStrongCore := fun x c => ∃ lever, setCore x lever = c

private theorem canSet (c : powers.Core) : powers.CanStrongCore true c :=
  ⟨c, by cases c <;> rfl⟩

def world (core choice : Bool) : powers.World := ⟨core, choice, trivial⟩

private def responseChoice (base choice target : Bool) : Bool :=
  if target = base then choice else !choice

private theorem responseChoice_centered (base choice : Bool) :
    responseChoice base choice base = choice := by cases base <;> rfl

/-- The other intervention would elicit the opposite choice. Both choices
are compatible with either intervention. -/
def responses : powers.Responses where
  would := fun w c _ => responseChoice w.1 w.2.val c
  compatible := fun _ _ _ => trivial
  centered := fun w => responseChoice_centered w.1 w.2.val

/-- The three predicates have independent interpretations. Action true is
helping; the ideal worlds require it. The limited agent omits it at the
false-choice worlds. The designated agent helps throughout. -/
def data : AttributeData powers where
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ x => x = true
  ability := fun _ => powers.CanStrongCore
  knows := fun x w v => x = true → v = w
  deon := fun _ v => v.2.val = true
  Action := Bool
  Does := fun x w a => a = true ∧ (x = true ∨ w.2.val = true)
  Assigned := fun x _ p => p = (fun v => x = true ∨ v.2.val = true)

theorem s5 : RichAttributes.FrameClass .S5 data.frame :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem actualism : RichAttributes.SeriousActualism data.frame :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩

theorem serial : DeonticSerial data.frame :=
  fun _ => ⟨world true true, rfl⟩

theorem attributes : AttributeEntailment data.frame := by
  intro w x hx
  change x = true at hx
  subst x
  refine ⟨⟨fun _ => rfl, ?_⟩, fun c _ => canSet c, ?_⟩
  · intro p hp v hv
    exact (hv rfl) ▸ hp
  · refine morallyPerfect_of_constant_action_profile (M := data.frame)
      (x := true) (w := w) serial ?_ ?_
    · intro φ
      induction φ with
      | any A =>
          intro v
          have hD : ∀ (u : powers.World) (a : data.frame.Action),
              data.frame.Does true u a ↔ a = true := by
            intro u a
            constructor
            · rintro ⟨ha, _⟩
              exact ha
            · intro ha
              exact ⟨ha, Or.inl rfl⟩
          constructor
          · rintro ⟨a, ha, hd⟩
            exact ⟨a, ha, (hD w a).2 ((hD v a).1 hd)⟩
          · rintro ⟨a, ha, hd⟩
            exact ⟨a, ha, (hD v a).2 ((hD w a).1 hd)⟩
      | neg φ ih =>
          intro v
          simp [ActFormula.Sat, ih v]
      | conj φ ψ ihφ ihψ =>
          intro v
          simp [ActFormula.Sat, ihφ v, ihψ v]
      | disj φ ψ ihφ ihψ =>
          intro v
          simp [ActFormula.Sat, ihφ v, ihψ v]
    · intro p hp
      change p = (fun v => true = true ∨ v.2.val = true) at hp
      subst p
      exact Or.inl rfl

theorem possibleGreat (w : powers.World) : RichAttributes.PossibleGreat data.frame w :=
  ⟨w, trivial, true, trivial, fun _ _ => rfl⟩

theorem limited_not_omnipotent (w : powers.World) : ¬ data.frame.Omnipotent w false := by
  intro h
  obtain ⟨lever, hlever⟩ := h true ⟨false, trivial⟩
  cases lever <;> exact Bool.noConfusion hlever

theorem limited_misses_duty : ¬ MorallyPerfect data.frame false (world false false) := by
  intro h
  have ho : Obligatory data.frame (world false false)
      (fun v => data.frame.Does false v true) := fun _ hv => ⟨rfl, Or.inr hv⟩
  rcases (does_single_obligation h true ho).2 with hf | hf <;> exact Bool.noConfusion hf

/-- At the false/false world the true response is weakly attainable via the
other core but cannot be guaranteed. The true/false target is possible
but counterfactually infeasible there, even for the omnipotent agent. -/
theorem separation :
    let w := world false false
    data.frame.Omnipotent w true ∧
    data.weakAt responses w true (fun _ s => s = true) ∧
    ¬ (powers.atWorld data.ability w).CanGuarantee true (fun _ s => s = true) ∧
    powers.Possible (fun c s => c = true ∧ s = false) ∧
    ¬ data.weakAt responses w true (fun c s => c = true ∧ s = false) := by
  refine ⟨fun c _ => canSet c, ⟨true, canSet true, ⟨true, trivial⟩, rfl⟩,
    ?_, ⟨true, false, trivial, rfl, rfl⟩, ?_⟩
  · rintro ⟨c, _, _, hall⟩
    exact Bool.noConfusion (hall false trivial)
  · rintro ⟨_, _, _, rfl, h⟩
    exact Bool.noConfusion h

theorem joint_model (w : powers.World) :
    RichAttributes.FrameClass .S5 data.frame ∧
    RichAttributes.SeriousActualism data.frame ∧ AttributeEntailment data.frame ∧
    DeonticSerial data.frame ∧ RichAttributes.PossibleGreat data.frame w ∧
    ∃ x, data.Exists w x ∧ ∀ v, data.rel w v → data.Exists v x ∧
      Omniscient data.frame x v ∧ (∀ c, powers.Viable c → data.ability v x c) ∧
      MorallyPerfect data.frame x v :=
  ⟨s5, actualism, attributes, serial, possibleGreat w,
    S5_possibleGreat_to_joint_attributes data s5 actualism attributes w (possibleGreat w)⟩

end Example
end Plantinga.Modal.Omnipotence
