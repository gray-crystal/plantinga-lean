import Plantinga.Modal.Quantified

set_option autoImplicit false

namespace Plantinga.Modal.TextualGreatness
open Plantinga.Modal

section TextualReading
universe u
variable {Being : Type u} (M : QFrame Being)

/-- God, Freedom, and Evil (30) and The Nature of Necessity (34),
with greatness primitive. -/
def GreatEntailsBoxExc (Great : M.World → Being → Prop) : Prop :=
  ∀ w x, Great w x → MaxGreat M w x

def Instantiated (Great : M.World → Being → Prop) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ Great w x

/-- Even symmetry suffices for the actual-excellence conclusion. -/
theorem possibleGreat_to_actualExcellence
    (Great : M.World → Being → Prop) (hText : GreatEntailsBoxExc M Great)
    (hSym : ∀ {w v}, M.rel w v → M.rel v w) (hSA : SeriousActualism M)
    (w : M.World) (h : Dia M (Instantiated M Great) w) : ActualExcellent M w := by
  rcases h with ⟨v, hwv, x, _, hg⟩
  have he := hText v x hg w (hSym hwv)
  exact ⟨x, hSA w x he, he⟩

/-- In S5 the same witness exists and is excellent at every accessible world. -/
theorem possibleGreat_to_necessaryExcellence
    (Great : M.World → Being → Prop) (hText : GreatEntailsBoxExc M Great)
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w : M.World) (h : Dia M (Instantiated M Great) w) :
    ∃ x, ∀ z, M.rel w z → M.Exists z x ∧ M.MaxExc z x := by
  rcases h with ⟨v, hwv, x, _, hg⟩
  refine ⟨x, ?_⟩
  intro z hwz
  have he := hText v x hg z (hS5.2.2 (hS5.2.1 hwv) hwz)
  exact ⟨hSA z x he, he⟩

/-- GFE (31) has boxes on both sides. On the accessible S5 component
it suffices to ascribe all three attributes to the same witness. -/
theorem necessary_attributes_of_box_entailment
    (Great Know Power Good : M.World → Being → Prop)
    (hGreat : GreatEntailsBoxExc M Great)
    (h31 : ∀ w x, MaxGreat M w x →
      Box M (fun v => Know v x ∧ Power v x ∧ Good v x) w)
    (hS : QFrameClass .S5 M) (hSA : SeriousActualism M)
    (w : M.World) (hp : Dia M (Instantiated M Great) w) :
    ∃ x, ∀ v, M.rel w v → M.Exists v x ∧ Know v x ∧ Power v x ∧ Good v x := by
  obtain ⟨x, hx⟩ := possibleGreat_to_necessaryExcellence M Great hGreat hS hSA w hp
  have hg : MaxGreat M w x := fun v hv => (hx v hv).2
  exact ⟨x, fun v hv => ⟨(hx v hv).1, h31 w x hg v hv⟩⟩

/-- All worlds are mutually accessible, and every being is excellent everywhere. -/
def twoWorlds : QFrame Unit where
  World := Bool
  rel := fun _ _ => True
  Exists := fun _ _ => True
  MaxExc := fun _ _ => True

def primitiveGreat (w : twoWorlds.World) (_ : Unit) : Prop := w = true

/-- The one-way textual premise allows primitive greatness to vary by world. -/
theorem primitiveGreat_countermodel :
    QFrameClass .S5 twoWorlds ∧ SeriousActualism twoWorlds ∧
    GreatEntailsBoxExc twoWorlds primitiveGreat ∧
    Dia twoWorlds (Instantiated twoWorlds primitiveGreat) false ∧
    ¬ Instantiated twoWorlds primitiveGreat false := by
  refine ⟨?_, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    ⟨true, trivial, (), trivial, rfl⟩, ?_⟩
  · exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  · rintro ⟨_, _, h⟩
    exact Bool.noConfusion h
end TextualReading

end Plantinga.Modal.TextualGreatness
