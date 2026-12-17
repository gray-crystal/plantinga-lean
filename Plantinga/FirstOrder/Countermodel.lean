import Plantinga.FirstOrder.Argument

set_option autoImplicit false

/-!
# An S4 countermodel to the first-order argument

The propositional S4 countermodel `F_rt` has worlds `0, 1` with `0`
seeing `0` and `1`, and `1` seeing itself.  Here we lift it to a
first-order varying-domain model:

* worlds and objects are both `Fin 2`;
* `Exists w x` is `w = x`, so the domain at `0` is `{0}` and at `1` is
  `{1}`;
* the only predicate `E` holds exactly at `(1, 1)`.

At world `0`, `◇∃x□E(x)` holds (at world `1`, object `1` is necessarily
excellent), but `∃x□E(x)` fails at `0`: the only existing object `0` is
not excellent at `0`.  The same model refutes the guarded
(relativized) formula under possibilist quantification.

Consequently the argument is not derivable in S4 and not valid on S4
frames, even with the Barcan axioms and serious actualism.
-/

namespace Plantinga.Modal.FO

abbrev W2 := Fin 2

/-- Reflexive and transitive frame `0 ≤ 1`; domains are singletons. -/
def F_s4 : Frame W2 where
  World := W2
  rel := fun w v => w ≤ v
  Exists := fun w x => w = x

/-- `E` holds only of object `1` at world `1`. -/
def M_s4 : Model F_s4 Unit where
  interp := fun _ w x => w = (1 : W2) ∧ x = (1 : W2)

theorem F_s4_S4 : FrameClass .S4 F_s4 := by
  unfold FrameClass F_s4 Plantinga.Modal.FrameClass
    Plantinga.Modal.Reflexive Plantinga.Modal.Transitive
  decide

theorem M_s4_seriousActualism : SeriousActualism F_s4 M_s4 := by
  intro P w x h
  simp [M_s4] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

/-- The assignment used in the countermodel. -/
def σ0 : Nat → W2 := fun _ => (0 : W2)

theorem PSat_refutes_moaGuarded :
    ¬ PSat F_s4 M_s4 (0 : W2) σ0 moaGuarded := by
  simp [moaGuarded, possibleGreatGuarded, greatExistsGuarded, great,
    PSat, Sat, F_s4, M_s4, excellence, update] <;> decide

theorem PSat_refutes_moaActual :
    ¬ PSat F_s4 M_s4 (0 : W2) σ0 moaActual := by
  simp [moaActual, possibleGreatActual, greatExistsActual,
    PSat, Sat, F_s4, M_s4, excellence, update] <;> decide

theorem ASat_refutes_moaActual :
    ¬ ASat F_s4 M_s4 (0 : W2) σ0 moaActual := by
  simp [moaActual, possibleGreatActual, greatExistsActual,
    ASat, Sat, F_s4, M_s4, excellence, update] <;> decide

/-- S4 does not derive the guarded first-order argument. -/
theorem S4_moaGuarded_not_derivable :
    ¬ QDerivable .S4 [] moaGuarded := by
  intro h
  have hs := QDerivable.sound (S := .S4) (F := F_s4) (M := M_s4)
    F_s4_S4 M_s4_seriousActualism h
  have hsat : PSat F_s4 M_s4 (0 : W2) σ0 moaGuarded :=
    hs (0 : W2) σ0 (by intro ψ hψ; simp at hψ)
  exact PSat_refutes_moaGuarded hsat

/-- S4 does not derive the actualist object-language argument either. -/
theorem S4_moaActual_not_derivable :
    ¬ QDerivable .S4 [] moaActual := by
  intro h
  have hs := QDerivable.sound (S := .S4) (F := F_s4) (M := M_s4)
    F_s4_S4 M_s4_seriousActualism h
  have hsat : PSat F_s4 M_s4 (0 : W2) σ0 moaActual :=
    hs (0 : W2) σ0 (by intro ψ hψ; simp at hψ)
  exact PSat_refutes_moaActual hsat

/-- The actualist formula itself fails on an S4 + serious-actualism model. -/
theorem not_actualist_valid_S4 :
    ¬ ∀ (w : F_s4.World) (σ : Nat → W2), ASat F_s4 M_s4 w σ moaActual := by
  intro h
  exact ASat_refutes_moaActual (h (0 : W2) σ0)

end Plantinga.Modal.FO
