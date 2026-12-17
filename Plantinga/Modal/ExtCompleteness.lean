import Plantinga.Modal.ExtCanonical

set_option autoImplicit false

/-!
# Completeness for the extended modal systems

This file combines the extended canonical model (`Plantinga.Modal.ExtCanonical`)
with soundness (`Plantinga.Modal.ExtHilbert`) to prove semantic completeness
for the nine canonical systems of Part 3:

```text
K4, K4.2, K4.3, KD, KD4, KD5, K45, S4.2, S4.3.
```

For these systems,

```lean
theorem complete_ext_of_valid {S : ExtSystem} (hS : S ≠ .GL) :
    ExtValid S φ → ExtDerivable S [] φ

theorem extValid_iff_derivable {S : ExtSystem} (hS : S ≠ .GL) :
    ExtValid S φ ↔ ExtDerivable S [] φ
```

`GL` is the one exception.  The canonical frame of `GL` is not conversely
well-founded (in fact `GL` is a standard example of a non-canonical logic),
so the canonical-model argument does not apply.  We still have soundness for
`GL` and finite countermodels; those give syntactic non-derivability of the
false instances, and completeness for `GL` would require a finite-model
property argument.  This is recorded as a boundary in `PART3.md`.

The argument is the same as in `Plantinga.Modal.Completeness`: if `φ` is not
derivable, then `{¬φ}` is consistent and extends to a maximal consistent set;
the truth lemma refutes `φ` in the canonical model, whose frame belongs to the
appropriate frame class.
-/

namespace Plantinga.Modal.Ext

/-- Semantic completeness for the nine canonical extended systems: every
formula valid in the frame class of `S` is derivable in the Hilbert system
for `S`. -/
theorem complete_ext_of_valid {Atom : Type} [Enumerable Atom] {S : ExtSystem}
    (hS : S ≠ .GL) {φ : Formula Atom} (h : ExtValid S φ) :
    ExtDerivable S [] φ := by
  apply Classical.byContradiction
  intro hnd
  -- `{¬φ}` is consistent.
  have hcons : ConsistentSet S (fun ψ : Formula Atom => ψ = Formula.neg φ) := by
    intro Γ hΓ hder
    have hsub : ∀ ψ ∈ Γ, ψ ∈ [Formula.neg φ] := by
      intro ψ hψ
      have hψ' : ψ = Formula.neg φ := hΓ ψ hψ
      rw [hψ']
      exact List.mem_cons_self ..
    have h1 : ExtDerivable S [Formula.neg φ] (Formula.falsum : Formula Atom) :=
      ExtDerivable.mono hder hsub
    have h2 : ExtDerivable S [] (Formula.neg (Formula.neg φ)) :=
      ExtDerivable.imp_intro h1
    have h3 : ExtDerivable S [] (Formula.neg (Formula.neg φ) ⟶ φ) :=
      ExtDerivable.dne φ
    exact hnd (ExtDerivable.mp h3 h2)
  -- Extend it to a maximal consistent theory.
  obtain ⟨T, hT, hsub⟩ := exists_maxConsistent_of_consistent hcons
  let w : MCSWorld S Atom := ⟨T, hT⟩
  have hneg : T (Formula.neg φ) := hsub (Formula.neg φ) rfl
  have hφnot : ¬ T φ := by
    intro hφ
    have hbot : ExtDerivable S [Formula.neg φ, φ] (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S [Formula.neg φ, φ] (Formula.neg φ) :=
        ExtDerivable.hyp (by simp)
      have h2 : ExtDerivable S [Formula.neg φ, φ] φ := ExtDerivable.hyp (by simp)
      exact ExtDerivable.mp h1 h2
    exact hT.1 [Formula.neg φ, φ] (by simp [hneg, hφ]) hbot
  -- The truth lemma refutes `φ` at `w`.
  have hnotsat : ¬ Sat (mcsModel S Atom) w φ := by
    rw [mcs_truth_lemma w φ]
    exact hφnot
  -- The canonical frame is in the frame class of `S`.
  have hvalid : Sat (mcsModel S Atom) w φ :=
    h (mcsFrame S Atom) (canonical_frameClass (S := S) (Atom := Atom) hS)
      (mcsModel S Atom) w
  exact hnotsat hvalid

/-- Validity and derivability coincide for the nine canonical extended
systems. -/
theorem extValid_iff_derivable {Atom : Type} [Enumerable Atom] {S : ExtSystem}
    (hS : S ≠ .GL) {φ : Formula Atom} :
    ExtValid S φ ↔ ExtDerivable S [] φ :=
  ⟨complete_ext_of_valid hS,
    fun h F hF M w => ExtDerivable.sound h F hF M w (by intro ψ hψ; simp at hψ)⟩

/-! ## Per-system corollaries -/

theorem complete_S42 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .S42 φ → ExtDerivable .S42 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_S43 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .S43 φ → ExtDerivable .S43 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_K4 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .K4 φ → ExtDerivable .K4 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_K42 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .K42 φ → ExtDerivable .K42 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_K43 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .K43 φ → ExtDerivable .K43 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_KD {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .KD φ → ExtDerivable .KD [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_KD4 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .KD4 φ → ExtDerivable .KD4 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_KD5 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .KD5 φ → ExtDerivable .KD5 [] φ :=
  complete_ext_of_valid (by decide)

theorem complete_K45 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ExtValid .K45 φ → ExtDerivable .K45 [] φ :=
  complete_ext_of_valid (by decide)

/-! ## Validity/derivability for each system -/

theorem extValid_iff_derivable_S42 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .S42 φ ↔ ExtDerivable .S42 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_S43 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .S43 φ ↔ ExtDerivable .S43 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_K4 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .K4 φ ↔ ExtDerivable .K4 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_K42 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .K42 φ ↔ ExtDerivable .K42 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_K43 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .K43 φ ↔ ExtDerivable .K43 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_KD {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .KD φ ↔ ExtDerivable .KD [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_KD4 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .KD4 φ ↔ ExtDerivable .KD4 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_KD5 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .KD5 φ ↔ ExtDerivable .KD5 [] φ :=
  extValid_iff_derivable (by decide)

theorem extValid_iff_derivable_K45 {Atom : Type} [Enumerable Atom]
    {φ : Formula Atom} : ExtValid .K45 φ ↔ ExtDerivable .K45 [] φ :=
  extValid_iff_derivable (by decide)

/-! ## Soundness gives syntactic non-derivability -/

/-- If a formula is not valid in a system, then it is not derivable there.
This is the contrapositive of soundness; it applies to `GL` as well. -/
theorem not_derivable_of_not_valid {Atom : Type} {S : ExtSystem}
    {φ : Formula Atom} (h : ¬ ExtValid S φ) : ¬ ExtDerivable S [] φ := by
  intro hd
  apply h
  intro F hF M w
  exact ExtDerivable.sound hd F hF M w (by intro ψ hψ; simp at hψ)

theorem S42_MOA_not_derivable :
    ¬ ExtDerivable .S42 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_S42_MOA

theorem S43_MOA_not_derivable :
    ¬ ExtDerivable .S43 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_S43_MOA

theorem K4_MOA_not_derivable :
    ¬ ExtDerivable .K4 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_K4_MOA

theorem K42_MOA_not_derivable :
    ¬ ExtDerivable .K42 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_K42_MOA

theorem K43_MOA_not_derivable :
    ¬ ExtDerivable .K43 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_K43_MOA

theorem KD_MOA_not_derivable :
    ¬ ExtDerivable .KD [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_KD_MOA

theorem KD4_MOA_not_derivable :
    ¬ ExtDerivable .KD4 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_KD4_MOA

theorem K45_MOA_not_derivable :
    ¬ ExtDerivable .K45 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_K45_MOA

theorem KD5_MOA_not_derivable :
    ¬ ExtDerivable .KD5 [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_KD5_MOA

theorem GL_MOA_not_derivable :
    ¬ ExtDerivable .GL [] (MOA (G0 : Formula Unit)) :=
  not_derivable_of_not_valid not_valid_GL_MOA

/-! ## The positive `MOABox` instances, now as theorems -/

theorem K45_MOABox_derivable {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : ExtDerivable .K45 [] (MOABox G) :=
  complete_ext_of_valid (by decide) (valid_K45_MOABox G)

theorem KD5_MOABox_derivable {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : ExtDerivable .KD5 [] (MOABox G) :=
  complete_ext_of_valid (by decide) (valid_KD5_MOABox G)

end Plantinga.Modal.Ext
