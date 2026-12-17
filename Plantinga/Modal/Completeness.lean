import Plantinga.Modal.Canonical

set_option autoImplicit false

/-!
# Semantic completeness of the nine normal modal systems

This file combines the canonical model (`Plantinga.Modal.Canonical`) with
soundness (`Plantinga.Modal.Hilbert`) to prove semantic completeness:

```lean
theorem complete_of_valid {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} : ValidIn S φ → Derivable S [] φ

theorem validIn_iff_derivable {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} : ValidIn S φ ↔ Derivable S [] φ
```

The theorem holds uniformly for all nine systems `K, T, B, KB, S4, K5, KD45,
S5, KB4` (with `S` an arbitrary element of `System`), and the per-system
corollaries below record this explicitly.

## Assumptions and scope

* `Atom : Type` (universe `0`).  This restriction comes from the project's
  `Frame` structure, whose `World` field lives in `Type`; the canonical frame
  has maximal consistent sets of formulas as worlds.  The application to the
  modal ontological argument uses `Atom = Unit` (and `Nat` also has an
  `Enumerable` instance).
* `[Enumerable Atom]`: an injection of the atoms into `Nat`.  This is used
  only to enumerate formulas and build maximal consistent sets without
  Zorn's lemma.  Instances are provided in `Plantinga.Modal.Enumeration` for
  `Unit`, `Nat`, `Bool`, `Empty`, and for `Formula Atom` whenever `Atom` is
  enumerable.

No Mathlib, no unfinished proofs, and no custom axioms are used.

## Proof outline

Suppose `φ` is not derivable from the empty context in `S`.  Then `{¬φ}` is
consistent (otherwise `⊢ ¬¬φ`, and double negation elimination would give
`⊢ φ`).  Extend `{¬φ}` to a maximal consistent set `w`.  In the canonical
model, the truth lemma gives `w ⊨ φ ↔ φ ∈ w`; since `¬φ ∈ w`, we have
`w ⊭ φ`.  The canonical frame belongs to the frame class of `S` (the frame
conditions follow from the corresponding axioms), so `φ` is not valid in
`S`.  Contraposition yields completeness.
-/

namespace Plantinga.Modal

/-- Semantic completeness: every formula valid in the frame class of `S` is
derivable in the Hilbert system for `S`.

The proof is by contraposition using the canonical model: a nonderivable
formula is refuted at a maximal consistent world of the canonical frame. -/
theorem complete_of_valid {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} (h : ValidIn S φ) : Derivable S [] φ := by
  apply Classical.byContradiction
  intro hnd
  -- Step 1: `{¬φ}` is consistent, otherwise `⊢ ¬¬φ` and hence `⊢ φ`.
  have hcons : ConsistentSet S (fun ψ : Formula Atom => ψ = Formula.neg φ) := by
    intro Γ hΓ hder
    have hsub : ∀ ψ ∈ Γ, ψ ∈ [Formula.neg φ] := by
      intro ψ hψ
      have hψ' : ψ = Formula.neg φ := hΓ ψ hψ
      rw [hψ']
      exact List.mem_cons_self ..
    have h1 : Derivable S [Formula.neg φ] (Formula.falsum : Formula Atom) :=
      Derivable.mono hder hsub
    have h2 : Derivable S [] (Formula.neg (Formula.neg φ)) := Derivable.imp_intro h1
    have h3 : Derivable S [] (Formula.neg (Formula.neg φ) ⟶ φ) := Derivable.dne φ
    exact hnd (Derivable.mp h3 h2)
  -- Step 2: extend `{¬φ}` to a maximal consistent theory `T`.
  obtain ⟨T, hT, hsub⟩ := exists_maxConsistent_of_consistent hcons
  let w : MCSWorld S Atom := ⟨T, hT⟩
  have hneg : T (Formula.neg φ) := hsub (Formula.neg φ) rfl
  have hφnot : ¬ T φ := by
    intro hφ
    have hbot : Derivable S [Formula.neg φ, φ] (Formula.falsum : Formula Atom) := by
      have h1 : Derivable S [Formula.neg φ, φ] (Formula.neg φ) := Derivable.hyp (by simp)
      have h2 : Derivable S [Formula.neg φ, φ] φ := Derivable.hyp (by simp)
      exact Derivable.mp h1 h2
    exact hT.1 [Formula.neg φ, φ] (by simp [hneg, hφ]) hbot
  -- Step 3: the truth lemma refutes `φ` at `w` in the canonical model.
  have hnotsat : ¬ Sat (mcsModel S Atom) w φ := by
    rw [mcs_truth_lemma w φ]
    exact hφnot
  -- Step 4: the canonical frame is in the frame class of `S`, so validity of
  -- `φ` would force `φ` to hold at `w`, a contradiction.
  have hvalid : Sat (mcsModel S Atom) w φ :=
    h (mcsFrame S Atom) (canonical_frameClass (S := S) (Atom := Atom))
      (mcsModel S Atom) w
  exact hnotsat hvalid

/-- Soundness and completeness together: for all nine systems, validity in
the frame class is equivalent to derivability in the Hilbert system. -/
theorem validIn_iff_derivable {Atom : Type} [Enumerable Atom] {S : System}
    {φ : Formula Atom} : ValidIn S φ ↔ Derivable S [] φ :=
  ⟨complete_of_valid,
    fun h F hF M w => Derivable.sound h F hF M w (by intro ψ hψ; simp at hψ)⟩

/-! ## Completeness for each of the nine systems

The uniform theorem `complete_of_valid` already covers every `S : System`.
These corollaries make the individual systems explicit. -/

theorem complete_K {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .K φ → Derivable .K [] φ := fun h => complete_of_valid h

theorem complete_T {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .T φ → Derivable .T [] φ := fun h => complete_of_valid h

theorem complete_B {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .B φ → Derivable .B [] φ := fun h => complete_of_valid h

theorem complete_KB {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .KB φ → Derivable .KB [] φ := fun h => complete_of_valid h

theorem complete_S4 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .S4 φ → Derivable .S4 [] φ := fun h => complete_of_valid h

theorem complete_K5 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .K5 φ → Derivable .K5 [] φ := fun h => complete_of_valid h

theorem complete_KD45 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .KD45 φ → Derivable .KD45 [] φ := fun h => complete_of_valid h

theorem complete_S5 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .S5 φ → Derivable .S5 [] φ := fun h => complete_of_valid h

theorem complete_KB4 {Atom : Type} [Enumerable Atom] (φ : Formula Atom) :
    ValidIn .KB4 φ → Derivable .KB4 [] φ := fun h => complete_of_valid h

/-! ## The biconditional for each system -/

theorem validIn_iff_derivable_K {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .K φ ↔ Derivable .K [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_T {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .T φ ↔ Derivable .T [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_B {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .B φ ↔ Derivable .B [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_KB {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .KB φ ↔ Derivable .KB [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_S4 {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .S4 φ ↔ Derivable .S4 [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_K5 {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .K5 φ ↔ Derivable .K5 [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_KD45 {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .KD45 φ ↔ Derivable .KD45 [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_S5 {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .S5 φ ↔ Derivable .S5 [] φ := validIn_iff_derivable

theorem validIn_iff_derivable_KB4 {Atom : Type} [Enumerable Atom] {φ : Formula Atom} :
    ValidIn .KB4 φ ↔ Derivable .KB4 [] φ := validIn_iff_derivable

/-! ## Application to the modal ontological argument -/

/-- The semantic S5 ontological argument, transported to a Hilbert derivation
of its formula form by completeness.  Here `Atom = Unit`, which has an
`Enumerable` instance. -/
theorem S5_MOA_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .S5 [] (MOA G) :=
  complete_of_valid (valid_S5_MOA G)

/-- The necessity-conclusion form of the argument, transported to a Hilbert
derivation by completeness. -/
theorem S5_MOABox_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .S5 [] (MOABox G) :=
  complete_of_valid (valid_S5_MOABox G)

/-- With a single atom `G0`, the formula form of the argument is valid in S5
exactly when it is derivable in the Hilbert system for S5. -/
theorem S5_MOA_G0_iff : ValidIn .S5 (MOA (G0 : Formula Unit)) ↔
    Derivable .S5 [] (MOA G0) :=
  validIn_iff_derivable

/-! ## Completeness applied to the propositional comparison table

The semantic results of `Plantinga.Modal.Propositional` can now be converted
into syntactic derivations.  These corollaries are not needed for the
completeness theorem itself; they illustrate that the Hilbert system really
does derive every formula that the semantic analysis of the argument marks as
valid. -/

theorem KB_MOA_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .KB [] (MOA G) :=
  complete_of_valid (valid_KB_MOA G)

theorem B_MOA_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .B [] (MOA G) :=
  complete_of_valid (valid_B_MOA G)

theorem B_MOABox_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .B [] (MOABox G) :=
  complete_of_valid (valid_B_MOABox G)

theorem K5_MOABox_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .K5 [] (MOABox G) :=
  complete_of_valid (valid_K5_MOABox G)

theorem KD45_MOABox_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .KD45 [] (MOABox G) :=
  complete_of_valid (valid_KD45_MOABox G)

theorem KB4_MOA_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .KB4 [] (MOA G) :=
  complete_of_valid (valid_KB4_MOA G)

theorem KB4_MOABox_derivable_from_valid {Atom : Type} [Enumerable Atom]
    (G : Formula Atom) : Derivable .KB4 [] (MOABox G) :=
  complete_of_valid (valid_KB4_MOABox G)

end Plantinga.Modal
