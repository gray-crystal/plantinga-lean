import Plantinga.Modal.ExtHilbert
import Plantinga.Modal.Enumeration

set_option autoImplicit false

/-!
# Canonical models and maximal consistent sets for the extended systems

This file adapts the construction of `Plantinga.Modal.Canonical` to the ten
systems of Part 3.  It builds the canonical model of an extended system
`S : ExtSystem`, proves the truth lemma, and verifies the canonical frame
conditions:

* reflexivity from `T`;
* transitivity from `4`;
* euclideanness from `5`;
* seriality from `D`;
* directedness from `.2`;
* weak connectedness from `.3w`.

The case `GL` is deliberately not covered by `canonical_frameClass`: the
logic `GL` is not canonical, so completeness for `GL` cannot be obtained
from the canonical model.  Soundness and finite countermodels for `GL` are
in `ExtHilbert.lean` and `Extensions.lean`; its completeness is discussed
in `PART3.md`.

The construction is completely elementary and avoids Zorn's lemma by using
the explicit enumeration of formulas from `Plantinga.Modal.Enumeration`:

* A *theory* is a predicate `Theory Atom = Formula Atom → Prop` (we avoid
  `Set` because this toolchain's core library does not provide it).
* `ConsistentSet S T` means no finite list of members of `T` derives `⊥`.
* `MaxConsistent S T` means `T` is consistent and for every `φ`, either
  `φ ∈ T` or `¬φ ∈ T`.
* `extend S T0 n` is the `n`-th stage of a maximal-consistent-set extension
  of a consistent `T0`; at step `n`, if the `n`-th enumerated formula is
  `φ`, we add `φ` when `T ∪ {φ}` is consistent and `¬φ` otherwise.  The
  union `extendUnion S T0` is then maximal consistent.

The canonical frame has maximal consistent sets as worlds and
`w R v ↔ ∀φ, (□φ ∈ w → φ ∈ v)`.  The truth lemma says that in the canonical
model, `w ⊨ φ` iff `φ ∈ w`.

Finally, `complete_ext_of_valid` in `ExtCompleteness.lean` uses these results
to prove semantic completeness for the nine canonical systems.

## Universe restriction

The project's `Frame` structure has `World : Type` (universe `0`), so the
canonical frame can only be a `Frame` when `Atom : Type` (universe `0`).
Accordingly, the canonical-model completeness results are stated for
`Atom : Type` with an `[Enumerable Atom]` instance; the application to the
modal ontological argument uses `Atom = Unit` (and `Nat` also has an
instance).
-/

namespace Plantinga.Modal.Ext

open Classical

/-- A theory (a set of formulas) over a fixed atom type, represented as a
predicate. -/
abbrev Theory (Atom : Type) := Formula Atom → Prop

namespace Theory

variable {Atom : Type}

/-- Inclusion of theories. -/
def Subset (T U : Theory Atom) : Prop := ∀ φ, T φ → U φ

theorem subset_refl (T : Theory Atom) : Subset T T := fun _ h => h

theorem subset_trans {T U V : Theory Atom} (h1 : Subset T U) (h2 : Subset U V) :
    Subset T V := fun φ h => h2 φ (h1 φ h)

/-- `cons T φ` is the theory `T ∪ {φ}`. -/
def cons (T : Theory Atom) (φ : Formula Atom) : Theory Atom :=
  fun ψ => T ψ ∨ ψ = φ

@[simp] theorem cons_apply {T : Theory Atom} {φ ψ : Formula Atom} :
    cons T φ ψ ↔ T ψ ∨ ψ = φ := Iff.rfl

theorem subset_cons (T : Theory Atom) (φ : Formula Atom) :
    Subset T (cons T φ) := fun _ h => Or.inl h

end Theory

/-! ## A list splitting lemma -/

/-- If every member of `Δ` is either in `T` or equal to `φ`, then `Δ` can be
split into a list `Δ₁` of members of `T` and occurrences of `φ`:
`Δ ⊆ Δ₁ ++ [φ]`. -/
theorem exists_sublist_cons {Atom : Type} {T : Theory Atom} {φ : Formula Atom} :
    ∀ (Δ : List (Formula Atom)), (∀ ψ ∈ Δ, T ψ ∨ ψ = φ) →
      ∃ Δ₁ : List (Formula Atom),
        (∀ ψ ∈ Δ₁, T ψ) ∧ (∀ ψ ∈ Δ, ψ ∈ Δ₁ ++ [φ])
  | [], _ => ⟨[], by simp, by simp⟩
  | χ :: Δ, h => by
      obtain ⟨Δ₁, hΔ₁T, hΔ₁sub⟩ :=
        exists_sublist_cons Δ (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
      by_cases hχ : χ = φ
      · subst hχ
        refine ⟨Δ₁, hΔ₁T, ?_⟩
        intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact hΔ₁sub ψ hψ
      · have hχT : T χ := by
          rcases h χ (List.mem_cons_self ..) with hχT | hχφ
          · exact hχT
          · exact absurd hχφ hχ
        refine ⟨χ :: Δ₁, ?_, ?_⟩
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact hχT
          · exact hΔ₁T ψ hψ
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hΔ₁sub ψ hψ)

/-- If every member of `Δ` is in `T` or in `U`, split `Δ` into a sublist of
members of `T` followed by a sublist of members of `U`. -/
theorem exists_sublist_union {Atom : Type} {T U : Theory Atom} :
    ∀ (Δ : List (Formula Atom)), (∀ ψ ∈ Δ, T ψ ∨ U ψ) →
      ∃ Δ₁ Δ₂ : List (Formula Atom),
        (∀ ψ ∈ Δ₁, T ψ) ∧ (∀ ψ ∈ Δ₂, U ψ) ∧
        (∀ ψ ∈ Δ, ψ ∈ Δ₁ ++ Δ₂)
  | [], _ => ⟨[], [], by simp, by simp, by simp⟩
  | χ :: Δ, h => by
      obtain ⟨Δ₁, Δ₂, hT, hU, hsub⟩ :=
        exists_sublist_union (T := T) (U := U) Δ
          (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
      rcases h χ (List.mem_cons_self ..) with hTχ | hUχ
      · refine ⟨χ :: Δ₁, Δ₂, ?_, hU, ?_⟩
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact hTχ
          · exact hT ψ hψ
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub ψ hψ)
      · refine ⟨Δ₁, χ :: Δ₂, hT, ?_, ?_⟩
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact hUχ
          · exact hU ψ hψ
        · intro ψ hψ
          rcases List.mem_cons.1 hψ with rfl | hψ
          · exact List.mem_append_right _ (List.mem_cons_self ..)
          · rcases List.mem_append.1 (hsub ψ hψ) with hmem | hmem
            · exact List.mem_append_left _ hmem
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)

/-! ## Consistent and maximal consistent theories -/

/-- A theory is consistent when no finite list of its members derives `⊥`. -/
def ConsistentSet {Atom : Type} (S : ExtSystem) (T : Theory Atom) : Prop :=
  ∀ Γ : List (Formula Atom),
    (∀ ψ ∈ Γ, T ψ) → ¬ ExtDerivable S Γ (Formula.falsum : Formula Atom)

/-- A maximal consistent theory: consistent, and every formula or its
negation belongs to it. -/
def MaxConsistent {Atom : Type} (S : ExtSystem) (T : Theory Atom) : Prop :=
  ConsistentSet S T ∧ ∀ φ : Formula Atom, T φ ∨ T (Formula.neg φ)

theorem ConsistentSet.subset {S : ExtSystem} {Atom : Type} {T U : Theory Atom}
    (hTU : Theory.Subset T U) (hU : ConsistentSet S U) : ConsistentSet S T :=
  fun Γ hΓ => hU Γ (fun ψ hψ => hTU ψ (hΓ ψ hψ))

/-- A maximal consistent theory is deductively closed. -/
theorem MaxConsistent.derivable_mem {S : ExtSystem} {Atom : Type} {T : Theory Atom}
    (hT : MaxConsistent S T) {Γ : List (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ ψ ∈ Γ, T ψ) (h : ExtDerivable S Γ φ) : T φ := by
  by_cases hφ : T φ
  · exact hφ
  · exfalso
    have hneg : T (Formula.neg φ) := (hT.2 φ).resolve_left hφ
    have hcon : ExtDerivable S (Γ ++ [Formula.neg φ]) (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S (Γ ++ [Formula.neg φ]) φ :=
        ExtDerivable.mono h (fun ψ hψ => List.mem_append_left _ hψ)
      have h2 : ExtDerivable S (Γ ++ [Formula.neg φ]) (Formula.neg φ) :=
        ExtDerivable.hyp (List.mem_append_right _ (List.mem_cons_self ..))
      exact ExtDerivable.mp h2 h1
    have hsub : ∀ ψ ∈ Γ ++ [Formula.neg φ], T ψ := by
      intro ψ hψ
      rcases List.mem_append.1 hψ with hψ | hψ
      · exact hΓ ψ hψ
      · rw [List.mem_singleton] at hψ
        rw [hψ]
        exact hneg
    exact hT.1 (Γ ++ [Formula.neg φ]) hsub hcon

/-- A maximal consistent theory does not contain `⊥`. -/
theorem MaxConsistent.falsum_not_mem {S : ExtSystem} {Atom : Type} {T : Theory Atom}
    (hT : MaxConsistent S T) : ¬ T (Formula.falsum : Formula Atom) := by
  intro hF
  refine hT.1 [Formula.falsum] ?_ (ExtDerivable.hyp (List.mem_cons_self ..))
  intro ψ hψ
  rw [List.mem_singleton] at hψ
  rw [hψ]
  exact hF

/-- If `T` is consistent and `T ∪ {φ}` is inconsistent, then `T ∩ {ψ | □ψ ∈ w}`
is irrelevant: more generally, `T ∪ {¬φ}` is consistent.  This is the key
step showing that the maximal-consistent-set construction can always add
either `φ` or `¬φ`. -/
theorem consistent_cons_neg_of_not_consistent_cons {S : ExtSystem} {Atom : Type} {T : Theory Atom}
    {φ : Formula Atom} (hT : ConsistentSet S T)
    (h : ¬ ConsistentSet S (Theory.cons T φ)) :
    ConsistentSet S (Theory.cons T (Formula.neg φ)) := by
  -- Inconsistency of `T ∪ {φ}` gives a finite `Δ₁ ⊆ T` with `Δ₁ ⊢ ¬φ`.
  have hex : ∃ Δ : List (Formula Atom),
      (∀ ψ ∈ Δ, Theory.cons T φ ψ) ∧ ExtDerivable S Δ (Formula.falsum : Formula Atom) := by
    apply Classical.byContradiction
    intro hnex
    apply h
    intro Δ hΔ hder
    exact hnex ⟨Δ, hΔ, hder⟩
  obtain ⟨Δ, hΔ, hΔder⟩ := hex
  have hΔ' : ∀ ψ ∈ Δ, T ψ ∨ ψ = φ := hΔ
  obtain ⟨Δ₁, hΔ₁T, hΔ₁sub⟩ :=
    exists_sublist_cons (T := T) (φ := φ) Δ hΔ'
  have hΔ₁der : ExtDerivable S Δ₁ (Formula.neg φ) := by
    have h1 : ExtDerivable S (Δ₁ ++ [φ]) (Formula.falsum : Formula Atom) :=
      ExtDerivable.mono hΔder hΔ₁sub
    exact ExtDerivable.append_singleton Δ₁ h1
  -- A derivation of `⊥` from `Γ ⊆ T ∪ {¬φ}` gives `Γ₁ ⊆ T` with `Γ₁ ⊢ ¬¬φ`.
  intro Γ hΓ hΓcon
  have hΓ' : ∀ ψ ∈ Γ, T ψ ∨ ψ = Formula.neg φ := hΓ
  obtain ⟨Γ₁, hΓ₁T, hΓ₁sub⟩ :=
    exists_sublist_cons (T := T) (φ := Formula.neg φ) Γ hΓ'
  have hΓ₁der : ExtDerivable S Γ₁ (Formula.neg (Formula.neg φ)) := by
    have h1 : ExtDerivable S (Γ₁ ++ [Formula.neg φ]) (Formula.falsum : Formula Atom) :=
      ExtDerivable.mono hΓcon hΓ₁sub
    exact ExtDerivable.append_singleton Γ₁ h1
  -- Combine: `Δ₁ ++ Γ₁ ⊆ T` derives `⊥`.
  have hcomb : ExtDerivable S (Δ₁ ++ Γ₁) (Formula.falsum : Formula Atom) := by
    have h1 : ExtDerivable S (Δ₁ ++ Γ₁) (Formula.neg φ) :=
      ExtDerivable.mono hΔ₁der (fun ψ hψ => List.mem_append_left _ hψ)
    have h2 : ExtDerivable S (Δ₁ ++ Γ₁) (Formula.neg (Formula.neg φ)) :=
      ExtDerivable.mono hΓ₁der (fun ψ hψ => List.mem_append_right _ hψ)
    exact ExtDerivable.mp h2 h1
  have hcombT : ∀ ψ ∈ Δ₁ ++ Γ₁, T ψ := by
    intro ψ hψ
    rcases List.mem_append.1 hψ with hψ | hψ
    · exact hΔ₁T ψ hψ
    · exact hΓ₁T ψ hψ
  exact hT (Δ₁ ++ Γ₁) hcombT hcomb

/-! ## Extending a consistent theory to a maximal consistent one -/

/-- One step of the extension, given the `n`-th enumerated formula. -/
noncomputable def extendStep (S : ExtSystem) {Atom : Type} [Enumerable Atom]
    (n : Nat) (T : Theory Atom) : Theory Atom :=
  match Enumerable.decode (α := Formula Atom) n with
  | some φ =>
      if ConsistentSet S (Theory.cons T φ)
      then Theory.cons T φ
      else Theory.cons T (Formula.neg φ)
  | none => T

/-- The first `n` stages of the maximal-consistent-set extension of `T0`. -/
noncomputable def extend (S : ExtSystem) {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) : Nat → Theory Atom :=
  Nat.rec T0 (extendStep S)

theorem extend_zero {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) : extend S T0 0 = T0 := rfl

theorem extend_succ {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) (n : Nat) :
    extend S T0 (n + 1) =
      match Enumerable.decode (α := Formula Atom) n with
      | some φ =>
          if ConsistentSet S (Theory.cons (extend S T0 n) φ)
          then Theory.cons (extend S T0 n) φ
          else Theory.cons (extend S T0 n) (Formula.neg φ)
      | none => extend S T0 n := rfl

/-- Each stage contains the previous one. -/
theorem extend_succ_subset {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) (n : Nat) :
    Theory.Subset (extend S T0 n) (extend S T0 (n + 1)) := by
  rw [extend_succ]
  cases h : Enumerable.decode (α := Formula Atom) n with
  | none => exact Theory.subset_refl _
  | some φ =>
      dsimp only
      by_cases hc : ConsistentSet S (Theory.cons (extend S T0 n) φ)
      · rw [ite_eq_left hc]
        exact Theory.subset_cons _ _
      · rw [ite_eq_right hc]
        exact Theory.subset_cons _ _

/-- Every stage satisfies the base theory. -/
theorem extend_subset {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) : ∀ n : Nat, Theory.Subset T0 (extend S T0 n)
  | 0 => Theory.subset_refl T0
  | n + 1 => Theory.subset_trans (extend_subset T0 n) (extend_succ_subset T0 n)

/-- Monotonicity of the stages in the index. -/
theorem extend_mono_le {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) {n m : Nat} (h : n ≤ m) :
    Theory.Subset (extend S T0 n) (extend S T0 m) := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h
      subst hn
      exact Theory.subset_refl _
  | succ m ih =>
      rcases Nat.lt_or_ge n (m + 1) with hlt | hge
      · exact Theory.subset_trans (ih (Nat.le_of_lt_succ hlt)) (extend_succ_subset T0 m)
      · have hn : n = m + 1 := Nat.le_antisymm h hge
        subst hn
        exact Theory.subset_refl _

/-- Every stage is consistent. -/
theorem extend_consistent {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {T0 : Theory Atom} (hT0 : ConsistentSet S T0) :
    ∀ n : Nat, ConsistentSet S (extend S T0 n)
  | 0 => hT0
  | n + 1 => by
      have ih : ConsistentSet S (extend S T0 n) := extend_consistent hT0 n
      rw [extend_succ]
      cases h : Enumerable.decode (α := Formula Atom) n with
      | none => exact ih
      | some φ =>
          dsimp only
          by_cases hc : ConsistentSet S (Theory.cons (extend S T0 n) φ)
          · rw [ite_eq_left hc]
            exact hc
          · rw [ite_eq_right hc]
            exact consistent_cons_neg_of_not_consistent_cons ih hc

/-- The union of all stages. -/
noncomputable def extendUnion (S : ExtSystem) {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) : Theory Atom :=
  fun φ => ∃ n : Nat, extend S T0 n φ

theorem extendUnion_subset {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) : Theory.Subset T0 (extendUnion S T0) :=
  fun _ hφ => ⟨0, hφ⟩

/-- Every finite list of members of the union lies in a single stage. -/
theorem exists_stage_of_forall_mem {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {T0 : Theory Atom} :
    ∀ (Γ : List (Formula Atom)),
      (∀ ψ ∈ Γ, ∃ n : Nat, extend S T0 n ψ) →
      ∃ N : Nat, ∀ ψ ∈ Γ, extend S T0 N ψ
  | [], _ => ⟨0, by simp⟩
  | χ :: Γ, h => by
      obtain ⟨nχ, hnχ⟩ := h χ (List.mem_cons_self ..)
      obtain ⟨N, hN⟩ :=
        exists_stage_of_forall_mem Γ (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
      refine ⟨max nχ N, ?_⟩
      intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact extend_mono_le T0 (Nat.le_max_left _ _) ψ hnχ
      · exact extend_mono_le T0 (Nat.le_max_right _ _) ψ (hN ψ hψ)

/-- The union of the stages is consistent. -/
theorem extendUnion_consistent {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {T0 : Theory Atom} (hT0 : ConsistentSet S T0) :
    ConsistentSet S (extendUnion S T0) := by
  intro Γ hΓ hder
  obtain ⟨N, hN⟩ := exists_stage_of_forall_mem Γ hΓ
  exact extend_consistent hT0 N Γ hN hder

/-- The union of the stages is maximal: every formula or its negation is in
the union. -/
theorem extendUnion_max {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (T0 : Theory Atom) :
    ∀ φ : Formula Atom, extendUnion S T0 φ ∨ extendUnion S T0 (Formula.neg φ) := by
  intro φ
  -- Consider the stage at which `φ` is enumerated.
  let n : Nat := Enumerable.encode φ
  have hdec : Enumerable.decode (α := Formula Atom) n = some φ :=
    Enumerable.decode_encode φ
  by_cases hc : ConsistentSet S (Theory.cons (extend S T0 n) φ)
  · left
    refine ⟨n + 1, ?_⟩
    rw [extend_succ, hdec]
    dsimp only
    rw [ite_eq_left hc]
    exact Or.inr rfl
  · right
    refine ⟨n + 1, ?_⟩
    rw [extend_succ, hdec]
    dsimp only
    rw [ite_eq_right hc]
    exact Or.inr rfl

/-- The union of the stages is maximal consistent. -/
theorem extendUnion_maxConsistent {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {T0 : Theory Atom} (hT0 : ConsistentSet S T0) :
    MaxConsistent S (extendUnion S T0) :=
  ⟨extendUnion_consistent hT0, extendUnion_max T0⟩

/-- Every consistent theory extends to a maximal consistent one. -/
theorem exists_maxConsistent_of_consistent {S : ExtSystem} {Atom : Type}
    [Enumerable Atom] {T0 : Theory Atom} (hT0 : ConsistentSet S T0) :
    ∃ T : Theory Atom, MaxConsistent S T ∧ Theory.Subset T0 T :=
  ⟨extendUnion S T0, extendUnion_maxConsistent hT0, extendUnion_subset T0⟩

/-! ## The canonical frame and model -/

/-- Worlds of the canonical model are maximal consistent theories. -/
abbrev MCSWorld (S : ExtSystem) (Atom : Type) :=
  { T : Theory Atom // MaxConsistent S T }

/-- The canonical accessibility relation: `w R v` iff every formula
necessitated by `w` belongs to `v`. -/
abbrev MCSRel {Atom : Type} (S : ExtSystem) (w v : MCSWorld S Atom) : Prop :=
  ∀ φ : Formula Atom, w.1 (Formula.box φ) → v.1 φ

/-- The canonical frame. -/
abbrev mcsFrame (S : ExtSystem) (Atom : Type) : Frame :=
  ⟨MCSWorld S Atom, MCSRel S⟩

/-- The canonical model, with the valuation `w ⊨ a` iff `a ∈ w`. -/
abbrev mcsModel (S : ExtSystem) (Atom : Type) : Model (mcsFrame S Atom) Atom :=
  ⟨fun a w => w.1 (Formula.atom a)⟩

/-- If `w` is maximal consistent, `w R v`, and `ψ ∈ v`, then `◇ψ ∈ w`.
This is the standard "diamond" observation used for the frame conditions. -/
theorem diamond_mem_of_rel {S : ExtSystem} {Atom : Type} {w v : MCSWorld S Atom}
    {ψ : Formula Atom}
    (hrel : MCSRel S w v) (hψ : v.1 ψ) : w.1 (Formula.diamond ψ) := by
  by_cases h : w.1 (Formula.diamond ψ)
  · exact h
  · exfalso
    have hneg : w.1 (Formula.neg (Formula.diamond ψ)) := (w.2.2 _).resolve_left h
    -- `¬◇ψ` is definitionally `¬¬□¬ψ`; double negation elimination gives `□¬ψ`.
    have hdne : ExtDerivable S [Formula.neg (Formula.diamond ψ)]
        (Formula.neg (Formula.neg (Formula.box (Formula.neg ψ))) ⟶
          Formula.box (Formula.neg ψ)) :=
      ExtDerivable.lift (ExtDerivable.dne (Formula.box (Formula.neg ψ))) _
    have hbox : w.1 (Formula.box (Formula.neg ψ)) :=
      w.2.derivable_mem (Γ := [Formula.neg (Formula.diamond ψ)]) (by simpa using hneg)
        (ExtDerivable.mp hdne (ExtDerivable.hyp (List.mem_cons_self ..)))
    have hnegv : v.1 (Formula.neg ψ) := hrel (Formula.neg ψ) hbox
    have hbot : ExtDerivable S [Formula.neg ψ, ψ] (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S [Formula.neg ψ, ψ] (Formula.neg ψ) := ExtDerivable.hyp (by simp)
      have h2 : ExtDerivable S [Formula.neg ψ, ψ] ψ := ExtDerivable.hyp (by simp)
      exact ExtDerivable.mp h1 h2
    exact v.2.falsum_not_mem
      (v.2.derivable_mem (Γ := [Formula.neg ψ, ψ]) (by simp [hnegv, hψ]) hbot)

/-- If `w` does not contain `□φ`, there is a successor `v` of `w` with
`φ ∉ v`.  This is the hard direction of the box clause of the truth lemma;
it uses the maximal-consistent-set extension starting from
`{ψ | □ψ ∈ w} ∪ {¬φ}`. -/
theorem exists_rel_of_box_not_mem {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {w : MCSWorld S Atom} {φ : Formula Atom} (hnot : ¬ w.1 (Formula.box φ)) :
    ∃ v : MCSWorld S Atom, MCSRel S w v ∧ ¬ v.1 φ := by
  -- `Δ = {ψ | □ψ ∈ w} ∪ {¬φ}`.
  let Δ : Theory Atom := fun ψ => w.1 (Formula.box ψ) ∨ ψ = Formula.neg φ
  have hΔ : ConsistentSet S Δ := by
    intro Γ hΓ hΓder
    -- Split `Γ ⊆ Δ` into `Γ₁ ⊆ {ψ | □ψ ∈ w}` and a possible final `¬φ`.
    obtain ⟨Γ₁, hΓ₁box, hΓ₁sub⟩ :=
      exists_sublist_cons (T := fun ψ => w.1 (Formula.box ψ)) (φ := Formula.neg φ) Γ hΓ
    have hder1 : ExtDerivable S (Γ₁ ++ [Formula.neg φ]) (Formula.falsum : Formula Atom) :=
      ExtDerivable.mono hΓder hΓ₁sub
    -- From `Γ₁, ¬φ ⊢ ⊥` we get `Γ₁ ⊢ ¬¬φ`, hence `Γ₁ ⊢ φ` by DNE.
    have hder2 : ExtDerivable S Γ₁ (Formula.neg (Formula.neg φ)) :=
      ExtDerivable.append_singleton Γ₁ hder1
    have hder3 : ExtDerivable S Γ₁ φ := by
      have hdne : ExtDerivable S Γ₁ (Formula.neg (Formula.neg φ) ⟶ φ) :=
        ExtDerivable.lift (ExtDerivable.dne φ) _
      exact ExtDerivable.mp hdne hder2
    -- Necessitation for assumptions gives `□Γ₁ ⊢ □φ`.
    have hnec : ExtDerivable S (Γ₁.map (fun ψ => Formula.box ψ)) (Formula.box φ) :=
      ExtDerivable.necessitation hder3
    have hboxmem : ∀ ψ ∈ Γ₁.map (fun χ => Formula.box χ), w.1 ψ := by
      intro ψ hψ
      rw [List.mem_map] at hψ
      obtain ⟨χ, hχ, rfl⟩ := hψ
      exact hΓ₁box χ hχ
    exact hnot (w.2.derivable_mem hboxmem hnec)
  -- Extend `Δ` to a maximal consistent theory.
  obtain ⟨T, hT, hsub⟩ := exists_maxConsistent_of_consistent hΔ
  refine ⟨⟨T, hT⟩, ?_, ?_⟩
  · intro ψ hbox
    exact hsub ψ (Or.inl hbox)
  · change ¬ T φ
    intro hφ
    have hneg : T (Formula.neg φ) := hsub (Formula.neg φ) (Or.inr rfl)
    have hbot : ExtDerivable S [Formula.neg φ, φ] (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S [Formula.neg φ, φ] (Formula.neg φ) := ExtDerivable.hyp (by simp)
      have h2 : ExtDerivable S [Formula.neg φ, φ] φ := ExtDerivable.hyp (by simp)
      exact ExtDerivable.mp h1 h2
    exact hT.1 [Formula.neg φ, φ] (by simp [hneg, hφ]) hbot

/-- If a maximal consistent world contains `◇β`, then it has a successor
which contains `β`.  This is the diamond half of the canonical relation. -/
theorem exists_rel_of_diamond_mem {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    {u : MCSWorld S Atom} {β : Formula Atom}
    (h : u.1 (Formula.diamond β)) :
    ∃ z : MCSWorld S Atom, MCSRel S u z ∧ z.1 β := by
  have hnotbox : ¬ u.1 (Formula.box (Formula.neg β)) := by
    intro hb
    have hder : ExtDerivable S [Formula.diamond β, Formula.box (Formula.neg β)]
        (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S [Formula.diamond β, Formula.box (Formula.neg β)]
          (Formula.diamond β) := ExtDerivable.hyp (by simp)
      have h2 : ExtDerivable S [Formula.diamond β, Formula.box (Formula.neg β)]
          (Formula.box (Formula.neg β)) := ExtDerivable.hyp (by simp)
      exact ExtDerivable.mp h1 h2
    exact u.2.1 [Formula.diamond β, Formula.box (Formula.neg β)] (by simp [h, hb]) hder
  obtain ⟨z, hrel, hnotneg⟩ :=
    exists_rel_of_box_not_mem (S := S) (w := u) (φ := Formula.neg β) hnotbox
  refine ⟨z, hrel, ?_⟩
  rcases z.2.2 β with hβ | hneg
  · exact hβ
  · exact absurd hneg hnotneg

/-! ## The truth lemma -/

/-- Truth lemma: in the canonical model, a formula holds at a maximal
consistent world exactly when it belongs to that world. -/
theorem mcs_truth_lemma {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (w : MCSWorld S Atom) (φ : Formula Atom) :
    Sat (mcsModel S Atom) w φ ↔ w.1 φ := by
  induction φ generalizing w with
  | atom a => rfl
  | falsum =>
      constructor
      · intro h
        exact h.elim
      · intro h
        exact w.2.falsum_not_mem h
  | imp φ ψ ihφ ihψ =>
      simp only [Sat.imp]
      rw [ihφ w, ihψ w]
      constructor
      · intro h
        -- From `φ ∈ w → ψ ∈ w` show `φ → ψ ∈ w`.
        by_cases hφ : w.1 φ
        · have hψ : w.1 ψ := h hφ
          have hder : ExtDerivable S [ψ] (φ ⟶ ψ) :=
            ExtDerivable.imp_of_derivable (ExtDerivable.hyp (List.mem_cons_self ..))
          exact w.2.derivable_mem (Γ := [ψ]) (by simpa using hψ) hder
        · have hneg : w.1 (Formula.neg φ) := (w.2.2 φ).resolve_left hφ
          exact w.2.derivable_mem (Γ := [Formula.neg φ]) (by simpa using hneg)
            (ExtDerivable.imp_of_neg φ ψ)
      · intro h hφ
        -- From `φ ∈ w` and `φ → ψ ∈ w` infer `ψ ∈ w` by modus ponens.
        have h1 : ExtDerivable S [φ, φ ⟶ ψ] (φ ⟶ ψ) := ExtDerivable.hyp (by simp)
        have h2 : ExtDerivable S [φ, φ ⟶ ψ] φ := ExtDerivable.hyp (by simp)
        exact w.2.derivable_mem (Γ := [φ, φ ⟶ ψ]) (by simp [hφ, h])
          (ExtDerivable.mp h1 h2)
  | box φ ih =>
      simp only [Sat.box]
      constructor
      · intro h
        by_cases hbox : w.1 (Formula.box φ)
        · exact hbox
        · exfalso
          obtain ⟨v, hrel, hnot⟩ := exists_rel_of_box_not_mem (S := S) hbox
          exact hnot ((ih v).1 (h v hrel))
      · intro hbox v hrel
        exact (ih v).2 (hrel φ hbox)

/-! ## Canonical frame conditions -/

/-- The canonical frame of any system with `T` is reflexive. -/
theorem canonical_reflexive {S : ExtSystem} {Atom : Type} (hS : extHasT S = true) :
    Reflexive (mcsFrame S Atom) := by
  intro w φ hbox
  have h1 : ExtDerivable S [Formula.box φ]
      (Formula.box φ ⟶ φ) := ExtDerivable.ax (ExtAxiom.T φ hS)
  have h2 : ExtDerivable S [Formula.box φ] φ :=
    ExtDerivable.mp h1 (ExtDerivable.hyp (List.mem_cons_self ..))
  exact w.2.derivable_mem (Γ := [Formula.box φ]) (by simpa using hbox) h2

/-- The canonical frame of any system with `4` is transitive. -/
theorem canonical_transitive {S : ExtSystem} {Atom : Type} (hS : extHas4 S = true) :
    Transitive (mcsFrame S Atom) := by
  intro w v u hwv hvu φ hbox
  have h1 : ExtDerivable S [Formula.box φ]
      (Formula.box φ ⟶ Formula.box (Formula.box φ)) := ExtDerivable.ax (ExtAxiom.Four φ hS)
  have h2 : ExtDerivable S [Formula.box φ] (Formula.box (Formula.box φ)) :=
    ExtDerivable.mp h1 (ExtDerivable.hyp (List.mem_cons_self ..))
  have hboxw : w.1 (Formula.box (Formula.box φ)) :=
    w.2.derivable_mem (Γ := [Formula.box φ]) (by simpa using hbox) h2
  have hboxv : v.1 (Formula.box φ) := hwv (Formula.box φ) hboxw
  exact hvu φ hboxv

/-- The canonical frame of any system with `5` is euclidean. -/
theorem canonical_euclidean {S : ExtSystem} {Atom : Type} (hS : extHas5 S = true) :
    Euclidean (mcsFrame S Atom) := by
  intro w v u hwv hwu φ hboxv
  have hdia : w.1 (Formula.diamond (Formula.box φ)) := diamond_mem_of_rel hwv hboxv
  have h1 : ExtDerivable S [Formula.diamond (Formula.box φ)]
      (Formula.diamond (Formula.box φ) ⟶ Formula.box φ) :=
    ExtDerivable.ax (ExtAxiom.Five φ hS)
  have h2 : ExtDerivable S [Formula.diamond (Formula.box φ)] (Formula.box φ) :=
    ExtDerivable.mp h1 (ExtDerivable.hyp (List.mem_cons_self ..))
  have hboxw : w.1 (Formula.box φ) :=
    w.2.derivable_mem (Γ := [Formula.diamond (Formula.box φ)]) (by simpa using hdia) h2
  exact hwu φ hboxw

/-- The canonical frame of any system with `D` is serial.  This uses the
maximal-consistent-set extension: `{ψ | □ψ ∈ w}` is consistent because `D`
turns `□⊥` into `◇⊥`, contradicting the theorem `□⊤`. -/
theorem canonical_serial {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (hS : extHasD S = true) : Serial (mcsFrame S Atom) := by
  intro w
  let Δ : Theory Atom := fun ψ => w.1 (Formula.box ψ)
  have hΔ : ConsistentSet S Δ := by
    intro Γ hΓ hΓder
    -- `□Γ ⊢ □⊥`.
    have hnec : ExtDerivable S (Γ.map (fun ψ => Formula.box ψ))
        (Formula.box (Formula.falsum : Formula Atom)) :=
      ExtDerivable.necessitation hΓder
    have hboxmem : ∀ ψ ∈ Γ.map (fun χ => Formula.box χ), w.1 ψ := by
      intro ψ hψ
      rw [List.mem_map] at hψ
      obtain ⟨χ, hχ, rfl⟩ := hψ
      exact hΓ χ hχ
    have hboxbot : w.1 (Formula.box (Formula.falsum : Formula Atom)) :=
      w.2.derivable_mem hboxmem hnec
    -- `D` applied to `⊥` gives `◇⊥ = ¬□⊤`.
    have hdia : w.1 (Formula.diamond (Formula.falsum : Formula Atom)) := by
      have h1 : ExtDerivable S [Formula.box (Formula.falsum : Formula Atom)]
          (Formula.box (Formula.falsum : Formula Atom) ⟶
            Formula.diamond (Formula.falsum : Formula Atom)) :=
        ExtDerivable.ax (ExtAxiom.D Formula.falsum hS)
      have h2 : ExtDerivable S [Formula.box (Formula.falsum : Formula Atom)]
          (Formula.diamond (Formula.falsum : Formula Atom)) :=
        ExtDerivable.mp h1 (ExtDerivable.hyp (List.mem_cons_self ..))
      exact w.2.derivable_mem (Γ := [Formula.box (Formula.falsum : Formula Atom)])
        (by simpa using hboxbot) h2
    -- `□⊤` is a theorem.
    have htop : ExtDerivable S [] (Formula.top : Formula Atom) := by
      change ExtDerivable S [] (Formula.falsum ⟶ Formula.falsum)
      exact ExtDerivable.imp_intro (ExtDerivable.hyp (List.mem_cons_self ..))
    have hboxtop : w.1 (Formula.box Formula.top) := by
      have h1 : ExtDerivable S [] (Formula.box Formula.top) := ExtDerivable.nec htop
      exact w.2.derivable_mem (Γ := []) (by simp) h1
    -- `◇⊥` is `□⊤ → ⊥`, so `w` derives `⊥`.
    have hbot : ExtDerivable S
        [Formula.box Formula.top, Formula.diamond (Formula.falsum : Formula Atom)]
        (Formula.falsum : Formula Atom) := by
      have h1 : ExtDerivable S
          [Formula.box Formula.top, Formula.diamond (Formula.falsum : Formula Atom)]
          (Formula.diamond (Formula.falsum : Formula Atom)) := ExtDerivable.hyp (by simp)
      have h2 : ExtDerivable S
          [Formula.box Formula.top, Formula.diamond (Formula.falsum : Formula Atom)]
          (Formula.box Formula.top) := ExtDerivable.hyp (by simp)
      exact ExtDerivable.mp h1 h2
    exact w.2.falsum_not_mem
      (w.2.derivable_mem
        (Γ := [Formula.box Formula.top, Formula.diamond (Formula.falsum : Formula Atom)])
        (by simp [hboxtop, hdia]) hbot)
  obtain ⟨T, hT, hsub⟩ := exists_maxConsistent_of_consistent hΔ
  exact ⟨⟨T, hT⟩, fun φ hbox => hsub φ hbox⟩

/-- The canonical frame of any system with `.2` is directed. -/
theorem canonical_directed {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (hS : extHasDot2 S = true) : Directed (mcsFrame S Atom) := by
  intro w v u hwv hwu
  let Δ : Theory Atom := fun ψ => v.1 (Formula.box ψ) ∨ u.1 (Formula.box ψ)
  have hΔ : ConsistentSet S Δ := by
    intro Γ hΓ hΓder
    obtain ⟨Γv, Γu, hΓv, hΓu, hΓsub⟩ :=
      exists_sublist_union (T := fun ψ => v.1 (Formula.box ψ))
        (U := fun ψ => u.1 (Formula.box ψ)) Γ hΓ
    have hder1 : ExtDerivable S (Γv ++ Γu) (Formula.falsum : Formula Atom) :=
      ExtDerivable.mono hΓder hΓsub
    have hder2 : ExtDerivable S (Γu ++ Γv) (Formula.falsum : Formula Atom) := by
      apply ExtDerivable.mono hder1
      intro ψ hψ
      rcases List.mem_append.1 hψ with hψ | hψ
      · exact List.mem_append_right _ hψ
      · exact List.mem_append_left _ hψ
    let β : Formula Atom := ExtDerivable.impClosure Γu (Formula.falsum : Formula Atom)
    have hβv : ExtDerivable S [] (ExtDerivable.impClosure Γv β) := by
      have hclosure : ExtDerivable S []
          (ExtDerivable.impClosure (Γu ++ Γv) (Formula.falsum : Formula Atom)) :=
        ExtDerivable.impClosure_of (Γu ++ Γv) hder2
      have hEq : ExtDerivable.impClosure (Γu ++ Γv) (Formula.falsum : Formula Atom) =
          ExtDerivable.impClosure Γv β := by
        unfold β
        rw [ExtDerivable.impClosure_append]
      rwa [hEq] at hclosure
    have hboxβv : v.1 (Formula.box β) := by
      have hboxes : ∀ ψ ∈ Γv.map (fun χ => Formula.box χ), v.1 ψ := by
        intro ψ hψ
        rw [List.mem_map] at hψ
        obtain ⟨χ, hχ, rfl⟩ := hψ
        exact hΓv χ hχ
      exact v.2.derivable_mem hboxes (ExtDerivable.box_impClosure Γv hβv)
    have hdia : w.1 (Formula.diamond (Formula.box β)) :=
      diamond_mem_of_rel hwv hboxβv
    have hboxdia : w.1 (Formula.box (Formula.diamond β)) := by
      have hdot2 : w.1 (Dot2 β) := by
        have hax : ExtDerivable S [] (Dot2 β) := ExtDerivable.ax (ExtAxiom.Dot2 β hS)
        exact w.2.derivable_mem (Γ := []) (by simp) hax
      have hmp : ExtDerivable S [Dot2 β, Formula.diamond (Formula.box β)]
          (Formula.box (Formula.diamond β)) := by
        have h1 : ExtDerivable S [Dot2 β, Formula.diamond (Formula.box β)]
            (Formula.diamond (Formula.box β) ⟶ Formula.box (Formula.diamond β)) :=
          ExtDerivable.hyp (by simp [Dot2])
        have h2 : ExtDerivable S [Dot2 β, Formula.diamond (Formula.box β)]
            (Formula.diamond (Formula.box β)) := ExtDerivable.hyp (by simp)
        exact ExtDerivable.mp h1 h2
      exact w.2.derivable_mem (by simp [hdot2, hdia]) hmp
    have hdia_u : u.1 (Formula.diamond β) := hwu (Formula.diamond β) hboxdia
    obtain ⟨z, huz, hβz⟩ := exists_rel_of_diamond_mem (S := S) (u := u) hdia_u
    have hbotz : z.1 (Formula.falsum : Formula Atom) := by
      have hmem : ∀ ψ ∈ β :: Γu, z.1 ψ := by
        intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact hβz
        · exact huz ψ (hΓu ψ hψ)
      exact z.2.derivable_mem hmem (ExtDerivable.derivable_impClosure_self Γu)
    exact z.2.falsum_not_mem hbotz
  obtain ⟨T, hT, hsub⟩ := exists_maxConsistent_of_consistent hΔ
  refine ⟨⟨T, hT⟩, ?_, ?_⟩
  · intro φ hbox
    exact hsub φ (Or.inl hbox)
  · intro φ hbox
    exact hsub φ (Or.inr hbox)

/-- The canonical frame of any system with `.3w` is weakly connected. -/
theorem canonical_weaklyConnected {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (hS : extHasDot3 S = true) : WeaklyConnected (mcsFrame S Atom) := by
  intro w v u hwv hwu
  apply Classical.byContradiction
  intro hnot
  have hne : v ≠ u := fun h => hnot (Or.inl h)
  have hnv : ¬ MCSRel S v u := fun h => hnot (Or.inr (Or.inl h))
  have hnu : ¬ MCSRel S u v := fun h => hnot (Or.inr (Or.inr h))
  have hnv' : ∃ φ, v.1 (Formula.box φ) ∧ ¬ u.1 φ := by
    apply Classical.byContradiction
    intro h
    apply hnv
    intro φ hbox
    apply Classical.byContradiction
    intro hφ
    exact h ⟨φ, hbox, hφ⟩
  have hnu' : ∃ ψ, u.1 (Formula.box ψ) ∧ ¬ v.1 ψ := by
    apply Classical.byContradiction
    intro h
    apply hnu
    intro ψ hbox
    apply Classical.byContradiction
    intro hψ
    exact h ⟨ψ, hbox, hψ⟩
  have hdiff : ∃ χ, v.1 χ ∧ ¬ u.1 χ := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply Subtype.ext
    funext χ
    apply propext
    constructor
    · intro hv
      apply Classical.byContradiction
      intro hu
      exact h ⟨χ, hv, hu⟩
    · intro hu
      apply Classical.byContradiction
      intro hv
      have hnegv : v.1 (Formula.neg χ) := (v.2.2 χ).resolve_left hv
      have hnegu : ¬ u.1 (Formula.neg χ) := by
        intro hneg
        have hder : ExtDerivable S [χ, Formula.neg χ] (Formula.falsum : Formula Atom) := by
          have h1 : ExtDerivable S [χ, Formula.neg χ] χ := ExtDerivable.hyp (by simp)
          have h2 : ExtDerivable S [χ, Formula.neg χ] (Formula.neg χ) :=
            ExtDerivable.hyp (by simp)
          exact ExtDerivable.mp h2 h1
        exact u.2.falsum_not_mem
          (u.2.derivable_mem (Γ := [χ, Formula.neg χ]) (by simp [hu, hneg]) hder)
      exact h ⟨Formula.neg χ, hnegv, hnegu⟩
  obtain ⟨φ, hφbox, hφnot⟩ := hnv'
  obtain ⟨ψ, hψbox, hψnot⟩ := hnu'
  obtain ⟨χ, hχv, hχnot⟩ := hdiff
  let M := mcsModel S Atom
  have hv_boxφ : Sat M v (□φ) := (mcs_truth_lemma v (□φ)).2 hφbox
  have hv_notψ : Sat M v (Formula.neg ψ) :=
    (mcs_truth_lemma v (Formula.neg ψ)).2 ((v.2.2 ψ).resolve_left hψnot)
  have hv_χ : Sat M v χ := (mcs_truth_lemma v χ).2 hχv
  have hu_boxψ : Sat M u (□ψ) := (mcs_truth_lemma u (□ψ)).2 hψbox
  have hu_notφ : Sat M u (Formula.neg φ) :=
    (mcs_truth_lemma u (Formula.neg φ)).2 ((u.2.2 φ).resolve_left hφnot)
  have hu_notχ : Sat M u (Formula.neg χ) :=
    (mcs_truth_lemma u (Formula.neg χ)).2 ((u.2.2 χ).resolve_left hχnot)
  let p : Formula Atom := (□φ) ∧ₘ ((Formula.neg ψ) ∧ₘ χ)
  let q : Formula Atom := (□ψ) ∧ₘ ((Formula.neg φ) ∧ₘ (Formula.neg χ))
  have hpv : Sat M v p := by
    simp only [p, Sat.and]
    exact ⟨hv_boxφ, hv_notψ, hv_χ⟩
  have hqu : Sat M u q := by
    simp only [q, Sat.and]
    exact ⟨hu_boxψ, hu_notφ, hu_notχ⟩
  have hpq : Sat M w ((◇p) ∧ₘ (◇q)) := by
    rw [Sat.and]
    constructor
    · exact (Sat.diamond (F := mcsFrame S Atom) (M := M) (w := w)
        (φ := p)).2 ⟨v, hwv, hpv⟩
    · exact (Sat.diamond (F := mcsFrame S Atom) (M := M) (w := w)
        (φ := q)).2 ⟨u, hwu, hqu⟩
  have hdot3_mem : w.1 (Dot3 p q) := by
    have hax : ExtDerivable S [] (Dot3 p q) := ExtDerivable.ax (ExtAxiom.Dot3 p q hS)
    exact w.2.derivable_mem (Γ := []) (by simp) hax
  have hdot3_sat : Sat M w (Dot3 p q) := (mcs_truth_lemma w (Dot3 p q)).2 hdot3_mem
  have hcons : Sat M w
      ((◇(p ∧ₘ (◇q))) ∨ₘ ((◇(p ∧ₘ q)) ∨ₘ (◇(q ∧ₘ (◇p))))) :=
    hdot3_sat hpq
  simp only [Sat.or] at hcons
  rcases hcons with hcase1 | hcase2
  · rw [Sat.diamond] at hcase1
    rcases hcase1 with ⟨x, hwx, hx⟩
    simp only [Sat.and] at hx
    rcases hx with ⟨hxp, hxdia⟩
    simp only [p, Sat.and] at hxp
    rcases hxp with ⟨hxboxφ, _⟩
    rw [Sat.diamond] at hxdia
    rcases hxdia with ⟨y, hxy, hyq⟩
    simp only [q, Sat.and] at hyq
    rcases hyq with ⟨_, hynegφ, _⟩
    exact hynegφ (hxboxφ y hxy)
  · rcases hcase2 with hcase2a | hcase2b
    · rw [Sat.diamond] at hcase2a
      rcases hcase2a with ⟨x, hwx, hx⟩
      simp only [Sat.and] at hx
      rcases hx with ⟨hxp, hxq⟩
      simp only [p, Sat.and] at hxp
      rcases hxp with ⟨_, _, hxχ⟩
      simp only [q, Sat.and] at hxq
      rcases hxq with ⟨_, _, hxnegχ⟩
      exact hxnegχ hxχ
    · rw [Sat.diamond] at hcase2b
      rcases hcase2b with ⟨x, hwx, hx⟩
      simp only [Sat.and] at hx
      rcases hx with ⟨hxq, hxdia⟩
      simp only [q, Sat.and] at hxq
      rcases hxq with ⟨hxboxψ, _⟩
      rw [Sat.diamond] at hxdia
      rcases hxdia with ⟨y, hxy, hyp⟩
      simp only [p, Sat.and] at hyp
      rcases hyp with ⟨_, hynegψ, _⟩
      exact hynegψ (hxboxψ y hxy)

/-- The canonical frame of `S` belongs to the frame class of `S`, for every
extended system except `GL`. -/
theorem canonical_frameClass {S : ExtSystem} {Atom : Type} [Enumerable Atom]
    (hS : S ≠ .GL) : ExtFrameClass S (mcsFrame S Atom) := by
  cases S with
  | K4 => exact canonical_transitive (S := .K4) (by rfl)
  | K42 => exact ⟨canonical_transitive (S := .K42) (by rfl),
                   canonical_directed (S := .K42) (by rfl)⟩
  | K43 => exact ⟨canonical_transitive (S := .K43) (by rfl),
                   canonical_weaklyConnected (S := .K43) (by rfl)⟩
  | KD => exact canonical_serial (S := .KD) (by rfl)
  | KD4 => exact ⟨canonical_serial (S := .KD4) (by rfl),
                   canonical_transitive (S := .KD4) (by rfl)⟩
  | KD5 => exact ⟨canonical_serial (S := .KD5) (by rfl),
                   canonical_euclidean (S := .KD5) (by rfl)⟩
  | K45 => exact ⟨canonical_transitive (S := .K45) (by rfl),
                   canonical_euclidean (S := .K45) (by rfl)⟩
  | S42 => exact ⟨canonical_reflexive (S := .S42) (by rfl),
                   canonical_transitive (S := .S42) (by rfl),
                   canonical_directed (S := .S42) (by rfl)⟩
  | S43 => exact ⟨canonical_reflexive (S := .S43) (by rfl),
                   canonical_transitive (S := .S43) (by rfl),
                   canonical_weaklyConnected (S := .S43) (by rfl)⟩
  | GL => exact absurd rfl hS

end Plantinga.Modal.Ext
