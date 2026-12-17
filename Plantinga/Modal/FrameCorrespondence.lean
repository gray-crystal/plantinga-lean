import Plantinga.Modal.Frames

set_option autoImplicit false

/-!
# Frame correspondence for the characteristic modal axioms

`Frames.lean` proves the easy half of the standard correspondence results:
each characteristic axiom is valid on every frame satisfying the matching
frame condition.  This module proves the converse half for a single frame
`F`: if the axiom schema is valid on `F` (true at every world in every model
based on `F`, for every formula), then `F` satisfies the frame condition.

The results are:

| schema | formula | frame condition |
| --- | --- | --- |
| `T` | `□φ → φ` | `Reflexive F` |
| `4` | `□φ → □□φ` | `Transitive F` |
| `5` | `◇φ → □◇φ` | `Euclidean F` |
| `5′` | `◇□φ → □φ` | `Euclidean F` |
| `B` | `φ → □◇φ` | `Symmetric F` |
| `B′` | `◇□φ → φ` | `Symmetric F` |
| `D` | `□φ → ◇φ` | `Serial F` |

The dual forms `5′` and `B′` are the ones actually used as axioms in
`Hilbert.lean`; we show that they are valid on exactly the same frames as
their standard counterparts.

## How the converse arguments work

To refute the schema on a frame that fails the frame condition, we exhibit a
failing pair of worlds and a single valuation of one propositional atom `p`.
The general proofs therefore assume `[Inhabited Atom]` so that an atom is
available; `D` needs no atom and is proved for an arbitrary atom type.

* `T`: if `¬ w R w`, take `p` true everywhere *except* `w`.  Every successor of
  `w` satisfies `p`, so `w ⊨ □p`, while `w ⊭ p`; hence `T` fails at `w`.
* `4`: if `w R v`, `v R u`, and `¬ w R u`, take `p` true everywhere *except*
  `u`.  No successor of `w` is `u`, so `w ⊨ □p`.  But `v` sees `u`, where `p`
  fails, so `v ⊭ □p` and hence `w ⊭ □□p`.
* `5`: if `w R v`, `w R u`, and `¬ v R u`, take `p` true exactly at worlds
  *not* accessible from `v`.  Then `u` satisfies `p`, so `w ⊨ ◇p`; but `v` has
  no accessible `p`-world, so `v ⊭ ◇p` and `w ⊭ □◇p`.
* `5′`: under the same failure of euclideanness, take `p` true exactly at
  worlds accessible from `v`.  Then `v ⊨ □p`, so `w ⊨ ◇□p`; but `u ⊨ ¬p`, so
  `w ⊭ □p`.
* `B`: if `w R v` and `¬ v R w`, take `p` true only at `w`.  Then `w ⊨ p`, but
  `v` sees no `p`-world (since `v` does not see `w`), so `v ⊭ ◇p` and hence
  `w ⊭ □◇p`.
* `B′`: under the same failure of symmetry, take `p` true everywhere *except*
  `w`.  Then `w ⊭ p`; but `v` sees no `p`-failing world, so `v ⊨ □p` and
  `w ⊨ ◇□p`.
* `D`: if `w` has no successor, take `φ = ⊤`: `w ⊨ □⊤` vacuously, while
  `w ⊭ ◇⊤` because no successor exists.  The countervaluation uses no atom at
  all.

The `[Inhabited Atom]` hypothesis is genuinely needed for `T`: if `Atom` is
empty then every formula is atom-free, and on the non-reflexive two-world
frame with arrows `w → v` and `v → v` every atom-free formula has the same
truth value at `w` and `v`; hence `□φ` and `φ` agree at `w`, so `T` is valid
on that frame even though it is not reflexive.  Having an atom available is
also convenient for the other countervaluations above.

At the end of the file we give explicit finite countermodels over
`Atom = Unit` as sanity checks.
-/

namespace Plantinga.Modal

universe u

/-- A formula is *valid on a single frame* `F` when it is true at every world
of every model based on `F`.  This is the frame-level analogue of `ValidOn`,
which takes a class of frames. -/
def ValidOnFrame {Atom : Type u} (F : Frame) (φ : Formula Atom) : Prop :=
  ∀ (M : Model F Atom) (w : F.World), Sat M w φ

/-! ## The axiom schemas as frame-level validity predicates -/

/-- The `T` schema `□φ → φ` is valid on the frame `F`. -/
def TValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (□φ ⟶ φ)

/-- The `4` schema `□φ → □□φ` is valid on the frame `F`. -/
def FourValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (□φ ⟶ □□φ)

/-- The standard `5` schema `◇φ → □◇φ` is valid on the frame `F`. -/
def FiveValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (◇φ ⟶ □◇φ)

/-- The dual `5′` schema `◇□φ → □φ` used in `Hilbert.lean` is valid on `F`. -/
def FiveDualValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (◇□φ ⟶ □φ)

/-- The standard `B` schema `φ → □◇φ` is valid on the frame `F`. -/
def BValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (φ ⟶ □◇φ)

/-- The dual `B′` schema `◇□φ → φ` used in `Hilbert.lean` is valid on `F`. -/
def BDualValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (◇□φ ⟶ φ)

/-- The `D` schema `□φ → ◇φ` is valid on the frame `F`. -/
def DValid {Atom : Type u} (F : Frame) : Prop :=
  ∀ φ : Formula Atom, ValidOnFrame F (□φ ⟶ ◇φ)

/-! ## Easy directions

These are immediate from the soundness lemmas in `Frames.lean`. -/

theorem TValid_of_reflexive {Atom : Type u} {F : Frame} (hF : Reflexive F) :
    TValid (Atom := Atom) F :=
  fun φ => valid_T φ F hF

theorem fourValid_of_transitive {Atom : Type u} {F : Frame}
    (hF : Transitive F) : FourValid (Atom := Atom) F :=
  fun φ => valid_four φ F hF

theorem fiveValid_of_euclidean {Atom : Type u} {F : Frame} (hF : Euclidean F) :
    FiveValid (Atom := Atom) F :=
  fun φ => valid_five φ F hF

theorem fiveDualValid_of_euclidean {Atom : Type u} {F : Frame}
    (hF : Euclidean F) : FiveDualValid (Atom := Atom) F :=
  fun φ => valid_five_dual φ F hF

theorem BValid_of_symmetric {Atom : Type u} {F : Frame} (hF : Symmetric F) :
    BValid (Atom := Atom) F :=
  fun φ => valid_B φ F hF

theorem BDualValid_of_symmetric {Atom : Type u} {F : Frame}
    (hF : Symmetric F) : BDualValid (Atom := Atom) F :=
  fun φ => valid_B_dual φ F hF

theorem DValid_of_serial {Atom : Type u} {F : Frame} (hF : Serial F) :
    DValid (Atom := Atom) F :=
  fun φ => valid_D φ F hF

/-! ## Converse directions

For each schema we prove that validity on `F` forces the frame condition.
The countervaluations are described in the module docstring and repeated in
the comments on the individual theorems.
-/

/-- `T` valid on `F` implies `F` is reflexive.

Countervaluation: if `¬ w R w`, let an atom `p` be true at every world except
`w`.  Then `w ⊨ □p` (no successor of `w` is `w`) but `w ⊭ p`. -/
theorem reflexive_of_TValid {Atom : Type u} [Inhabited Atom] {F : Frame}
    (h : TValid (Atom := Atom) F) : Reflexive F := by
  intro w
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => x ≠ w⟩
  have hT := h (Formula.atom a)
  have hfailed : ¬ Sat M w (□(Formula.atom a) ⟶ Formula.atom a) := by
    intro himp
    have hbox : Sat M w (□(Formula.atom a)) := by
      intro v hv
      show v ≠ w
      intro hvw
      exact hnot (hvw ▸ hv)
    have hp : Sat M w (Formula.atom a) := himp hbox
    exact hp rfl
  exact hfailed (hT M w)

/-- `4` valid on `F` implies `F` is transitive.

Countervaluation: if `w R v`, `v R u`, and `¬ w R u`, let an atom `p` be true
at every world except `u`.  Then `w ⊨ □p` (no successor of `w` is `u`), while
`v ⊭ □p` (because `v R u` and `u ⊭ p`), so `w ⊭ □□p`. -/
theorem transitive_of_fourValid {Atom : Type u} [Inhabited Atom] {F : Frame}
    (h : FourValid (Atom := Atom) F) : Transitive F := by
  intro w v u hwv hvu
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => x ≠ u⟩
  have h4 := h (Formula.atom a)
  have hfailed : ¬ Sat M w (□(Formula.atom a) ⟶ □□(Formula.atom a)) := by
    intro himp
    have hbox : Sat M w (□(Formula.atom a)) := by
      intro x hwx
      show x ≠ u
      intro hxu
      exact hnot (hxu ▸ hwx)
    have hboxbox : Sat M w (□□(Formula.atom a)) := himp hbox
    have hvbox : Sat M v (□(Formula.atom a)) := hboxbox v hwv
    have hu : Sat M u (Formula.atom a) := hvbox u hvu
    exact hu rfl
  exact hfailed (h4 M w)

/-- `5` valid on `F` implies `F` is euclidean.

Countervaluation: if `w R v`, `w R u`, and `¬ v R u`, let an atom `p` be true
exactly at worlds not accessible from `v`.  Then `u ⊨ p`, so `w ⊨ ◇p`; while
`v ⊨ □¬p`, so `v ⊭ ◇p` and hence `w ⊭ □◇p`. -/
theorem euclidean_of_fiveValid {Atom : Type u} [Inhabited Atom] {F : Frame}
    (h : FiveValid (Atom := Atom) F) : Euclidean F := by
  intro w v u hwv hwu
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => ¬ F.rel v x⟩
  have h5 := h (Formula.atom a)
  have hfailed : ¬ Sat M w (◇(Formula.atom a) ⟶ □◇(Formula.atom a)) := by
    intro himp
    have hdia : Sat M w (◇(Formula.atom a)) := by
      refine (Sat.diamond (F := F) (M := M) (w := w)
        (φ := Formula.atom a)).2 ?_
      exact ⟨u, hwu, hnot⟩
    have hboxdia : Sat M w (□◇(Formula.atom a)) := himp hdia
    have hvdia : Sat M v (◇(Formula.atom a)) := hboxdia v hwv
    rcases (Sat.diamond (F := F) (M := M) (w := v)
        (φ := Formula.atom a)).1 hvdia with ⟨z, hvz, hz⟩
    exact hz hvz
  exact hfailed (h5 M w)

/-- The dual `5′` valid on `F` implies `F` is euclidean.

Countervaluation: if `w R v`, `w R u`, and `¬ v R u`, let an atom `p` be true
exactly at worlds accessible from `v`.  Then `v ⊨ □p`, so `w ⊨ ◇□p`; while
`u ⊨ ¬p`, so `w ⊭ □p`. -/
theorem euclidean_of_fiveDualValid {Atom : Type u} [Inhabited Atom]
    {F : Frame} (h : FiveDualValid (Atom := Atom) F) : Euclidean F := by
  intro w v u hwv hwu
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => F.rel v x⟩
  have h5 := h (Formula.atom a)
  have hfailed : ¬ Sat M w (◇□(Formula.atom a) ⟶ □(Formula.atom a)) := by
    intro himp
    have hdia : Sat M w (◇□(Formula.atom a)) := by
      refine (Sat.diamond (F := F) (M := M) (w := w)
        (φ := □(Formula.atom a))).2 ?_
      refine ⟨v, hwv, ?_⟩
      intro z hvz
      exact hvz
    have hbox : Sat M w (□(Formula.atom a)) := himp hdia
    have hu : Sat M u (Formula.atom a) := hbox u hwu
    exact hnot hu
  exact hfailed (h5 M w)

/-- `B` valid on `F` implies `F` is symmetric.

Countervaluation: if `w R v` and `¬ v R w`, let an atom `p` be true only at
`w`.  Then `w ⊨ p`; but `v` sees no world satisfying `p` (it does not see
`w`), so `v ⊭ ◇p` and hence `w ⊭ □◇p`. -/
theorem symmetric_of_BValid {Atom : Type u} [Inhabited Atom] {F : Frame}
    (h : BValid (Atom := Atom) F) : Symmetric F := by
  intro w v hwv
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => x = w⟩
  have hB := h (Formula.atom a)
  have hfailed : ¬ Sat M w (Formula.atom a ⟶ □◇(Formula.atom a)) := by
    intro himp
    have hp : Sat M w (Formula.atom a) := rfl
    have hboxdia : Sat M w (□◇(Formula.atom a)) := himp hp
    have hvdia : Sat M v (◇(Formula.atom a)) := hboxdia v hwv
    rcases (Sat.diamond (F := F) (M := M) (w := v)
        (φ := Formula.atom a)).1 hvdia with ⟨z, hvz, hz⟩
    exact hnot (hz ▸ hvz)
  exact hfailed (hB M w)

/-- The dual `B′` valid on `F` implies `F` is symmetric.

Countervaluation: if `w R v` and `¬ v R w`, let an atom `p` be true at every
world except `w`.  Then `w ⊭ p`; while `v` sees no world falsifying `p` (it
does not see `w`), so `v ⊨ □p` and `w ⊨ ◇□p`. -/
theorem symmetric_of_BDualValid {Atom : Type u} [Inhabited Atom] {F : Frame}
    (h : BDualValid (Atom := Atom) F) : Symmetric F := by
  intro w v hwv
  apply Classical.byContradiction
  intro hnot
  let a : Atom := default
  let M : Model F Atom := ⟨fun _ x => x ≠ w⟩
  have hB := h (Formula.atom a)
  have hfailed : ¬ Sat M w (◇□(Formula.atom a) ⟶ Formula.atom a) := by
    intro himp
    have hdia : Sat M w (◇□(Formula.atom a)) := by
      refine (Sat.diamond (F := F) (M := M) (w := w)
        (φ := □(Formula.atom a))).2 ?_
      refine ⟨v, hwv, ?_⟩
      intro z hvz
      show z ≠ w
      intro hzw
      exact hnot (hzw ▸ hvz)
    have hp : Sat M w (Formula.atom a) := himp hdia
    exact hp rfl
  exact hfailed (hB M w)

/-- `D` valid on `F` implies `F` is serial.

Countervaluation: if `w` has no successor, `w ⊨ □⊤` vacuously, while
`w ⊭ ◇⊤` because there is no successor at all.  No atom is needed; this works
for any atom type. -/
theorem serial_of_DValid {Atom : Type u} {F : Frame}
    (h : DValid (Atom := Atom) F) : Serial F := by
  intro w
  apply Classical.byContradiction
  intro hnot
  let M : Model F Atom := ⟨fun _ _ => False⟩
  have hD := h Formula.top
  have hfailed : ¬ Sat M w (□Formula.top ⟶ ◇Formula.top) := by
    intro himp
    have hbox : Sat M w (□Formula.top) := by
      intro v _
      exact Sat.top
    have hdia : Sat M w (◇Formula.top) := himp hbox
    rcases (Sat.diamond (F := F) (M := M) (w := w)
        (φ := Formula.top)).1 hdia with ⟨v, hwv, _⟩
    exact hnot ⟨v, hwv⟩
  exact hfailed (hD M w)

/-! ## The correspondence biconditionals -/

theorem TValid_iff_reflexive {Atom : Type u} [Inhabited Atom] (F : Frame) :
    TValid (Atom := Atom) F ↔ Reflexive F :=
  ⟨reflexive_of_TValid, TValid_of_reflexive⟩

theorem fourValid_iff_transitive {Atom : Type u} [Inhabited Atom] (F : Frame) :
    FourValid (Atom := Atom) F ↔ Transitive F :=
  ⟨transitive_of_fourValid, fourValid_of_transitive⟩

theorem fiveValid_iff_euclidean {Atom : Type u} [Inhabited Atom] (F : Frame) :
    FiveValid (Atom := Atom) F ↔ Euclidean F :=
  ⟨euclidean_of_fiveValid, fiveValid_of_euclidean⟩

theorem fiveDualValid_iff_euclidean {Atom : Type u} [Inhabited Atom]
    (F : Frame) : FiveDualValid (Atom := Atom) F ↔ Euclidean F :=
  ⟨euclidean_of_fiveDualValid, fiveDualValid_of_euclidean⟩

theorem BValid_iff_symmetric {Atom : Type u} [Inhabited Atom] (F : Frame) :
    BValid (Atom := Atom) F ↔ Symmetric F :=
  ⟨symmetric_of_BValid, BValid_of_symmetric⟩

theorem BDualValid_iff_symmetric {Atom : Type u} [Inhabited Atom]
    (F : Frame) : BDualValid (Atom := Atom) F ↔ Symmetric F :=
  ⟨symmetric_of_BDualValid, BDualValid_of_symmetric⟩

theorem DValid_iff_serial {Atom : Type u} (F : Frame) :
    DValid (Atom := Atom) F ↔ Serial F :=
  ⟨serial_of_DValid, DValid_of_serial⟩

/-- The standard `5` and its dual `5′` are valid on exactly the same frames. -/
theorem fiveValid_iff_fiveDualValid {Atom : Type u} [Inhabited Atom]
    (F : Frame) :
    FiveValid (Atom := Atom) F ↔ FiveDualValid (Atom := Atom) F :=
  (fiveValid_iff_euclidean F).trans (fiveDualValid_iff_euclidean F).symm

/-- The standard `B` and its dual `B′` are valid on exactly the same frames. -/
theorem BValid_iff_BDualValid {Atom : Type u} [Inhabited Atom] (F : Frame) :
    BValid (Atom := Atom) F ↔ BDualValid (Atom := Atom) F :=
  (BValid_iff_symmetric F).trans (BDualValid_iff_symmetric F).symm

/-! ## Concrete finite countermodels (sanity checks)

These specialize the general countervaluations to `Atom = Unit` and small
finite frames.  They are not needed for the correspondence theorems, but they
make each failure explicit and check that the general proofs have no hidden
assumptions.
-/

section ConcreteCountermodels

/-- The one-world frame with no arrows.  It is neither reflexive nor serial. -/
abbrev Fc_irreflexive : Frame := ⟨Unit, fun _ _ => False⟩

theorem Fc_irreflexive_not_reflexive : ¬ Reflexive Fc_irreflexive := by
  simp [Reflexive, Fc_irreflexive]

/-- The atom is false everywhere. -/
def Mc_irreflexive : Model Fc_irreflexive Unit := ⟨fun _ _ => False⟩

/-- `T` fails at the only world: `□p` holds vacuously and `p` is false. -/
theorem Mc_irreflexive_refutes_T :
    ¬ Sat Mc_irreflexive () (□(Formula.atom ()) ⟶ Formula.atom ()) := by
  simp [Sat, Fc_irreflexive, Mc_irreflexive]

/-- `D` fails at the only world: `□⊤` holds vacuously and `◇⊤` fails because
there is no successor. -/
theorem Mc_irreflexive_refutes_D :
    ¬ Sat Mc_irreflexive () (□Formula.top ⟶ ◇Formula.top) := by
  simp [Sat, Fc_irreflexive, Mc_irreflexive]

/-- The three-world frame `0 → 1 → 2` (and no other arrows).  It is not
transitive, since `0 → 1` and `1 → 2` but not `0 → 2`. -/
abbrev Fc_nontransitive : Frame :=
  ⟨Fin 3, fun w v => (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 2)⟩

theorem Fc_nontransitive_not_transitive : ¬ Transitive Fc_nontransitive := by
  intro h
  have h01 : Fc_nontransitive.rel 0 1 := by decide
  have h12 : Fc_nontransitive.rel 1 2 := by decide
  have h02 : Fc_nontransitive.rel 0 2 := h h01 h12
  exact absurd h02 (by decide)

/-- The atom is true everywhere except at `2`. -/
def Mc_nontransitive : Model Fc_nontransitive Unit :=
  ⟨fun _ x => x ≠ (2 : Fin 3)⟩

/-- `4` fails at `0`: `□p` holds at `0` (its only successor is `1`), but
`1 ⊭ □p` because `1` sees `2`, where `p` fails; hence `0 ⊭ □□p`. -/
theorem Mc_nontransitive_refutes_four :
    ¬ Sat Mc_nontransitive (0 : Fin 3)
      (□(Formula.atom ()) ⟶ □□(Formula.atom ())) := by
  simp [Sat, Fc_nontransitive, Mc_nontransitive] <;> decide

/-- The three-world frame in which `0` sees `1` and `2` and `1`, `2` see
nothing.  It is not euclidean: `0 → 1`, `0 → 2`, but not `1 → 2`. -/
abbrev Fc_noneuclidean : Frame :=
  ⟨Fin 3, fun w v => w = 0 ∧ (v = 1 ∨ v = 2)⟩

theorem Fc_noneuclidean_not_euclidean : ¬ Euclidean Fc_noneuclidean := by
  intro h
  have h01 : Fc_noneuclidean.rel 0 1 := by decide
  have h02 : Fc_noneuclidean.rel 0 2 := by decide
  have h12 : Fc_noneuclidean.rel 1 2 := h h01 h02
  exact absurd h12 (by decide)

/-- For the standard `5` schema: the atom is true exactly at worlds not
accessible from `1`.  Since `1` has no successors it is true everywhere, but
`1` has no accessible `p`-world; at `0` we have `◇p` (via `1`) and `¬◇p` at
`1`, so `□◇p` fails. -/
def Mc_noneuclidean_five : Model Fc_noneuclidean Unit :=
  ⟨fun _ x => ¬ Fc_noneuclidean.rel 1 x⟩

theorem Mc_noneuclidean_five_refutes_five :
    ¬ Sat Mc_noneuclidean_five (0 : Fin 3)
      (◇(Formula.atom ()) ⟶ □◇(Formula.atom ())) := by
  simp [Sat, Fc_noneuclidean, Mc_noneuclidean_five] <;> decide

/-- For the dual `5′` schema: the atom is true exactly at worlds accessible
from `1` (here, nowhere).  At `0`, `◇□p` holds via `1` (which has no
successors and hence satisfies `□p` vacuously), but `□p` fails at `0` since
`0` sees `1`, where `p` is false. -/
def Mc_noneuclidean_fiveDual : Model Fc_noneuclidean Unit :=
  ⟨fun _ x => Fc_noneuclidean.rel 1 x⟩

theorem Mc_noneuclidean_fiveDual_refutes_fiveDual :
    ¬ Sat Mc_noneuclidean_fiveDual (0 : Fin 3)
      (◇□(Formula.atom ()) ⟶ □(Formula.atom ())) := by
  simp [Sat, Fc_noneuclidean, Mc_noneuclidean_fiveDual] <;> decide

/-- The two-world frame `0 → 1` only.  It is not symmetric because `1` does
not see `0`. -/
abbrev Fc_nonsymmetric : Frame :=
  ⟨Fin 2, fun w v => w = 0 ∧ v = 1⟩

theorem Fc_nonsymmetric_not_symmetric : ¬ Symmetric Fc_nonsymmetric := by
  intro h
  have h01 : Fc_nonsymmetric.rel 0 1 := by decide
  have h10 : Fc_nonsymmetric.rel 1 0 := h h01
  exact absurd h10 (by decide)

/-- For the standard `B` schema: the atom is true only at `0`.  Then `p` holds
at `0`, but `0` sees `1` and `1` has no successors, so `1 ⊭ ◇p` and `0 ⊭ □◇p`. -/
def Mc_nonsymmetric_B : Model Fc_nonsymmetric Unit :=
  ⟨fun _ x => x = (0 : Fin 2)⟩

theorem Mc_nonsymmetric_B_refutes_B :
    ¬ Sat Mc_nonsymmetric_B (0 : Fin 2)
      (Formula.atom () ⟶ □◇(Formula.atom ())) := by
  simp [Sat, Fc_nonsymmetric, Mc_nonsymmetric_B] <;> decide

/-- For the dual `B′` schema: the atom is true everywhere except at `0`.  At
`0` we have `◇□p` via `1` (which has no successors and hence satisfies `□p`
vacuously), while `p` fails at `0`. -/
def Mc_nonsymmetric_BDual : Model Fc_nonsymmetric Unit :=
  ⟨fun _ x => x ≠ (0 : Fin 2)⟩

theorem Mc_nonsymmetric_BDual_refutes_BDual :
    ¬ Sat Mc_nonsymmetric_BDual (0 : Fin 2)
      (◇□(Formula.atom ()) ⟶ Formula.atom ()) := by
  simp [Sat, Fc_nonsymmetric, Mc_nonsymmetric_BDual] <;> decide

end ConcreteCountermodels

end Plantinga.Modal
