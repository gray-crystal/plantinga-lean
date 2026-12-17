import Plantinga.Modal.Frames

set_option autoImplicit false

/-!
# The first-order core of Plantinga's argument

This file uses a semantic embedding of quantified modal logic.  A
`QFrame` supplies:

* a type of worlds and an accessibility relation;
* a type of possible objects `Being`;
* an existence predicate `Exists : World → Being → Prop`;
* a predicate `MaxExc : World → Being → Prop` for maximal excellence
  (traditionally analyzed as omnipotence, omniscience, and moral
  perfection; its internal analysis is irrelevant to the validity of
  the argument).

Quantifiers range over objects that exist at the world of evaluation:
`GreatExists M w := ∃ x, M.Exists w x ∧ MaxGreat M w x`.  This is the
actualist reading of the quantifier.

`SeriousActualism M` says that an object has a property in a world
only if it exists in that world.  This is Plantinga's own assumption:
"a being has no properties at all ... in a world in which it does not
exist."  Under this assumption, `MaxGreat` (maximal excellence in
every accessible world) entails existence in every accessible world.
-/

namespace Plantinga.Modal

universe u

/-- A first-order Kripke frame with an existence predicate and a
predicate for maximal excellence. -/
structure QFrame (Being : Type u) where
  World : Type
  rel : World → World → Prop
  Exists : World → Being → Prop
  MaxExc : World → Being → Prop

/-- Lift a propositional frame condition to a first-order frame. -/
def QFrameClass {Being : Type u} (S : System) (M : QFrame Being) : Prop :=
  FrameClass S { World := M.World, rel := M.rel }

/-- Serious actualism: no properties of non-existent objects. -/
def SeriousActualism {Being : Type u} (M : QFrame Being) : Prop :=
  ∀ w x, M.MaxExc w x → M.Exists w x

/-- Constant-domain (possibilist) semantics: every object exists at
every world. -/
def ConstantDomain {Being : Type u} (M : QFrame Being) : Prop :=
  ∀ w x, M.Exists w x

/-- The box modality on world-predicates. -/
def Box {Being : Type u} (M : QFrame Being) (P : M.World → Prop) :
    M.World → Prop :=
  fun w => ∀ v, M.rel w v → P v

/-- The diamond modality on world-predicates. -/
def Dia {Being : Type u} (M : QFrame Being) (P : M.World → Prop) :
    M.World → Prop :=
  fun w => ∃ v, M.rel w v ∧ P v

/-- Maximal greatness at a world: maximal excellence in every
accessible world. -/
def MaxGreat {Being : Type u} (M : QFrame Being) (w : M.World)
    (x : Being) : Prop :=
  Box M (fun v => M.MaxExc v x) w

/-- A maximally great being exists at a world. -/
def GreatExists {Being : Type u} (M : QFrame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ MaxGreat M w x

/-- Possibly, a maximally great being exists at the actual world. -/
def PossibleGreat {Being : Type u} (M : QFrame Being) (w : M.World) : Prop :=
  Dia M (GreatExists M) w

/-- A maximally excellent being actually exists. -/
def ActualExcellent {Being : Type u} (M : QFrame Being) (w : M.World) : Prop :=
  ∃ x, M.Exists w x ∧ M.MaxExc w x

/-! ## Basic lemmas -/

/-- Under serious actualism, `MaxGreat` is equivalent to its
"strong" form, which explicitly includes existence in every accessible
world. -/
theorem maxGreat_iff_strong {Being : Type u} {M : QFrame Being}
    (hSA : SeriousActualism M) (w : M.World) (x : Being) :
    MaxGreat M w x ↔
      ∀ v, M.rel w v → M.Exists v x ∧ M.MaxExc v x := by
  constructor
  · intro h v hv
    exact ⟨hSA v x (h v hv), h v hv⟩
  · intro h v hv
    exact (h v hv).2

/-- Under serious actualism, maximal greatness implies existence in
every accessible world. -/
theorem maxGreat_implies_existence {Being : Type u} {M : QFrame Being}
    (hSA : SeriousActualism M)
    {w : M.World} {x : Being} (hMG : MaxGreat M w x) :
    ∀ v, M.rel w v → M.Exists v x ∧ M.MaxExc v x :=
  (maxGreat_iff_strong hSA w x).1 hMG

/-! ## The S5 argument -/

/-- In an S5 frame with serious actualism, possible maximal greatness
entails actual maximal greatness. -/
theorem S5_PossibleGreat_imp_GreatExists {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hsym : ∀ {w v}, M.rel w v → M.rel v w := hS5.2.1
  have htrans : ∀ {w v u}, M.rel w v → M.rel v u → M.rel w u := hS5.2.2
  have hExw : M.Exists w0 x :=
    hSA w0 x (hMGv w0 (hsym hwv))
  have hMGw : MaxGreat M w0 x := by
    intro u hw0u
    exact hMGv u (htrans (hsym hwv) hw0u)
  exact ⟨x, hExw, hMGw⟩

/-- In an S5 frame with serious actualism, possible maximal greatness
entails the actual existence of a maximally excellent being. -/
theorem S5_PossibleGreat_imp_ActualExcellent {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → ActualExcellent M w0 := by
  intro h
  rcases S5_PossibleGreat_imp_GreatExists hS5 hSA w0 h with
    ⟨x, hExw, hMGw⟩
  exact ⟨x, hExw, hMGw w0 (hS5.1 w0)⟩

/-- In `S5`, `GreatExists` is "box-stable": if it holds at a world, it
holds at every accessible world.  This is the modal content of the
necessity premise. -/
theorem S5_GreatExists_imp_box {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) :
    ∀ w, GreatExists M w → Box M (GreatExists M) w := by
  intro w hG v hwv
  rcases hG with ⟨x, _hExw, hMGw⟩
  have hExv : M.Exists v x := hSA v x (hMGw v hwv)
  have hMGv : MaxGreat M v x := by
    intro u hvu
    exact hMGw u (hS5.2.2 hwv hvu)
  exact ⟨x, hExv, hMGv⟩

/-- The SEP-style necessity premise `□(G → □G)` is a theorem of S5
for `G = GreatExists`, assuming serious actualism. -/
theorem S5_necessity_premise {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) :
    ∀ w, Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w := by
  intro w v _ hGv
  exact S5_GreatExists_imp_box hS5 hSA v hGv

/-- The SEP-style argument, with the necessity premise taken as an
explicit premise.  In S5 this premise is redundant, by
`S5_necessity_premise`. -/
theorem S5_MOA_from_necessity {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (w0 : M.World) :
    PossibleGreat M w0 →
    Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0 →
    GreatExists M w0 := by
  intro hP hN
  rcases hP with ⟨v, hwv, hGv⟩
  have hBox : Box M (GreatExists M) v := hN v hwv hGv
  exact hBox w0 (hS5.2.1 hwv)

/-! ## Comparison with `B` and with constant domains -/

/-- In `B` (reflexive and symmetric frames), the bare possibility
premise does not suffice; but with the necessity premise it does. -/
theorem B_MOA_from_necessity {Being : Type u} {M : QFrame Being}
    (hB : QFrameClass .B M) (w0 : M.World) :
    PossibleGreat M w0 →
    Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0 →
    GreatExists M w0 := by
  intro hP hN
  rcases hP with ⟨v, hwv, hGv⟩
  have hBox : Box M (GreatExists M) v := hN v hwv hGv
  exact hBox w0 (hB.2 hwv)

/-- In `B`, with the necessity premise, one also gets necessary
existence. -/
theorem B_MOABox_from_necessity {Being : Type u} {M : QFrame Being}
    (hB : QFrameClass .B M) (w0 : M.World) :
    PossibleGreat M w0 →
    Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0 →
    Box M (GreatExists M) w0 := by
  intro hP hN
  rcases hP with ⟨v, hwv, hGv⟩
  have hBox : Box M (GreatExists M) v := hN v hwv hGv
  have hG0 : GreatExists M w0 := hBox w0 (hB.2 hwv)
  exact hN w0 (hB.1 w0) hG0

/-- In `B`, actual maximal greatness entails actual maximal excellence
(by reflexivity). -/
theorem B_GreatExists_imp_ActualExcellent {Being : Type u} {M : QFrame Being}
    (hB : QFrameClass .B M) (w0 : M.World) :
    GreatExists M w0 → ActualExcellent M w0 := by
  intro h
  rcases h with ⟨x, hExw, hMGw⟩
  exact ⟨x, hExw, hMGw w0 (hB.1 w0)⟩

/-- In `B` with serious actualism, the bare possibility premise already
entails actual maximal excellence, although it does not entail actual
maximal greatness. -/
theorem B_PossibleGreat_imp_ActualExcellent {Being : Type u} {M : QFrame Being}
    (hB : QFrameClass .B M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → ActualExcellent M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hMaxExc : M.MaxExc w0 x := hMGv w0 (hB.2 hwv)
  exact ⟨x, hSA w0 x hMaxExc, hMaxExc⟩

/-- In `K5` with a constant domain, the bare possibility premise
suffices for maximal greatness (though not for actual excellence,
because reflexivity is absent). -/
theorem K5_PossibleGreat_imp_GreatExists {Being : Type u} {M : QFrame Being}
    (hK5 : QFrameClass .K5 M) (hCD : ConstantDomain M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hExw : M.Exists w0 x := hCD w0 x
  have hMGw : MaxGreat M w0 x := by
    intro u hw0u
    exact hMGv u (hK5 hwv hw0u)
  exact ⟨x, hExw, hMGw⟩

/-- The same for `KD45` with a constant domain. -/
theorem KD45_PossibleGreat_imp_GreatExists {Being : Type u} {M : QFrame Being}
    (hKD45 : QFrameClass .KD45 M) (hCD : ConstantDomain M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hExw : M.Exists w0 x := hCD w0 x
  have hMGw : MaxGreat M w0 x := by
    intro u hw0u
    exact hMGv u (hKD45.2.2 hwv hw0u)
  exact ⟨x, hExw, hMGw⟩

/-! ## The role of reflexivity in the first-order S5 theorem

The `GreatExists` half of the S5 theorem does not invoke the T axiom:
symmetry and transitivity suffice.  This is a *local* omission of
reflexivity, not a frame in which reflexivity is absent where the argument
applies: in `KB4`, a possible witness `w0 R v` yields `v R w0` by symmetry
and then `w0 R w0` by transitivity.  Hence any world at which the premise
`◇G` holds is already locally reflexive in `KB4`.

With serious actualism, the `ActualExcellent` corollary can be proved using
symmetry alone (already in `KB`), because a possible witness `w0 R v` gives
`v R w0`; it does not need `w0 R w0` at all. -/

/-- In a `KB4` frame, any world from which another world is accessible is
itself reflexive: symmetry and transitivity turn `w R v` into `w R w`. -/
theorem KB4_possible_world_refl {Being : Type u} {M : QFrame Being}
    (hKB4 : QFrameClass .KB4 M) {w v : M.World} (hwv : M.rel w v) :
    M.rel w w :=
  hKB4.2 hwv (hKB4.1 hwv)

/-- Every world accessible from a world in a `KB4` frame is itself
reflexive. -/
theorem KB4_accessible_world_refl {Being : Type u} {M : QFrame Being}
    (hKB4 : QFrameClass .KB4 M) {w v : M.World} (hwv : M.rel w v) :
    M.rel v v :=
  hKB4.2 (hKB4.1 hwv) hwv

/-- The first-order collapse `PossibleGreat → GreatExists` already holds
in `KB4` (symmetric and transitive frames).  The proof does not use the T
axiom; note, however, that `◇G` gives `w0 R v` and therefore `w0 R w0` by
symmetry and transitivity (`KB4_possible_world_refl`), so reflexivity is
locally available at the evaluation world. -/
theorem KB4_PossibleGreat_imp_GreatExists {Being : Type u} {M : QFrame Being}
    (hKB4 : QFrameClass .KB4 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → GreatExists M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hExw : M.Exists w0 x :=
    hSA w0 x (hMGv w0 (hKB4.1 hwv))
  have hMGw : MaxGreat M w0 x := by
    intro u hw0u
    exact hMGv u (hKB4.2 (hKB4.1 hwv) hw0u)
  exact ⟨x, hExw, hMGw⟩

/-- The actual-excellence corollary uses only symmetry, so it holds
already in `KB` (symmetric frames without reflexivity). -/
theorem KB_PossibleGreat_imp_ActualExcellent {Being : Type u} {M : QFrame Being}
    (hKB : QFrameClass .KB M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 → ActualExcellent M w0 := by
  intro h
  rcases h with ⟨v, hwv, x, _hExv, hMGv⟩
  have hMaxExc : M.MaxExc w0 x := hMGv w0 (hKB hwv)
  exact ⟨x, hSA w0 x hMaxExc, hMaxExc⟩

/-! ## The necessity premise in `S4` -/

/-- `GreatExists` is box-stable in `S4` as well: the proof only uses
transitivity and serious actualism.  Thus the necessity premise
`G → □G` is already available in S4; S4 fails the argument at the
possibility-to-actuality collapse, not at the necessity premise. -/
theorem S4_GreatExists_imp_box {Being : Type u} {M : QFrame Being}
    (hS4 : QFrameClass .S4 M) (hSA : SeriousActualism M) :
    ∀ w, GreatExists M w → Box M (GreatExists M) w := by
  intro w hG v hwv
  rcases hG with ⟨x, _hExw, hMGw⟩
  have hExv : M.Exists v x := hSA v x (hMGw v hwv)
  have hMGv : MaxGreat M v x := by
    intro u hvu
    exact hMGw u (hS4.2 hwv hvu)
  exact ⟨x, hExv, hMGv⟩

/-- The SEP-style necessity premise in S4. -/
theorem S4_necessity_premise {Being : Type u} {M : QFrame Being}
    (hS4 : QFrameClass .S4 M) (hSA : SeriousActualism M) :
    ∀ w, Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w := by
  intro w v _ hGv
  exact S4_GreatExists_imp_box hS4 hSA v hGv

/-! ## Equivalences in the first-order argument

In `S5` with serious actualism the necessity premise for `GreatExists` is
itself a theorem, so the three statements `◇GreatExists`, `GreatExists`,
and `□GreatExists` are equivalent.  In `B` the same equivalences hold
once the necessity premise is assumed explicitly.  In `S4`,
`GreatExists ↔ □GreatExists` still holds, but `◇GreatExists → GreatExists`
does not: the S4 first-order countermodel in `FirstOrder/Countermodel.lean`
(`S4_moaGuarded_not_derivable`, `S4_moaActual_not_derivable`) shows that the
possibility-to-actuality collapse is the step that fails. -/

/-- In `S5` with serious actualism, `GreatExists` is equivalent to its
necessitation. -/
theorem S5_GreatExists_iff_box {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    GreatExists M w0 ↔ Box M (GreatExists M) w0 := by
  constructor
  · exact S5_GreatExists_imp_box hS5 hSA w0
  · intro h
    exact h w0 (hS5.1 w0)

/-- In `S5` with serious actualism, `PossibleGreat` and `GreatExists` are
equivalent. -/
theorem S5_PossibleGreat_iff_GreatExists {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 ↔ GreatExists M w0 := by
  constructor
  · exact S5_PossibleGreat_imp_GreatExists hS5 hSA w0
  · intro hG
    exact ⟨w0, hS5.1 w0, hG⟩

/-- In `S5` with serious actualism, `PossibleGreat` and `□GreatExists`
are equivalent. -/
theorem S5_PossibleGreat_iff_box {Being : Type u} {M : QFrame Being}
    (hS5 : QFrameClass .S5 M) (hSA : SeriousActualism M) (w0 : M.World) :
    PossibleGreat M w0 ↔ Box M (GreatExists M) w0 := by
  constructor
  · intro hP
    exact (S5_GreatExists_iff_box hS5 hSA w0).1
      (S5_PossibleGreat_imp_GreatExists hS5 hSA w0 hP)
  · intro hBox
    exact (S5_PossibleGreat_iff_GreatExists hS5 hSA w0).2
      ((S5_GreatExists_iff_box hS5 hSA w0).2 hBox)

/-- In `S4` with serious actualism, `GreatExists` is equivalent to its
necessitation.  The further step `◇GreatExists → GreatExists` fails. -/
theorem S4_GreatExists_iff_box {Being : Type u} {M : QFrame Being}
    (hS4 : QFrameClass .S4 M) (hSA : SeriousActualism M) (w0 : M.World) :
    GreatExists M w0 ↔ Box M (GreatExists M) w0 := by
  constructor
  · exact S4_GreatExists_imp_box hS4 hSA w0
  · intro h
    exact h w0 (hS4.1 w0)

/-- In `B`, under the necessity premise, `PossibleGreat` is equivalent to
`GreatExists`. -/
theorem B_PossibleGreat_iff_GreatExists_of_necessity {Being : Type u}
    {M : QFrame Being} (hB : QFrameClass .B M) (w0 : M.World)
    (hP2 : Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0) :
    PossibleGreat M w0 ↔ GreatExists M w0 := by
  constructor
  · intro hP
    exact B_MOA_from_necessity hB w0 hP hP2
  · intro hG
    exact ⟨w0, hB.1 w0, hG⟩

/-- In `B`, under the necessity premise, `GreatExists` is equivalent to
`□GreatExists`. -/
theorem B_GreatExists_iff_box_of_necessity {Being : Type u}
    {M : QFrame Being} (hB : QFrameClass .B M) (w0 : M.World)
    (hP2 : Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0) :
    GreatExists M w0 ↔ Box M (GreatExists M) w0 := by
  constructor
  · intro hG
    exact hP2 w0 (hB.1 w0) hG
  · intro hBox
    exact hBox w0 (hB.1 w0)

/-- In `B`, under the necessity premise, `PossibleGreat` is equivalent to
`□GreatExists`. -/
theorem B_PossibleGreat_iff_box_of_necessity {Being : Type u}
    {M : QFrame Being} (hB : QFrameClass .B M) (w0 : M.World)
    (hP2 : Box M (fun v => GreatExists M v → Box M (GreatExists M) v) w0) :
    PossibleGreat M w0 ↔ Box M (GreatExists M) w0 := by
  constructor
  · intro hP
    exact (B_GreatExists_iff_box_of_necessity hB w0 hP2).1
      (B_MOA_from_necessity hB w0 hP hP2)
  · intro hBox
    exact (B_PossibleGreat_iff_GreatExists_of_necessity hB w0 hP2).2
      ((B_GreatExists_iff_box_of_necessity hB w0 hP2).2 hBox)

end Plantinga.Modal
