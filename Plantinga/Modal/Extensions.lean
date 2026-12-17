import Plantinga.Modal.Reverse

set_option autoImplicit false

/-!
# Part 3: the argument in further modal systems

This file extends the comparison beyond the nine systems of `Frames.lean`.
We keep the semantic framework fixed and add systems that are prominent in
contemporary modal logic and in the philosophy of religion:

* `S4.2`  : reflexive, transitive, directed (convergence);
* `S4.3`  : reflexive, transitive, weakly connected (linearity);
* `K4`, `K4.2`, `K4.3` : the corresponding non-reflexive systems;
* `KD`, `KD4`, `KD5`, `K45` : seriality / transitivity / euclideanness in
  combinations not covered by the original nine;
* `GL`    : the logic of provability, represented by transitive,
  irreflexive frames with a decreasing rank function.

For each system we test the two propositional conclusions of Plantinga's
argument:

* `MOA G`    : the premises imply actual existence `G`;
* `MOABox G` : the premises imply necessary existence `□G`.

All negative results are backed by finite countermodels; the positive
result for `K45` and `KD5` is a general frame argument.  This file is
semantic: it does not add new Hilbert systems or completeness theorems.
-/

namespace Plantinga.Modal.Ext

universe u

/-! ## Additional frame conditions -/

/-- Directedness (convergence): any two successors of a world have a common
successor. -/
def Directed (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel w u → ∃ z, F.rel v z ∧ F.rel u z

/-- Weak connectedness (linearity): any two successors of a world are
comparable. -/
def WeaklyConnected (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel w u → v = u ∨ F.rel v u ∨ F.rel u v

/-- Irreflexivity. -/
def Irreflexive (F : Frame) : Prop := ∀ w, ¬ F.rel w w

/-- A rank function decreasing along accessibility.  This is a convenient
sufficient condition for converse well-foundedness and hence for the
finite-height frames of `GL`. -/
def Ranked (F : Frame) : Prop :=
  ∃ rank : F.World → Nat, ∀ {w v}, F.rel w v → rank v < rank w

/-- A `GL` frame: transitive, irreflexive, and conversely well-founded via a
decreasing rank. -/
def GLFrame (F : Frame) : Prop := Transitive F ∧ Irreflexive F ∧ Ranked F

/-! ## The extended systems -/

inductive ExtSystem where
  | K4
  | K42
  | K43
  | KD
  | KD4
  | KD5
  | K45
  | S42
  | S43
  | GL
  deriving DecidableEq, Repr

/-- The frame class of each extended system. -/
def ExtFrameClass : ExtSystem → Frame → Prop
  | .K4 => Transitive
  | .K42 => fun F => Transitive F ∧ Directed F
  | .K43 => fun F => Transitive F ∧ WeaklyConnected F
  | .KD => Serial
  | .KD4 => fun F => Serial F ∧ Transitive F
  | .KD5 => fun F => Serial F ∧ Euclidean F
  | .K45 => fun F => Transitive F ∧ Euclidean F
  | .S42 => fun F => Reflexive F ∧ Transitive F ∧ Directed F
  | .S43 => fun F => Reflexive F ∧ Transitive F ∧ WeaklyConnected F
  | .GL => GLFrame

/-- Semantic validity for an extended system. -/
def ExtValid (S : ExtSystem) {Atom : Type u} (φ : Formula Atom) : Prop :=
  ValidOn (ExtFrameClass S) φ

/-- A finite countermodel refutes semantic validity. -/
theorem not_ext_valid_of_counter {Atom : Type u} {S : ExtSystem} {φ : Formula Atom}
    {F : Frame} (hF : ExtFrameClass S F) {M : Model F Atom} {w : F.World}
    (h : ¬ Sat M w φ) : ¬ ExtValid S φ :=
  fun hv => h (hv F hF M w)

/-! ## Reused countermodels

We reuse `F_rt` and `M_rt` from `Countermodels.lean`.  They are reflexive,
transitive, and linear (hence directed and weakly connected). -/

theorem F_rt_directed : Directed F_rt := by
  unfold Directed F_rt
  decide

theorem F_rt_weaklyConnected : WeaklyConnected F_rt := by
  unfold WeaklyConnected F_rt
  decide

theorem F_rt_S42 : ExtFrameClass .S42 F_rt :=
  ⟨F_rt_T, F_rt_S4.2, F_rt_directed⟩

theorem F_rt_S43 : ExtFrameClass .S43 F_rt :=
  ⟨F_rt_T, F_rt_S4.2, F_rt_weaklyConnected⟩

/-! ## Countermodel for `K4.2`, `K4.3`, `KD4`, and also `K4`/`KD`

Three worlds: `0` sees `1` and `2`; `1` sees itself; `2` sees `1`.  `G` holds
only at `1`.  This frame is transitive, directed, weakly connected, and
serial; it refutes both `MOA` and `MOABox`. -/

abbrev R_dir (w v : W3) : Prop :=
  (w = 0 ∧ v = 1) ∨ (w = 0 ∧ v = 2) ∨ (w = 1 ∧ v = 1) ∨ (w = 2 ∧ v = 1)

def F_dir : Frame := ⟨W3, R_dir⟩

def M_dir : Model F_dir Unit := ⟨fun _ w => w = (1 : W3)⟩

theorem F_dir_transitive : Transitive F_dir := by
  unfold Transitive F_dir
  decide

theorem F_dir_directed : Directed F_dir := by
  unfold Directed F_dir
  decide

theorem F_dir_weaklyConnected : WeaklyConnected F_dir := by
  unfold WeaklyConnected F_dir
  decide

theorem F_dir_serial : Serial F_dir := by
  unfold Serial F_dir
  decide

theorem F_dir_K4 : ExtFrameClass .K4 F_dir := F_dir_transitive

theorem F_dir_K42 : ExtFrameClass .K42 F_dir :=
  ⟨F_dir_transitive, F_dir_directed⟩

theorem F_dir_K43 : ExtFrameClass .K43 F_dir :=
  ⟨F_dir_transitive, F_dir_weaklyConnected⟩

theorem F_dir_KD : ExtFrameClass .KD F_dir := F_dir_serial

theorem F_dir_KD4 : ExtFrameClass .KD4 F_dir :=
  ⟨F_dir_serial, F_dir_transitive⟩

theorem M_dir_refutes_MOA :
    ¬ Sat M_dir (0 : W3) (MOA (G0 : Formula Unit)) := by
  simp [MOA, Sat, M_dir, F_dir, R_dir] <;> decide

theorem M_dir_refutes_MOABox :
    ¬ Sat M_dir (0 : W3) (MOABox (G0 : Formula Unit)) := by
  simp [MOABox, Sat, M_dir, F_dir, R_dir] <;> decide

/-! ## The `K45` / `KD5` positive result

`F_k5` (the two-world Euclidean countermodel from `Countermodels.lean`) is
both `K45` and `KD5`.  Euclidean frames validate `◇□G → □G`, so both
systems validate necessary existence; the same frame shows that neither
validates actual existence. -/

theorem F_k5_K45 : ExtFrameClass .K45 F_k5 :=
  ⟨F_k5_KD45.2.1, F_k5_KD45.2.2⟩

theorem F_k5_KD5 : ExtFrameClass .KD5 F_k5 :=
  ⟨F_k5_KD45.1, F_k5_KD45.2.2⟩

theorem valid_K45_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ExtValid .K45 (DiaBoxImpBox G) :=
  validOn_mono (ExtFrameClass .K45) Euclidean (fun _ h => h.2)
    (valid_five_dual G)

theorem valid_KD5_diaBoxImpBox {Atom : Type u} (G : Formula Atom) :
    ExtValid .KD5 (DiaBoxImpBox G) :=
  validOn_mono (ExtFrameClass .KD5) Euclidean (fun _ h => h.2)
    (valid_five_dual G)

theorem valid_K45_MOABox {Atom : Type u} (G : Formula Atom) :
    ExtValid .K45 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_K45_diaBoxImpBox G)

theorem valid_KD5_MOABox {Atom : Type u} (G : Formula Atom) :
    ExtValid .KD5 (MOABox G) :=
  valid_MOABox_of_diaBoxImpBox G (valid_KD5_diaBoxImpBox G)

/-! ## The `GL` countermodel

Two successors of `0` with no loops, and `G` true only at `1`.  The rank
function is `1` at world `0` and `0` elsewhere.  This refutes `MOA` and
`MOABox`; `□G` fails at `0` because of the `¬G` successor `2`. -/

abbrev R_gl (w v : W3) : Prop := (w = 0 ∧ v = 1) ∨ (w = 0 ∧ v = 2)

def F_gl : Frame := ⟨W3, R_gl⟩

def M_gl : Model F_gl Unit := ⟨fun _ w => w = (1 : W3)⟩

theorem F_gl_transitive : Transitive F_gl := by
  unfold Transitive F_gl
  decide

theorem F_gl_irreflexive : Irreflexive F_gl := by
  unfold Irreflexive F_gl
  decide

theorem F_gl_ranked : Ranked F_gl := by
  refine ⟨fun (w : W3) => if w = (0 : W3) then 1 else 0, ?_⟩
  unfold F_gl R_gl
  decide

theorem F_gl_GL : ExtFrameClass .GL F_gl :=
  ⟨F_gl_transitive, F_gl_irreflexive, F_gl_ranked⟩

theorem M_gl_refutes_MOA :
    ¬ Sat M_gl (0 : W3) (MOA (G0 : Formula Unit)) := by
  simp [MOA, Sat, M_gl, F_gl, R_gl] <;> decide

theorem M_gl_refutes_MOABox :
    ¬ Sat M_gl (0 : W3) (MOABox (G0 : Formula Unit)) := by
  simp [MOABox, Sat, M_gl, F_gl, R_gl] <;> decide

theorem M_gl_refutes_DiaBoxImpBox :
    ¬ Sat M_gl (0 : W3) (DiaBoxImpBox (G0 : Formula Unit)) := by
  simp [DiaBoxImpBox, Sat, M_gl, F_gl, R_gl] <;> decide

theorem M_gl_refutes_DiaBoxImpG :
    ¬ Sat M_gl (0 : W3) (DiaBoxImpG (G0 : Formula Unit)) := by
  simp [DiaBoxImpG, Sat, M_gl, F_gl, R_gl] <;> decide

/-! ## Non-validity in the extended systems -/

theorem not_valid_S42_MOA :
    ¬ ExtValid .S42 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S42) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S42 M_rt_refutes_MOA

theorem not_valid_S42_MOABox :
    ¬ ExtValid .S42 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S42) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S42 M_rt_refutes_MOABox

theorem not_valid_S43_MOA :
    ¬ ExtValid .S43 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S43) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S43 M_rt_refutes_MOA

theorem not_valid_S43_MOABox :
    ¬ ExtValid .S43 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S43) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S43 M_rt_refutes_MOABox

theorem not_valid_K4_MOA :
    ¬ ExtValid .K4 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K4 M_dir_refutes_MOA

theorem not_valid_K4_MOABox :
    ¬ ExtValid .K4 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K4 M_dir_refutes_MOABox

theorem not_valid_K42_MOA :
    ¬ ExtValid .K42 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K42) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K42 M_dir_refutes_MOA

theorem not_valid_K42_MOABox :
    ¬ ExtValid .K42 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K42) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K42 M_dir_refutes_MOABox

theorem not_valid_K43_MOA :
    ¬ ExtValid .K43 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K43) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K43 M_dir_refutes_MOA

theorem not_valid_K43_MOABox :
    ¬ ExtValid .K43 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K43) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K43 M_dir_refutes_MOABox

theorem not_valid_KD_MOA :
    ¬ ExtValid .KD (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD M_dir_refutes_MOA

theorem not_valid_KD_MOABox :
    ¬ ExtValid .KD (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD M_dir_refutes_MOABox

theorem not_valid_KD4_MOA :
    ¬ ExtValid .KD4 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD4 M_dir_refutes_MOA

theorem not_valid_KD4_MOABox :
    ¬ ExtValid .KD4 (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD4 M_dir_refutes_MOABox

theorem not_valid_K45_MOA :
    ¬ ExtValid .K45 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K45) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_K45 M_k5_refutes_MOA

theorem not_valid_KD5_MOA :
    ¬ ExtValid .KD5 (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD5) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_KD5 M_k5_refutes_MOA

theorem not_valid_GL_MOA :
    ¬ ExtValid .GL (MOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .GL) (F := F_gl) (M := M_gl) (w := (0 : W3))
    F_gl_GL M_gl_refutes_MOA

theorem not_valid_GL_MOABox :
    ¬ ExtValid .GL (MOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .GL) (F := F_gl) (M := M_gl) (w := (0 : W3))
    F_gl_GL M_gl_refutes_MOABox

theorem not_valid_S42_DiaBoxImpBox :
    ¬ ExtValid .S42 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S42) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S42 M_rt_refutes_DiaBoxImpBox

theorem not_valid_S42_DiaBoxImpG :
    ¬ ExtValid .S42 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S42) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S42 M_rt_refutes_DiaBoxImpG

theorem not_valid_S43_DiaBoxImpBox :
    ¬ ExtValid .S43 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S43) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S43 M_rt_refutes_DiaBoxImpBox

theorem not_valid_S43_DiaBoxImpG :
    ¬ ExtValid .S43 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S43) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S43 M_rt_refutes_DiaBoxImpG

theorem not_valid_K45_DiaBoxImpG :
    ¬ ExtValid .K45 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K45) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_K45 M_k5_refutes_DiaBoxImpG

theorem not_valid_KD5_DiaBoxImpG :
    ¬ ExtValid .KD5 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD5) (F := F_k5) (M := M_k5) (w := (0 : W2))
    F_k5_KD5 M_k5_refutes_DiaBoxImpG

theorem not_valid_GL_DiaBoxImpBox :
    ¬ ExtValid .GL (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .GL) (F := F_gl) (M := M_gl) (w := (0 : W3))
    F_gl_GL M_gl_refutes_DiaBoxImpBox

theorem not_valid_GL_DiaBoxImpG :
    ¬ ExtValid .GL (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .GL) (F := F_gl) (M := M_gl) (w := (0 : W3))
    F_gl_GL M_gl_refutes_DiaBoxImpG

theorem not_valid_K4_DiaBoxImpBox :
    ¬ ExtValid .K4 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K4 (by
      simp [DiaBoxImpBox, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_K4_DiaBoxImpG :
    ¬ ExtValid .K4 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K4 (by
      simp [DiaBoxImpG, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_K42_DiaBoxImpBox :
    ¬ ExtValid .K42 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K42) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K42 (by
      simp [DiaBoxImpBox, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_K42_DiaBoxImpG :
    ¬ ExtValid .K42 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K42) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K42 (by
      simp [DiaBoxImpG, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_K43_DiaBoxImpBox :
    ¬ ExtValid .K43 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K43) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K43 (by
      simp [DiaBoxImpBox, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_K43_DiaBoxImpG :
    ¬ ExtValid .K43 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K43) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_K43 (by
      simp [DiaBoxImpG, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_KD_DiaBoxImpBox :
    ¬ ExtValid .KD (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD (by
      simp [DiaBoxImpBox, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_KD_DiaBoxImpG :
    ¬ ExtValid .KD (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD (by
      simp [DiaBoxImpG, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_KD4_DiaBoxImpBox :
    ¬ ExtValid .KD4 (DiaBoxImpBox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD4 (by
      simp [DiaBoxImpBox, Sat, M_dir, F_dir, R_dir] <;> decide)

theorem not_valid_KD4_DiaBoxImpG :
    ¬ ExtValid .KD4 (DiaBoxImpG (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD4) (F := F_dir) (M := M_dir) (w := (0 : W3))
    F_dir_KD4 (by
      simp [DiaBoxImpG, Sat, M_dir, F_dir, R_dir] <;> decide)

/-! ## Reverse argument in the extended systems

`S4.2` and `S4.3`, like `S4`, are reflexive: the reverse argument to
actual non-existence is valid, but the forward argument is not.  `K45`
and `KD5` are Euclidean: both the forward and reverse arguments to
necessary non-existence are valid, while actual existence is not. -/

theorem valid_S42_RMOA {Atom : Type u} (G : Formula Atom) :
    ExtValid .S42 (RMOA G) :=
  validOn_mono (ExtFrameClass .S42) Reflexive (fun _ h => h.1)
    (valid_RMOA_of_reflexive G)

theorem valid_S43_RMOA {Atom : Type u} (G : Formula Atom) :
    ExtValid .S43 (RMOA G) :=
  validOn_mono (ExtFrameClass .S43) Reflexive (fun _ h => h.1)
    (valid_RMOA_of_reflexive G)

theorem not_valid_S42_RMOABox :
    ¬ ExtValid .S42 (RMOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S42) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S42 M_rt_refutes_RMOABox

theorem not_valid_S43_RMOABox :
    ¬ ExtValid .S43 (RMOABox (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .S43) (F := F_rt) (M := M_rt) (w := (0 : W2))
    F_rt_S43 M_rt_refutes_RMOABox

theorem S42_asymmetry :
    ExtValid .S42 (RMOA (G0 : Formula Unit)) ∧
      ¬ ExtValid .S42 (MOA (G0 : Formula Unit)) :=
  ⟨valid_S42_RMOA G0, not_valid_S42_MOA⟩

theorem S43_asymmetry :
    ExtValid .S43 (RMOA (G0 : Formula Unit)) ∧
      ¬ ExtValid .S43 (MOA (G0 : Formula Unit)) :=
  ⟨valid_S43_RMOA G0, not_valid_S43_MOA⟩

theorem valid_K45_RMOABox {Atom : Type u} (G : Formula Atom) :
    ExtValid .K45 (RMOABox G) :=
  validOn_mono (ExtFrameClass .K45) Euclidean (fun _ h => h.2)
    (valid_RMOABox_of_euclidean G)

theorem valid_KD5_RMOABox {Atom : Type u} (G : Formula Atom) :
    ExtValid .KD5 (RMOABox G) :=
  validOn_mono (ExtFrameClass .KD5) Euclidean (fun _ h => h.2)
    (valid_RMOABox_of_euclidean G)

theorem not_valid_K45_RMOA :
    ¬ ExtValid .K45 (RMOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .K45) (F := F_k5) (M := M_k5_rmoa) (w := (0 : W2))
    F_k5_K45 M_k5_rmoa_refutes_RMOA

theorem not_valid_KD5_RMOA :
    ¬ ExtValid .KD5 (RMOA (G0 : Formula Unit)) :=
  not_ext_valid_of_counter (S := .KD5) (F := F_k5) (M := M_k5_rmoa) (w := (0 : W2))
    F_k5_KD5 M_k5_rmoa_refutes_RMOA

/-! ## Relating the extensions back to `S5`

Adding symmetry to `S4.2` or `S4.3` gives `S5`; adding reflexivity to
`K45` or `KD5` gives `S5`.  Thus the extra principles `.2` and `.3` do
not replace the symmetry/reflexivity ingredients needed for the
argument. -/

theorem s42_symmetric_is_s5 {F : Frame} (h : ExtFrameClass .S42 F)
    (hs : Symmetric F) : FrameClass .S5 F :=
  ⟨h.1, hs, h.2.1⟩

theorem s43_symmetric_is_s5 {F : Frame} (h : ExtFrameClass .S43 F)
    (hs : Symmetric F) : FrameClass .S5 F :=
  ⟨h.1, hs, h.2.1⟩

theorem k45_reflexive_is_s5 {F : Frame} (h : ExtFrameClass .K45 F)
    (hr : Reflexive F) : FrameClass .S5 F :=
  ⟨hr, symmetric_of_reflexive_euclidean hr h.2, h.1⟩

theorem kd5_reflexive_is_s5 {F : Frame} (h : ExtFrameClass .KD5 F)
    (hr : Reflexive F) : FrameClass .S5 F :=
  ⟨hr, symmetric_of_reflexive_euclidean hr h.2,
    transitive_of_reflexive_euclidean hr h.2⟩

end Plantinga.Modal.Ext
