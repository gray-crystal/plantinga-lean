import Plantinga.Modal.Syntax
import Plantinga.Modal.Semantics
import Plantinga.Modal.Frames
import Plantinga.Modal.FrameCorrespondence
import Plantinga.Modal.Propositional
import Plantinga.Modal.Countermodels
import Plantinga.Modal.Quantified
import Plantinga.Modal.DeepQuantified
import Plantinga.Modal.QuantifiedCountermodels
import Plantinga.Modal.ActualInclusive
import Plantinga.Modal.Perfections
import Plantinga.Modal.AttributeEntailment
import Plantinga.Modal.RichAttributes
import Plantinga.Modal.Omnipotence
import Plantinga.Modal.DivinePower
import Plantinga.Modal.DisjunctiveDuty
import Plantinga.Modal.DutyClosure
import Plantinga.Modal.TextualGreatness
import Plantinga.Modal.Hilbert
import Plantinga.Modal.Completeness
import Plantinga.FirstOrder.Bridge
import Plantinga.FirstOrder.Perfections
import Plantinga.FirstOrder.Barcan
import Plantinga.FirstOrder.Countermodel
import Plantinga.Modal.Reverse
import Plantinga.Modal.Extensions
import Plantinga.Modal.ExtHilbert
import Plantinga.Modal.ExtCanonical
import Plantinga.Modal.ExtCompleteness
import Plantinga.Modal.Nonvacuity

/-!
# Plantinga's Modal Ontological Argument in Lean 4

This project is a self-contained formalization of Alvin Plantinga's
S5 modal ontological argument.  It uses only Lean's core library and
`Init`; the Lake manifest has no external package dependencies.

The main entry points are:

* `Plantinga.Modal.Propositional`: the propositional modal core, including
  `valid_S5_MOA`, `valid_S5_MOABox`, and the necessity-premise equivalences
  `valid_S5_P2_equivalences` and `valid_B_P2_equivalences`;
* `Plantinga.Modal.Quantified`: the first-order core, including
  `S5_PossibleGreat_imp_GreatExists` and
  `S5_PossibleGreat_imp_ActualExcellent`, the four equivalences
  `S5_PossibleGreat_iff_GreatExists`, `S5_GreatExists_iff_box`,
  `S5_PossibleGreat_iff_box`, and the `KB4` weakening
  `KB4_PossibleGreat_imp_GreatExists` and `KB_PossibleGreat_imp_ActualExcellent`;
* `Plantinga.Modal.Perfections`: the definitional/biconditional reading
  of maximal excellence as omniscience, omnipotence, and moral
  perfection, with transfer of the S5 theorem and S4 countermodel;
* `Plantinga.Modal.AttributeEntailment`: the text-near one-way reading
  (`MaxExc → O ∧ P ∧ M`), its S5 attribute consequences, and the
  countermodels separating the attributes from maximal excellence and
  maximal greatness;
* `Plantinga.Modal.RichAttributes`: a rich semantic layer for two of the
  attributes: factive omniscience over all world-propositions (with the
  epistemic-collapse theorem), and a serial, non-reflexive deontic-action
  analysis of moral perfection (`S5_PossibleGreat_imp_actualAttributes`,
  `omniscient_cell_eq`, `QF_notOmni`, `QF_notMoral`); omnipotence is left
  as a primitive parameter here, with the selected model in the next module;
* `Plantinga.Modal.Omnipotence`: the selected core/choice model of divine
  power (`CoreChoiceModel`, `Omnipotent`, `CanGuarantee`, `Possible`,
  `I_Omnipotent`) with the separation result
  `boolModel_omnipotent_and_not_I_Omnipotent` and non-implication
  `omnipotent_not_imp_I_Omnipotent`; `Omnipotent` remains a primitive
  parameter in the main S5 transfer and this module is an optional model;
* `Plantinga.Modal.DivinePower` instantiates that parameter in a joint S5
  model and proves the counterfactual feasibility criterion for worlds.
* `Plantinga.Modal.TextualGreatness` proves the weak GF&E reading with
  primitive greatness and its countermodel.  `Plantinga.Modal.DisjunctiveDuty`
  tests a missed disjunctive duty; `Plantinga.Modal.DutyClosure` tests a
  forbidden conjunction whose individual actions are each permitted.
* `Plantinga.FirstOrder.Perfections`: the object-language argument under
  that rich interpretation of the single excellence predicate;
* `Plantinga.Modal.DeepQuantified`: a deep object-language embedding
  of quantified modal formulas and the formula-level S5 theorem;
* `Plantinga.Modal.Countermodels` and
  `Plantinga.Modal.QuantifiedCountermodels`: finite countermodels;
* `Plantinga.Modal.ActualInclusive`: a sensitivity check for the
  "all possible worlds" reading of maximal greatness.  The actual-inclusive
  variant is equivalent to the main definitions in T systems and `KB4`, but
  refutes the constant-domain `K5`/`KD45` positive result
  (`K5_actualInclusive_greatExists_invalid`,
  `KD45_actualInclusive_greatExists_invalid`); the underlying `F_k5` frame
  is also `K45`/`KD5`;
* `Plantinga.Modal.Hilbert`: a Hilbert-style proof system, its soundness,
  and the syntactic derivation `S5_MOA_derivable`;
* `Plantinga.Modal.Completeness`: semantic completeness of the Hilbert
  system for all nine systems (`complete_of_valid`,
  `validIn_iff_derivable`);
* `Plantinga.FirstOrder.Hilbert`: the first-order Hilbert system with
  quantifier axioms, substitution, Barcan/converse-Barcan, and its
  soundness (`QDerivable.sound`);
* `Plantinga.FirstOrder.Argument`: the syntactic S5 derivation of the
  first-order argument (`S5_moaGuarded_derivable`,
  `S5_actualist_argument_translation_derivable`);
* `Plantinga.FirstOrder.Barcan`: Barcan/converse-Barcan correspond to
  decreasing/expanding domains and together to constant domains;
* `Plantinga.FirstOrder.Countermodel`: an S4 first-order countermodel
  (`S4_moaActual_not_derivable`, `S4_moaGuarded_not_derivable`);
* `Plantinga.Modal.Reverse`: the reverse argument and the symmetry problem.
* `Plantinga.Modal.Extensions`: Part 3, semantic comparison in ten further
  systems (`S4.2`, `S4.3`, `K4`, `K4.2`, `K4.3`, `KD`, `KD4`, `KD5`,
  `K45`, `GL`) with finite countermodels and positive results.
* `Plantinga.Modal.ExtHilbert`: Hilbert systems and soundness for the ten
  extended systems, including the `.2`, `.3w`, and Löb axioms.
* `Plantinga.Modal.ExtCanonical`: the canonical model, truth lemma, and
  frame conditions for the nine canonical extended systems.
* `Plantinga.Modal.ExtCompleteness`: semantic completeness
  (`complete_ext_of_valid`, `extValid_iff_derivable`) for those nine
  systems, plus syntactic non-derivability results and the positive
  `MOABox` derivations for `K45` and `KD5`.  `GL` is not canonical; its
  completeness is left as a documented boundary.
* `Plantinga.Modal.Nonvacuity`: small inhabited models showing that the
  frame classes and the first-order S5 assumptions are not vacuous
  (`F_top_frameClass`, `F_top_extFrameClass`, `F_gl_GLFrame`,
  `S5_premises_satisfiable`, `S5_firstOrder_assumptions_consistent`),
  including a genuinely varying-domain S5 model
  (`S5_varyingDomain_assumptions_consistent`).
-/
