import Plantinga

/-!
# Axiom audit

Run `lake env lean Audit.lean`.  The output should list only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no
`sorryAx` and no user-declared axioms should appear.
-/

open Plantinga.Modal
open Plantinga.Modal.FO
open Plantinga.Modal.Ext
open Plantinga.Modal.Nonvacuity

#print axioms valid_S5_MOA
#print axioms valid_S5_MOABox
#print axioms valid_S5_diaBoxImpBox
#print axioms valid_S5_diaBoxImpG
#print axioms S5_PossibleGreat_imp_GreatExists
#print axioms S5_PossibleGreat_imp_ActualExcellent
#print axioms S5_QPossibleGreat_imp_QGreatExists
#print axioms S5_QPossibleGreat_imp_QActualExcellent
#print axioms S5_GreatExists_imp_box
#print axioms S5_necessity_premise
#print axioms S4_GreatExists_imp_box
#print axioms S4_necessity_premise
#print axioms S5_MOA_from_necessity
#print axioms B_MOA_from_necessity
#print axioms B_MOABox_from_necessity
#print axioms B_PossibleGreat_imp_ActualExcellent
#print axioms B_GreatExists_imp_ActualExcellent
#print axioms K5_PossibleGreat_imp_GreatExists
#print axioms KD45_PossibleGreat_imp_GreatExists
#print axioms S5_MOA_derivable
#print axioms S5_MOA_derivable_formula
#print axioms S4_MOA_not_derivable
#print axioms not_valid_S4_MOA
#print axioms valid_S5_RMOABox
#print axioms valid_S4_RMOA
#print axioms valid_T_RMOA
#print axioms valid_B_RMOA
#print axioms valid_B_RMOABox
#print axioms valid_KB4_RMOA
#print axioms S5_symmetry
#print axioms S4_asymmetry
#print axioms S5_incompatible_possibilities

/-! ## Necessity-premise equivalences and assumption redundancy -/

#print axioms valid_S5_P2_equivalences
#print axioms valid_B_P2_equivalences
#print axioms valid_S4_P2_g_iff_box
#print axioms valid_T_P2_g_iff_box
#print axioms S5_PossibleGreat_iff_GreatExists
#print axioms S5_GreatExists_iff_box
#print axioms S5_PossibleGreat_iff_box
#print axioms S4_GreatExists_iff_box
#print axioms B_PossibleGreat_iff_GreatExists_of_necessity
#print axioms B_GreatExists_iff_box_of_necessity
#print axioms B_PossibleGreat_iff_box_of_necessity
#print axioms KB4_PossibleGreat_imp_GreatExists
#print axioms KB_PossibleGreat_imp_ActualExcellent
#print axioms KB4_possible_world_refl
#print axioms KB4_accessible_world_refl

/-! ## Non-vacuity checks -/

#print axioms F_top_frameClass
#print axioms F_top_extFrameClass
#print axioms F_gl_GLFrame
#print axioms S5_premises_satisfiable
#print axioms QTop_frameClass
#print axioms QTop_seriousActualism
#print axioms QTop_possibleGreat
#print axioms QTop_greatExists
#print axioms QTop_boxGreatExists
#print axioms S5_firstOrder_assumptions_consistent
#print axioms QVary_frameClass
#print axioms QVary_not_constantDomain
#print axioms QVary_seriousActualism
#print axioms QVary_possibleGreat
#print axioms QVary_greatExists
#print axioms QVary_actualExcellent
#print axioms QVary_boxGreatExists
#print axioms S5_varyingDomain_assumptions_consistent

/-! ## Actual-inclusive reading of maximal greatness -/

#print axioms maxGreatIncl_iff_maxGreat_of_refl
#print axioms greatExistsIncl_iff_greatExists_of_refl
#print axioms possibleGreatIncl_iff_possibleGreat_of_accessible_refl
#print axioms possibleGreatIncl_iff_possibleGreat_of_reflexive
#print axioms S5_GreatExistsIncl_iff_GreatExists
#print axioms S5_PossibleGreatIncl_iff_PossibleGreat
#print axioms S5_PossibleGreatIncl_imp_GreatExistsIncl
#print axioms S5_PossibleGreatIncl_imp_ActualExcellent
#print axioms KB4_PossibleGreatIncl_iff_PossibleGreat
#print axioms KB4_PossibleGreatIncl_imp_GreatExistsIncl
#print axioms KB4_PossibleGreatIncl_imp_ActualExcellent
#print axioms KB_PossibleGreatIncl_imp_ActualExcellent
#print axioms QF_k5_BoxGreatExists
#print axioms QF_k5_actualInclusive_possibleGreat
#print axioms QF_k5_actualInclusive_not_greatExists
#print axioms QF_k5_actualInclusive_not_actualExcellent
#print axioms QF_k5_actualInclusive_boxGreatExists
#print axioms QF_k5_underlying_K45
#print axioms QF_k5_underlying_KD5
#print axioms K5_actualInclusive_greatExists_invalid
#print axioms KD45_actualInclusive_greatExists_invalid
#print axioms K5_actualInclusive_actualExcellent_invalid
#print axioms KD45_actualInclusive_actualExcellent_invalid
#print axioms QF_dead_GreatExistsIncl
#print axioms QF_dead_GreatExists
#print axioms QF_dead_not_PossibleGreatIncl
#print axioms QF_dead_not_PossibleGreat
#print axioms greatExistsIncl_not_imp_possibleGreatIncl

/-! ## Propositional completeness and frame correspondence -/

#print axioms complete_of_valid
#print axioms validIn_iff_derivable
#print axioms complete_S5
#print axioms validIn_iff_derivable_S5
#print axioms S5_MOA_derivable_from_valid

#print axioms TValid_iff_reflexive
#print axioms fourValid_iff_transitive
#print axioms fiveValid_iff_euclidean
#print axioms fiveDualValid_iff_euclidean
#print axioms BValid_iff_symmetric
#print axioms BDualValid_iff_symmetric
#print axioms DValid_iff_serial

/-! ## First-order Hilbert system, Barcan correspondence, first-order argument -/

#print axioms QAxiom.sound
#print axioms QDerivable.sound
#print axioms S5_moaGuarded_derivable
#print axioms S5_actualist_argument_translation_derivable
#print axioms S5_moaGuardedExcellent_derivable
#print axioms S5_actualist_excellence_translation_derivable
#print axioms S5_actualist_argument_valid
#print axioms S5_actualist_excellence_valid
#print axioms S5_actualist_possibleGreat_imp_greatExists
#print axioms S5_actualist_possibleGreat_imp_actualExcellent
#print axioms S5_possibleGreat_imp_greatExists_from_syntax
#print axioms S4_moaGuarded_not_derivable
#print axioms S4_moaActual_not_derivable
#print axioms bf_valid_iff_decreasingDomains
#print axioms cbf_valid_iff_expandingDomains
#print axioms constantDomains_iff_bf_and_cbf

/-! ## Part 3: further modal systems -/

#print axioms not_valid_S42_MOA
#print axioms not_valid_S42_MOABox
#print axioms not_valid_S43_MOA
#print axioms not_valid_S43_MOABox
#print axioms not_valid_K4_MOA
#print axioms not_valid_K4_MOABox
#print axioms not_valid_K42_MOA
#print axioms not_valid_K42_MOABox
#print axioms not_valid_K43_MOA
#print axioms not_valid_K43_MOABox
#print axioms not_valid_KD_MOA
#print axioms not_valid_KD_MOABox
#print axioms not_valid_KD4_MOA
#print axioms not_valid_KD4_MOABox
#print axioms not_valid_K45_MOA
#print axioms not_valid_KD5_MOA
#print axioms valid_K45_MOABox
#print axioms valid_KD5_MOABox
#print axioms not_valid_GL_MOA
#print axioms not_valid_GL_MOABox
#print axioms not_valid_S42_DiaBoxImpBox
#print axioms not_valid_GL_DiaBoxImpBox
#print axioms valid_K45_diaBoxImpBox
#print axioms S42_asymmetry
#print axioms S43_asymmetry
#print axioms s42_symmetric_is_s5
#print axioms k45_reflexive_is_s5

/-! ## Part 3 addendum: Hilbert systems and completeness -/

#print axioms ExtAxiom.sound
#print axioms ExtDerivable.sound
#print axioms valid_dot2
#print axioms valid_dot3
#print axioms valid_lob
#print axioms complete_ext_of_valid
#print axioms extValid_iff_derivable
#print axioms complete_S42
#print axioms complete_S43
#print axioms complete_K4
#print axioms complete_K42
#print axioms complete_K43
#print axioms complete_KD
#print axioms complete_KD4
#print axioms complete_KD5
#print axioms complete_K45
#print axioms not_derivable_of_not_valid
#print axioms S42_MOA_not_derivable
#print axioms S43_MOA_not_derivable
#print axioms K43_MOA_not_derivable
#print axioms GL_MOA_not_derivable
#print axioms K45_MOABox_derivable
#print axioms KD5_MOABox_derivable

/-! ## God's perfections: the simple unpacking of maximal excellence -/

#print axioms Plantinga.Modal.Perfections.maxGreat_iff_boxes
#print axioms Plantinga.Modal.Perfections.greatExists_iff_attributes
#print axioms Plantinga.Modal.Perfections.actualExcellent_iff_attributes
#print axioms Plantinga.Modal.Perfections.S5_PossibleGreat_imp_GreatExists
#print axioms Plantinga.Modal.Perfections.S5_PossibleGreat_imp_ActualExcellent
#print axioms Plantinga.Modal.Perfections.S4_bare_MOA_invalid
#print axioms Plantinga.Modal.Perfections.S5_without_serious_actualism_invalid
#print axioms Plantinga.Modal.Perfections.ofQFrame_varyS5_not_seriousActualism
#print axioms Plantinga.Modal.Perfections.ofQFrame_seriousActualism
#print axioms Plantinga.Modal.Perfections.ofQFrame_maxExc
#print axioms Plantinga.Modal.Perfections.ofQFrame_greatExists_iff
#print axioms Plantinga.Modal.Perfections.ofQFrame_possibleGreat_iff
#print axioms Plantinga.Modal.Perfections.ofQFrame_actualExcellent_iff
#print axioms Plantinga.Modal.Perfections.ofQFrame_frameClass
#print axioms Plantinga.Modal.Perfections.toQFrame_seriousActualism
#print axioms Plantinga.Modal.Perfections.toQFrame_maxExc
#print axioms Plantinga.Modal.Perfections.frameClass_iff_qFrameClass
#print axioms Plantinga.Modal.Perfections.maxExc_iff_toQFrame
#print axioms Plantinga.Modal.Perfections.maxGreat_iff_toQFrame
#print axioms Plantinga.Modal.Perfections.greatExists_iff_toQFrame
#print axioms Plantinga.Modal.Perfections.possibleGreat_iff_toQFrame
#print axioms Plantinga.Modal.Perfections.actualExcellent_iff_toQFrame
#print axioms Plantinga.Modal.FO.richFrame_frameClass
#print axioms Plantinga.Modal.FO.richModel_seriousActualism
#print axioms Plantinga.Modal.FO.ASat_possibleGreatActual_iff_rich
#print axioms Plantinga.Modal.FO.ASat_greatExistsActual_iff_rich
#print axioms Plantinga.Modal.FO.ASat_actualExcellent_iff_rich
#print axioms Plantinga.Modal.FO.richModel_interp
#print axioms Plantinga.Modal.FO.S5_rich_actualist_argument_valid
#print axioms Plantinga.Modal.FO.S5_rich_actualist_possibleGreat_imp_greatExists
#print axioms Plantinga.Modal.FO.S5_rich_actualist_excellence_valid
#print axioms Plantinga.Modal.FO.S5_rich_actualist_possibleGreat_imp_actualExcellent

/-! ## Attributes: the text-near one-way reading and its countermodels -/

#print axioms Plantinga.Modal.Attributes.toQFrame_seriousActualism
#print axioms Plantinga.Modal.Attributes.actualExcellent_imp_attributes
#print axioms Plantinga.Modal.Attributes.S5_PossibleGreat_imp_actualAttributes
#print axioms Plantinga.Modal.Attributes.S5_PossibleGreat_imp_boxAttributes
#print axioms Plantinga.Modal.Attributes.S5_PossibleGreat_imp_GreatExists
#print axioms Plantinga.Modal.Attributes.S5_PossibleGreat_imp_ActualExcellent
#print axioms Plantinga.Modal.Attributes.S4_bare_MOA_invalid
#print axioms Plantinga.Modal.Attributes.S5_without_serious_actualism_invalid
#print axioms Plantinga.Modal.Attributes.ofQFrame_attributeEntailment
#print axioms Plantinga.Modal.Attributes.ofQFrame_seriousActualism
#print axioms Plantinga.Modal.Attributes.ofQFrame_frameClass
#print axioms Plantinga.Modal.Attributes.ofQFrame_greatExists_iff
#print axioms Plantinga.Modal.Attributes.ofQFrame_possibleGreat_iff
#print axioms Plantinga.Modal.Attributes.frameClass_iff_qFrameClass
#print axioms Plantinga.Modal.Attributes.maxExc_iff_toQFrame
#print axioms Plantinga.Modal.Attributes.maxGreat_iff_toQFrame
#print axioms Plantinga.Modal.Attributes.greatExists_iff_toQFrame
#print axioms Plantinga.Modal.Attributes.possibleGreat_iff_toQFrame
#print axioms Plantinga.Modal.Attributes.actualExcellent_iff_toQFrame
#print axioms Plantinga.Modal.Attributes.QF_attrs_attributeEntailment
#print axioms Plantinga.Modal.Attributes.QF_attrs_seriousActualism
#print axioms Plantinga.Modal.Attributes.QF_attrs_S5
#print axioms Plantinga.Modal.Attributes.QF_attrs_possibleAttributes
#print axioms Plantinga.Modal.Attributes.QF_attrs_not_PossibleGreat
#print axioms Plantinga.Modal.Attributes.possibleAttributes_not_possibleGreat_under_entailment
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_attributeEquivalence
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_seriousActualism
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_S5
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_possibleAttributes
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_ActualExcellent
#print axioms Plantinga.Modal.Attributes.QF_iffAttrs_not_PossibleGreat

/-! ## Rich attribute semantics: omniscience and moral perfection -/

#print axioms Plantinga.Modal.RichAttributes.omniscient_knows_iff_true
#print axioms Plantinga.Modal.RichAttributes.omniscient_cell_subset
#print axioms Plantinga.Modal.RichAttributes.omniscient_cell_eq
#print axioms Plantinga.Modal.RichAttributes.omniscient_of_knows_all_true
#print axioms Plantinga.Modal.RichAttributes.obligatory_imp_permitted
#print axioms Plantinga.Modal.RichAttributes.morallyPerfect_iff_fulfilsObligations
#print axioms Plantinga.Modal.RichAttributes.morallyPerfect_no_forbidden_action
#print axioms Plantinga.Modal.RichAttributes.morallyPerfect_actions_permitted
#print axioms Plantinga.Modal.RichAttributes.moralIntegrity_imp_morallyPerfect
#print axioms Plantinga.Modal.RichAttributes.morallyPerfect_of_constant_action_profile
#print axioms Plantinga.Modal.RichAttributes.morallyPerfect_of_does_everything
#print axioms Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_actualAttributes
#print axioms Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_boxAttributes
#print axioms Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_actualAttributes_of_equiv
#print axioms Plantinga.Modal.RichAttributes.S4_bare_MOA_invalid
#print axioms Plantinga.Modal.RichAttributes.QF_rich_S5
#print axioms Plantinga.Modal.RichAttributes.QF_rich_omniscient
#print axioms Plantinga.Modal.RichAttributes.QF_rich_morallyPerfect
#print axioms Plantinga.Modal.RichAttributes.QF_rich_moralIntegrity
#print axioms Plantinga.Modal.RichAttributes.QF_rich_not_deonticReflexive
#print axioms Plantinga.Modal.RichAttributes.QF_rich_possibleGreat
#print axioms Plantinga.Modal.RichAttributes.QF_rich_actualAttributes
#print axioms Plantinga.Modal.RichAttributes.S5_rich_assumptions_consistent
#print axioms Plantinga.Modal.RichAttributes.QF_notOmni_not_omniscient
#print axioms Plantinga.Modal.RichAttributes.QF_notOmni_not_attributeEntailment
#print axioms Plantinga.Modal.RichAttributes.QF_notMoral_not_morallyPerfect
#print axioms Plantinga.Modal.RichAttributes.QF_notMoral_attributeEntailment_fails
#print axioms Plantinga.Modal.RichAttributes.frameClass_iff_qFrameClass
#print axioms Plantinga.Modal.RichAttributes.maxExc_iff_toQFrame
#print axioms Plantinga.Modal.RichAttributes.maxGreat_iff_toQFrame
#print axioms Plantinga.Modal.RichAttributes.greatExists_iff_toQFrame
#print axioms Plantinga.Modal.RichAttributes.possibleGreat_iff_toQFrame
#print axioms Plantinga.Modal.RichAttributes.actualExcellent_iff_toQFrame

/-! ## Omnipotence: the core/choice model (selected route 3) -/

#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.possible_iff_exists_world
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.canGuarantee_imp_possible
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.canGuarantee_of_possible_of_choice_independent
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.not_canGuarantee_of_bad_choices
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.not_I_Omnipotent_of_bad_choices
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent_imp_Omnipotent
#print axioms Plantinga.Modal.Omnipotence.boolModel_viable
#print axioms Plantinga.Modal.Omnipotence.boolModel_omnipotent
#print axioms Plantinga.Modal.Omnipotence.boolModel_possibleAlwaysRight
#print axioms Plantinga.Modal.Omnipotence.boolModel_not_canGuaranteeAlwaysRight
#print axioms Plantinga.Modal.Omnipotence.boolModel_not_I_Omnipotent
#print axioms Plantinga.Modal.Omnipotence.boolModel_omnipotent_and_not_I_Omnipotent
#print axioms Plantinga.Modal.Omnipotence.omnipotent_not_imp_I_Omnipotent

#print axioms Plantinga.Modal.TextualGreatness.possibleGreat_to_actualExcellence
#print axioms Plantinga.Modal.TextualGreatness.possibleGreat_to_necessaryExcellence
#print axioms Plantinga.Modal.TextualGreatness.primitiveGreat_countermodel
#print axioms Plantinga.Modal.TextualGreatness.necessary_attributes_of_box_entailment
#print axioms Plantinga.Modal.RichAttributes.does_single_obligation
#print axioms Plantinga.Modal.RichAttributes.DisjunctiveDuty.missed_disjunctive_duty
#print axioms Plantinga.Modal.RichAttributes.DutyClosure.closure_catches_conjunctive_prohibition
#print axioms Plantinga.Modal.RichAttributes.DutyClosure.not_morallyPerfect
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.omnipotent_iff_guarantees_cores
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.guarantee_implies_weak
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.weak_implies_possible
#print axioms Plantinga.Modal.Omnipotence.CoreChoiceModel.weak_world_iff
#print axioms Plantinga.Modal.Omnipotence.S5_possibleGreat_to_joint_attributes
#print axioms Plantinga.Modal.Omnipotence.Example.joint_model
#print axioms Plantinga.Modal.Omnipotence.possible_iff_diamond
#print axioms Plantinga.Modal.Omnipotence.Example.separation
#print axioms Plantinga.Modal.Omnipotence.Example.limited_not_omnipotent
#print axioms Plantinga.Modal.Omnipotence.Example.limited_misses_duty
#print axioms Plantinga.Modal.RichAttributes.omniscient_iff_content
