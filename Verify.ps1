# Verify the Plantinga Lean project.
#
# Usage (from the project root):
#   powershell -NoProfile -ExecutionPolicy Bypass -File Verify.ps1
# or simply:
#   .\verify.cmd
#
# The script (1) builds the project, (2) runs the axiom audit, and
# (3) reports any occurrence of `sorry` or `admit` in the Lean sources.

$ErrorActionPreference = "Stop"
Set-Location -LiteralPath $PSScriptRoot

Write-Host "== lake build =="
lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host ""
Write-Host "== axiom audit =="
$auditLines = @(lake env lean Audit.lean)
$auditExit = $LASTEXITCODE
$auditLines | ForEach-Object { Write-Host $_ }
if ($auditExit -ne 0) { exit $auditExit }

$approved = @('propext', 'Classical.choice', 'Quot.sound')
$expected = @(Select-String -LiteralPath 'Audit.lean' -Pattern '^\s*#print\s+axioms\s+').Count
$pattern = "(?m)^'[^'\n]+' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$"
$entries = [regex]::Matches(($auditLines -join [Environment]::NewLine), $pattern)
if ($expected -eq 0 -or $entries.Count -ne $expected) {
  throw "Read $($entries.Count) axiom reports for $expected audit commands."
}
foreach ($entry in $entries) {
  if ($entry.Groups[1].Success) {
    foreach ($name in ($entry.Groups[1].Value -split ',')) {
      if ($approved -cnotcontains $name.Trim()) { throw "Unexpected axiom in $($entry.Value)" }
    }
  }
}

Write-Host ""
Write-Host "== scan for sorry/admit =="
$sources = @(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter "*.lean") +
  @(Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'Plantinga') -File -Recurse -Filter "*.lean")
$hits = $sources | Select-String -Pattern "\b(sorry|admit)\b"
if ($hits) {
  $hits | ForEach-Object { Write-Host "$($_.Path):$($_.LineNumber): $($_.Line.Trim())" }
  Write-Host "Found sorry/admit; please inspect."
  exit 1
} else {
  Write-Host "No sorry or admit found."
}

Write-Host ""
Write-Host "== key theorem signatures =="
$check = @'
import Plantinga
open Plantinga.Modal
open Plantinga.Modal.FO
open Plantinga.Modal.Ext
#check valid_S5_MOA
#check valid_S5_MOABox
#check S5_PossibleGreat_imp_GreatExists
#check S5_PossibleGreat_imp_ActualExcellent
#check S5_MOA_derivable_formula
#check S4_MOA_not_derivable
#check S5_symmetry
#check S4_asymmetry
#check valid_S5_P2_equivalences
#check valid_B_P2_equivalences
#check valid_S4_P2_g_iff_box
#check S5_PossibleGreat_iff_GreatExists
#check S5_GreatExists_iff_box
#check KB4_PossibleGreat_imp_GreatExists
#check KB_PossibleGreat_imp_ActualExcellent
#check Plantinga.Modal.Nonvacuity.S5_premises_satisfiable
#check Plantinga.Modal.Nonvacuity.S5_firstOrder_assumptions_consistent
#check Plantinga.Modal.Nonvacuity.S5_varyingDomain_assumptions_consistent
#check S5_PossibleGreatIncl_imp_GreatExistsIncl
#check K5_actualInclusive_greatExists_invalid
#check KD45_actualInclusive_greatExists_invalid
#check greatExistsIncl_not_imp_possibleGreatIncl
#check KB4_PossibleGreat_imp_GreatExists
#check KB4_possible_world_refl
#check complete_of_valid
#check validIn_iff_derivable
#check TValid_iff_reflexive
#check bf_valid_iff_decreasingDomains
#check cbf_valid_iff_expandingDomains
#check QDerivable.sound
#check S5_moaGuarded_derivable
#check S5_moaGuardedExcellent_derivable
#check S5_actualist_argument_valid
#check S5_actualist_excellence_valid
#check S4_moaActual_not_derivable
#check ExtDerivable.sound
#check complete_ext_of_valid
#check extValid_iff_derivable
#check complete_S42
#check complete_S43
#check complete_K43
#check K45_MOABox_derivable
#check GL_MOA_not_derivable
#check Plantinga.Modal.Perfections.maxGreat_iff_boxes
#check Plantinga.Modal.Perfections.greatExists_iff_attributes
#check Plantinga.Modal.Perfections.S5_PossibleGreat_imp_GreatExists
#check Plantinga.Modal.Perfections.S4_bare_MOA_invalid
#check Plantinga.Modal.Perfections.frameClass_iff_qFrameClass
#check Plantinga.Modal.Perfections.maxExc_iff_toQFrame
#check Plantinga.Modal.Perfections.maxGreat_iff_toQFrame
#check Plantinga.Modal.Perfections.greatExists_iff_toQFrame
#check Plantinga.Modal.Perfections.possibleGreat_iff_toQFrame
#check Plantinga.Modal.Perfections.actualExcellent_iff_toQFrame
#check Plantinga.Modal.FO.richModel_interp
#check Plantinga.Modal.FO.S5_rich_actualist_argument_valid
#check Plantinga.Modal.FO.S5_rich_actualist_possibleGreat_imp_greatExists
#check Plantinga.Modal.Attributes.AttributeEntailment
#check Plantinga.Modal.Attributes.S5_PossibleGreat_imp_actualAttributes
#check Plantinga.Modal.Attributes.S5_PossibleGreat_imp_boxAttributes
#check Plantinga.Modal.Attributes.QF_attrs_possibleAttributes
#check Plantinga.Modal.Attributes.QF_attrs_not_PossibleGreat
#check Plantinga.Modal.Attributes.possibleAttributes_not_possibleGreat_under_entailment
#check Plantinga.Modal.Attributes.frameClass_iff_qFrameClass
#check Plantinga.Modal.Attributes.maxExc_iff_toQFrame
#check Plantinga.Modal.Attributes.maxGreat_iff_toQFrame
#check Plantinga.Modal.Attributes.greatExists_iff_toQFrame
#check Plantinga.Modal.Attributes.possibleGreat_iff_toQFrame
#check Plantinga.Modal.Attributes.actualExcellent_iff_toQFrame
#check Plantinga.Modal.Attributes.QF_iffAttrs_possibleAttributes
#check Plantinga.Modal.Attributes.QF_iffAttrs_ActualExcellent
#check Plantinga.Modal.Attributes.QF_iffAttrs_not_PossibleGreat
#check Plantinga.Modal.RichAttributes.omniscient_knows_iff_true
#check Plantinga.Modal.RichAttributes.omniscient_cell_eq
#check Plantinga.Modal.RichAttributes.morallyPerfect_no_forbidden_action
#check Plantinga.Modal.RichAttributes.morallyPerfect_actions_permitted
#check Plantinga.Modal.RichAttributes.moralIntegrity_imp_morallyPerfect
#check Plantinga.Modal.RichAttributes.morallyPerfect_iff_fulfilsObligations
#check Plantinga.Modal.RichAttributes.morallyPerfect_of_constant_action_profile
#check Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_actualAttributes
#check Plantinga.Modal.RichAttributes.S5_PossibleGreat_imp_boxAttributes
#check Plantinga.Modal.RichAttributes.S5_rich_assumptions_consistent
#check Plantinga.Modal.RichAttributes.QF_notOmni_not_omniscient
#check Plantinga.Modal.RichAttributes.QF_notMoral_not_morallyPerfect
#check Plantinga.Modal.RichAttributes.frameClass_iff_qFrameClass
#check Plantinga.Modal.RichAttributes.maxExc_iff_toQFrame
#check Plantinga.Modal.RichAttributes.maxGreat_iff_toQFrame
#check Plantinga.Modal.RichAttributes.greatExists_iff_toQFrame
#check Plantinga.Modal.RichAttributes.possibleGreat_iff_toQFrame
#check Plantinga.Modal.RichAttributes.actualExcellent_iff_toQFrame
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.Omnipotent
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.CanGuarantee
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.canGuarantee_imp_possible
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.I_Omnipotent_imp_Omnipotent
#check Plantinga.Modal.Omnipotence.boolModel_omnipotent_and_not_I_Omnipotent
#check Plantinga.Modal.Omnipotence.omnipotent_not_imp_I_Omnipotent
#check Plantinga.Modal.TextualGreatness.possibleGreat_to_actualExcellence
#check Plantinga.Modal.TextualGreatness.possibleGreat_to_necessaryExcellence
#check Plantinga.Modal.TextualGreatness.primitiveGreat_countermodel
#check Plantinga.Modal.TextualGreatness.necessary_attributes_of_box_entailment
#check Plantinga.Modal.RichAttributes.does_single_obligation
#check Plantinga.Modal.RichAttributes.DisjunctiveDuty.missed_disjunctive_duty
#check Plantinga.Modal.RichAttributes.DutyClosure.closure_catches_conjunctive_prohibition
#check Plantinga.Modal.RichAttributes.DutyClosure.not_morallyPerfect
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.omnipotent_iff_guarantees_cores
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.guarantee_implies_weak
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.weak_implies_possible
#check Plantinga.Modal.Omnipotence.CoreChoiceModel.weak_world_iff
#check Plantinga.Modal.Omnipotence.S5_possibleGreat_to_joint_attributes
#check Plantinga.Modal.Omnipotence.Example.joint_model
#check Plantinga.Modal.Omnipotence.possible_iff_diamond
#check Plantinga.Modal.Omnipotence.Example.separation
#check Plantinga.Modal.Omnipotence.Example.limited_not_omnipotent
#check Plantinga.Modal.Omnipotence.Example.limited_misses_duty
#check Plantinga.Modal.RichAttributes.omniscient_iff_content
'@
$checkPath = Join-Path ([IO.Path]::GetTempPath()) ("plantinga-check-" + [Guid]::NewGuid() + ".lean")
try {
  $utf8NoBom = New-Object System.Text.UTF8Encoding($false)
  [IO.File]::WriteAllText($checkPath, $check, $utf8NoBom)
  lake env lean $checkPath
  $checkExit = $LASTEXITCODE
} finally {
  Remove-Item -LiteralPath $checkPath -ErrorAction SilentlyContinue
}
exit $checkExit
