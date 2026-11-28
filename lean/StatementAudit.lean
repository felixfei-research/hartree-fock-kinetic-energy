import Research
import Lean

/-!
Expose the actual types and modeling definitions used by the original-paper
consistency review. The final theorem must begin with an existential, with
no externally supplied scientific premises. The public record is expanded
so that its names cannot hide weaker statements.
-/

set_option pp.universes false
set_option pp.proofs false

open Lean in
run_cmd do
  let env ← getEnv
  let name := `Research.HFFullCounterexample.exists_full_coulomb_counterexample
  match env.find? name with
  | some (.thmInfo info) =>
    unless info.type.getAppFn.isConstOf ``Exists do
      throwError "The main theorem has outer premises or is not an existential theorem"
    logInfo "MAIN_ENTRY_HAS_NO_OUTER_PREMISES"
  | _ => throwError "The main entrypoint is not a kernel theorem"

-- The exact final quantifiers and all same-state certificate fields.
#print Research.HFFullCounterexample.exists_full_coulomb_counterexample
#print axioms Research.HFFullCounterexample.exists_full_coulomb_counterexample
#print Research.HFFullCounterexample.CertifiedSystem
#print Research.HFExactProtection.ProtectedMinimum
#print Research.HFExactIsolation.IsolatedSimpleGround
#print Research.HFExactIsolation.HasRealResolvent

-- Genuine continuous Sobolev, Coulomb and full complex Slater meanings.
#print Research.HFDilation.WeakH1
#print Research.HFSobolev.HasWeakGradient
#print Research.HFPhysicalClass.IsSlater
#print Research.HFDilationVariational.CorrelatedAdmissible
#print Research.HFDilationVariational.HFAdmissible
#print Research.HFDilation.kinetic
#print Research.HFDilation.coulombEnergy
#print Research.HFSpatialCoulomb.PreservesPotentialAE
#check Research.HFSobolev.physical_injective
#check Research.HFMollification.smoothCore_dense
#check Research.HFFormExtension.coulomb_infinitesimal_form_bound_H1
#check Research.HFTwoElectronForms.spin_repulsion_infinitesimal_form_bound_H1
#check Research.HFTwoElectronForms.spin_nuclear_infinitesimal_form_bound_H1
#check Research.HFTwoElectronForms.spin_coulomb_potential_integrable
#check Research.HFSlaterDomain.slater_orbitals_have_H1_representatives
#check Research.HFWedgeDomain.slater_hasWeakH1_iff
#check Research.HFWedgeDomain.finite_energy_slater_kinetic

-- Actual self-adjoint operators, full operator domains and ground states.
#check Research.HFUnboundedCoulomb.coulombOperator_domain_iff
#check Research.HFActualGround.exists_simple_isolated_negative_ground
#check Research.HFActualGround.exists_analytic_global_HF_minimum
#check Research.HFClosedShell.exists_closedShell_global_HF_minimum
#check Research.HFExactOperator.coulombOperator_domain_iff
#check Research.HFExactIsolation.isolated_simple_ground

-- Intrinsic coefficients of actual minima, actual trial bounds and resonance.
#check Research.HFIntrinsicRegularity.correlationCoefficient_analytic
#check Research.HFCorrelationKinetic.exists_actual_kinetic_difference_expansion
#check Research.HFCorrelationBounds.correlationCoefficient_lower
#check Research.HFCorrelationBounds.correlationCoefficient_upper
#check Research.HFRationalResonance.exists_rational_resonant_and_detuned_geometry
#check Research.HFActualCoefficientDrop.exists_positive_rational_geometry_with_coefficient_drop

-- Fixed literal paper geometry, integer charges and true dilation.
#print Research.HFClusterLowMode.paperCharges
#print Research.HFClusterLowMode.paperGeometry
#print Research.HFScaledPaperGeometry.baseIntegerCharges
#print Research.HFScaledPaperGeometry.integerCharges
#check Research.HFScaledPaperGeometry.paperGeometry_rational
#check Research.HFDilation.physical_energy_scaling
#check Research.HFDilationVariational.correlated_minimum_scaling
#check Research.HFDilationVariational.hf_minimum_scaling
#check Research.HFDilationVariational.kinetic_difference_scaling
#check Research.HFMinimizerBound.scaled_bound_for_all_minima
#check Research.HFFullCounterexample.scale_certificate
