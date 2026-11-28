import Research.HFIntrinsicRegularity
import Research.HFExactMinimum

/-!
# Intrinsic coefficients equal the actual form-space responses

The physical exact Rayleigh response and the full complex HF graph response
are identified with the canonical positive-coupling Taylor coefficients by
uniqueness of the actual global minimum value.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFResponseIdentification

open Research.HFIntrinsicCoefficient Research.HFIntrinsicRegularity
  Research.HFTaylorUniqueness Research.HFEnergyDerivatives Research.HFDilationVariational
  Filter Set
open scoped Topology BigOperators InnerProductSpace

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Research.HFVirtualSpace.Position}
variable (r : Research.HFVirtualSpace.GroundReference s Z A)
  (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)
local instance : InnerProductSpace ℝ (Research.HFExactPhysicalSpace.Virtual r hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (Research.HFExactPhysicalSpace.Virtual r hs hZ G)

/-- Every local analytic physical minimum has the same exact coefficient,
the negative squared norm of the genuine Coulomb forcing functional on the
complete antisymmetric H¹ energy complement. -/
theorem exact_coefficients (P : MinimumPair Z A s) :
    coefficientZero P.exactEnergy 0 = 2 * r.energy ∧
      coefficientOne P.exactEnergy 0 = Research.HFExactMinimum.referenceInteraction r ∧
      coefficientTwo P.exactEnergy 0 = -‖Research.HFExactMinimum.forcing r hs hZ G‖ ^ 2 := by
  obtain ⟨lam0, hlam0, _, R, _, hR, _, _, hmin⟩ :=
    Research.HFExactMinimum.exists_global_exact_minimum_and_expansion r hs hZ G
  obtain ⟨S, hS, hfactor⟩ := slice_cubic_expansion P.exact_analytic
  apply cubic_coefficients_unique hS.continuousAt hR.continuousAt
  filter_upwards [right_small (lt_min P.radius_pos hlam0)] with lam hlam
  obtain ⟨u, hu, henergy, _⟩ := hmin lam hlam.1.le
    (le_of_lt (lt_of_lt_of_le hlam.2 (min_le_right _ _)))
  have hp : ‖((0 : ℝ), lam)‖ < P.radius := pair_norm_lt
    (by simpa using P.radius_pos) hlam.1.le (lt_of_lt_of_le hlam.2 (min_le_left _ _))
  have hv := P.exact_value (0, lam) hp hlam.1.le
  simp only [add_zero] at hv
  have hv' := hv.trans ((infimum_eq_of_minimum (correlatedEnergy Z A s lam) u hu).trans henergy)
  calc
    _ = P.exactEnergy (0, lam) := (hfactor lam).symm
    _ = _ := hv'
    _ = _ := by unfold cubic; ring

/-- The HF coefficient comes from the actual derivative of the globally
minimizing full complex graph branch, with no Taylor coefficient assumed. -/
theorem hf_coefficients (P : MinimumPair Z A s) :
    ∃ b : ℝ → (Fin 2 → r.SpinVirtual hs hZ G), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      coefficientZero P.hfEnergy 0 = 2 * r.energy ∧
      coefficientOne P.hfEnergy 0 = Research.HFPhysicalMinimum.referenceInteraction r ∧
      coefficientTwo P.hfEnergy 0 = -(∑ i, ‖deriv b 0 i‖ ^ 2) := by
  obtain ⟨lam0, hlam0, b, hb, hb0, R, hR, hmin⟩ :=
    Research.HFPhysicalMinimum.exists_global_HF_minimum_and_expansion r hs hZ G
  obtain ⟨S, hS, hfactor⟩ := slice_cubic_expansion P.hf_analytic
  refine ⟨b, hb, hb0, ?_⟩
  apply cubic_coefficients_unique hS.continuousAt hR.continuousAt
  filter_upwards [right_small (lt_min P.radius_pos hlam0)] with lam hlam
  obtain ⟨u, hu, henergy, _⟩ := hmin lam hlam.1.le
    (le_of_lt (lt_of_lt_of_le hlam.2 (min_le_right _ _)))
  have hp : ‖((0 : ℝ), lam)‖ < P.radius := pair_norm_lt
    (by simpa using P.radius_pos) hlam.1.le (lt_of_lt_of_le hlam.2 (min_le_left _ _))
  have hv := P.hf_value (0, lam) hp hlam.1.le
  simp only [add_zero] at hv
  have hv' := hv.trans ((infimum_eq_of_minimum (hfEnergy Z A s lam) u hu).trans henergy)
  calc
    _ = P.hfEnergy (0, lam) := (hfactor lam).symm
    _ = _ := hv'
    _ = _ := by unfold cubic; ring

theorem intrinsic_response_formula (hpos : ∃ j, 0 < Z j) :
    ∃ b : ℝ → (Fin 2 → r.SpinVirtual hs hZ G), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      correlationCoefficient Z A s = (∑ i, ‖deriv b 0 i‖ ^ 2) -
        ‖Research.HFExactMinimum.forcing r hs hZ G‖ ^ 2 := by
  obtain ⟨P⟩ := exists_minimumPair s hs Z hZ A hpos
  obtain ⟨b, hb, hb0, _, _, hH⟩ := hf_coefficients r hs hZ G P
  have hE := (exact_coefficients r hs hZ G P).2.2
  have hC := coefficient_eq_at P (t := 0) (by simpa using P.radius_pos)
    P.exact_analytic P.hf_analytic P.common_zero P.common_one
  simp only [add_zero, hE, hH] at hC
  refine ⟨b, hb, hb0, ?_⟩
  linarith

end Research.HFResponseIdentification
