import Research.HFCorrelationBounds
import Research.HFRationalResonance

/-!
# Strict decrease of the actual correlation coefficient

The two estimates concern the same positive rational four-nucleus geometry.
Both energies are the infima over their original complete continuum classes.
Every ground, gap, response, and resonant coupling input is constructed by
the preceding actual Coulomb theorems.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFActualCoefficientDrop

open Research.HFIntrinsicCoefficient Research.HFBalancedProfiles
open Research.HFClusterLowMode Research.HFCorrelationBounds

/-- The original four positive Coulomb nuclei at one fixed positive rational
geometry have a strictly decreasing intrinsic correlation coefficient
between two positive kinetic parameters. -/
theorem exists_positive_rational_geometry_with_coefficient_drop :
    ∃ (a b : ℚ) (s : ℝ), 0 < a ∧ 0 < b ∧ 0 < s ∧ s < 1 ∧
      correlationCoefficient paperCharges (paperGeometry a b) 1 <
        correlationCoefficient paperCharges (paperGeometry a b) s := by
  obtain ⟨s, hs, K, hs1, hK, hfamily⟩ :=
    HFRationalResonance.exists_rational_resonant_and_detuned_geometry
  have hL : 0 < 2 * (K ^ 2 + 1) := by positivity
  obtain ⟨a, b, v, ha, hb, hm, ho, he, _, hlarge, Ghi, Glo, hforce⟩ :=
    hfamily (2 * (K ^ 2 + 1)) hL
  let rhi := paperReference 1 zero_lt_one a b
  let rlo := paperReference s hs a b
  have hupper : correlationCoefficient paperCharges (paperGeometry a b) 1 ≤
      -(HFCoulombMixing.coupling rhi.orbital v ^ 2 / (2 * excess rhi v)) := by
    have h := correlationCoefficient_upper rhi zero_lt_one paperCharges_nonnegative Ghi v hm ho
    simpa only [excess, hm, mul_one] using h
  have hlower := correlationCoefficient_lower rlo hs paperCharges_nonnegative Glo
  have hsquare : ‖HFExactMinimum.forcing rlo hs paperCharges_nonnegative Glo‖ ^ 2 ≤ K ^ 2 := by
    nlinarith [norm_nonneg (HFExactMinimum.forcing rlo hs paperCharges_nonnegative Glo)]
  have hquot : K ^ 2 + 1 <
      HFCoulombMixing.coupling rhi.orbital v ^ 2 / (2 * excess rhi v) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) he)).mpr
    nlinarith only [hlarge]
  refine ⟨a, b, s, ha, hb, hs, hs1, ?_⟩
  linarith only [hupper, hlower, hsquare, hquot]

end Research.HFActualCoefficientDrop
