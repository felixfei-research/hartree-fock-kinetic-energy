import Research.HFIntrinsicRegularity
import Research.HF

/-!
# From the intrinsic correlation derivative to actual kinetic reversal

The two observables below are the original full four-spin R⁶ weak-gradient
integrals at actual global minima. The expansion uses the derivative of the
canonical positive-coupling correlation coefficient, whose existence and
analyticity were proved from the original variational classes.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFCorrelationKinetic

open Research.HFIntrinsicCoefficient Research.HFIntrinsicRegularity
  Research.HFEnergyDerivatives Research.HFJointRegularity
  Research.HFDilationVariational Filter Set
open scoped Topology

variable {N : Type*} [Fintype N]

/-- A differentiated quadratic correlation expansion on actual attained
global minima, with an analytic cubic remainder and no supplied response
coefficient or differentiable-error assumption. -/
theorem exists_actual_kinetic_difference_expansion
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧
      ∀ lam : ℝ, 0 ≤ lam → lam < δ →
        ∃ u : CorrelatedState, ∃ v : HFState,
          (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
          (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
          Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 =
            lam ^ 2 * deriv (correlationCoefficient Z A) s + lam ^ 3 * R lam := by
  obtain ⟨P⟩ := exists_minimumPair s hs Z hZ A hpos
  obtain ⟨Re, hRe, he⟩ := kinetic_response_cubic_expansion P.exact_analytic
  obtain ⟨Rh, hRh, hh⟩ := kinetic_response_cubic_expansion P.hf_analytic
  obtain ⟨h₀, h₁⟩ := common_coefficient_derivatives P hs hZ hpos
  have h₂ := coefficient_derivative_eq P hs hZ hpos
  have hEreg : ∀ᶠ p in 𝓝 (0 : Parameter), DifferentiableAt ℝ P.exactEnergy p := by
    filter_upwards [P.exact_analytic.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  have hHreg : ∀ᶠ p in 𝓝 (0 : Parameter), DifferentiableAt ℝ P.hfEnergy p := by
    filter_upwards [P.hf_analytic.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  obtain ⟨dE, hdE, hbE⟩ := Metric.mem_nhds_iff.mp hEreg
  obtain ⟨dH, hdH, hbH⟩ := Metric.mem_nhds_iff.mp hHreg
  let δ := min P.radius (min dE dH)
  have hδ : 0 < δ := lt_min P.radius_pos (lt_min hdE hdH)
  refine ⟨δ, hδ, (fun lam => Re lam - Rh lam), hRe.sub hRh, ?_⟩
  intro lam hlam hsmall
  have hp : ‖((0 : ℝ), lam)‖ < δ := pair_norm_lt (by simpa using hδ) hlam hsmall
  have hpP : ‖((0 : ℝ), lam)‖ < P.radius := lt_of_lt_of_le hp (min_le_left _ _)
  have hpE : ‖((0 : ℝ), lam)‖ < dE :=
    lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
  have hpH : ‖((0 : ℝ), lam)‖ < dH :=
    lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨u, hu, humin⟩ := P.exact_minimum (0, lam) hpP hlam
  obtain ⟨v, hv, hvmin⟩ := P.hf_minimum (0, lam) hpP hlam
  simp only [add_zero] at hu hv humin hvmin
  have hPE : ∀ p : Parameter, ‖p‖ < P.radius → 0 ≤ p.2 →
      ∀ w : CorrelatedState, P.exactEnergy p ≤ correlatedEnergy Z A (s + p.1) p.2 w := by
    intro p hp hl
    obtain ⟨_, _, h⟩ := P.exact_minimum p hp hl
    exact h
  have hPH : ∀ p : Parameter, ‖p‖ < P.radius → 0 ≤ p.2 →
      ∀ w : HFState, P.hfEnergy p ≤ hfEnergy Z A (s + p.1) p.2 w := by
    intro p hp hl
    obtain ⟨_, _, h⟩ := P.hf_minimum p hp hl
    exact h
  have hKu := Research.HFExactJointKinetic.kinetic_response_of_physical_minimum
    Z A s lam P.radius P.exactEnergy (hbE (by simpa using hpE)) hlam hpP hPE u hu
  have hKv := Research.HFJointKinetic.kinetic_response_of_physical_minimum
    Z A s lam P.radius P.hfEnergy (hbH (by simpa using hpH)) hlam hpP hPH v hv
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro w
    rw [hu]
    exact humin w
  · intro w
    rw [hv]
    exact hvmin w
  · rw [hKu, hKv, he, hh, h₀, h₁, h₂]
    ring

/-- A strictly negative derivative of the intrinsic coefficient gives a
strictly negative actual kinetic difference for every sufficiently small
positive electron-repulsion coupling. -/
theorem negative_kinetic_difference_of_derivative_neg
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j)
    (hneg : deriv (correlationCoefficient Z A) s < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, 0 < lam → lam < δ →
      ∃ u : CorrelatedState, ∃ v : HFState,
        (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
        (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 < 0 := by
  obtain ⟨d, hd, R, hR, hmin⟩ := exists_actual_kinetic_difference_expansion s hs Z hZ A hpos
  have hcont : ContinuousAt (fun lam => deriv (correlationCoefficient Z A) s + lam * R lam) 0 :=
    continuousAt_const.add (continuousAt_id.mul hR.continuousAt)
  have hlim : Tendsto (fun lam => deriv (correlationCoefficient Z A) s + lam * R lam)
      (𝓝 (0 : ℝ)) (𝓝 (deriv (correlationCoefficient Z A) s)) := by
    simpa only [zero_mul, add_zero] using hcont.tendsto
  have hnear := hlim.eventually (eventually_lt_nhds hneg)
  obtain ⟨dR, hdR, hbR⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min d dR, lt_min hd hdR, ?_⟩
  intro lam hlam hsmall
  obtain ⟨u, v, hu, hv, hkin⟩ := hmin lam hlam.le
    (lt_of_lt_of_le hsmall (min_le_left _ _))
  have hRneg : deriv (correlationCoefficient Z A) s + lam * R lam < 0 :=
    hbR (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos hlam] using lt_of_lt_of_le hsmall (min_le_right _ _))
  refine ⟨u, v, hu, hv, ?_⟩
  rw [hkin]
  calc
    _ = lam ^ 2 * (deriv (correlationCoefficient Z A) s + lam * R lam) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hlam) hRneg

/-- The manuscript's mean-value step now acts on the actual intrinsic
coefficient and concludes a reversal for original physical minimizing states. -/
theorem exists_negative_kinetic_of_coefficient_drop
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFVirtualSpace.Position)
    (hpos : ∃ j, 0 < Z j) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hdrop : correlationCoefficient Z A b < correlationCoefficient Z A a) :
    ∃ s ∈ Ioo a b, ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, 0 < lam → lam < δ →
      ∃ u : CorrelatedState, ∃ v : HFState,
        (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
        (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 < 0 := by
  have hcont : ContinuousOn (correlationCoefficient Z A) (Icc a b) := by
    intro t ht
    exact (correlationCoefficient_analytic t (lt_of_lt_of_le ha ht.1) Z hZ A hpos).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (correlationCoefficient Z A) (Ioo a b) := by
    intro t ht
    exact ((correlationCoefficient_analytic t (ha.trans ht.1) Z hZ A hpos).differentiableAt
      (by norm_num)).differentiableWithinAt
  obtain ⟨s, hs, hneg⟩ := Research.HF.exists_negative_derivative hab hcont hdiff hdrop
  exact ⟨s, hs, negative_kinetic_difference_of_derivative_neg s (ha.trans hs.1) Z hZ A hpos hneg⟩

end Research.HFCorrelationKinetic
