import Research.HFCorrelationKinetic

/-!
# Rational kinetic parameters and uniform integer nuclear scaling

The intrinsic derivative is continuous because the canonical physical
coefficient is locally analytic. A negative derivative can therefore be
chosen at a positive rational kinetic parameter. The true analytic kinetic
remainder supplies a uniform quadratic bound, which is transported by the
proved bijections of the original two variational classes.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFRationalKinetic

open Research.HFIntrinsicCoefficient Research.HFIntrinsicRegularity
  Research.HFCorrelationKinetic Research.HFDilationVariational Filter Set
open scoped Topology

variable {N : Type*} [Fintype N]

theorem quantitative_kinetic_bound_of_derivative_neg
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j)
    (hneg : deriv (correlationCoefficient Z A) s < 0) :
    ∃ d : ℝ, 0 < d ∧ ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 → ∃ u : CorrelatedState, ∃ v : HFState,
        (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
        (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2 := by
  obtain ⟨dE, hdE, R, hR, hmin⟩ := exists_actual_kinetic_difference_expansion s hs Z hZ A hpos
  let B : ℝ := ‖R 0‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound : ∀ᶠ lam in 𝓝 (0 : ℝ), ‖R lam‖ < B :=
    hR.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨dR, hdR, hbR⟩ := Metric.mem_nhds_iff.mp hbound
  let a := -deriv (correlationCoefficient Z A) s
  have ha : 0 < a := neg_pos.mpr hneg
  let lam0 := min (dE / 2) (min (dR / 2) (a / (2 * B)))
  have hlam0 : 0 < lam0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨a / 2, by positivity, lam0, hlam0, ?_⟩
  intro lam hlam hl
  have hlE : lam < dE := lt_of_le_of_lt (hl.trans (min_le_left _ _)) (by linarith)
  have hlR : lam < dR := lt_of_le_of_lt
    (hl.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hr : |R lam| ≤ B := le_of_lt (by
    simpa only [Real.norm_eq_abs] using hbR (by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hlam] using hlR))
  have hsmall : B * lam ≤ a / 2 := by
    have hx : lam ≤ a / (2 * B) := hl.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hx
    nlinarith
  obtain ⟨u, v, hu, hv, hk⟩ := hmin lam hlam.le hlE
  refine ⟨u, v, hu, hv, ?_⟩
  rw [hk]
  have hh := Research.HF.cubic_remainder_upper_bound (d := a) hlam.le hr hsmall
  dsimp only [a] at hh ⊢
  nlinarith

theorem exists_rational_quantitative_reversal_of_drop
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFVirtualSpace.Position)
    (hpos : ∃ j, 0 < Z j) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hdrop : correlationCoefficient Z A b < correlationCoefficient Z A a) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ∈ Ioo a b ∧
      ∃ d : ℝ, 0 < d ∧ ∃ lam0 : ℝ, 0 < lam0 ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam0 → ∃ u : CorrelatedState, ∃ v : HFState,
          (∀ w : CorrelatedState, correlatedEnergy Z A (q : ℝ) lam u ≤ correlatedEnergy Z A (q : ℝ) lam w) ∧
          (∀ w : HFState, hfEnergy Z A (q : ℝ) lam v ≤ hfEnergy Z A (q : ℝ) lam w) ∧
          Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2 := by
  have hcont : ContinuousOn (correlationCoefficient Z A) (Icc a b) := by
    intro t ht
    exact (correlationCoefficient_analytic t (lt_of_lt_of_le ha ht.1) Z hZ A hpos).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (correlationCoefficient Z A) (Ioo a b) := by
    intro t ht
    exact ((correlationCoefficient_analytic t (ha.trans ht.1) Z hZ A hpos).differentiableAt
      (by norm_num)).differentiableWithinAt
  obtain ⟨s, hs, hneg⟩ := Research.HF.exists_negative_derivative hab hcont hdiff hdrop
  have hC := correlationCoefficient_analytic s (ha.trans hs.1) Z hZ A hpos
  have hD : ContinuousAt (deriv (correlationCoefficient Z A)) s :=
    ((hC.fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const).continuousAt
  obtain ⟨q, hq, hqneg⟩ := Research.HF.exists_rational_negative_in_interval hs hD hneg
  have hqpos : 0 < (q : ℝ) := ha.trans hq.1
  refine ⟨q, by exact_mod_cast hqpos, hq, ?_⟩
  exact quantitative_kinetic_bound_of_derivative_neg (q : ℝ) hqpos Z hZ A hpos hqneg

/-- Transport the proved quantitative minima to standard physical kinetic
and interaction coefficients, uniformly for all sufficiently large integer
charge multipliers. -/
theorem integer_scaled_minimum_family
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position)
    (d lam0 : ℝ) (hlam0 : 0 < lam0)
    (hmin : ∀ lam : ℝ, 0 < lam → lam ≤ lam0 → ∃ u : CorrelatedState, ∃ v : HFState,
      (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
      (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
      Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      ∃ u : CorrelatedState, ∃ v : HFState,
        (∀ w : CorrelatedState,
          correlatedEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1 u ≤
          correlatedEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1 w) ∧
        (∀ w : HFState,
          hfEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1 v ≤
          hfEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1 w) ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -(s ^ 2 * d) := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / lam0)
  have hM0pos : (0 : ℝ) < M0 := (one_div_pos.mpr hlam0).trans hM0
  refine ⟨M0, by exact_mod_cast hM0pos, ?_⟩
  intro M hM
  have hMpos : (0 : ℝ) < M := hM0pos.trans_le (by exact_mod_cast hM)
  let lam : ℝ := 1 / (M : ℝ)
  have hlam : 0 < lam := one_div_pos.mpr hMpos
  have hl : lam ≤ lam0 := by
    apply (div_le_iff₀ hMpos).mpr
    have hh : 1 / lam0 < (M : ℝ) := hM0.trans_le (by exact_mod_cast hM)
    have hh' := (div_lt_iff₀ hlam0).mp hh
    nlinarith
  obtain ⟨u, v, hu, hv, hk⟩ := hmin lam hlam hl
  let u' := correlatedDilation (s / lam) (div_pos hs hlam) u
  let v' := hfDilation (s / lam) (div_pos hs hlam) v
  have hcharges : (fun j => Z j / lam) = (fun j => (M : ℝ) * Z j) := by
    funext j
    dsimp [lam]
    field_simp
  have hpositions : (fun j => (lam / s) • A j) = (fun j => ((M : ℝ) * s)⁻¹ • A j) := by
    funext j
    congr 1
    dsimp [lam]
    field_simp
  have hu' := (correlated_minimum_scaling Z A hs hlam u).mp hu
  have hv' := (hf_minimum_scaling Z A hs hlam v).mp hv
  rw [hcharges, hpositions] at hu' hv'
  refine ⟨u', v', hu', hv', ?_⟩
  rw [kinetic_difference_scaling u v hs hlam]
  calc
    _ ≤ (s / lam) ^ 2 * (-d * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ = -(s ^ 2 * d) := by field_simp

omit [Fintype N] in
theorem rational_scaled_positions (q : ℚ) (M : ℕ)
    (A : N → Research.HFVirtualSpace.Position)
    (hA : ∀ j i, ∃ a : ℚ, A j i = (a : ℝ)) :
    ∀ j i, ∃ a : ℚ, (((M : ℝ) * (q : ℝ))⁻¹ • A j) i = (a : ℝ) := by
  intro j i
  obtain ⟨a, ha⟩ := hA j i
  refine ⟨((M : ℚ) * q)⁻¹ * a, ?_⟩
  change ((M : ℝ) * (q : ℝ))⁻¹ * A j i = _
  rw [ha]
  norm_cast

/-- A drop for integer base charges at fixed rational positions yields
one positive rational kinetic parameter and a uniform negative physical
kinetic bound for all sufficiently large integer charge multipliers. -/
theorem uniform_integer_charge_family_of_drop
    (Z : N → ℕ) (hpos : ∃ j, 0 < Z j) (A : N → Research.HFVirtualSpace.Position)
    (hA : ∀ j i, ∃ a : ℚ, A j i = (a : ℝ))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hdrop : correlationCoefficient (fun j => (Z j : ℝ)) A b <
      correlationCoefficient (fun j => (Z j : ℝ)) A a) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ∈ Ioo a b ∧ ∃ c : ℝ, 0 < c ∧
      ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
        (∀ j i, ∃ a : ℚ, (((M : ℝ) * (q : ℝ))⁻¹ • A j) i = (a : ℝ)) ∧
        ∃ u : CorrelatedState, ∃ v : HFState,
          (∀ w : CorrelatedState,
            correlatedEnergy (fun j => ((M * Z j : ℕ) : ℝ))
              (fun j => ((M : ℝ) * (q : ℝ))⁻¹ • A j) 1 1 u ≤
            correlatedEnergy (fun j => ((M * Z j : ℕ) : ℝ))
              (fun j => ((M : ℝ) * (q : ℝ))⁻¹ • A j) 1 1 w) ∧
          (∀ w : HFState,
            hfEnergy (fun j => ((M * Z j : ℕ) : ℝ))
              (fun j => ((M : ℝ) * (q : ℝ))⁻¹ • A j) 1 1 v ≤
            hfEnergy (fun j => ((M * Z j : ℕ) : ℝ))
              (fun j => ((M : ℝ) * (q : ℝ))⁻¹ • A j) 1 1 w) ∧
          Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -c := by
  have hZ : ∀ j, 0 ≤ (Z j : ℝ) := fun j => Nat.cast_nonneg _
  have hpos' : ∃ j, 0 < (Z j : ℝ) := by
    obtain ⟨j, hj⟩ := hpos
    exact ⟨j, by exact_mod_cast hj⟩
  obtain ⟨q, hq, hqi, d, hd, lam0, hlam0, hmin⟩ :=
    exists_rational_quantitative_reversal_of_drop (fun j => (Z j : ℝ)) hZ A hpos' a b ha hab hdrop
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨M0, hM0, hfamily⟩ := integer_scaled_minimum_family (q : ℝ) hq'
    (fun j => (Z j : ℝ)) A d lam0 hlam0 hmin
  refine ⟨q, hq, hqi, (q : ℝ) ^ 2 * d, mul_pos (sq_pos_of_pos hq') hd, M0, hM0, ?_⟩
  intro M hM
  refine ⟨rational_scaled_positions q M A hA, ?_⟩
  simpa only [Nat.cast_mul] using hfamily M hM

end Research.HFRationalKinetic
