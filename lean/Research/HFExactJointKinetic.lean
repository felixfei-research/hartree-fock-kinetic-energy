import Research.HFExactJointPhysical
import Research.HFEnergyDerivatives

/-!
# Actual exact kinetic response and differentiated remainder

The kinetic observable is the original R⁶ four-spin weak-gradient integral.
Its equality with the kinetic-parameter derivative follows directly from
the full physical variational minimum and the affine parameter dependence.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFExactJointKinetic

open Research.HFJointRegularity Research.HFEnergyDerivatives
  Research.HFDilationVariational Filter
open scoped Topology

variable {N : Type*} [Fintype N]

theorem correlatedEnergy_kinetic_shift (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position)
    (s lam t : ℝ) (u : CorrelatedState) :
    correlatedEnergy Z A (s + t) lam u = correlatedEnergy Z A s lam u +
      t * Research.HFDilation.kinetic u.1.2 := by
  unfold correlatedEnergy stateEnergy Research.HFDilation.coulombEnergy
  ring

/-- Every actual attained correlated minimum satisfies Hellmann--Feynman for the
true kinetic integral. The minimizing state itself need not be differentiated. -/
theorem kinetic_response_of_physical_minimum
    (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s lam δ : ℝ)
    (E : Parameter → ℝ) (hE : DifferentiableAt ℝ E (0, lam))
    (hlam : 0 ≤ lam) (hp : ‖((0 : ℝ), lam)‖ < δ)
    (hmin : ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
      ∀ v : CorrelatedState, E p ≤ correlatedEnergy Z A (s + p.1) p.2 v)
    (u : CorrelatedState) (hu : correlatedEnergy Z A s lam u = E (0, lam)) :
    Research.HFDilation.kinetic u.1.2 = kineticResponse E lam := by
  have hmap : HasDerivAt (fun t : ℝ => (t, lam)) kineticDirection 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) lam)
  have hd := hE.hasFDerivAt.comp_hasDerivAt 0 hmap
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(t, lam)‖ < δ :=
    (isOpen_lt (continuous_id.prodMk continuous_const).norm continuous_const).mem_nhds hp
  have hupper : ∀ᶠ t in 𝓝 (0 : ℝ), E (t, lam) ≤ correlatedEnergy Z A s lam u +
      t * Research.HFDilation.kinetic u.1.2 := by
    filter_upwards [hnear] with t ht
    have h := hmin (t, lam) ht hlam u
    rwa [correlatedEnergy_kinetic_shift] at h
  have he := minimum_value_derivative hd.differentiableAt hu.symm hupper
  have hder : deriv (fun t : ℝ => E (t, lam)) 0 = kineticResponse E lam := by
    simpa only [kineticResponse, directional, axis, couplingDirection,
      Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] using hd.deriv
  exact he.symm.trans hder

/-- Both the actual energy and the actual kinetic expectation have cubic
analytic remainders. The kinetic coefficients are the genuine derivatives
of the corresponding energy coefficients in the kinetic parameter. -/
theorem exists_actual_correlated_energy_and_kinetic_expansions
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ E : Parameter → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∃ Renergy Rkinetic : ℝ → ℝ,
        ContDiffAt ℝ ⊤ Renergy 0 ∧ ContDiffAt ℝ ⊤ Rkinetic 0 ∧
        ∀ lam : ℝ, 0 ≤ lam → lam < δ → ∃ u : CorrelatedState,
          (∀ v : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam v) ∧
          correlatedEnergy Z A s lam u = coefficientZero E 0 +
            lam * coefficientOne E 0 + lam ^ 2 * coefficientTwo E 0 + lam ^ 3 * Renergy lam ∧
          Research.HFDilation.kinetic u.1.2 = deriv (coefficientZero E) 0 +
            lam * deriv (coefficientOne E) 0 + lam ^ 2 * deriv (coefficientTwo E) 0 +
              lam ^ 3 * Rkinetic lam := by
  obtain ⟨ε, hε, d, hd, E, hE, hE0, hmin⟩ :=
    Research.HFExactJointPhysical.exists_actual_joint_analytic_correlated_minimum
      (s := s) (Z := Z) (A := A) hs hZ hpos
  have hregular : ∀ᶠ p in 𝓝 (0 : Parameter), DifferentiableAt ℝ E p := by
    filter_upwards [hE.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  obtain ⟨dE, hdE, hbE⟩ := Metric.mem_nhds_iff.mp hregular
  obtain ⟨Re, hRe, henergy⟩ := energy_cubic_expansion hE
  obtain ⟨Rk, hRk, hkinetic⟩ := kinetic_response_cubic_expansion hE
  refine ⟨ε, hε, min d dE, lt_min hd hdE, E, hE, hE0, Re, Rk, hRe, hRk, ?_⟩
  intro lam hlam hsmall
  have hp : ‖((0 : ℝ), lam)‖ < min d dE := by
    simpa only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg hlam,
      max_eq_right hlam] using hsmall
  have hpd : ‖((0 : ℝ), lam)‖ < d := lt_of_lt_of_le hp (min_le_left _ _)
  have hpE : ‖((0 : ℝ), lam)‖ < dE := lt_of_lt_of_le hp (min_le_right _ _)
  have hEd : DifferentiableAt ℝ E (0, lam) := hbE (by simpa using hpE)
  obtain ⟨u, hu, hv⟩ := hmin (0, lam) hpd hlam
  simp only [add_zero] at hu hv
  have hbound : ∀ p : Parameter, ‖p‖ < d → 0 ≤ p.2 →
      ∀ v : CorrelatedState, E p ≤ correlatedEnergy Z A (s + p.1) p.2 v := by
    intro p hp hl
    obtain ⟨_, _, hh⟩ := hmin p hp hl
    exact hh
  have hKu := kinetic_response_of_physical_minimum Z A s lam d E hEd hlam hpd hbound u hu
  refine ⟨u, ?_, ?_, ?_⟩
  · intro v
    rw [hu]
    exact hv v
  · rw [hu]
    simpa only [axis, couplingDirection, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
      using henergy lam
  · rw [hKu]
    exact hkinetic lam

end Research.HFExactJointKinetic
