import Research.HFIntrinsicRegularity

/-! # The actual kinetic expectation is independent of minimizing-state choices -/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFMinimizerKinetic

open Research.HFIntrinsicCoefficient Research.HFIntrinsicRegularity
  Research.HFEnergyDerivatives Research.HFJointRegularity
  Research.HFDilationVariational Filter
open scoped Topology

variable {N : Type*} [Fintype N]

/-- Every global minimum has the same true kinetic observable, separately
in the exact and HF original classes. This permits choosing protected or
closed-shell representatives without changing a proved kinetic bound. -/
theorem exists_kinetic_rigidity
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
      (∀ u v : CorrelatedState,
        IsGlobalMinimum (correlatedEnergy Z A s lam) u →
        IsGlobalMinimum (correlatedEnergy Z A s lam) v →
        Research.HFDilation.kinetic u.1.2 = Research.HFDilation.kinetic v.1.2) ∧
      (∀ u v : HFState,
        IsGlobalMinimum (hfEnergy Z A s lam) u →
        IsGlobalMinimum (hfEnergy Z A s lam) v →
        Research.HFDilation.kinetic u.1.2 = Research.HFDilation.kinetic v.1.2) := by
  obtain ⟨P⟩ := exists_minimumPair s hs Z hZ A hpos
  have hEreg : ∀ᶠ p in 𝓝 (0 : Parameter), DifferentiableAt ℝ P.exactEnergy p := by
    filter_upwards [P.exact_analytic.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  have hHreg : ∀ᶠ p in 𝓝 (0 : Parameter), DifferentiableAt ℝ P.hfEnergy p := by
    filter_upwards [P.hf_analytic.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  obtain ⟨dE, hdE, hbE⟩ := Metric.mem_nhds_iff.mp hEreg
  obtain ⟨dH, hdH, hbH⟩ := Metric.mem_nhds_iff.mp hHreg
  let d := min P.radius (min dE dH)
  have hd : 0 < d := lt_min P.radius_pos (lt_min hdE hdH)
  refine ⟨d / 2, by positivity, ?_⟩
  intro lam hlam hsmall
  have hl : lam < d := lt_of_le_of_lt hsmall (by linarith)
  have hp : ‖((0 : ℝ), lam)‖ < d := pair_norm_lt (by simpa using hd) hlam hl
  have hpP : ‖((0 : ℝ), lam)‖ < P.radius := lt_of_lt_of_le hp (min_le_left _ _)
  have hpE : ‖((0 : ℝ), lam)‖ < dE :=
    lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
  have hpH : ‖((0 : ℝ), lam)‖ < dH :=
    lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e0, he0, hemin⟩ := P.exact_minimum (0, lam) hpP hlam
  obtain ⟨h0, hh0, hhmin⟩ := P.hf_minimum (0, lam) hpP hlam
  simp only [add_zero] at he0 hh0 hemin hhmin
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
  have hKe (u : CorrelatedState) (hu : IsGlobalMinimum (correlatedEnergy Z A s lam) u) :
      Research.HFDilation.kinetic u.1.2 = kineticResponse P.exactEnergy lam := by
    have hvalue : correlatedEnergy Z A s lam u = P.exactEnergy (0, lam) :=
      le_antisymm ((hu e0).trans_eq he0) (hemin u)
    exact Research.HFExactJointKinetic.kinetic_response_of_physical_minimum
      Z A s lam P.radius P.exactEnergy (hbE (by simpa using hpE)) hlam hpP hPE u hvalue
  have hKh (u : HFState) (hu : IsGlobalMinimum (hfEnergy Z A s lam) u) :
      Research.HFDilation.kinetic u.1.2 = kineticResponse P.hfEnergy lam := by
    have hvalue : hfEnergy Z A s lam u = P.hfEnergy (0, lam) :=
      le_antisymm ((hu h0).trans_eq hh0) (hhmin u)
    exact Research.HFJointKinetic.kinetic_response_of_physical_minimum
      Z A s lam P.radius P.hfEnergy (hbH (by simpa using hpH)) hlam hpP hPH u hvalue
  exact ⟨fun u v hu hv => (hKe u hu).trans (hKe v hv).symm,
    fun u v hu hv => (hKh u hu).trans (hKh v hv).symm⟩

end Research.HFMinimizerKinetic
