import Research.HFMinimizerKinetic
import Research.HFDomainDilation

/-! # A quantitative negative kinetic bound for every pair of actual minima -/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFMinimizerBound

open Research.HFDilationVariational

variable {N : Type*} [Fintype N]

/-- Analytic variational rigidity removes every choice of minimizing state
from an already proved quantitative auxiliary kinetic inequality. -/
theorem exists_all_minima_radius
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j)
    (d lam0 : ℝ) (hlam0 : 0 < lam0)
    (hmin : ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
      ∃ u : CorrelatedState, ∃ v : HFState,
        IsGlobalMinimum (correlatedEnergy Z A s lam) u ∧
        IsGlobalMinimum (hfEnergy Z A s lam) v ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2) :
    ∃ cap : ℝ, 0 < cap ∧ cap ≤ lam0 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ cap →
      ∀ u : CorrelatedState, ∀ v : HFState,
        IsGlobalMinimum (correlatedEnergy Z A s lam) u →
        IsGlobalMinimum (hfEnergy Z A s lam) v →
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2 := by
  obtain ⟨r, hr, hrigid⟩ :=
    Research.HFMinimizerKinetic.exists_kinetic_rigidity s hs Z hZ A hpos
  refine ⟨min lam0 r, lt_min hlam0 hr, min_le_left _ _, ?_⟩
  intro lam hlam hsmall u v hu hv
  obtain ⟨u0, v0, hu0, hv0, hb⟩ := hmin lam hlam (hsmall.trans (min_le_left _ _))
  obtain ⟨he, hh⟩ := hrigid lam hlam.le (hsmall.trans (min_le_right _ _))
  rw [he u u0 hu hu0, hh v v0 hv hv0]
  exact hb

/-- The uniform physical margin holds for any exact and HF global minima,
so that protected, closed-shell and symmetric representatives can be chosen
without changing the negative kinetic conclusion. -/
theorem scaled_bound_for_all_minima
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position)
    (d lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ u : CorrelatedState, ∀ v : HFState,
      IsGlobalMinimum (correlatedEnergy Z A s lam) u →
      IsGlobalMinimum (hfEnergy Z A s lam) v →
      Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2)
    (u : CorrelatedState) (v : HFState)
    (hu : IsGlobalMinimum
      (correlatedEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1) u)
    (hv : IsGlobalMinimum
      (hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1) v) :
    Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -(s ^ 2 * d) := by
  obtain ⟨ue, rfl⟩ := (correlatedDilation (s / lam) (div_pos hs hlam)).surjective u
  obtain ⟨vh, rfl⟩ := (hfDilation (s / lam) (div_pos hs hlam)).surjective v
  have hb := hmin ue vh ((correlated_minimum_scaling Z A hs hlam ue).mpr hu)
    ((hf_minimum_scaling Z A hs hlam vh).mpr hv)
  calc
    _ = (s / lam) ^ 2 *
        (Research.HFDilation.kinetic ue.1.2 - Research.HFDilation.kinetic vh.1.2) :=
      kinetic_difference_scaling ue vh hs hlam
    _ ≤ (s / lam) ^ 2 * (-d * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = -(s ^ 2 * d) := by
      field_simp

end Research.HFMinimizerBound
