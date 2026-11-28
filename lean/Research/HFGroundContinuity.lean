import Research.HFClusterSeparation
import Research.HFNuclearContinuity

/-! # Actual Coulomb bottom energies under nuclear displacement -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFGroundContinuity

open MeasureTheory Set Filter Metric
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation
open scoped Topology BigOperators

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N M : Type*} [Fintype N] [Fintype M]

theorem groundEnergy_negative (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) : groundEnergy s hs Z hZ A hpos < 0 := by
  obtain ⟨_, hn, _, _, _, _⟩ :=
    Classical.choose_spec (HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos)
  exact hn

/-- Every normalized nonpositive-energy state has a uniform actual H¹ bound,
with the same constant for all nuclear positions. -/
theorem uniform_nonpositive_form_bound (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : N → Position) (u : Domain),
      massSquared u = 1 → coulombForm s Z A u u ≤ 0 → ‖u‖ ^ 2 ≤ K := by
  obtain ⟨C, hC, hb⟩ := finite_nuclei_infinitesimal_bound Z hZ (s / 4) (by positivity)
  refine ⟨1 + 4 * C / s, by positivity, ?_⟩
  intro A u hm he
  have h := hb A u
  rw [coulombForm_diagonal] at he
  rw [hm] at h
  have hg : gradientSquared u ≤ 4 * C / s := by
    apply (le_div_iff₀ hs).mpr
    nlinarith
  rw [formDomain_norm_identity, hm]
  exact add_le_add_left hg 1

private theorem bilinear_diagonal_abs_le (Q : Domain →L[ℝ] Domain →L[ℝ] ℝ) (u : Domain) :
    |Q u u| ≤ ‖Q‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖Q u‖ * ‖u‖ := (Q u).le_opNorm u
    _ ≤ (‖Q‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm u) (norm_nonneg u)
    _ = _ := by ring

/-- Uniform quantitative stability of the actual bottom energy in the full
Coulomb form-operator norm. Both minimizers are constructed from existence. -/
theorem groundEnergy_form_stability (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B : N → Position),
      |groundEnergy s hs Z hZ A hpos - groundEnergy s hs Z hZ B hpos| ≤
        ‖coulombForm s Z A - coulombForm s Z B‖ * K := by
  obtain ⟨K, hK, hbound⟩ := uniform_nonpositive_form_bound s hs Z hZ
  refine ⟨K, hK, ?_⟩
  have hone (A B : N → Position) :
      groundEnergy s hs Z hZ A hpos - groundEnergy s hs Z hZ B hpos ≤
        ‖coulombForm s Z A - coulombForm s Z B‖ * K := by
    obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ B hpos
    have hnorm : ‖u‖ ^ 2 ≤ K := hbound B u hm (he.trans_le (groundEnergy_negative s hs Z hZ B hpos).le)
    have hmin := groundEnergy_lower_bound s hs Z hZ A hpos u
    rw [hm, mul_one] at hmin
    have hdiff := bilinear_diagonal_abs_le (coulombForm s Z A - coulombForm s Z B) u
    have hdiag : (coulombForm s Z A - coulombForm s Z B) u u =
        coulombForm s Z A u u - groundEnergy s hs Z hZ B hpos := by
      simp only [ContinuousLinearMap.sub_apply, he]
    rw [hdiag] at hdiff
    have hb := hdiff.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    exact (by linarith : groundEnergy s hs Z hZ A hpos - groundEnergy s hs Z hZ B hpos ≤
      coulombForm s Z A u u - groundEnergy s hs Z hZ B hpos).trans ((le_abs_self _).trans hb)
  intro A B
  apply abs_le.mpr
  constructor
  · have h := hone B A
    rw [norm_sub_rev] at h
    linarith
  · exact hone A B

/-- Actual finite-nuclear bottom energies are continuous even through nuclear
collisions; no eigenvector branch or simplicity assumption is used. -/
theorem groundEnergy_continuous (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    Continuous (fun A : N → Position => groundEnergy s hs Z hZ A hpos) := by
  obtain ⟨K, hK, hb⟩ := groundEnergy_form_stability s hs Z hZ hpos
  apply continuous_iff_continuousAt.mpr
  intro A
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp
    ((HFNuclearContinuity.coulombForm_continuous_geometry s Z).tendsto A)
    (ε / K) (div_pos hε hK)
  filter_upwards [h] with B hB
  rw [Real.dist_eq]
  calc
    _ ≤ ‖coulombForm s Z B - coulombForm s Z A‖ * K := hb B A
    _ < (ε / K) * K := mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hB) hK
    _ = ε := div_mul_cancel₀ _ hK.ne'

/-- Bottom energies are intrinsic to the actual quadratic form. -/
theorem groundEnergy_eq_of_form_eq (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (heq : ∀ u : Domain, coulombForm s ZA A u u = coulombForm s ZB B u u) :
    groundEnergy s hs ZA hZA A hposA = groundEnergy s hs ZB hZB B hposB := by
  apply le_antisymm
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs ZB hZB B hposB
    have h := groundEnergy_lower_bound s hs ZA hZA A hposA u
    simpa only [hm, mul_one, heq u, he] using h
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs ZA hZA A hposA
    have h := groundEnergy_lower_bound s hs ZB hZB B hposB u
    rw [hm, mul_one, ← heq u, he] at h
    exact h

/-- Rigidly translating every actual nucleus preserves the bottom energy. -/
theorem groundEnergy_translate (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) (a : Position) :
    groundEnergy s hs Z hZ (fun j => a + A j) hpos = groundEnergy s hs Z hZ A hpos := by
  apply le_antisymm
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ A hpos
    have h := groundEnergy_lower_bound s hs Z hZ (fun j => a + A j) hpos
      (HFTranslation.translate (Fin 3) (-a) u)
    rw [HFTranslation.massSquared_translate, hm, mul_one, HFTranslation.coulombForm_translate] at h
    simpa only [neg_add_cancel_left, he] using h
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ (fun j => a + A j) hpos
    have h := groundEnergy_lower_bound s hs Z hZ A hpos (HFTranslation.translate (Fin 3) a u)
    rw [HFTranslation.massSquared_translate, hm, mul_one, HFTranslation.coulombForm_translate, he] at h
    exact h

end Research.HFGroundContinuity
