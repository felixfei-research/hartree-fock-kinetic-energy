import Research.HFTrimerBalance
import Research.HFGroundGeometry

/-! # Actual finite-separation half-mass Coulomb balancing -/

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFBalancedCluster

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFTrimerBalance Research.HFGroundGeometry
open Research.HFOneBodyDilation
open scoped Topology BigOperators

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

variable {N M : Type*} [Fintype N] [Fintype M]

private theorem isolated_translated_lower (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j) (a : Position) (u : Domain) :
    groundEnergy s hs Z hZ A hpos * massSquared u ≤
      coulombForm s Z (fun j => a + A j) u u := by
  have h := groundEnergy_lower_bound s hs Z hZ A hpos (HFTranslation.translate (Fin 3) a u)
  rw [HFTranslation.massSquared_translate, HFTranslation.coulombForm_translate] at h
  exact h

/-- A weighted two-cluster bound retains the actual left and right masses.
It follows from the explicit true Coulomb IMS partition and cross bounds. -/
theorem separated_weighted_lower (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (u : Domain) :
    groundEnergy s hs ZA hZA A hposA * massSquared (localized R hR 0 u) +
      groundEnergy s hs ZB hZB B hposB * massSquared (localized R hR 1 u) ≤
        coulombForm s (charges ZA ZB) (positions R A B) u u +
          ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
            3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) * massSquared u := by
  have hm : massSquared (localized R hR 0 u) + massSquared (localized R hR 1 u) = massSquared u := by
    simpa only [Fin.sum_univ_two] using localized_mass_sum R hR u
  have hm0 : massSquared (localized R hR 0 u) ≤ massSquared u := by
    linarith only [hm, massSquared_nonneg (localized R hR 1 u)]
  have hm1 : massSquared (localized R hR 1 u) ≤ massSquared u := by
    linarith only [hm, massSquared_nonneg (localized R hR 0 u)]
  have hQA : 0 ≤ ∑ j, ZA j := Finset.sum_nonneg (fun j _ => hZA j)
  have hQB : 0 ≤ ∑ j, ZB j := Finset.sum_nonneg (fun j _ => hZB j)
  have hcB : (∑ j : M, ZB j * ∫ x, nuclearDensity (R • axis + B j) (localized R hR 0 u) x) ≤
      (4 / R) * (∑ j, ZB j) * massSquared u := by
    calc
      _ ≤ ∑ j : M, ZB j * ((4 / R) * massSquared (localized R hR 0 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 0 (B j) (hB j) u) (hZB j)
      _ = (4 / R) * (∑ j, ZB j) * massSquared (localized R hR 0 u) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm0 (mul_nonneg (by positivity) hQB)
  have hcA : (∑ j : N, ZA j * ∫ x, nuclearDensity (-(R • axis) + A j) (localized R hR 1 u) x) ≤
      (4 / R) * (∑ j, ZA j) * massSquared u := by
    calc
      _ ≤ ∑ j : N, ZA j * ((4 / R) * massSquared (localized R hR 1 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 1 (A j) (hA j) u) (hZA j)
      _ = (4 / R) * (∑ j, ZA j) * massSquared (localized R hR 1 u) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm1 (mul_nonneg (by positivity) hQA)
  have hl := isolated_translated_lower s hs ZA hZA A hposA (-(R • axis)) (localized R hR 0 u)
  have hr := isolated_translated_lower s hs ZB hZB B hposB (R • axis) (localized R hR 1 u)
  have el := energy_split_left R s ZA ZB A B (localized R hR 0 u)
  have er := energy_split_right R s ZA ZB A B (localized R hR 1 u)
  have he := localized_energy_sum R hR s (charges ZA ZB) (positions R A B) u
  rw [Fin.sum_univ_two] at he
  have herr := mul_le_mul_of_nonneg_left (imsError_bound R hR u) (show 0 ≤ s / 2 by positivity)
  linarith only [hl, hr, el, er, hcB, hcA, he, herr]

/-- Actual lower-right-well ground states have an explicitly small left
mass. No convergence or localization premise is supplied. -/
theorem ground_left_mass_bound (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4) :
    (groundEnergy s hs ZA hZA A hposA - groundEnergy s hs ZB hZB B hposB) *
      groundLocalMass s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
        (charges_pos ZA ZB hposA) R 0 (positions R A B) ≤
      (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
        3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 := by
  let u := groundOrbital s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
    (positions R A B) (charges_pos ZA ZB hposA)
  have hm : massSquared u = 1 := groundOrbital_mass _ _ _ _ _ _
  have hu : coulombForm s (charges ZA ZB) (positions R A B) u u ≤
      groundEnergy s hs ZB hZB B hposB := by
    rw [groundOrbital_energy]
    exact (separatedEnergy_le_min s hs ZA ZB hZA hZB A B hposA hposB R).trans (min_le_right _ _)
  have hmass := localized_mass_sum R hR u
  rw [Fin.sum_univ_two, hm] at hmass
  have h := separated_weighted_lower s hs ZA ZB hZA hZB A B hposA hposB R hR hA hB u
  rw [hm, mul_one] at h
  rw [groundLocalMass_eq _ _ _ _ _ R hR]
  change (_ - _) * massSquared (localized R hR 0 u) ≤ _
  have hbal := congrArg (fun t : ℝ => groundEnergy s hs ZB hZB B hposB * t) hmass
  nlinarith only [h, hu, hbal]

/-- The matching bound when the left isolated cluster is lower. -/
theorem ground_right_mass_bound (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4) :
    (groundEnergy s hs ZB hZB B hposB - groundEnergy s hs ZA hZA A hposA) *
      groundLocalMass s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
        (charges_pos ZA ZB hposA) R 1 (positions R A B) ≤
      (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
        3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 := by
  let u := groundOrbital s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
    (positions R A B) (charges_pos ZA ZB hposA)
  have hm : massSquared u = 1 := groundOrbital_mass _ _ _ _ _ _
  have hu : coulombForm s (charges ZA ZB) (positions R A B) u u ≤
      groundEnergy s hs ZA hZA A hposA := by
    rw [groundOrbital_energy]
    exact (separatedEnergy_le_min s hs ZA ZB hZA hZB A B hposA hposB R).trans (min_le_left _ _)
  have hmass := localized_mass_sum R hR u
  rw [Fin.sum_univ_two, hm] at hmass
  have h := separated_weighted_lower s hs ZA ZB hZA hZB A B hposA hposB R hR hA hB u
  rw [hm, mul_one] at h
  rw [groundLocalMass_eq _ _ _ _ _ R hR]
  change (_ - _) * massSquared (localized R hR 1 u) ≤ _
  have hbal := congrArg (fun t : ℝ => groundEnergy s hs ZA hZA A hposA * t) hmass
  nlinarith only [h, hu, hbal]


/-- The actual cutoff mass in either member of a finite separated cluster. -/
def separatedLocalMass (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (R : ℝ) (j : Fin 2) : ℝ :=
  groundLocalMass s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
    (charges_pos ZA ZB hposA) R j (positions R A B)

theorem separatedLocalMass_nonneg (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (R : ℝ) (j : Fin 2) :
    0 ≤ separatedLocalMass s hs ZA ZB hZA hZB A B hposA R j := sq_nonneg _

theorem separatedLocalMass_partition (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (R : ℝ) (hR : 0 < R) :
    separatedLocalMass s hs ZA ZB hZA hZB A B hposA R 0 +
      separatedLocalMass s hs ZA ZB hZA hZB A B hposA R 1 = 1 := by
  simp only [separatedLocalMass, groundLocalMass_eq _ _ _ _ _ R hR]
  have h := localized_mass_sum R hR (groundOrbital s hs (charges ZA ZB)
    (charges_nonneg ZA ZB hZA hZB) (positions R A B) (charges_pos ZA ZB hposA))
  simpa only [Fin.sum_univ_two, groundOrbital_mass] using h

private theorem radius_bounds_eventually (A : N → Position) (B : M → Position) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ (∀ j, ‖A j‖ ≤ R / 4) ∧ ∀ j, ‖B j‖ ≤ R / 4 := by
  let d : ℝ := (∑ j, ‖A j‖) + (∑ j, ‖B j‖) + 1
  have hA0 : 0 ≤ ∑ j, ‖A j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hB0 : 0 ≤ ∑ j, ‖B j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hd : 0 < d := by dsimp only [d]; linarith
  filter_upwards [eventually_ge_atTop (4 * d)] with R hR
  refine ⟨lt_of_lt_of_le (by positivity) hR, ?_, ?_⟩
  · intro j
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (A k)) (Finset.mem_univ j)
    dsimp only [d] at hR
    linarith only [h, hR, hB0]
  · intro j
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (B k)) (Finset.mem_univ j)
    dsimp only [d] at hR
    linarith only [h, hR, hA0]

private theorem separation_error_tendsto (s : ℝ) (ZA : N → ℝ) (ZB : M → ℝ) :
    Tendsto (fun R : ℝ => (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((hi.const_mul 4).mul_const ((∑ j, ZA j) + (∑ j, ZB j))).add
    (((hi.const_mul HFClusterSeparation.derivativeBound).pow 2).const_mul (3 * s))
  simpa only [div_eq_mul_inv, mul_zero, zero_mul, zero_pow (by omega : (2 : ℕ) ≠ 0), add_zero] using h

/-- The genuine ground mass lies in the lower right well in the detuned
limit. The spectral detuning is between two constructed actual minima. -/
theorem separatedLocalMass_tendsto_zero_of_lower_right (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (hdetune : groundEnergy s hs ZB hZB B hposB < groundEnergy s hs ZA hZA A hposA) :
    Tendsto (fun R : ℝ => separatedLocalMass s hs ZA ZB hZA hZB A B hposA R 0) atTop (𝓝 0) := by
  let g := groundEnergy s hs ZA hZA A hposA - groundEnergy s hs ZB hZB B hposB
  have hg : 0 < g := sub_pos.mpr hdetune
  have hup : Tendsto (fun R : ℝ => ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) / g) atTop (𝓝 0) := by
    simpa only [zero_div] using (separation_error_tendsto s ZA ZB).div_const g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact .of_forall (fun R => separatedLocalMass_nonneg s hs ZA ZB hZA hZB A B hposA R 0)
  · filter_upwards [radius_bounds_eventually A B] with R hR
    apply (le_div_iff₀ hg).mpr
    have h := ground_left_mass_bound s hs ZA ZB hZA hZB A B hposA hposB R hR.1 hR.2.1 hR.2.2
    simpa only [separatedLocalMass, g, mul_comm] using h

/-- The matching actual left-well concentration when its isolated energy is
lower. This statement is about the real Coulomb ground, not a model vector. -/
theorem separatedLocalMass_tendsto_one_of_lower_left (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (hdetune : groundEnergy s hs ZA hZA A hposA < groundEnergy s hs ZB hZB B hposB) :
    Tendsto (fun R : ℝ => separatedLocalMass s hs ZA ZB hZA hZB A B hposA R 0) atTop (𝓝 1) := by
  let g := groundEnergy s hs ZB hZB B hposB - groundEnergy s hs ZA hZA A hposA
  have hg : 0 < g := sub_pos.mpr hdetune
  have herr : Tendsto (fun R : ℝ => ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) / g) atTop (𝓝 0) := by
    simpa only [zero_div] using (separation_error_tendsto s ZA ZB).div_const g
  have hlow : Tendsto (fun R : ℝ => 1 - ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) / g) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using hone.sub herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [radius_bounds_eventually A B] with R hR
    have h := ground_right_mass_bound s hs ZA ZB hZA hZB A B hposA hposB R hR.1 hR.2.1 hR.2.2
    have hb : separatedLocalMass s hs ZA ZB hZA hZB A B hposA R 1 ≤
        ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
          3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) / g := by
      apply (le_div_iff₀ hg).mpr
      simpa only [separatedLocalMass, g, mul_comm] using h
    have hm := separatedLocalMass_partition s hs ZA ZB hZA hZB A B hposA R hR.1
    linarith only [hm, hb]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hm := separatedLocalMass_partition s hs ZA ZB hZA hZB A B hposA R hR
    linarith only [hm, separatedLocalMass_nonneg s hs ZA ZB hZA hZB A B hposA R 1]

private theorem unitCharges_nonnegative : ∀ j, 0 ≤ unitCharges j := fun _ => by norm_num [unitCharges]
private theorem unitCharges_positive : ∃ j, 0 < unitCharges j := ⟨0, by norm_num [unitCharges]⟩

/-- Left localized ground mass for the exact original four-centre geometry:
charge two at −R e₁ and three unit charges at R e₁−r e₂,R e₁,R e₁+r e₂. -/
def paperLeftMass (s : ℝ) (hs : 0 < s) (R r : ℝ) : ℝ :=
  separatedLocalMass s hs (fun _ : Fin 1 => 2) unitCharges (fun _ => by norm_num)
    unitCharges_nonnegative (fun _ => 0) (paperTrimerPositions r) ⟨0, by norm_num⟩ R 0

theorem paperLeftMass_continuous (s : ℝ) (hs : 0 < s) (R : ℝ) :
    Continuous (paperLeftMass s hs R) := by
  apply (groundLocalMass_continuous s hs
    (charges (fun _ : Fin 1 => 2) unitCharges)
    (charges_nonneg _ _ (fun _ => by norm_num) unitCharges_nonnegative)
    (charges_pos _ _ ⟨0, by norm_num⟩) R 0).comp
  apply continuous_pi
  intro j
  cases j with
  | inl j => exact continuous_const
  | inr j =>
    fin_cases j
    · change Continuous (fun r : ℝ => R • axis + -(r • coordinate (Fin 3) 1))
      fun_prop
    · change Continuous (fun _ : ℝ => R • axis + (0 : Position))
      exact continuous_const
    · change Continuous (fun r : ℝ => R • axis + r • coordinate (Fin 3) 1)
      fun_prop

theorem paperLeftMass_tendsto_zero (s : ℝ) (hs : 0 < s) (r : ℝ)
    (hr : paperTrimerEnergy s hs r < atomicEnergy s hs 2 (by norm_num)) :
    Tendsto (fun R : ℝ => paperLeftMass s hs R r) atTop (𝓝 0) :=
  separatedLocalMass_tendsto_zero_of_lower_right s hs (fun _ : Fin 1 => 2) unitCharges
    (fun _ => by norm_num) unitCharges_nonnegative (fun _ => 0) (paperTrimerPositions r)
    ⟨0, by norm_num⟩ unitCharges_positive hr

theorem paperLeftMass_tendsto_one (s : ℝ) (hs : 0 < s) (r : ℝ)
    (hr : atomicEnergy s hs 2 (by norm_num) < paperTrimerEnergy s hs r) :
    Tendsto (fun R : ℝ => paperLeftMass s hs R r) atTop (𝓝 1) :=
  separatedLocalMass_tendsto_one_of_lower_left s hs (fun _ : Fin 1 => 2) unitCharges
    (fun _ => by norm_num) unitCharges_nonnegative (fun _ => 0) (paperTrimerPositions r)
    ⟨0, by norm_num⟩ unitCharges_positive hr

/-- Actual finite-separation half-mass tuning in the original nuclear
geometry. Both bracketing geometries and the large-separation threshold are
constructed; no localization or continuity input remains. -/
theorem exists_actual_half_mass_family (s : ℝ) (hs : 0 < s) :
    ∃ rSmall rLarge R₀ : ℝ, 0 < rSmall ∧ rSmall < rLarge ∧ 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∃ r : ℝ, 0 < r ∧ r ∈ Icc rSmall rLarge ∧
        paperLeftMass s hs R r = (1 / 2 : ℝ) := by
  obtain ⟨rSmall, rLarge, hrSmall, hrr, hleft, hright⟩ := exists_balancing_interval s hs
  have hl : paperTrimerEnergy s hs rSmall < atomicEnergy s hs 2 (by norm_num) := by
    rwa [paperTrimerEnergy_eq]
  have hr : atomicEnergy s hs 2 (by norm_num) < paperTrimerEnergy s hs rLarge := by
    rwa [paperTrimerEnergy_eq]
  have hlow : ∀ᶠ R : ℝ in atTop, paperLeftMass s hs R rSmall < 1 / 2 :=
    (paperLeftMass_tendsto_zero s hs rSmall hl).eventually (eventually_lt_nhds (by norm_num))
  have hhigh : ∀ᶠ R : ℝ in atTop, 1 / 2 < paperLeftMass s hs R rLarge :=
    (paperLeftMass_tendsto_one s hs rLarge hr).eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and (hlow.and hhigh))
  refine ⟨rSmall, rLarge, max R₁ 1, hrSmall, hrr, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro R hR
  have hh := hR₁ R ((le_max_left _ _).trans hR)
  obtain ⟨r, hrI, he⟩ := intermediate_value_Icc hrr.le
    (paperLeftMass_continuous s hs R).continuousOn ⟨hh.2.1.le, hh.2.2.le⟩
  exact ⟨r, hrSmall.trans_le hrI.1, hrI, he⟩

end Research.HFBalancedCluster
