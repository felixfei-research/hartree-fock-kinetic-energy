import Research.HFOneBodyDilation
import Research.HFCoordinateSymmetry

/-!
# Actual equal-spacing three-nucleus energy balancing

Two translated plane partitions localize the three true Coulomb wells. The
three resulting H¹ states have exact total mass and an explicit IMS error.
The construction is then compared with the actual atomic ground energies.
-/

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTrimerBalance

open MeasureTheory Set Filter Metric
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFOneBodyDilation
open scoped Topology ENNReal BigOperators ContDiff

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

/-- Translation of the already certified physical plane localization. -/
def shiftedLocalized (W : ℝ) (hW : 0 < W) (c : Position) (j : Fin 2) (u : Domain) : Domain :=
  HFTranslation.translate (Fin 3) (-c)
    (localized W hW j (HFTranslation.translate (Fin 3) c u))

theorem shiftedLocalized_physical (W : ℝ) (hW : 0 < W) (c : Position) (j : Fin 2) (u : Domain) :
    physical (Fin 3) (shiftedLocalized W hW c j u) =ᵐ[volume]
      fun x => cutoff W j (-c + x) • physical (Fin 3) u x := by
  filter_upwards [HFTranslation.translate_physical_ae (Fin 3) (-c)
      (localized W hW j (HFTranslation.translate (Fin 3) c u)),
    (measurePreserving_add_left volume (-c)).quasiMeasurePreserving.ae
      (localized_physical W hW j (HFTranslation.translate (Fin 3) c u)),
    (measurePreserving_add_left volume (-c)).quasiMeasurePreserving.ae
      (HFTranslation.translate_physical_ae (Fin 3) c u)] with x ht hl hu
  change physical (Fin 3) (HFTranslation.translate (Fin 3) (-c)
    (localized W hW j (HFTranslation.translate (Fin 3) c u))) x = _
  rw [ht, hl, hu, add_neg_cancel_left]

theorem shiftedLocalized_mass_sum (W : ℝ) (hW : 0 < W) (c : Position) (u : Domain) :
    (∑ j : Fin 2, massSquared (shiftedLocalized W hW c j u)) = massSquared u := by
  simp only [shiftedLocalized, HFTranslation.massSquared_translate]
  simpa only [HFTranslation.massSquared_translate] using
    localized_mass_sum W hW (HFTranslation.translate (Fin 3) c u)

theorem shiftedLocalized_mass_le (W : ℝ) (hW : 0 < W) (c : Position) (j : Fin 2) (u : Domain) :
    massSquared (shiftedLocalized W hW c j u) ≤ massSquared u := by
  calc
    _ ≤ ∑ k : Fin 2, massSquared (shiftedLocalized W hW c k u) :=
      Finset.single_le_sum (fun k _ => massSquared_nonneg _) (Finset.mem_univ j)
    _ = _ := shiftedLocalized_mass_sum W hW c u

theorem shiftedLocalized_energy_upper {N : Type*} [Fintype N]
    (W : ℝ) (hW : 0 < W) (c : Position) (s : ℝ) (hs : 0 < s)
    (Z : N → ℝ) (A : N → Position) (u : Domain) :
    (∑ j : Fin 2, coulombForm s Z A (shiftedLocalized W hW c j u) (shiftedLocalized W hW c j u)) ≤
      coulombForm s Z A u u + 3 * s * (derivativeBound / W) ^ 2 * massSquared u := by
  have he :
      (∑ j : Fin 2, coulombForm s Z A (shiftedLocalized W hW c j u) (shiftedLocalized W hW c j u)) =
        coulombForm s Z A u u + (s / 2) * imsError W (HFTranslation.translate (Fin 3) c u) := by
    calc
      _ = ∑ j : Fin 2, coulombForm s Z (fun k => -c + A k)
          (localized W hW j (HFTranslation.translate (Fin 3) c u))
          (localized W hW j (HFTranslation.translate (Fin 3) c u)) := by
        simp only [shiftedLocalized, HFTranslation.coulombForm_translate]
      _ = coulombForm s Z (fun k => -c + A k)
          (HFTranslation.translate (Fin 3) c u) (HFTranslation.translate (Fin 3) c u) +
            (s / 2) * imsError W (HFTranslation.translate (Fin 3) c u) :=
        localized_energy_sum W hW s Z (fun k => -c + A k) (HFTranslation.translate (Fin 3) c u)
      _ = _ := by
        rw [HFTranslation.coulombForm_translate c s Z (fun k => -c + A k) u]
        simp only [add_neg_cancel_left]
  rw [he]
  have h := imsError_bound W hW (HFTranslation.translate (Fin 3) c u)
  rw [HFTranslation.massSquared_translate] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s / 2 by positivity)
  linarith only [hh]

private theorem shiftedLocalized_left_nonzero (W : ℝ) (hW : 0 < W) (c : Position) (u : Domain) :
    ∀ᵐ x ∂volume, physical (Fin 3) (shiftedLocalized W hW c 0 u) x ≠ 0 →
      firstCoordinate x < firstCoordinate c + W / 2 := by
  filter_upwards [shiftedLocalized_physical W hW c 0 u] with x hx
  intro hn
  by_contra! hh
  have hcoord : W / 2 ≤ firstCoordinate (-c + x) := by
    rw [map_add, map_neg]
    linarith
  apply hn
  rw [hx, cutoff_left_support hW _ hcoord, zero_smul]

private theorem shiftedLocalized_right_nonzero (W : ℝ) (hW : 0 < W) (c : Position) (u : Domain) :
    ∀ᵐ x ∂volume, physical (Fin 3) (shiftedLocalized W hW c 1 u) x ≠ 0 →
      firstCoordinate c - W / 2 < firstCoordinate x := by
  filter_upwards [shiftedLocalized_physical W hW c 1 u] with x hx
  intro hn
  by_contra! hh
  have hcoord : firstCoordinate (-c + x) ≤ -W / 2 := by
    rw [map_add, map_neg]
    linarith
  apply hn
  rw [hx, cutoff_right_support hW _ hcoord, zero_smul]

private def leftPiece (r : ℝ) (hr : 0 < r) (u : Domain) : Domain :=
  shiftedLocalized (r / 2) (half_pos hr) (-((r / 2) • axis)) 0 u

private def rightPiece (r : ℝ) (hr : 0 < r) (u : Domain) : Domain :=
  shiftedLocalized (r / 2) (half_pos hr) (-((r / 2) • axis)) 1 u

private def middlePiece (r : ℝ) (hr : 0 < r) (u : Domain) : Domain :=
  shiftedLocalized (r / 2) (half_pos hr) ((r / 2) • axis) 0 (rightPiece r hr u)

private def farRightPiece (r : ℝ) (hr : 0 < r) (u : Domain) : Domain :=
  shiftedLocalized (r / 2) (half_pos hr) ((r / 2) • axis) 1 (rightPiece r hr u)

def trimerStates (r : ℝ) (hr : 0 < r) (u : Domain) : Fin 3 → Domain :=
  ![leftPiece r hr u, middlePiece r hr u, farRightPiece r hr u]

theorem trimerStates_mass_sum (r : ℝ) (hr : 0 < r) (u : Domain) :
    (∑ j : Fin 3, massSquared (trimerStates r hr u j)) = massSquared u := by
  have h₁ := shiftedLocalized_mass_sum (r / 2) (half_pos hr) (-((r / 2) • axis)) u
  have h₂ := shiftedLocalized_mass_sum (r / 2) (half_pos hr) ((r / 2) • axis) (rightPiece r hr u)
  simp only [Fin.sum_univ_two] at h₁ h₂
  change massSquared (leftPiece r hr u) + massSquared (rightPiece r hr u) = _ at h₁
  change massSquared (middlePiece r hr u) + massSquared (farRightPiece r hr u) = _ at h₂
  simp [trimerStates, Fin.sum_univ_succ]
  linarith

/-- Genuine three-well IMS bound from two translated binary partitions. -/
theorem trimerStates_energy_upper {N : Type*} [Fintype N]
    (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    (∑ j : Fin 3, coulombForm s Z A (trimerStates r hr u j) (trimerStates r hr u j)) ≤
      coulombForm s Z A u u + 6 * s * (derivativeBound / (r / 2)) ^ 2 * massSquared u := by
  have h₁ := shiftedLocalized_energy_upper (r / 2) (half_pos hr) (-((r / 2) • axis)) s hs Z A u
  have h₂ := shiftedLocalized_energy_upper (r / 2) (half_pos hr) ((r / 2) • axis) s hs Z A (rightPiece r hr u)
  have hm := shiftedLocalized_mass_le (r / 2) (half_pos hr) (-((r / 2) • axis)) 1 u
  change massSquared (rightPiece r hr u) ≤ massSquared u at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 3 * s * (derivativeBound / (r / 2)) ^ 2 by positivity)
  simp only [Fin.sum_univ_two] at h₁ h₂
  change coulombForm s Z A (leftPiece r hr u) (leftPiece r hr u) +
    coulombForm s Z A (rightPiece r hr u) (rightPiece r hr u) ≤ _ at h₁
  change coulombForm s Z A (middlePiece r hr u) (middlePiece r hr u) +
    coulombForm s Z A (farRightPiece r hr u) (farRightPiece r hr u) ≤ _ at h₂
  simp only [trimerStates, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  linarith only [h₁, h₂, hh]

private theorem trimerStates_support (r : ℝ) (hr : 0 < r) (u : Domain) :
    ∀ᵐ x ∂volume,
      (physical (Fin 3) (trimerStates r hr u 0) x ≠ 0 → firstCoordinate x < -r / 4) ∧
      (physical (Fin 3) (trimerStates r hr u 1) x ≠ 0 →
        -3 * r / 4 < firstCoordinate x ∧ firstCoordinate x < 3 * r / 4) ∧
      (physical (Fin 3) (trimerStates r hr u 2) x ≠ 0 → r / 4 < firstCoordinate x) := by
  filter_upwards [shiftedLocalized_left_nonzero (r / 2) (half_pos hr) (-((r / 2) • axis)) u,
    shiftedLocalized_right_nonzero (r / 2) (half_pos hr) (-((r / 2) • axis)) u,
    shiftedLocalized_left_nonzero (r / 2) (half_pos hr) ((r / 2) • axis) (rightPiece r hr u),
    shiftedLocalized_right_nonzero (r / 2) (half_pos hr) ((r / 2) • axis) (rightPiece r hr u),
    shiftedLocalized_physical (r / 2) (half_pos hr) ((r / 2) • axis) 0 (rightPiece r hr u)]
      with x hL hV hM hR hMP
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have h := hL hn
    rw [map_neg, map_smul, firstCoordinate_axis, smul_eq_mul, mul_one] at h
    linarith
  · intro hn
    have hmid := hM hn
    have hv : physical (Fin 3) (rightPiece r hr u) x ≠ 0 := by
      intro hz
      apply hn
      change physical (Fin 3) (shiftedLocalized (r / 2) (half_pos hr) ((r / 2) • axis) 0
        (rightPiece r hr u)) x = 0
      rw [hMP, hz, smul_zero]
    have hlow := hV hv
    rw [map_smul, firstCoordinate_axis, smul_eq_mul, mul_one] at hmid
    rw [map_neg, map_smul, firstCoordinate_axis, smul_eq_mul, mul_one] at hlow
    constructor <;> linarith
  · intro hn
    have h := hR hn
    rw [map_smul, firstCoordinate_axis, smul_eq_mul, mul_one] at h
    linarith

def trimerPositions (r : ℝ) : Fin 3 → Position := ![-(r • axis), 0, r • axis]

private theorem coordinate_distance_lower (x a : Position) {d : ℝ}
    (h : d ≤ firstCoordinate x - firstCoordinate a) : d ≤ ‖x - a‖ := by
  have hn := firstCoordinate_abs_le (x - a)
  rw [map_sub] at hn
  exact (h.trans (le_abs_self _)).trans hn

private theorem coordinate_distance_lower_rev (x a : Position) {d : ℝ}
    (h : d ≤ firstCoordinate a - firstCoordinate x) : d ≤ ‖x - a‖ := by
  have hn := firstCoordinate_abs_le (x - a)
  rw [map_sub, abs_sub_comm] at hn
  exact (h.trans (le_abs_self _)).trans hn

private theorem trimerStates_cross_distance (r : ℝ) (hr : 0 < r) (u : Domain)
    (j k : Fin 3) (hjk : j ≠ k) :
    ∀ᵐ x ∂volume, physical (Fin 3) (trimerStates r hr u j) x ≠ 0 →
      r / 4 ≤ ‖x - trimerPositions r k‖ := by
  filter_upwards [trimerStates_support r hr u] with x hx
  intro hn
  fin_cases j
  · have hpos := hx.1 hn
    fin_cases k
    · exact False.elim (hjk rfl)
    · apply coordinate_distance_lower_rev
      simp [trimerPositions]
      linarith
    · apply coordinate_distance_lower_rev
      simp [trimerPositions, map_smul, firstCoordinate_axis]
      linarith
  · have hpos := hx.2.1 hn
    fin_cases k
    · apply coordinate_distance_lower
      simp [trimerPositions, map_neg, map_smul, firstCoordinate_axis]
      linarith [hpos.1]
    · exact False.elim (hjk rfl)
    · apply coordinate_distance_lower_rev
      simp [trimerPositions, map_smul, firstCoordinate_axis]
      linarith [hpos.2]
  · have hpos := hx.2.2 hn
    fin_cases k
    · apply coordinate_distance_lower
      simp [trimerPositions, map_neg, map_smul, firstCoordinate_axis]
      linarith
    · apply coordinate_distance_lower
      simp [trimerPositions]
      linarith
    · exact False.elim (hjk rfl)


/-- Every nuclear attraction from a different trimer site is controlled on
its actual weak-H¹ localized state, with the integral known to be finite. -/
theorem trimerStates_cross_nuclear_bound (r : ℝ) (hr : 0 < r) (u : Domain)
    (j k : Fin 3) (hjk : j ≠ k) :
    (∫ x, nuclearDensity (trimerPositions r k) (trimerStates r hr u j) x) ≤
      (4 / r) * massSquared (trimerStates r hr u j) := by
  rw [massSquared, physical_norm_sq_eq_integral, ← integral_const_mul]
  apply integral_mono_ae (nuclearDensity_integrable _ _)
    (((Lp.memLp (physical (Fin 3) (trimerStates r hr u j))).integrable_norm_pow
      (by norm_num)).const_mul _)
  filter_upwards [trimerStates_cross_distance r hr u j k hjk] with x hx
  by_cases hz : physical (Fin 3) (trimerStates r hr u j) x = 0
  · simp only [nuclearDensity, hz, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero]
    exact le_rfl
  · have hd := hx hz
    have hq : 0 < r / 4 := by positivity
    have hk : HFCoulombForm.coulomb (x - trimerPositions r k) ≤ 4 / r := by
      calc
        _ ≤ (r / 4)⁻¹ := (inv_le_inv₀ (hq.trans_le hd) hq).mpr hd
        _ = _ := by field_simp
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

def unitCharges : Fin 3 → ℝ := fun _ => 1

private theorem unitCharges_nonneg : ∀ j, 0 ≤ unitCharges j := fun _ => by norm_num [unitCharges]
private theorem unitCharges_pos : ∃ j, 0 < unitCharges j := ⟨0, by norm_num [unitCharges]⟩

private theorem atomic_translated_lower (s : ℝ) (hs : 0 < s) (a : Position) (u : Domain) :
    atomicEnergy s hs 1 (by norm_num) * massSquared u ≤
      (s / 2) * gradientSquared u - (∫ x, nuclearDensity a u x) := by
  have h := atomicEnergy_lower_bound s hs 1 (by norm_num) (HFTranslation.translate (Fin 3) a u)
  simpa only [HFTranslation.massSquared_translate, HFTranslation.gradientSquared_translate,
    HFTranslation.nuclear_integral_translate, add_zero, one_mul] using h

private theorem trimerStates_energy_lower (s : ℝ) (hs : 0 < s)
    (r : ℝ) (hr : 0 < r) (u : Domain) (j : Fin 3) :
    (atomicEnergy s hs 1 (by norm_num) - 8 / r) * massSquared (trimerStates r hr u j) ≤
      coulombForm s unitCharges (trimerPositions r) (trimerStates r hr u j) (trimerStates r hr u j) := by
  have h := atomic_translated_lower s hs (trimerPositions r j) (trimerStates r hr u j)
  have hsum : (∑ k : Fin 3, ∫ x, nuclearDensity (trimerPositions r k) (trimerStates r hr u j) x) ≤
      (∫ x, nuclearDensity (trimerPositions r j) (trimerStates r hr u j) x) +
        (8 / r) * massSquared (trimerStates r hr u j) := by
    calc
      _ ≤ ∑ k : Fin 3, (if k = j then
          (∫ x, nuclearDensity (trimerPositions r j) (trimerStates r hr u j) x)
          else (4 / r) * massSquared (trimerStates r hr u j)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k = j
        · simp only [hk, ite_true, le_refl]
        · simp only [hk, ite_false]
          exact trimerStates_cross_nuclear_bound r hr u j k (Ne.symm hk)
      _ = _ := by
        have h3 (i : Fin 3) (a b : ℝ) : (∑ k : Fin 3, if k = i then a else b) = a + 2 * b := by
          fin_cases i
          · change (∑ k : Fin 3, if k = 0 then a else b) = a + 2 * b
            simp only [Fin.sum_univ_three, show (1 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 0 by decide, ite_true, ite_false]
            ring
          · change (∑ k : Fin 3, if k = 1 then a else b) = a + 2 * b
            simp only [Fin.sum_univ_three, show (0 : Fin 3) ≠ 1 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false]
            ring
          · change (∑ k : Fin 3, if k = 2 then a else b) = a + 2 * b
            simp only [Fin.sum_univ_three, show (0 : Fin 3) ≠ 2 by decide,
              show (1 : Fin 3) ≠ 2 by decide, ite_true, ite_false]
            ring
        rw [h3]
        ring
  rw [coulombForm_diagonal]
  simp only [unitCharges, one_mul]
  linarith only [h, hsum]

/-- A direct three-well Coulomb lower bound on the complete continuous form
domain. Both localization error terms and all cross attractions are proved. -/
theorem trimer_form_lower_bound (s : ℝ) (hs : 0 < s) (r : ℝ) (hr : 0 < r) (u : Domain) :
    (atomicEnergy s hs 1 (by norm_num) - 8 / r -
      6 * s * (derivativeBound / (r / 2)) ^ 2) * massSquared u ≤
      coulombForm s unitCharges (trimerPositions r) u u := by
  have hl : (atomicEnergy s hs 1 (by norm_num) - 8 / r) * massSquared u ≤
      ∑ j : Fin 3, coulombForm s unitCharges (trimerPositions r)
        (trimerStates r hr u j) (trimerStates r hr u j) := by
    rw [← trimerStates_mass_sum r hr u, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => trimerStates_energy_lower s hs r hr u j)
  have hu := trimerStates_energy_upper r hr s hs unitCharges (trimerPositions r) u
  linarith only [hl, hu]

/-- The actual equal-spacing trimer bottom, with no spectral assumption. -/
def trimerEnergy (s : ℝ) (hs : 0 < s) (r : ℝ) : ℝ :=
  groundEnergy s hs unitCharges unitCharges_nonneg (trimerPositions r) unitCharges_pos

theorem trimerEnergy_lower (s : ℝ) (hs : 0 < s) (r : ℝ) (hr : 0 < r) :
    atomicEnergy s hs 1 (by norm_num) - 8 / r -
      6 * s * (derivativeBound / (r / 2)) ^ 2 ≤ trimerEnergy s hs r := by
  obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs unitCharges unitCharges_nonneg
    (trimerPositions r) unitCharges_pos
  have h := trimer_form_lower_bound s hs r hr u
  simpa only [hm, mul_one, he] using h

/-- The central isolated atomic ground state is an actual variational trial. -/
theorem trimerEnergy_upper (s : ℝ) (hs : 0 < s) (r : ℝ) :
    trimerEnergy s hs r ≤ atomicEnergy s hs 1 (by norm_num) := by
  obtain ⟨u, hm, he⟩ := atomicEnergy_minimizer s hs 1 (by norm_num)
  have h := groundEnergy_lower_bound s hs unitCharges unitCharges_nonneg
    (trimerPositions r) unitCharges_pos u
  change trimerEnergy s hs r * massSquared u ≤ coulombForm s unitCharges (trimerPositions r) u u at h
  rw [hm, mul_one, coulombForm_diagonal] at h
  simp only [unitCharges, one_mul, Fin.sum_univ_succ, trimerPositions,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  have hn (a : Position) : 0 ≤ ∫ x, nuclearDensity a u x :=
    integral_nonneg (fun x => mul_nonneg (HFCoulombForm.coulomb_nonneg _) (sq_nonneg _))
  change trimerEnergy s hs r ≤ _
  linarith only [h, he, hn (-(r • axis)), hn (r • axis)]


/-- Actual trimer dissociation to the one-unit-charge atom. -/
theorem trimerEnergy_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (trimerEnergy s hs) atTop (𝓝 (atomicEnergy s hs 1 (by norm_num))) := by
  let e := atomicEnergy s hs 1 (by norm_num)
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun r : ℝ => derivativeBound / (r / 2)) atTop (𝓝 0) := by
    have h := hi.const_mul (derivativeBound * 2)
    simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_zero] using h
  have hl : Tendsto (fun r : ℝ => e - 8 / r - 6 * s * (derivativeBound / (r / 2)) ^ 2)
      atTop (𝓝 e) := by
    have he : Tendsto (fun _ : ℝ => e) atTop (𝓝 e) := tendsto_const_nhds
    have h := (he.sub (hi.const_mul 8)).sub ((hd.pow 2).const_mul (6 * s))
    simpa only [mul_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), sub_zero, div_eq_mul_inv] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact trimerEnergy_lower s hs r hr
  · exact .of_forall (trimerEnergy_upper s hs)

/-- Nuclear coincidence is allowed in the actual form norm, so the trimer
bottom is continuous on the whole real spacing axis. -/
theorem trimerEnergy_continuous (s : ℝ) (hs : 0 < s) : Continuous (trimerEnergy s hs) := by
  apply (HFGroundContinuity.groundEnergy_continuous s hs unitCharges
    unitCharges_nonneg unitCharges_pos).comp
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun r : ℝ => -(r • axis))
    fun_prop
  · change Continuous (fun _ : ℝ => (0 : Position))
    exact continuous_const
  · change Continuous (fun r : ℝ => r • axis)
    fun_prop

/-- Three coincident unit nuclei have exactly the charge-three Coulomb form. -/
theorem trimerEnergy_zero (s : ℝ) (hs : 0 < s) :
    trimerEnergy s hs 0 = atomicEnergy s hs 3 (by norm_num) := by
  apply HFGroundContinuity.groundEnergy_eq_of_form_eq s hs
    unitCharges (fun _ : Fin 1 => 3) unitCharges_nonneg (fun _ => by norm_num)
    (trimerPositions 0) (fun _ => 0) unitCharges_pos ⟨0, by norm_num⟩
  intro u
  simp only [coulombForm_diagonal, unitCharges, trimerPositions, zero_smul, neg_zero,
    one_mul, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  ring

/-- Strict bracketing is attained at two finite positive spacings; no
monotonicity of the molecular energy is assumed. -/
theorem exists_balancing_interval (s : ℝ) (hs : 0 < s) :
    ∃ rSmall rLarge : ℝ, 0 < rSmall ∧ rSmall < rLarge ∧
      trimerEnergy s hs rSmall < atomicEnergy s hs 2 (by norm_num) ∧
      atomicEnergy s hs 2 (by norm_num) < trimerEnergy s hs rLarge := by
  have horder := atomic_charge_3_2_1_order s hs
  have hzero : trimerEnergy s hs 0 < atomicEnergy s hs 2 (by norm_num) := by
    rw [trimerEnergy_zero]
    exact horder.1
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), trimerEnergy s hs r < atomicEnergy s hs 2 (by norm_num) :=
    (trimerEnergy_continuous s hs).continuousAt.eventually (eventually_lt_nhds hzero)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hδhalf : trimerEnergy s hs (δ / 2) < atomicEnergy s hs 2 (by norm_num) := by
    apply hball
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)] using half_lt_self hδ
  have hlarge : ∀ᶠ r in atTop, atomicEnergy s hs 2 (by norm_num) < trimerEnergy s hs r :=
    (trimerEnergy_tendsto s hs).eventually (eventually_gt_nhds horder.2)
  obtain ⟨R, hR, heR⟩ := ((eventually_gt_atTop (δ / 2)).and hlarge).exists
  exact ⟨δ / 2, R, half_pos hδ, hR, hδhalf, heR⟩

/-- An actual positive, equally spaced three-unit-nucleus configuration has
the same bottom energy as the actual charge-two atom. -/
theorem exists_balanced_trimer (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ trimerEnergy s hs r = atomicEnergy s hs 2 (by norm_num) := by
  obtain ⟨rSmall, rLarge, hrSmall, hrr, hleft, hright⟩ := exists_balancing_interval s hs
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hrr.le
    (trimerEnergy_continuous s hs).continuousOn ⟨hleft.le, hright.le⟩
  exact ⟨r, hrSmall.trans_le hr.1, he⟩

/-- The original paper's isolated right cluster is aligned with the second
physical coordinate, while its eventual intercluster axis is the first. -/
def paperTrimerPositions (r : ℝ) : Fin 3 → Position :=
  ![-(r • coordinate (Fin 3) 1), 0, r • coordinate (Fin 3) 1]

theorem paperTrimerPositions_eq_swap (r : ℝ) :
    paperTrimerPositions r = fun j => HFCoordinateSymmetry.swap (trimerPositions r j) := by
  have hax : HFCoordinateSymmetry.swap axis = coordinate (Fin 3) 1 := by
    simpa only [axis, HFCoordinateSymmetry.coordinateSwap, Equiv.swap_apply_left] using
      HFCoordinateSymmetry.swap_coordinate 0
  funext j
  fin_cases j
  · change -(r • coordinate (Fin 3) 1) = HFCoordinateSymmetry.swap (-(r • axis))
    rw [map_neg, map_smul, hax]
  · change (0 : Position) = HFCoordinateSymmetry.swap 0
    rw [map_zero]
  · change r • coordinate (Fin 3) 1 = HFCoordinateSymmetry.swap (r • axis)
    rw [map_smul, hax]

def paperTrimerEnergy (s : ℝ) (hs : 0 < s) (r : ℝ) : ℝ :=
  groundEnergy s hs unitCharges unitCharges_nonneg (paperTrimerPositions r) unitCharges_pos

theorem paperTrimerEnergy_eq (s : ℝ) (hs : 0 < s) (r : ℝ) :
    paperTrimerEnergy s hs r = trimerEnergy s hs r := by
  unfold paperTrimerEnergy
  rw [paperTrimerPositions_eq_swap]
  exact HFCoordinateSymmetry.groundEnergy_swap s hs unitCharges unitCharges_nonneg
    (trimerPositions r) unitCharges_pos

/-- Exact original isolated-cluster geometry, with genuine Coulomb bottom
energy equality and no molecular-energy monotonicity assumption. -/
theorem exists_paper_balanced_trimer (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ paperTrimerEnergy s hs r = atomicEnergy s hs 2 (by norm_num) := by
  obtain ⟨r, hr, he⟩ := exists_balanced_trimer s hs
  exact ⟨r, hr, (paperTrimerEnergy_eq s hs r).trans he⟩

end Research.HFTrimerBalance
