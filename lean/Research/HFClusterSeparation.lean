import Research.HFTranslation
import Research.HFLocalization
import Research.HFCoulombGroundState
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Actual dissociation of two finite Coulomb nuclear clusters

The localization functions are explicit C∞ plane cutoffs. Their gradients,
partition identity, Coulomb cross-tail bounds, and all H¹ integral identities
are proved on actual Euclidean space, without localization assumptions.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFClusterSeparation

open MeasureTheory Set Filter Metric
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFLocalization.Distributional
open scoped Topology ENNReal BigOperators ContDiff

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

/-- A smooth two-function partition on the line, constant outside [-1/2,1/2]. -/
def profile (j : Fin 2) (t : ℝ) : ℝ :=
  if j = 0 then Real.cos ((Real.pi / 2) * Real.smoothTransition (t + 1 / 2))
  else Real.sin ((Real.pi / 2) * Real.smoothTransition (t + 1 / 2))

theorem profile_contDiff (j : Fin 2) : ContDiff ℝ ∞ (profile j) := by
  fin_cases j
  · exact Real.contDiff_cos.comp
      (contDiff_const.mul ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).comp
        (contDiff_id.add contDiff_const)))
  · exact Real.contDiff_sin.comp
      (contDiff_const.mul ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).comp
        (contDiff_id.add contDiff_const)))

theorem profile_norm_le (j : Fin 2) (t : ℝ) : ‖profile j t‖ ≤ 1 := by
  fin_cases j <;> simp only [profile, Fin.isValue, Real.norm_eq_abs]
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem profile_partition (t : ℝ) : ∑ j : Fin 2, (profile j t) ^ 2 = 1 := by
  simp only [Fin.sum_univ_two, profile, Fin.isValue, ↓reduceIte]
  exact Real.cos_sq_add_sin_sq _

theorem profile_left (j : Fin 2) {t : ℝ} (ht : t ≤ -(1 / 2 : ℝ)) :
    profile j t = if j = 0 then 1 else 0 := by
  have h : t + 1 / 2 ≤ 0 := by linarith
  simp only [profile, Real.smoothTransition.zero_of_nonpos h, mul_zero,
    Real.cos_zero, Real.sin_zero]

theorem profile_right (j : Fin 2) {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    profile j t = if j = 0 then 0 else 1 := by
  have h : 1 ≤ t + 1 / 2 := by linarith
  simp only [profile, Real.smoothTransition.one_of_one_le h, mul_one,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem profile_derivative_compact (j : Fin 2) : HasCompactSupport (deriv (profile j)) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-(1 / 2 : ℝ)) (1 / 2)))
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with hl | hr
  · have he : profile j =ᶠ[𝓝 t] (fun _ => if j = 0 then (1 : ℝ) else 0) := by
      filter_upwards [gt_mem_nhds hl] with y hy
      exact profile_left j hy.le
    simpa only [deriv_const] using he.deriv_eq
  · have he : profile j =ᶠ[𝓝 t] (fun _ => if j = 0 then (0 : ℝ) else 1) := by
      filter_upwards [lt_mem_nhds hr] with y hy
      exact profile_right j hy.le
    simpa only [deriv_const] using he.deriv_eq

private theorem exists_profile_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ j t, ‖deriv (profile j) t‖ ≤ C := by
  have hb (j : Fin 2) : ∃ C : ℝ, ∀ t, ‖deriv (profile j) t‖ ≤ C :=
    ((profile_contDiff j).continuous_deriv (by simp)).bounded_above_of_compact_support
      (profile_derivative_compact j)
  obtain ⟨C₀, h₀⟩ := hb 0
  obtain ⟨C₁, h₁⟩ := hb 1
  refine ⟨max 1 (max C₀ C₁), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j t
  fin_cases j
  · exact (h₀ t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₁ t).trans ((le_max_right _ _).trans (le_max_right _ _))

def derivativeBound : ℝ := Classical.choose exists_profile_derivative_bound

theorem derivativeBound_pos : 0 < derivativeBound :=
  (Classical.choose_spec exists_profile_derivative_bound).1

theorem profile_derivative_bound (j : Fin 2) (t : ℝ) :
    ‖deriv (profile j) t‖ ≤ derivativeBound :=
  (Classical.choose_spec exists_profile_derivative_bound).2 j t

/-- The first coordinate projection is a genuine Euclidean continuous linear map. -/
def firstCoordinate : Position →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

def cutoff (R : ℝ) (j : Fin 2) (x : Position) : ℝ := profile j (firstCoordinate x / R)

theorem cutoff_contDiff (R : ℝ) (j : Fin 2) : ContDiff ℝ ∞ (cutoff R j) :=
  (profile_contDiff j).comp (firstCoordinate.contDiff.div_const R)

theorem cutoff_norm_le (R : ℝ) (j : Fin 2) (x : Position) : ‖cutoff R j x‖ ≤ 1 :=
  profile_norm_le j _

theorem cutoff_partition (R : ℝ) (x : Position) : ∑ j : Fin 2, (cutoff R j x) ^ 2 = 1 :=
  profile_partition _

theorem cutoff_derivative (R : ℝ) (j : Fin 2) (i : Fin 3) (x : Position) :
    testDerivative (Fin 3) (cutoff R j) i x =
      deriv (profile j) (firstCoordinate x / R) * (firstCoordinate (coordinate (Fin 3) i) / R) := by
  have hlin : HasFDerivAt (fun y => firstCoordinate y / R) (R⁻¹ • firstCoordinate) x := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      firstCoordinate.hasFDerivAt.const_smul (R⁻¹ : ℝ)
  have h := ((profile_contDiff j).differentiable (by simp)
    (firstCoordinate x / R)).hasDerivAt.comp_hasFDerivAt x hlin
  dsimp only [Function.comp_def] at h
  unfold testDerivative cutoff
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem cutoff_derivative_bound {R : ℝ} (hR : 0 < R) (j : Fin 2) (i : Fin 3) (x : Position) :
    ‖testDerivative (Fin 3) (cutoff R j) i x‖ ≤ derivativeBound / R := by
  rw [cutoff_derivative, norm_mul, norm_div, Real.norm_of_nonneg hR.le]
  have hc : ‖firstCoordinate (coordinate (Fin 3) i)‖ ≤ 1 := by
    change ‖(coordinate (Fin 3) i) 0‖ ≤ 1
    simp only [coordinate, EuclideanSpace.single_apply]
    split_ifs <;> norm_num
  calc
    _ ≤ derivativeBound * (1 / R) :=
      mul_le_mul (profile_derivative_bound j _) (div_le_div_of_nonneg_right hc hR.le)
        (by positivity) derivativeBound_pos.le
    _ = _ := by ring

theorem cutoff_left_support {R : ℝ} (hR : 0 < R) (x : Position)
    (hx : R / 2 ≤ firstCoordinate x) : cutoff R 0 x = 0 := by
  have h : (1 / 2 : ℝ) ≤ firstCoordinate x / R := (le_div_iff₀ hR).mpr (by linarith)
  exact profile_right 0 h

theorem cutoff_right_support {R : ℝ} (hR : 0 < R) (x : Position)
    (hx : firstCoordinate x ≤ -R / 2) : cutoff R 1 x = 0 := by
  have h : firstCoordinate x / R ≤ -(1 / 2 : ℝ) := (div_le_iff₀ hR).mpr (by linarith)
  exact profile_left 1 h

def localized (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) : Domain :=
  smoothMul (cutoff R j) (cutoff_contDiff R j) 1 (cutoff_norm_le R j)
    (fun _ => derivativeBound / R) (cutoff_derivative_bound hR j) u

theorem localized_physical (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    physical (Fin 3) (localized R hR j u) =ᵐ[volume]
      fun x => cutoff R j x • physical (Fin 3) u x :=
  smoothMul_physical _ _ _ _ _ _ _

theorem localized_gradient (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) (i : Fin 3) :
    gradient (Fin 3) i (localized R hR j u) =ᵐ[volume]
      productGradient (cutoff R j) (physical (Fin 3) u) (fun k => gradient (Fin 3) k u) i :=
  smoothMul_gradient _ _ _ _ _ _ _ _


private theorem localized_integral_sum (R : ℝ) (hR : 0 < R) (u : Domain)
    (K : Position → ℝ)
    (hi : ∀ j : Fin 2, Integrable (fun x => K x * ‖physical (Fin 3) (localized R hR j u) x‖ ^ 2)
      volume) :
    (∑ j : Fin 2, ∫ x, K x * ‖physical (Fin 3) (localized R hR j u) x‖ ^ 2) =
      ∫ x, K x * ‖physical (Fin 3) u x‖ ^ 2 := by
  rw [← integral_finset_sum Finset.univ (fun j _ => hi j)]
  apply integral_congr_ae
  have he : ∀ᵐ x ∂volume, ∀ j : Fin 2,
      physical (Fin 3) (localized R hR j u) x = cutoff R j x • physical (Fin 3) u x :=
    (ae_all_iff).mpr (fun j => localized_physical R hR j u)
  filter_upwards [he] with x hx
  simp_rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum, ← Finset.sum_mul, cutoff_partition, one_mul]

theorem localized_mass_sum (R : ℝ) (hR : 0 < R) (u : Domain) :
    (∑ j : Fin 2, massSquared (localized R hR j u)) = massSquared u := by
  simp only [massSquared, physical_norm_sq_eq_integral]
  have h := localized_integral_sum R hR u (fun _ => 1) (fun j => by
    simpa only [one_mul] using
      (Lp.memLp (physical (Fin 3) (localized R hR j u))).integrable_norm_pow (by norm_num))
  simpa only [one_mul] using h

theorem localized_nuclear_sum (R : ℝ) (hR : 0 < R) (a : Position) (u : Domain) :
    (∑ j : Fin 2, ∫ x, nuclearDensity a (localized R hR j u) x) =
      ∫ x, nuclearDensity a u x :=
  localized_integral_sum R hR u (fun x => HFCoulombForm.coulomb (x - a))
    (fun j => nuclearDensity_integrable a (localized R hR j u))

def imsError (R : ℝ) (u : Domain) : ℝ :=
  ∑ i : Fin 3, ∫ x, (∑ j : Fin 2, (testDerivative (Fin 3) (cutoff R j) i x) ^ 2) *
    ‖physical (Fin 3) u x‖ ^ 2

/-- Exact IMS on the full H¹ space for the concrete plane partition. -/
theorem localized_gradient_sum (R : ℝ) (hR : 0 < R) (u : Domain) :
    (∑ j : Fin 2, gradientSquared (localized R hR j u)) = gradientSquared u + imsError R u := by
  have hims := kinetic_IMS (Lp.memLp (physical (Fin 3) u))
    (fun i => Lp.memLp (gradient (Fin 3) i u)) (formDomain_hasWeakGradient (Fin 3) u)
    (cutoff_contDiff R) (cutoff_partition R) (cutoff_derivative_bound hR)
  have hj (j : Fin 2) : gradientSquared (localized R hR j u) =
      2 * gradientKinetic (productGradient (cutoff R j) (physical (Fin 3) u)
        (fun i => gradient (Fin 3) i u)) := by
    unfold gradientSquared gradientKinetic
    rw [← mul_assoc]
    norm_num
    apply Finset.sum_congr rfl
    intro i _
    rw [physical_norm_sq_eq_integral]
    exact integral_congr_ae ((localized_gradient R hR j u i).fun_comp (fun z => ‖z‖ ^ 2))
  simp_rw [hj]
  rw [← Finset.mul_sum, hims.2.2]
  simp only [gradientKinetic, gradientSquared, imsError, physical_norm_sq_eq_integral]
  ring

/-- The localization error is an explicit O(R⁻²) bound, not an assumption. -/
theorem imsError_bound (R : ℝ) (hR : 0 < R) (u : Domain) :
    imsError R u ≤ 6 * (derivativeBound / R) ^ 2 * massSquared u := by
  have hims := kinetic_IMS (Lp.memLp (physical (Fin 3) u))
    (fun i => Lp.memLp (gradient (Fin 3) i u)) (formDomain_hasWeakGradient (Fin 3) u)
    (cutoff_contDiff R) (cutoff_partition R) (cutoff_derivative_bound hR)
  have hmass : Integrable (fun x => ‖physical (Fin 3) u x‖ ^ 2) volume :=
    (Lp.memLp (physical (Fin 3) u)).integrable_norm_pow (by norm_num)
  have hb (i : Fin 3) :
      (∫ x, (∑ j : Fin 2, (testDerivative (Fin 3) (cutoff R j) i x) ^ 2) *
        ‖physical (Fin 3) u x‖ ^ 2) ≤ 2 * (derivativeBound / R) ^ 2 * massSquared u := by
    rw [massSquared, physical_norm_sq_eq_integral, ← integral_const_mul]
    apply integral_mono (hims.2.1 i) (hmass.const_mul _)
    intro x
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ ∑ j : Fin 2, (derivativeBound / R) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := cutoff_derivative_bound hR j i x
        have hn : 0 ≤ derivativeBound / R := div_nonneg derivativeBound_pos.le hR.le
        exact (sq_le_sq₀ (abs_nonneg _) hn).mpr (by simpa only [Real.norm_eq_abs] using h) |>
          (by simpa only [sq_abs] using ·)
      _ = _ := by simp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hb i)
  calc
    imsError R u ≤ ∑ i : Fin 3, 2 * (derivativeBound / R) ^ 2 * massSquared u := h
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Coulomb IMS including all actual nuclear integrals. -/
theorem localized_energy_sum {N : Type*} [Fintype N]
    (R : ℝ) (hR : 0 < R) (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    (∑ j : Fin 2, coulombForm s Z A (localized R hR j u) (localized R hR j u)) =
      coulombForm s Z A u u + (s / 2) * imsError R u := by
  simp only [coulombForm_diagonal, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, localized_gradient_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, localized_nuclear_sum]
  ring


/-- The separation axis is a unit vector in physical Euclidean space. -/
def axis : Position := coordinate (Fin 3) 0

theorem firstCoordinate_axis : firstCoordinate axis = 1 := by
  simp [firstCoordinate, axis, coordinate, PiLp.proj_apply]

theorem firstCoordinate_abs_le (x : Position) : |firstCoordinate x| ≤ ‖x‖ :=
  PiLp.norm_apply_le x 0

/-- The centre in the opposite half-space from the localized component. -/
def oppositeCenter (R : ℝ) (j : Fin 2) (a : Position) : Position :=
  if j = 0 then R • axis + a else -(R • axis) + a

private theorem cross_distance {R : ℝ} (hR : 0 < R) (j : Fin 2) (a x : Position)
    (ha : ‖a‖ ≤ R / 4) (hx : cutoff R j x ≠ 0) :
    R / 4 ≤ ‖x - oppositeCenter R j a‖ := by
  have ha0 := abs_le.mp ((firstCoordinate_abs_le a).trans ha)
  fin_cases j
  · have hx0 : firstCoordinate x < R / 2 := by
      by_contra! hh
      exact hx (cutoff_left_support hR x hh)
    have hsep : R / 4 ≤ firstCoordinate (R • axis + a) - firstCoordinate x := by
      rw [map_add, map_smul, firstCoordinate_axis, smul_eq_mul, mul_one]
      linarith
    have hn := firstCoordinate_abs_le (x - (R • axis + a))
    rw [map_sub, abs_sub_comm] at hn
    exact (hsep.trans (le_abs_self _)).trans hn
  · have hx0 : -R / 2 < firstCoordinate x := by
      by_contra! hh
      exact hx (cutoff_right_support hR x hh)
    have hsep : R / 4 ≤ firstCoordinate x - firstCoordinate (-(R • axis) + a) := by
      rw [map_add, map_neg, map_smul, firstCoordinate_axis, smul_eq_mul, mul_one]
      linarith
    have hn := firstCoordinate_abs_le (x - (-(R • axis) + a))
    rw [map_sub] at hn
    exact (hsep.trans (le_abs_self _)).trans hn

private theorem cross_kernel_bound {R : ℝ} (hR : 0 < R) (j : Fin 2) (a x : Position)
    (ha : ‖a‖ ≤ R / 4) (hx : cutoff R j x ≠ 0) :
    HFCoulombForm.coulomb (x - oppositeCenter R j a) ≤ 4 / R := by
  have hd := cross_distance hR j a x ha hx
  have hq : 0 < R / 4 := by positivity
  calc
    _ ≤ (R / 4)⁻¹ := (inv_le_inv₀ (hq.trans_le hd) hq).mpr hd
    _ = _ := by field_simp

/-- Cross-cluster nuclear attraction on each actual localized state is O(R⁻¹). -/
theorem cross_nuclear_bound {R : ℝ} (hR : 0 < R) (j : Fin 2) (a : Position)
    (ha : ‖a‖ ≤ R / 4) (u : Domain) :
    (∫ x, nuclearDensity (oppositeCenter R j a) (localized R hR j u) x) ≤
      (4 / R) * massSquared (localized R hR j u) := by
  rw [massSquared, physical_norm_sq_eq_integral, ← integral_const_mul]
  apply integral_mono_ae (nuclearDensity_integrable _ _)
    (((Lp.memLp (physical (Fin 3) (localized R hR j u))).integrable_norm_pow
      (by norm_num)).const_mul _)
  filter_upwards [localized_physical R hR j u] with x hx
  by_cases hz : cutoff R j x = 0
  · simp only [nuclearDensity, hx, hz, zero_smul, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero]
    exact le_rfl
  · exact mul_le_mul_of_nonneg_right (cross_kernel_bound hR j a x ha hz) (sq_nonneg _)

variable {N M : Type*} [Fintype N] [Fintype M]

/-- The real ground energy, selected from the already proved actual existence theorem. -/
def groundEnergy (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) : ℝ :=
  Classical.choose (HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos)

theorem groundEnergy_minimizer (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ u : Domain, massSquared u = 1 ∧
      coulombForm s Z A u u = groundEnergy s hs Z hZ A hpos := by
  obtain ⟨u, _, hm, he, _, _⟩ :=
    Classical.choose_spec (HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos)
  exact ⟨u, hm, he⟩

theorem groundEnergy_lower_bound (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) (u : Domain) :
    groundEnergy s hs Z hZ A hpos * massSquared u ≤ coulombForm s Z A u u := by
  obtain ⟨_, _, _, _, _, hb⟩ :=
    Classical.choose_spec (HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos)
  exact hb u

def charges (ZA : N → ℝ) (ZB : M → ℝ) : N ⊕ M → ℝ := Sum.elim ZA ZB

def positions (R : ℝ) (A : N → Position) (B : M → Position) : N ⊕ M → Position :=
  Sum.elim (fun j => -(R • axis) + A j) (fun j => R • axis + B j)

omit [Fintype N] [Fintype M] in
theorem charges_nonneg (ZA : N → ℝ) (ZB : M → ℝ)
    (hA : ∀ j, 0 ≤ ZA j) (hB : ∀ j, 0 ≤ ZB j) : ∀ j, 0 ≤ charges ZA ZB j :=
  Sum.rec hA hB

omit [Fintype N] [Fintype M] in
theorem charges_pos (ZA : N → ℝ) (ZB : M → ℝ) (hA : ∃ j, 0 < ZA j) :
    ∃ j, 0 < charges ZA ZB j := by
  obtain ⟨j, hj⟩ := hA
  exact ⟨Sum.inl j, hj⟩

theorem energy_split_left (R s : ℝ) (ZA : N → ℝ) (ZB : M → ℝ)
    (A : N → Position) (B : M → Position) (u : Domain) :
    coulombForm s (charges ZA ZB) (positions R A B) u u =
      coulombForm s ZA (fun j => -(R • axis) + A j) u u -
        ∑ j : M, ZB j * ∫ x, nuclearDensity (R • axis + B j) u x := by
  simp only [coulombForm_diagonal, charges, positions, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem energy_split_right (R s : ℝ) (ZA : N → ℝ) (ZB : M → ℝ)
    (A : N → Position) (B : M → Position) (u : Domain) :
    coulombForm s (charges ZA ZB) (positions R A B) u u =
      coulombForm s ZB (fun j => R • axis + B j) u u -
        ∑ j : N, ZA j * ∫ x, nuclearDensity (-(R • axis) + A j) u x := by
  simp only [coulombForm_diagonal, charges, positions, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

private theorem translated_cluster_lower (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j) (a : Position) (u : Domain) :
    groundEnergy s hs Z hZ A hpos * massSquared u ≤
      coulombForm s Z (fun j => a + A j) u u := by
  have h := groundEnergy_lower_bound s hs Z hZ A hpos (HFTranslation.translate (Fin 3) a u)
  rw [HFTranslation.massSquared_translate, HFTranslation.coulombForm_translate] at h
  exact h


private theorem localized_left_lower (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j)
    {R : ℝ} (hR : 0 < R) (hB : ∀ j, ‖B j‖ ≤ R / 4) (u : Domain) :
    (groundEnergy s hs ZA hZA A hposA - (4 / R) * (∑ j, ZB j)) *
        massSquared (localized R hR 0 u) ≤
      coulombForm s (charges ZA ZB) (positions R A B)
        (localized R hR 0 u) (localized R hR 0 u) := by
  have hl := translated_cluster_lower s hs ZA hZA A hposA (-(R • axis)) (localized R hR 0 u)
  have hc : (∑ j : M, ZB j * ∫ x, nuclearDensity (R • axis + B j) (localized R hR 0 u) x) ≤
      ((4 / R) * (∑ j, ZB j)) * massSquared (localized R hR 0 u) := by
    calc
      _ ≤ ∑ j : M, ZB j * ((4 / R) * massSquared (localized R hR 0 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 0 (B j) (hB j) u) (hZB j)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [energy_split_left]
  nlinarith

private theorem localized_right_lower (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposB : ∃ j, 0 < ZB j)
    {R : ℝ} (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (u : Domain) :
    (groundEnergy s hs ZB hZB B hposB - (4 / R) * (∑ j, ZA j)) *
        massSquared (localized R hR 1 u) ≤
      coulombForm s (charges ZA ZB) (positions R A B)
        (localized R hR 1 u) (localized R hR 1 u) := by
  have hr := translated_cluster_lower s hs ZB hZB B hposB (R • axis) (localized R hR 1 u)
  have hc : (∑ j : N, ZA j * ∫ x, nuclearDensity (-(R • axis) + A j) (localized R hR 1 u) x) ≤
      ((4 / R) * (∑ j, ZA j)) * massSquared (localized R hR 1 u) := by
    calc
      _ ≤ ∑ j : N, ZA j * ((4 / R) * massSquared (localized R hR 1 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 1 (A j) (hA j) u) (hZA j)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [energy_split_right]
  nlinarith

/-- A quantitative lower bound for every actual H¹ state in the separated
finite-nuclear problem. The ground energies are constructed, and the only
size conditions concern the explicitly listed nuclear positions. -/
theorem separated_form_lower_bound (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    {R : ℝ} (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (u : Domain) :
    (min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB) -
        (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) -
        3 * s * (derivativeBound / R) ^ 2) * massSquared u ≤
      coulombForm s (charges ZA ZB) (positions R A B) u u := by
  let e := min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB)
  let d := (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j))
  have hQA : 0 ≤ ∑ j, ZA j := Finset.sum_nonneg (fun j _ => hZA j)
  have hQB : 0 ≤ ∑ j, ZB j := Finset.sum_nonneg (fun j _ => hZB j)
  have hcrossA : (4 / R) * (∑ j, ZA j) ≤ d := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQB) (by positivity)
  have hcrossB : (4 / R) * (∑ j, ZB j) ≤ d := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQA) (by positivity)
  have hcoefA : e - d ≤ groundEnergy s hs ZA hZA A hposA - (4 / R) * (∑ j, ZB j) :=
    sub_le_sub (min_le_left _ _) hcrossB
  have hcoefB : e - d ≤ groundEnergy s hs ZB hZB B hposB - (4 / R) * (∑ j, ZA j) :=
    sub_le_sub (min_le_right _ _) hcrossA
  have hleft := (mul_le_mul_of_nonneg_right hcoefA (massSquared_nonneg (localized R hR 0 u))).trans
    (localized_left_lower s hs ZA ZB hZA hZB A B hposA hR hB u)
  have hright := (mul_le_mul_of_nonneg_right hcoefB (massSquared_nonneg (localized R hR 1 u))).trans
    (localized_right_lower s hs ZA ZB hZA hZB A B hposB hR hA u)
  have hmass : massSquared (localized R hR 0 u) + massSquared (localized R hR 1 u) = massSquared u := by
    simpa only [Fin.sum_univ_two] using localized_mass_sum R hR u
  have hsum : (e - d) * massSquared u ≤
      ∑ j : Fin 2, coulombForm s (charges ZA ZB) (positions R A B)
        (localized R hR j u) (localized R hR j u) := by
    rw [Fin.sum_univ_two]
    calc
      _ = (e - d) * massSquared (localized R hR 0 u) +
          (e - d) * massSquared (localized R hR 1 u) := by rw [← hmass]; ring
      _ ≤ _ := add_le_add hleft hright
  rw [localized_energy_sum] at hsum
  have herr := mul_le_mul_of_nonneg_left (imsError_bound R hR u) (show 0 ≤ s / 2 by positivity)
  change (e - d - 3 * s * (derivativeBound / R) ^ 2) * massSquared u ≤ _
  nlinarith

def separatedEnergy (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (R : ℝ) : ℝ :=
  groundEnergy s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
    (positions R A B) (charges_pos ZA ZB hposA)

/-- The actual combined ground energy is bounded above by each isolated
cluster ground energy. The additional nuclei are attractive, so no tail
or localization assumption is needed for this upper bound. -/
theorem separatedEnergy_le_min (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j) (R : ℝ) :
    separatedEnergy s hs ZA ZB hZA hZB A B hposA R ≤
      min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB) := by
  apply le_min
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs ZA hZA A hposA
    let v := HFTranslation.translate (Fin 3) (R • axis) u
    have hmv : massSquared v = 1 := (HFTranslation.massSquared_translate _ _).trans hm
    have hq : coulombForm s ZA (fun j => -(R • axis) + A j) v v = groundEnergy s hs ZA hZA A hposA := by
      dsimp only [v]
      rw [HFTranslation.coulombForm_translate]
      simpa only [add_neg_cancel_left] using he
    have hb := groundEnergy_lower_bound s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
      (positions R A B) (charges_pos ZA ZB hposA) v
    rw [hmv, mul_one, energy_split_left, hq] at hb
    have hn : 0 ≤ ∑ j : M, ZB j * ∫ x, nuclearDensity (R • axis + B j) v x :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hZB j) (integral_nonneg (fun x =>
        mul_nonneg (HFCoulombForm.coulomb_nonneg _) (sq_nonneg _))))
    exact hb.trans (sub_le_self _ hn)
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs ZB hZB B hposB
    let v := HFTranslation.translate (Fin 3) (-(R • axis)) u
    have hmv : massSquared v = 1 := (HFTranslation.massSquared_translate _ _).trans hm
    have hq : coulombForm s ZB (fun j => R • axis + B j) v v = groundEnergy s hs ZB hZB B hposB := by
      dsimp only [v]
      rw [HFTranslation.coulombForm_translate]
      simpa only [neg_add_cancel_left] using he
    have hb := groundEnergy_lower_bound s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
      (positions R A B) (charges_pos ZA ZB hposA) v
    rw [hmv, mul_one, energy_split_right, hq] at hb
    have hn : 0 ≤ ∑ j : N, ZA j * ∫ x, nuclearDensity (-(R • axis) + A j) v x :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hZA j) (integral_nonneg (fun x =>
        mul_nonneg (HFCoulombForm.coulomb_nonneg _) (sq_nonneg _))))
    exact hb.trans (sub_le_self _ hn)

/-- A two-sided quantitative dissociation estimate for the actual ground energy. -/
theorem separatedEnergy_bounds (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    {R : ℝ} (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4) :
    min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB) -
        (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) - 3 * s * (derivativeBound / R) ^ 2 ≤
      separatedEnergy s hs ZA ZB hZA hZB A B hposA R ∧
    separatedEnergy s hs ZA ZB hZA hZB A B hposA R ≤
      min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB) := by
  refine ⟨?_, separatedEnergy_le_min s hs ZA ZB hZA hZB A B hposA hposB R⟩
  obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs (charges ZA ZB)
    (charges_nonneg ZA ZB hZA hZB) (positions R A B) (charges_pos ZA ZB hposA)
  have h := separated_form_lower_bound s hs ZA ZB hZA hZB A B hposA hposB hR hA hB u
  simpa only [hm, mul_one, he] using h

/-- Actual bottom-of-spectrum dissociation for any two finite nonnegative
Coulomb clusters, each containing a positive charge. No spectral-gap,
localization-error, compact-support, or energy-existence assumption occurs. -/
theorem separatedEnergy_tendsto (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j) :
    Tendsto (separatedEnergy s hs ZA ZB hZA hZB A B hposA) atTop
      (𝓝 (min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB))) := by
  let r : ℝ := (∑ j, ‖A j‖) + (∑ j, ‖B j‖) + 1
  have hA0 : 0 ≤ ∑ j, ‖A j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hB0 : 0 ≤ ∑ j, ‖B j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hr : 0 < r := by dsimp [r]; linarith
  have hA (j : N) : ‖A j‖ ≤ r := by
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (A k)) (Finset.mem_univ j)
    dsimp [r]
    linarith
  have hB (j : M) : ‖B j‖ ≤ r := by
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (B k)) (Finset.mem_univ j)
    dsimp [r]
    linarith
  let e := min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB)
  let Q := (∑ j, ZA j) + (∑ j, ZB j)
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun R : ℝ => e - (4 / R) * Q - 3 * s * (derivativeBound / R) ^ 2)
      atTop (𝓝 e) := by
    have heconst : Tendsto (fun _ : ℝ => e) atTop (𝓝 e) := tendsto_const_nhds
    have h := (heconst.sub ((hi.const_mul 4).mul_const Q)).sub
      (((hi.const_mul derivativeBound).pow 2).const_mul (3 * s))
    simpa only [mul_zero, zero_mul, zero_pow (by omega : (2 : ℕ) ≠ 0), sub_zero, div_eq_mul_inv] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (4 * r)] with R hR
    have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR
    exact (separatedEnergy_bounds s hs ZA ZB hZA hZB A B hposA hposB hRp
      (fun j => by have h := hA j; linarith) (fun j => by have h := hB j; linarith)).1
  · exact .of_forall (separatedEnergy_le_min s hs ZA ZB hZA hZB A B hposA hposB)

end Research.HFClusterSeparation
