import Research.HFSobolevCompactness
import Research.HFCoulombOperator

/-!
# Compactness of the actual Coulomb square-root multiplier

The singular near-nucleus part is small in H¹ operator norm, the bounded
middle region uses actual local Rellich compactness, and the distant part
is small by Coulomb decay.
-/

noncomputable section

namespace Research.HFCoulombCompactness

open MeasureTheory Set Filter Metric
open Research.HFSobolev Research.HFCoulombForm Research.HFFormExtension
open Research.HFCoulombOperator Research.HFSobolevCompactness
open scoped Topology ENNReal ContDiff InnerProductSpace

abbrev Position := Research.HFCoulombForm.Position

def nearCoefficient (n : ℕ) : ℝ :=
  (eLpNorm (nearCoulomb (cutRadius n)) (3 / 2 : ℝ≥0∞) volume).toReal * sobolevConstant ^ 2

theorem nearCoefficient_nonneg (n : ℕ) : 0 ≤ nearCoefficient n :=
  mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem nearCoefficient_tendsto_zero : Tendsto nearCoefficient atTop (𝓝 0) := by
  simpa [nearCoefficient] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp nearCoulomb_norm_tendsto_zero).mul_const
      (sobolevConstant ^ 2)

def nearDensity (n : ℕ) (a : Position) (u : Domain) (x : Position) : ℝ :=
  nearCoulomb (cutRadius n) (x - a) * ‖physical (Fin 3) u x‖ ^ 2

private theorem smooth_derivative_bound (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫ x, ‖fderiv ℝ w x‖ ^ 2) ≤ ‖ofSmooth (Fin 3) w hw hc‖ ^ 2 := by
  have hD := (fderiv_memLp_two (hw.of_le (by simp)) hc).integrable_norm_pow (by norm_num)
  have hi (i : Fin 3) : Integrable (fun x => ‖classicalGradient (Fin 3) w i x‖ ^ 2) volume :=
    (classicalGradient_memLp (Fin 3) w hw hc i).integrable_norm_pow (by norm_num)
  have hsum : (∫ x, ‖fderiv ℝ w x‖ ^ 2) ≤ ∑ i, ∫ x, ‖classicalGradient (Fin 3) w i x‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun i _ => hi i)]
    exact integral_mono hD (integrable_finset_sum Finset.univ (fun i _ => hi i))
      (fun x => derivative_norm_sq_le_coordinate_sum (fderiv ℝ w x))
  rw [← ofSmooth_gradientSquared w hw hc] at hsum
  rw [formDomain_norm_identity]
  exact hsum.trans (le_add_of_nonneg_left (massSquared_nonneg _))

private theorem near_smooth_bound (n : ℕ) (a : Position) (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (nearDensity n a (ofSmooth (Fin 3) w hw hc)) volume ∧
      (∫ x, nearDensity n a (ofSmooth (Fin 3) w hw hc) x) ≤
        nearCoefficient n * ‖ofSmooth (Fin 3) w hw hc‖ ^ 2 := by
  let v : Position → ℂ := fun x => w (x + a)
  have hv : ContDiff ℝ 1 v := (hw.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have hvc : HasCompactSupport v := hc.comp_homeomorph (Homeomorph.addRight a)
  have hi := near_density_integrable (cutRadius_pos n) hv.continuous hvc
  have hb := near_density_form_bound (cutRadius_pos n) hv hvc
  rw [← integral_norm_sq_eq_Lp (fderiv_memLp_two hv hvc)] at hb
  have hD : (∫ x, ‖fderiv ℝ v x‖ ^ 2) = ∫ x, ‖fderiv ℝ w x‖ ^ 2 := by
    simpa only [v, fderiv_comp_add_right] using
      integral_add_right_eq_self (fun x : Position => ‖fderiv ℝ w x‖ ^ 2) a (μ := volume)
  have hV : (∫ x, nearCoulomb (cutRadius n) x * density v x) =
      ∫ x, nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2 := by
    simpa [v, density] using integral_add_right_eq_self
      (fun x : Position => nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) a (μ := volume)
  have hip : Integrable (fun x => nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) volume := by
    simpa [v, density, Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure Position) (-a)).integrable_comp_of_integrable hi
  have hae : nearDensity n a (ofSmooth (Fin 3) w hw hc) =ᵐ[volume]
      (fun x => nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) := by
    filter_upwards [ofSmooth_physical (Fin 3) w hw hc] with x hx
    simp only [nearDensity, hx]
  refine ⟨hip.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  rw [hV, hD] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (smooth_derivative_bound w hw hc)
    (nearCoefficient_nonneg n))

private theorem near_bound_isClosed (n : ℕ) (a : Position) :
    IsClosed {u : Domain | Integrable (nearDensity n a u) volume ∧
      (∫ x, nearDensity n a u x) ≤ nearCoefficient n * ‖u‖ ^ 2} := by
  apply IsSeqClosed.isClosed
  intro un u hmem ht
  have hp := (physical (Fin 3)).continuous.continuousAt.tendsto.comp ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  apply integral_bound_of_ae_limit
    (fun k => (hmem (ns k)).1)
    (fun k => .of_forall (fun x => mul_nonneg (nearCoulomb_nonneg _ _) (sq_nonneg _)))
    ?_ (.of_forall (fun x => mul_nonneg (nearCoulomb_nonneg _ _) (sq_nonneg _)))
    ?_ (fun k => (hmem (ns k)).2)
    ((ht.comp hns.tendsto_atTop).norm.pow 2 |>.const_mul (nearCoefficient n))
    (mul_nonneg (nearCoefficient_nonneg n) (sq_nonneg _))
  · exact ((measurable_nearCoulomb (cutRadius n)).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (physical (Fin 3) u)).norm.pow 2)
  · filter_upwards [hae] with x hx
    exact (hx.norm.pow 2).const_mul (nearCoulomb (cutRadius n) (x - a))

/-- The singular contribution is uniformly small on the entire H¹ unit ball. -/
theorem near_form_bound (n : ℕ) (a : Position) (u : Domain) :
    Integrable (nearDensity n a u) volume ∧
      (∫ x, nearDensity n a u x) ≤ nearCoefficient n * ‖u‖ ^ 2 := by
  apply closure_minimal (t := {u : Domain | Integrable (nearDensity n a u) volume ∧
    (∫ x, nearDensity n a u x) ≤ nearCoefficient n * ‖u‖ ^ 2}) ?_
      (near_bound_isClosed n a) (HFMollification.smoothCore_dense (Fin 3) u)
  rintro v ⟨w, hw, hc, rfl⟩
  exact near_smooth_bound n a w hw hc

private theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = RCLike.re (⟪f, f⟫_ℂ) := norm_sq_eq_re_inner (𝕜 := ℂ) f
    _ = _ := by
      rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
      exact integral_congr_ae (.of_forall (fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm))

private theorem local_norm_sq (K : Set Position) (hK : MeasurableSet K)
    (f : HFCoulombOperator.Physical) :
    ‖localRestriction (Fin 3) K hK f‖ ^ 2 = ∫ x in K, ‖f x‖ ^ 2 := by
  rw [l2_norm_sq]
  calc
    _ = ∫ x : K, ‖f x‖ ^ (2 : ℕ) ∂localMeasure (Fin 3) K :=
      integral_congr_ae ((localRestriction_ae (Fin 3) K hK f).fun_comp (fun z => ‖z‖ ^ 2))
    _ = _ := integral_subtype_comap (μ := (volume : Measure Position)) hK
      (fun x : Position => ‖f x‖ ^ (2 : ℕ))

private theorem kernel_split (n : ℕ) (a : Position) {R : ℝ} (hR : 0 < R) (x : Position) :
    coulomb (x - a) ≤ nearCoulomb (cutRadius n) (x - a) +
      (closedBall a R).indicator (fun _ => (cutRadius n)⁻¹) x + R⁻¹ := by
  have hn := cutRadius_pos n
  have hmid : 0 ≤ (closedBall a R).indicator (fun _ : Position => (cutRadius n)⁻¹) x :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr hn.le) x
  by_cases hnear : x - a ∈ ball 0 (cutRadius n)
  · simp only [nearCoulomb, indicator_of_mem hnear]
    linarith [inv_nonneg.mpr hR.le]
  · have hd : cutRadius n ≤ ‖x - a‖ := by
      simpa only [mem_ball, dist_zero_right, not_lt] using hnear
    by_cases hmidmem : x ∈ closedBall a R
    · rw [indicator_of_mem hmidmem]
      have hv : coulomb (x - a) ≤ (cutRadius n)⁻¹ := by
        exact (inv_le_inv₀ (lt_of_lt_of_le hn hd) hn).mpr hd
      linarith [nearCoulomb_nonneg (cutRadius n) (x - a), inv_nonneg.mpr hR.le]
    · rw [indicator_of_notMem hmidmem]
      have hdR : R < ‖x - a‖ := by
        simpa only [mem_closedBall, dist_eq_norm, not_le] using hmidmem
      have hv : coulomb (x - a) ≤ R⁻¹ :=
        (inv_le_inv₀ (hR.trans hdR) hR).mpr hdR.le
      linarith [nearCoulomb_nonneg (cutRadius n) (x - a)]

/-- Near, middle, and far contributions to the true Coulomb multiplier. -/
theorem weighted_split_bound (n : ℕ) (a : Position) {R : ℝ} (hR : 0 < R) (u : Domain) :
    ‖weightedMap a u‖ ^ 2 ≤
      (nearCoefficient n + R⁻¹) * ‖u‖ ^ 2 +
        (cutRadius n)⁻¹ * ‖localRestriction (Fin 3) (closedBall a R)
          measurableSet_closedBall (physical (Fin 3) u)‖ ^ 2 := by
  have hmass : Integrable (fun x => ‖physical (Fin 3) u x‖ ^ 2) volume :=
    (Lp.memLp (physical (Fin 3) u)).integrable_norm_pow (by norm_num)
  have hmid : Integrable ((closedBall a R).indicator (fun x => ‖physical (Fin 3) u x‖ ^ 2)) volume :=
    hmass.indicator measurableSet_closedBall
  have hnear := near_form_bound n a u
  rw [weightedMap_apply, weightedLp_norm_sq]
  have hb : (∫ x, nuclearDensity a u x) ≤
      (∫ x, nearDensity n a u x) +
      (cutRadius n)⁻¹ * (∫ x in closedBall a R, ‖physical (Fin 3) u x‖ ^ 2) +
      R⁻¹ * (∫ x, ‖physical (Fin 3) u x‖ ^ 2) := by
    calc
      _ ≤ ∫ x, nearDensity n a u x +
          (cutRadius n)⁻¹ * (closedBall a R).indicator (fun x => ‖physical (Fin 3) u x‖ ^ 2) x +
          R⁻¹ * ‖physical (Fin 3) u x‖ ^ 2 := by
        apply integral_mono (nuclearDensity_integrable a u)
          ((hnear.1.add (hmid.const_mul _)).add (hmass.const_mul _))
        intro x
        have h := mul_le_mul_of_nonneg_right (kernel_split n a hR x)
          (sq_nonneg ‖physical (Fin 3) u x‖)
        change coulomb (x - a) * ‖physical (Fin 3) u x‖ ^ 2 ≤
          nearCoulomb (cutRadius n) (x - a) * ‖physical (Fin 3) u x‖ ^ 2 +
          (cutRadius n)⁻¹ * (closedBall a R).indicator (fun x => ‖physical (Fin 3) u x‖ ^ 2) x +
          R⁻¹ * ‖physical (Fin 3) u x‖ ^ 2
        by_cases hx : x ∈ closedBall a R
        · simpa only [indicator_of_mem hx, add_mul] using h
        · simpa only [indicator_of_notMem hx, zero_mul, mul_zero, add_zero, add_mul] using h
      _ = _ := by
        change (∫ x, ((nearDensity n a u + fun x => (cutRadius n)⁻¹ *
          (closedBall a R).indicator (fun x => ‖physical (Fin 3) u x‖ ^ 2) x) x) +
          R⁻¹ * ‖physical (Fin 3) u x‖ ^ 2) = _
        rw [integral_add (hnear.1.add (hmid.const_mul _)) (hmass.const_mul _)]
        simp only [Pi.add_apply]
        rw [
          integral_add hnear.1 (hmid.const_mul _), integral_const_mul, integral_const_mul,
          integral_indicator measurableSet_closedBall]
  rw [← local_norm_sq (closedBall a R) measurableSet_closedBall (physical (Fin 3) u),
    ← physical_norm_sq_eq_integral] at hb
  have hm : ‖physical (Fin 3) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [formDomain_norm_identity]
    exact le_add_of_nonneg_right (gradientSquared_nonneg u)
  have hfar := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hR.le)
  nlinarith [hnear.2]

set_option maxHeartbeats 600000 in
/-- Multiplication by `sqrt(1 / |x-a|)` is compact from the full continuous
distributional H¹ space into physical L², for every nuclear position. -/
theorem weightedMap_compact (a : Position) : IsCompactOperator (weightedMap a) := by
  classical
  have htb : TotallyBounded (weightedMap a '' closedBall 0 1) := by
    apply Metric.totallyBounded_of_finite_discretization
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨n, hn⟩ := (nearCoefficient_tendsto_zero.eventually
      (Iio_mem_nhds (show 0 < ε ^ 2 / 32 by positivity))).exists
    let R : ℝ := (ε ^ 2 / 32)⁻¹
    have hR : 0 < R := by dsimp [R]; positivity
    let K := closedBall a R
    let L : Domain →L[ℂ] LocalL2 (Fin 3) K :=
      (localRestriction (Fin 3) K measurableSet_closedBall).comp (physical (Fin 3))
    have hL : IsCompactOperator L := local_rellich (Fin 3) K (isCompact_closedBall a R)
    have hT : TotallyBounded (L '' closedBall 0 1) :=
      TotallyBounded.subset subset_closure (hL.isCompact_closure_image_closedBall 1).totallyBounded
    let δ : ℝ := ε * Real.sqrt (cutRadius n) / 4
    have hδ : 0 < δ := by
      dsimp [δ]
      exact div_pos (mul_pos hε (Real.sqrt_pos.mpr (cutRadius_pos n))) (by norm_num)
    obtain ⟨T, hTfin, hcover⟩ := Metric.totallyBounded_iff.mp hT δ hδ
    let S := weightedMap a '' closedBall 0 1
    have hp (z : S) : ∃ u : Domain, u ∈ closedBall 0 1 ∧ weightedMap a u = z := z.property
    choose pre hpre hpreEq using hp
    have hc (z : S) : ∃ t : T, dist (L (pre z)) t.val < δ := by
      obtain ⟨t, ht, hd⟩ := mem_iUnion₂.mp (hcover ⟨pre z, hpre z, rfl⟩)
      exact ⟨⟨t, ht⟩, hd⟩
    choose c hc using hc
    letI : Fintype T := hTfin.fintype
    refine ⟨T, inferInstance, c, ?_⟩
    intro x y hxy
    have hdx : ‖pre x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hpre x
    have hdy : ‖pre y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hpre y
    have hd : ‖pre x - pre y‖ ≤ 2 := by
      have h := norm_sub_le (pre x) (pre y)
      linarith only [h, hdx, hdy]
    have hd2 : ‖pre x - pre y‖ ^ 2 ≤ 4 := by
      nlinarith only [hd, norm_nonneg (pre x - pre y)]
    have hlocal : ‖L (pre x - pre y)‖ < 2 * δ := by
      rw [map_sub, ← dist_eq_norm]
      have hcx : dist (L (pre x)) (c y).val < δ := by simpa only [hxy] using hc x
      exact (dist_triangle_right (L (pre x)) (L (pre y)) (c y).val).trans_lt
        (by linarith only [hcx, hc y])
    have hcoeff : nearCoefficient n + R⁻¹ ≤ ε ^ 2 / 16 := by
      dsimp only [R]
      rw [inv_inv]
      linarith only [hn]
    have hfirst : (nearCoefficient n + R⁻¹) * ‖pre x - pre y‖ ^ 2 ≤ ε ^ 2 / 4 := by
      calc
        _ ≤ (ε ^ 2 / 16) * 4 :=
          mul_le_mul hcoeff hd2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hlocal2 : ‖L (pre x - pre y)‖ ^ 2 ≤ (2 * δ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlocal.le
    have hsecond : (cutRadius n)⁻¹ * ‖L (pre x - pre y)‖ ^ 2 ≤ ε ^ 2 / 4 := by
      calc
        _ ≤ (cutRadius n)⁻¹ * (2 * δ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlocal2 (inv_nonneg.mpr (cutRadius_pos n).le)
        _ = _ := by
          dsimp only [δ]
          calc
            _ = (ε ^ 2 / 4) * ((cutRadius n)⁻¹ * (Real.sqrt (cutRadius n)) ^ 2) := by ring
            _ = _ := by rw [Real.sq_sqrt (cutRadius_pos n).le, inv_mul_cancel₀ (cutRadius_pos n).ne', mul_one]
    have hbound := weighted_split_bound n a hR (pre x - pre y)
    change ‖weightedMap a (pre x - pre y)‖ ^ 2 ≤
      (nearCoefficient n + R⁻¹) * ‖pre x - pre y‖ ^ 2 +
        (cutRadius n)⁻¹ * ‖L (pre x - pre y)‖ ^ 2 at hbound
    have hfinal : ‖weightedMap a (pre x - pre y)‖ ^ 2 < ε ^ 2 := by
      nlinarith only [hbound, hfirst, hsecond, hε2]
    rw [← hpreEq x, ← hpreEq y, dist_eq_norm, ← map_sub]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hfinal
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (weightedMap a).toLinearMap zero_lt_one).mpr
  exact htb.closure.isCompact_of_isClosed isClosed_closure

variable {N : Type*} [Fintype N]

abbrev NuclearTarget (N : Type*) [Fintype N] := PiLp 2 (fun _ : N => HFCoulombOperator.Physical)

/-- The finite Hilbert direct sum of the genuine nuclear multipliers.
Its squared norm is exactly the full nuclear potential energy. -/
def nuclearWeightMap (Z : N → ℝ) (A : N → Position) : Domain →L[ℂ] NuclearTarget N :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : N => HFCoulombOperator.Physical)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => (Real.sqrt (Z j) : ℂ) • weightedMap (A j)))

theorem nuclearWeightMap_apply (Z : N → ℝ) (A : N → Position) (u : Domain) (j : N) :
    nuclearWeightMap Z A u j = (Real.sqrt (Z j) : ℂ) • weightedMap (A j) u := rfl

theorem nuclearWeightMap_norm_sq (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u : Domain) :
    ‖nuclearWeightMap Z A u‖ ^ 2 = ∑ j, Z j * ∫ x, nuclearDensity (A j) u x := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  rw [nuclearWeightMap_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hZ j),
    weightedMap_apply, weightedLp_norm_sq]

set_option maxHeartbeats 800000 in
theorem nuclearWeightMap_inner (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u v : Domain) :
    ⟪nuclearWeightMap Z A u, nuclearWeightMap Z A v⟫_ℝ =
      ∑ j, Z j * nuclearForm (A j) u v := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [nuclearWeightMap_apply, nuclearWeightMap_apply, nuclearForm, pullbackInner_apply]
  simp only [physical_real_inner_eq, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hsq : (Real.sqrt (Z j) : ℂ) * (Real.sqrt (Z j) : ℂ) = (Z j : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (hZ j)
  rw [← mul_assoc, hsq]
  simp [Complex.mul_re]

theorem nuclearWeightMap_compact (Z : N → ℝ) (A : N → Position) :
    IsCompactOperator (nuclearWeightMap Z A) := by
  let L (j : N) : Domain →L[ℂ] HFCoulombOperator.Physical :=
    (Real.sqrt (Z j) : ℂ) • weightedMap (A j)
  have hc (j : N) : IsCompact (closure (L j '' closedBall 0 1)) :=
    ((weightedMap_compact (A j)).smul (Real.sqrt (Z j) : ℂ)).isCompact_closure_image_closedBall 1
  let C : Set (N → HFCoulombOperator.Physical) :=
    Set.pi univ (fun j => closure (L j '' closedBall 0 1))
  have hC : IsCompact C := isCompact_univ_pi hc
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : N => HFCoulombOperator.Physical)).symm
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (nuclearWeightMap Z A).toLinearMap zero_lt_one).mpr
  refine ⟨e '' C, hC.image e.continuous, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  refine ⟨fun j => L j u, ?_, rfl⟩
  intro j _
  exact subset_closure ⟨u, hu, rfl⟩

end Research.HFCoulombCompactness
