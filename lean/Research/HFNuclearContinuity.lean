import Research.HFCoulombCompactness
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Actual nuclear-position continuity in the complete H¹ form norm

The singular near part is uniformly small by the proved full-domain estimate.
Outside two nearby nuclear balls the actual inverse-distance difference is
bounded by displacement over radius squared. The resulting operator-norm
continuity is proved for the genuine square-root Coulomb multiplier and then
for its actual quadratic form. No spectral or nuclear-continuity input occurs.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFNuclearContinuity

open MeasureTheory Filter Set Metric
open Research.HFSobolev Research.HFCoulombForm Research.HFFormExtension
open Research.HFCoulombOperator Research.HFCoulombCompactness
open scoped Topology ENNReal InnerProductSpace BigOperators

abbrev Position := Research.HFCoulombForm.Position
abbrev Domain := Research.HFFormExtension.Domain
abbrev Physical := Research.HFCoulombOperator.Physical

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℂ] Physical) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

private theorem abs_coulomb_sub_le (a b : Position) :
    |coulomb a - coulomb b| ≤ coulomb a + coulomb b := by
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (coulomb_nonneg a), abs_of_nonneg (coulomb_nonneg b)])

/-- A pointwise estimate for the actual displaced Coulomb singularities.
Both near terms have the same small radius and are handled on the full H¹ domain. -/
theorem kernel_difference_split {r : ℝ} (hr : 0 < r) (a b x : Position)
    (hab : ‖a - b‖ < r / 2) :
    |coulomb (x - a) - coulomb (x - b)| ≤
      nearCoulomb r (x - a) + nearCoulomb r (x - b) + 4 * ‖a - b‖ / r ^ 2 := by
  have htail : 0 ≤ 4 * ‖a - b‖ / r ^ 2 := by positivity
  by_cases ha : ‖x - a‖ < r / 2
  · have hb : ‖x - b‖ < r := by
      calc
        _ ≤ ‖x - a‖ + ‖a - b‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x - a) (a - b)
        _ < r := by linarith
    have hma : x - a ∈ ball (0 : Position) r := by
      simpa only [mem_ball, dist_zero_right] using (show ‖x - a‖ < r by linarith)
    have hmb : x - b ∈ ball (0 : Position) r := by
      simpa only [mem_ball, dist_zero_right] using hb
    simp only [nearCoulomb, indicator_of_mem hma, indicator_of_mem hmb]
    exact (abs_coulomb_sub_le _ _).trans (le_add_of_nonneg_right htail)
  by_cases hb : ‖x - b‖ < r / 2
  · have ha' : ‖x - a‖ < r := by
      calc
        _ ≤ ‖x - b‖ + ‖b - a‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x - b) (b - a)
        _ < r := by rw [norm_sub_rev b a]; linarith
    have hma : x - a ∈ ball (0 : Position) r := by
      simpa only [mem_ball, dist_zero_right] using ha'
    have hmb : x - b ∈ ball (0 : Position) r := by
      simpa only [mem_ball, dist_zero_right] using (show ‖x - b‖ < r by linarith)
    simp only [nearCoulomb, indicator_of_mem hma, indicator_of_mem hmb]
    exact (abs_coulomb_sub_le _ _).trans (le_add_of_nonneg_right htail)
  have hA : r / 2 ≤ ‖x - a‖ := le_of_not_gt ha
  have hB : r / 2 ≤ ‖x - b‖ := le_of_not_gt hb
  have hA0 : 0 < ‖x - a‖ := lt_of_lt_of_le (half_pos hr) hA
  have hB0 : 0 < ‖x - b‖ := lt_of_lt_of_le (half_pos hr) hB
  have hden : r ^ 2 / 4 ≤ ‖x - a‖ * ‖x - b‖ := by
    nlinarith [mul_le_mul hA hB (half_pos hr).le (norm_nonneg (x - a))]
  have hdiff : |‖x - b‖ - ‖x - a‖| ≤ ‖a - b‖ := by
    simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (x - b) (x - a)
  have hfar : |coulomb (x - a) - coulomb (x - b)| ≤ 4 * ‖a - b‖ / r ^ 2 := by
    calc
      _ = |‖x - b‖ - ‖x - a‖| / (‖x - a‖ * ‖x - b‖) := by
        rw [coulomb, coulomb, inv_sub_inv hA0.ne' hB0.ne', abs_div,
          abs_of_pos (mul_pos hA0 hB0)]
      _ ≤ ‖a - b‖ / (‖x - a‖ * ‖x - b‖) :=
        div_le_div_of_nonneg_right hdiff (mul_nonneg hA0.le hB0.le)
      _ ≤ ‖a - b‖ / (r ^ 2 / 4) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
      _ = _ := by field_simp
  exact hfar.trans (le_add_of_nonneg_left
    (add_nonneg (nearCoulomb_nonneg r (x - a)) (nearCoulomb_nonneg r (x - b))))

def positionModulus (n : ℕ) (a b : Position) : ℝ :=
  2 * nearCoefficient n + 4 * ‖a - b‖ / cutRadius n ^ 2

theorem positionModulus_nonneg (n : ℕ) (a b : Position) : 0 ≤ positionModulus n a b := by
  exact add_nonneg (mul_nonneg (by norm_num) (nearCoefficient_nonneg n)) (by positivity)

def differenceDensity (a b : Position) (u : Domain) (x : Position) : ℝ :=
  |coulomb (x - a) - coulomb (x - b)| * ‖physical (Fin 3) u x‖ ^ 2

/-- Absolute potential differences satisfy a uniform full-H¹ form estimate.
The integrability assertion is part of the result. -/
theorem difference_form_bound (n : ℕ) (a b : Position)
    (hab : ‖a - b‖ < cutRadius n / 2) (u : Domain) :
    Integrable (differenceDensity a b u) volume ∧
      (∫ x, differenceDensity a b u x) ≤ positionModulus n a b * ‖u‖ ^ 2 := by
  have hnearA := near_form_bound n a u
  have hnearB := near_form_bound n b u
  let d : ℝ := 4 * ‖a - b‖ / cutRadius n ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hmass : Integrable (fun x => ‖physical (Fin 3) u x‖ ^ 2) volume :=
    (Lp.memLp (physical (Fin 3) u)).integrable_norm_pow (by norm_num)
  have hmajor : Integrable (fun x => nearDensity n a u x + nearDensity n b u x +
      d * ‖physical (Fin 3) u x‖ ^ 2) volume :=
    (hnearA.1.add hnearB.1).add (hmass.const_mul d)
  have hmK : Measurable (fun x : Position => |coulomb (x - a) - coulomb (x - b)|) := by
    simpa only [Real.norm_eq_abs] using
      (((measurable_coulomb.comp (measurable_id.sub measurable_const)).sub
        (measurable_coulomb.comp (measurable_id.sub measurable_const))).norm :
        Measurable (fun x : Position => ‖coulomb (x - a) - coulomb (x - b)‖))
  have hm : AEStronglyMeasurable (differenceDensity a b u) volume :=
    hmK.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (physical (Fin 3) u)).norm.pow 2)
  have hpoint (x : Position) : differenceDensity a b u x ≤
      nearDensity n a u x + nearDensity n b u x + d * ‖physical (Fin 3) u x‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (kernel_difference_split (cutRadius_pos n) a b x hab)
      (sq_nonneg ‖physical (Fin 3) u x‖)
    simpa only [differenceDensity, nearDensity, add_mul, d] using h
  have hi : Integrable (differenceDensity a b u) volume := by
    apply hmajor.mono' hm
    apply Filter.Eventually.of_forall
    intro x
    have hnonneg : 0 ≤ differenceDensity a b u x :=
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    exact hpoint x
  refine ⟨hi, ?_⟩
  have hmassle : (∫ x, ‖physical (Fin 3) u x‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← physical_norm_sq_eq_integral]
    rw [HFCoulombOperator.formDomain_norm_identity]
    exact le_add_of_nonneg_right (gradientSquared_nonneg u)
  calc
    _ ≤ ∫ x, nearDensity n a u x + nearDensity n b u x + d * ‖physical (Fin 3) u x‖ ^ 2 :=
      integral_mono hi hmajor hpoint
    _ = (∫ x, nearDensity n a u x) + (∫ x, nearDensity n b u x) +
        d * (∫ x, ‖physical (Fin 3) u x‖ ^ 2) := by
      rw [integral_add (f := fun x => nearDensity n a u x + nearDensity n b u x)
          (g := fun x => d * ‖physical (Fin 3) u x‖ ^ 2)
          (hnearA.1.add hnearB.1) (hmass.const_mul d),
        integral_add hnearA.1 hnearB.1, integral_const_mul]
    _ ≤ nearCoefficient n * ‖u‖ ^ 2 + nearCoefficient n * ‖u‖ ^ 2 + d * ‖u‖ ^ 2 :=
      add_le_add (add_le_add hnearA.2 hnearB.2) (mul_le_mul_of_nonneg_left hmassle hd)
    _ = _ := by unfold positionModulus; dsimp only [d]; ring

private theorem sqrt_difference_sq_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Real.sqrt s - Real.sqrt t) ^ 2 ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    have h := mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
    nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    have h := mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr (Real.sqrt_le_sqrt hts))
    nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]

/-- The square-root Coulomb multiplier varies in the actual H¹→L² norm. -/
theorem weightedMap_difference_sq (n : ℕ) (a b : Position)
    (hab : ‖a - b‖ < cutRadius n / 2) (u : Domain) :
    ‖(weightedMap a - weightedMap b) u‖ ^ 2 ≤ positionModulus n a b * ‖u‖ ^ 2 := by
  have hi := difference_form_bound n a b hab u
  have hleft : Integrable (fun x => ‖(weightedMap a u - weightedMap b u) x‖ ^ 2) volume :=
    (Lp.memLp (weightedMap a u - weightedMap b u)).integrable_norm_pow (by norm_num)
  have hae : ∀ᵐ x ∂volume, ‖(weightedMap a u - weightedMap b u) x‖ ^ 2 ≤
      differenceDensity a b u x := by
    filter_upwards [Lp.coeFn_sub (weightedMap a u) (weightedMap b u),
      weightedLp_coe a u, weightedLp_coe b u] with x hsub ha hb
    change weightedMap a u x = _ at ha
    change weightedMap b u x = _ at hb
    simp only [Pi.sub_apply] at hsub
    rw [hsub, ha, hb]
    unfold weightedRepresentative
    rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (sqrt_difference_sq_le (coulomb_nonneg _) (coulomb_nonneg _)) (sq_nonneg _)
  rw [ContinuousLinearMap.sub_apply, physical_norm_sq_eq_integral]
  exact (integral_mono_ae hleft hi.1 hae).trans hi.2

theorem weightedMap_difference_bound (n : ℕ) (a b : Position)
    (hab : ‖a - b‖ < cutRadius n / 2) :
    ‖weightedMap a - weightedMap b‖ ≤ Real.sqrt (positionModulus n a b) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (positionModulus_nonneg n a b)]
  exact weightedMap_difference_sq n a b hab u

/-- Uniform operator-norm continuity with respect to the actual nuclear position. -/
theorem weightedMap_uniformContinuous : UniformContinuous (weightedMap : Position → Domain →L[ℂ] Physical) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have heps : 0 < ε ^ 2 / 8 := by positivity
  obtain ⟨n, hn⟩ := (nearCoefficient_tendsto_zero.eventually (Iio_mem_nhds heps)).exists
  have hr : 0 < cutRadius n := cutRadius_pos n
  let δ := min (cutRadius n / 2) (ε ^ 2 * cutRadius n ^ 2 / 16)
  have hδ : 0 < δ := lt_min (half_pos (cutRadius_pos n)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro a b hab
  have hd : ‖a - b‖ < δ := by simpa only [dist_eq_norm] using hab
  have hnear : ‖a - b‖ < cutRadius n / 2 := hd.trans_le (min_le_left _ _)
  have hsmall : 4 * ‖a - b‖ / cutRadius n ^ 2 < ε ^ 2 / 4 := by
    apply (div_lt_iff₀ (sq_pos_of_pos (cutRadius_pos n))).mpr
    have h := hd.trans_le (min_le_right _ _)
    nlinarith
  have hmod : positionModulus n a b < ε ^ 2 := by
    change nearCoefficient n < ε ^ 2 / 8 at hn
    unfold positionModulus
    nlinarith [sq_pos_of_pos hε]
  rw [dist_eq_norm]
  exact (weightedMap_difference_bound n a b hnear).trans_lt ((Real.sqrt_lt' hε).mpr hmod)

theorem weightedMap_continuous : Continuous (weightedMap : Position → Domain →L[ℂ] Physical) :=
  weightedMap_uniformContinuous.continuous

/-- The actual Coulomb nuclear quadratic form is continuous in nuclear
position in the full H¹→H¹* operator norm, including at coincident nuclei. -/
theorem nuclearForm_continuous : Continuous (nuclearForm : Position → Domain →L[ℝ] Domain →L[ℝ] ℝ) := by
  have hR : Continuous (fun a : Position => (weightedMap a).restrictScalars ℝ) :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp weightedMap_continuous
  have h₁ : Continuous (fun a : Position => (innerSL ℝ).comp ((weightedMap a).restrictScalars ℝ)) :=
    continuous_const.clm_comp hR
  have h₂ : Continuous (fun a : Position =>
      ((innerSL ℝ).comp ((weightedMap a).restrictScalars ℝ)).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Domain Physical ℝ).continuous.comp h₁
  exact (ContinuousLinearMap.flipₗᵢ ℝ Domain Domain ℝ).continuous.comp (h₂.clm_comp hR)

/-- Any finite actual Coulomb geometry is continuous as an H¹ form. -/
theorem coulombForm_continuous_geometry {N : Type*} [Fintype N]
    (s : ℝ) (Z : N → ℝ) : Continuous (fun A : N → Position => coulombForm s Z A) := by
  unfold coulombForm
  apply continuous_const.sub
  apply continuous_finset_sum
  intro j _
  exact continuous_const.smul (nuclearForm_continuous.comp (continuous_apply j))

end Research.HFNuclearContinuity
