import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual Coulomb singularity on three-dimensional space

The functions in this file live on Euclidean three-space with Lebesgue measure.
No orbital basis or spatial discretisation is introduced.
-/

noncomputable section

namespace Research.HFCoulombForm

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal BigOperators

abbrev Position := EuclideanSpace ℝ (Fin 3)

/-- The value at the single nuclear point is immaterial for Lebesgue integrals. -/
def coulomb (x : Position) : ℝ := ‖x‖⁻¹

def nearCoulomb (R : ℝ) : Position → ℝ :=
  (ball 0 R).indicator coulomb

theorem coulomb_nonneg (x : Position) : 0 ≤ coulomb x := by
  exact inv_nonneg.mpr (norm_nonneg x)

theorem measurable_coulomb : Measurable coulomb := by
  exact measurable_norm.inv

theorem measurable_nearCoulomb (R : ℝ) : Measurable (nearCoulomb R) := by
  exact measurable_coulomb.indicator measurableSet_ball

theorem nearCoulomb_nonneg (R : ℝ) (x : Position) : 0 ≤ nearCoulomb R x := by
  exact Set.indicator_nonneg (fun x _ ↦ coulomb_nonneg x) x

theorem sobolev_six {u : Position → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Position) 2 *
        eLpNorm (fderiv ℝ u) 2 volume := by
  simpa using eLpNorm_le_eLpNorm_fderiv_of_eq_inner
    (volume : Measure Position) hu hc (p := 2) (p' := 6)
    (by norm_num) (by simp) (by norm_num)

theorem integrable_nearCoulomb_power {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : Position ↦ (nearCoulomb R x) ^ (3 / 2 : ℝ)) volume := by
  let f : ℝ → ℝ := fun r ↦ if r < R then (r⁻¹) ^ (3 / 2 : ℝ) else 0
  have hf : (fun x : Position ↦ (nearCoulomb R x) ^ (3 / 2 : ℝ)) =
      fun x ↦ f ‖x‖ := by
    funext x
    simp only [nearCoulomb, f]
    split_ifs <;> simp_all [coulomb]
  rw [hf, integrable_fun_norm_addHaar (volume : Measure Position)]
  have hpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num)
  have hind : IntegrableOn ((Iio R).indicator (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)))
      (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio,
      IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
    simpa only [IntegrableOn, Iio_inter_Ioi] using hpow
  apply hind.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
    f, indicator_apply, mem_Iio]
  split_ifs with hrR
  · rw [Real.inv_rpow hr0.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
    norm_num
  · simp

theorem nearCoulomb_memLp {R : ℝ} (hR : 0 < R) :
    MemLp (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume := by
  apply (integrable_norm_rpow_iff
    (measurable_nearCoulomb R).aestronglyMeasurable
    (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num) : (3 / 2 : ℝ≥0∞) ≠ ∞)).mp
  simpa only [Real.norm_of_nonneg (nearCoulomb_nonneg R _),
    ENNReal.toReal_div, ENNReal.toReal_ofNat] using integrable_nearCoulomb_power hR

theorem nearCoulomb_mono {R S : ℝ} (hRS : R ≤ S) (x : Position) :
    nearCoulomb R x ≤ nearCoulomb S x := by
  by_cases hx : x ∈ ball (0 : Position) R
  · have hxS : x ∈ ball (0 : Position) S := (ball_subset_ball hRS) hx
    simp [nearCoulomb, hx, hxS]
  · simp only [nearCoulomb, indicator_of_notMem hx]
    exact nearCoulomb_nonneg S x

def cutRadius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem cutRadius_pos (n : ℕ) : 0 < cutRadius n := by
  unfold cutRadius
  positivity

theorem cutRadius_le_one (n : ℕ) : cutRadius n ≤ 1 := by
  unfold cutRadius
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem cutRadius_tendsto : Tendsto cutRadius atTop (𝓝 0) := by
  simpa [cutRadius, Function.comp_def] using
    tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

theorem nearCoulomb_cutRadius_eventually_zero (x : Position) :
    ∀ᶠ n in atTop, nearCoulomb (cutRadius n) x = 0 := by
  by_cases hx : x = 0
  · subst x
    exact .of_forall (fun n ↦ by simp [nearCoulomb, coulomb])
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    filter_upwards [cutRadius_tendsto.eventually (gt_mem_nhds hnorm)] with n hn
    exact indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using hn.le)
      coulomb

/-- The singular part has arbitrarily small L^(3/2) norm; this is a result
about the actual Lebesgue Coulomb kernel, not an assumed form estimate. -/
theorem nearCoulomb_norm_tendsto_zero :
    Tendsto (fun n ↦ eLpNorm (nearCoulomb (cutRadius n)) (3 / 2 : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
  let F : ℕ → Position → ℝ≥0∞ := fun n x ↦
    ‖nearCoulomb (cutRadius n) x‖ₑ ^ (3 / 2 : ℝ)
  let B : Position → ℝ≥0∞ := fun x ↦ ‖nearCoulomb 1 x‖ₑ ^ (3 / 2 : ℝ)
  have hmeas : ∀ n, Measurable (F n) := fun n ↦
    ((measurable_nearCoulomb (cutRadius n)).enorm).pow_const _
  have hbound : ∀ n, F n ≤ᵐ[volume] B := by
    intro n
    apply Eventually.of_forall
    intro x
    dsimp [F, B]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.enorm_eq_ofReal (nearCoulomb_nonneg _ _),
      Real.enorm_eq_ofReal (nearCoulomb_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (nearCoulomb_mono (cutRadius_le_one n) x)
  have hfin : ∫⁻ x, B x ∂volume ≠ ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
      (ENNReal.div_ne_top (by norm_num) (by norm_num) : (3 / 2 : ℝ≥0∞) ≠ ∞)).mp
      (nearCoulomb_memLp (R := 1) (by norm_num)).eLpNorm_lt_top
    exact (by simpa [B, ENNReal.toReal_div] using h.ne)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [nearCoulomb_cutRadius_eventually_zero x] with n hn
    simp [F, hn]
  have hint : Tendsto (fun n ↦ ∫⁻ x, F n x ∂volume) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence B hmeas hbound hfin hlim
  have hp := hint.ennrpow_const (2 / 3 : ℝ)
  simp only [eLpNorm_eq_lintegral_rpow_enorm
    (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num) : (3 / 2 : ℝ≥0∞) ≠ ∞)]
  norm_num [F, ENNReal.toReal_div] at hp ⊢
  exact hp

def density (u : Position → ℂ) (x : Position) : ℝ := ‖u x‖ ^ 2

theorem density_memLp {u : Position → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) (p : ℝ≥0∞) : MemLp (density u) p volume := by
  exact (hu.norm.pow 2).memLp_of_hasCompactSupport
    (hc.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))

theorem density_Lp_three (u : Position → ℂ) :
    eLpNorm (density u) 3 volume = (eLpNorm u 6 volume) ^ 2 := by
  have h := eLpNorm_norm_rpow (p := 3) (μ := volume) u (q := 2) (by norm_num)
  norm_num [density, Real.rpow_two, ENNReal.rpow_two] at h ⊢
  exact h

theorem integral_nonneg_eq_Lp_one {f : Position → ℝ}
    (hf : Integrable f volume) (hn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂volume = (eLpNorm f 1 volume).toReal := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall (fun x ↦ (Real.norm_of_nonneg (hn x)).symm)

private theorem holder_three_half_three : ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 := by
  constructor
  rw [inv_one]
  calc
    (3 / 2 : ℝ≥0∞)⁻¹ + 3⁻¹ = 2 / 3 + 1 / 3 := by
      rw [ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num)), one_div]
    _ = (2 + 1) / 3 := ENNReal.add_div.symm
    _ = 1 := by
      norm_num only [show (2 + 1 : ℝ≥0∞) = 3 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)

theorem near_density_integrable {R : ℝ} (hR : 0 < R)
    {u : Position → ℂ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x ↦ nearCoulomb R x * density u x) volume := by
  letI := holder_three_half_three
  exact memLp_one_iff_integrable.mp
    ((density_memLp hu hc 3).mul' (nearCoulomb_memLp hR))

theorem near_density_norm_bound {R : ℝ} (hR : 0 < R)
    {u : Position → ℂ} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∫ x, nearCoulomb R x * density u x ∂volume ≤
      (eLpNorm (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume).toReal *
        ((eLpNorm u 6 volume).toReal) ^ 2 := by
  letI := holder_three_half_three
  have hn := eLpNorm_smul_le_mul_eLpNorm (p := (3 / 2 : ℝ≥0∞)) (q := 3) (r := 1)
    (density_memLp hu hc 3).aestronglyMeasurable
    (nearCoulomb_memLp hR).aestronglyMeasurable
  have ht : eLpNorm (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume *
      eLpNorm (density u) 3 volume ≠ ∞ :=
    ENNReal.mul_ne_top (nearCoulomb_memLp hR).eLpNorm_ne_top
      (density_memLp hu hc 3).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono ht hn
  rw [integral_nonneg_eq_Lp_one (near_density_integrable hR hu hc)
    (fun x ↦ mul_nonneg (nearCoulomb_nonneg R x) (sq_nonneg _))]
  simpa only [Pi.smul_apply, smul_eq_mul, density_Lp_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow] using hreal

theorem coulomb_split_bound {R : ℝ} (hR : 0 < R) (x : Position) :
    coulomb x ≤ nearCoulomb R x + R⁻¹ := by
  by_cases hx : x ∈ ball (0 : Position) R
  · simp only [nearCoulomb, indicator_of_mem hx]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hR.le)
  · have hxR : R ≤ ‖x‖ := by
      simpa only [mem_ball, dist_zero_right, not_lt] using hx
    simpa only [nearCoulomb, indicator_of_notMem hx, zero_add, coulomb] using
      inv_anti₀ hR hxR

theorem coulomb_density_integrable {u : Position → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x ↦ coulomb x * density u x) volume := by
  have hd : Integrable (density u) volume :=
    memLp_one_iff_integrable.mp (density_memLp hu hc 1)
  have hmajor := (near_density_integrable (R := 1) (by norm_num) hu hc).add hd
  apply hmajor.mono'
    (measurable_coulomb.aestronglyMeasurable.mul
      (density_memLp hu hc 1).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖coulomb x * density u x‖ ≤ nearCoulomb 1 x * density u x + density u x
  have hnn : 0 ≤ coulomb x * density u x := mul_nonneg (coulomb_nonneg x) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hs := mul_le_mul_of_nonneg_right
    (coulomb_split_bound (R := 1) (by norm_num) x) (sq_nonneg ‖u x‖)
  simpa [density, add_mul] using hs

theorem coulomb_density_split {R : ℝ} (hR : 0 < R)
    {u : Position → ℂ} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∫ x, coulomb x * density u x ∂volume ≤
      ∫ x, nearCoulomb R x * density u x ∂volume +
        R⁻¹ * ∫ x, density u x ∂volume := by
  have hd : Integrable (density u) volume :=
    memLp_one_iff_integrable.mp (density_memLp hu hc 1)
  have hnear := near_density_integrable hR hu hc
  rw [← integral_const_mul, ← integral_add hnear (hd.const_mul R⁻¹)]
  apply integral_mono (coulomb_density_integrable hu hc)
    (hnear.add (hd.const_mul R⁻¹))
  intro x
  simpa [add_mul] using mul_le_mul_of_nonneg_right (coulomb_split_bound hR x)
    (sq_nonneg ‖u x‖)

theorem integral_norm_sq_eq_Lp {F : Type*} [NormedAddCommGroup F]
    {f : Position → F} (hf : MemLp f 2 volume) :
    ∫ x, ‖f x‖ ^ 2 ∂volume = (eLpNorm f 2 volume).toReal ^ 2 := by
  have hi : Integrable (fun x ↦ ‖f x‖ ^ 2) volume :=
    hf.integrable_norm_pow (by norm_num)
  rw [integral_nonneg_eq_Lp_one hi (fun x ↦ sq_nonneg _)]
  have heq : eLpNorm (fun x ↦ ‖f x‖ ^ 2) 1 volume = (eLpNorm f 2 volume) ^ 2 := by
    simpa [Real.rpow_two, ENNReal.rpow_two] using
      eLpNorm_norm_rpow (p := 1) (μ := volume) f (q := 2) (by norm_num)
  rw [heq, ENNReal.toReal_pow]

def sobolevConstant : ℝ :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Position) 2

theorem sobolevConstant_nonneg : 0 ≤ sobolevConstant := NNReal.coe_nonneg _

theorem fderiv_memLp_two {u : Position → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemLp (fderiv ℝ u) 2 volume :=
  (hu.continuous_fderiv le_rfl).memLp_of_hasCompactSupport (hc.fderiv ℝ)

theorem sobolev_six_real {u : Position → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    (eLpNorm u 6 volume).toReal ≤
      sobolevConstant * (eLpNorm (fderiv ℝ u) 2 volume).toReal := by
  have ht : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Position) 2 : ℝ≥0∞) *
      eLpNorm (fderiv ℝ u) 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (fderiv_memLp_two hu hc).eLpNorm_ne_top
  have h := ENNReal.toReal_mono ht (sobolev_six hu hc)
  simpa [sobolevConstant, ENNReal.toReal_mul] using h

theorem near_density_form_bound {R : ℝ} (hR : 0 < R)
    {u : Position → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x, nearCoulomb R x * density u x ∂volume ≤
      ((eLpNorm (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume).toReal *
        sobolevConstant ^ 2) * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ 2 := by
  have hs := sobolev_six_real hu hc
  have hsq : (eLpNorm u 6 volume).toReal ^ 2 ≤
      (sobolevConstant * (eLpNorm (fderiv ℝ u) 2 volume).toReal) ^ 2 := by
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hs 2
  calc
    _ ≤ (eLpNorm (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume).toReal *
        (eLpNorm u 6 volume).toReal ^ 2 := near_density_norm_bound hR hu.continuous hc
    _ ≤ (eLpNorm (nearCoulomb R) (3 / 2 : ℝ≥0∞) volume).toReal *
        (sobolevConstant * (eLpNorm (fderiv ℝ u) 2 volume).toReal) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    _ = _ := by ring

/-- An unconditional infinitesimal Coulomb form bound on the genuine smooth
compactly supported core. The constant is uniform over all complex orbitals.
The estimate uses the operator norm of the real derivative; no finite basis
or assumed Coulomb inequality appears in its hypotheses. -/
theorem coulomb_infinitesimal_form_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Position → ℂ,
      ContDiff ℝ 1 u → HasCompactSupport u →
      Integrable (fun x ↦ coulomb x * ‖u x‖ ^ 2) volume ∧
      (∫ x, coulomb x * ‖u x‖ ^ 2 ∂volume) ≤
        ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume) +
          C * (∫ x, ‖u x‖ ^ 2 ∂volume) := by
  have hlim : Tendsto (fun n ↦
      (eLpNorm (nearCoulomb (cutRadius n)) (3 / 2 : ℝ≥0∞) volume).toReal *
        sobolevConstant ^ 2) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      nearCoulomb_norm_tendsto_zero).mul_const (sobolevConstant ^ 2)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨(cutRadius n)⁻¹, inv_pos.mpr (cutRadius_pos n), ?_⟩
  intro u hu hc
  refine ⟨coulomb_density_integrable hu.continuous hc, ?_⟩
  change (∫ x, coulomb x * density u x ∂volume) ≤ _
  calc
    _ ≤ (∫ x, nearCoulomb (cutRadius n) x * density u x ∂volume) +
        (cutRadius n)⁻¹ * ∫ x, density u x ∂volume :=
      coulomb_density_split (cutRadius_pos n) hu.continuous hc
    _ ≤ ((eLpNorm (nearCoulomb (cutRadius n)) (3 / 2 : ℝ≥0∞) volume).toReal *
        sobolevConstant ^ 2) * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ 2 +
        (cutRadius n)⁻¹ * ∫ x, density u x ∂volume :=
      add_le_add_right (near_density_form_bound (cutRadius_pos n) hu hc) _
    _ ≤ ε * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ 2 +
        (cutRadius n)⁻¹ * ∫ x, density u x ∂volume :=
      add_le_add_right (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)) _
    _ = _ := by rw [integral_norm_sq_eq_Lp (fderiv_memLp_two hu hc)]; rfl

/-- The same constant works for every location of a point nucleus. -/
theorem coulomb_infinitesimal_form_bound_uniform_center (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (u : Position → ℂ),
      ContDiff ℝ 1 u → HasCompactSupport u →
      Integrable (fun x ↦ coulomb (x - a) * ‖u x‖ ^ 2) volume ∧
      (∫ x, coulomb (x - a) * ‖u x‖ ^ 2 ∂volume) ≤
        ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume) +
          C * (∫ x, ‖u x‖ ^ 2 ∂volume) := by
  obtain ⟨C, hC, hbound⟩ := coulomb_infinitesimal_form_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro a u hu hc
  let v : Position → ℂ := fun x ↦ u (x + a)
  have hv : ContDiff ℝ 1 v := hu.comp (contDiff_id.add contDiff_const)
  have hvc : HasCompactSupport v := hc.comp_homeomorph (Homeomorph.addRight a)
  obtain ⟨hi, hb⟩ := hbound v hv hvc
  have hin := (measurePreserving_add_right (volume : Measure Position) (-a)).integrable_comp_of_integrable hi
  have hphysical : Integrable (fun x ↦ coulomb (x - a) * ‖u x‖ ^ 2) volume := by
    simpa [v, Function.comp_def, sub_eq_add_neg] using hin
  refine ⟨hphysical, ?_⟩
  have hV : (∫ x, coulomb x * ‖v x‖ ^ 2 ∂volume) =
      ∫ x, coulomb (x - a) * ‖u x‖ ^ 2 ∂volume := by
    simpa [v] using integral_add_right_eq_self
      (fun x : Position ↦ coulomb (x - a) * ‖u x‖ ^ 2) a (μ := volume)
  have hD : (∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂volume) =
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume := by
    simpa only [v, fderiv_comp_add_right] using integral_add_right_eq_self
      (fun x : Position ↦ ‖fderiv ℝ u x‖ ^ 2) a (μ := volume)
  have hL : (∫ x, ‖v x‖ ^ 2 ∂volume) = ∫ x, ‖u x‖ ^ 2 ∂volume :=
    integral_add_right_eq_self (fun x : Position ↦ ‖u x‖ ^ 2) a
  rwa [hV, hD, hL] at hb

def nuclearAttraction {ι : Type*} [Fintype ι]
    (Z : ι → ℝ) (a : ι → Position) (x : Position) : ℝ :=
  ∑ i, Z i * coulomb (x - a i)

/-- An arbitrary finite point-nuclear attraction obeys the same genuine
smooth-core estimate, uniformly over the nuclear positions. -/
theorem finite_nuclei_infinitesimal_form_bound {ι : Type*} [Fintype ι]
    (Z : ι → ℝ) (hZ : ∀ i, 0 ≤ Z i) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ι → Position) (u : Position → ℂ),
      ContDiff ℝ 1 u → HasCompactSupport u →
      Integrable (fun x ↦ nuclearAttraction Z a x * ‖u x‖ ^ 2) volume ∧
      (∫ x, nuclearAttraction Z a x * ‖u x‖ ^ 2 ∂volume) ≤
        ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume) +
          C * (∫ x, ‖u x‖ ^ 2 ∂volume) := by
  classical
  let m : ℝ := ∑ i, Z i
  have hm : 0 ≤ m := Finset.sum_nonneg (fun i _ ↦ hZ i)
  let δ := ε / (m + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C₀, hC₀, hcenter⟩ := coulomb_infinitesimal_form_bound_uniform_center δ hδ
  refine ⟨m * C₀ + 1, by positivity, ?_⟩
  intro a u hu hc
  have hi : ∀ i, Integrable (fun x ↦ Z i * (coulomb (x - a i) * ‖u x‖ ^ 2)) volume :=
    fun i ↦ (hcenter (a i) u hu hc).1.const_mul (Z i)
  have hint : Integrable (fun x ↦ nuclearAttraction Z a x * ‖u x‖ ^ 2) volume := by
    simpa only [nuclearAttraction, Finset.sum_mul, mul_assoc] using
      integrable_finset_sum Finset.univ (fun i _ ↦ hi i)
  refine ⟨hint, ?_⟩
  have heq : (∫ x, nuclearAttraction Z a x * ‖u x‖ ^ 2 ∂volume) =
      ∑ i, Z i * ∫ x, coulomb (x - a i) * ‖u x‖ ^ 2 ∂volume := by
    simp only [nuclearAttraction, Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum Finset.univ (fun i _ ↦ hi i)]
    simp only [integral_const_mul]
  have hsmall : m * δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < m + 1)).mpr
    nlinarith
  have hkin : 0 ≤ ∫ x : Position, ‖fderiv ℝ u x‖ ^ 2 ∂volume :=
    integral_nonneg (fun x ↦ sq_nonneg _)
  have hmass : 0 ≤ ∫ x : Position, ‖u x‖ ^ 2 ∂volume :=
    integral_nonneg (fun x ↦ sq_nonneg _)
  calc
    _ = ∑ i, Z i * ∫ x, coulomb (x - a i) * ‖u x‖ ^ 2 ∂volume := heq
    _ ≤ ∑ i, Z i * (δ * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume) +
        C₀ * ∫ x, ‖u x‖ ^ 2 ∂volume) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hcenter (a i) u hu hc).2 (hZ i))
    _ = (m * δ) * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume) +
        (m * C₀) * (∫ x, ‖u x‖ ^ 2 ∂volume) := by
      rw [← Finset.sum_mul]
      dsimp only [m]
      ring
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall hkin]

end Research.HFCoulombForm
