import Research.HFSobolev
import Research.HFLocalization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong H¹ approximation by actual compactly supported weak functions -/

noncomputable section

namespace Research.HFCutoff

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff
open Research.HFSobolev

variable (ι : Type*) [Fintype ι]

def unitBump : ContDiffBump (0 : Space ι) := ⟨1, 2, by norm_num, by norm_num⟩

theorem unitBump_contDiff : ContDiff ℝ ∞ (unitBump ι) := (unitBump ι).contDiff

def cutoffBump (n : ℕ) : ContDiffBump (0 : Space ι) :=
  ⟨(n : ℝ) + 1, 2 * ((n : ℝ) + 1), by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

def cutoff (n : ℕ) (x : Space ι) : ℝ := cutoffBump ι n x

theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoff ι n) :=
  (cutoffBump ι n).contDiff

theorem cutoff_hasCompactSupport (n : ℕ) : HasCompactSupport (cutoff ι n) :=
  (cutoffBump ι n).hasCompactSupport

theorem cutoff_bound (n : ℕ) (x : Space ι) : ‖cutoff ι n x‖ ≤ 1 := by
  change ‖(cutoffBump ι n) x‖ ≤ 1
  rw [Real.norm_of_nonneg (cutoffBump ι n).nonneg]
  exact (cutoffBump ι n).le_one

theorem cutoff_scale (n : ℕ) : cutoff ι n = fun x ↦ unitBump ι (((n : ℝ) + 1)⁻¹ • x) := by
  funext x
  simp only [cutoff, ContDiffBump.apply, cutoffBump, unitBump, sub_zero, inv_one,
    one_smul, div_one]
  rw [mul_div_cancel_right₀ 2 (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem cutoff_tendsto_one (x : Space ι) :
    Tendsto (fun n ↦ cutoff ι n x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with n hn
  symm
  apply (cutoffBump ι n).one_of_mem_closedBall
  simpa only [mem_closedBall_iff_norm, sub_zero, cutoffBump] using hn

theorem cutoff_derivative_scale (n : ℕ) (i : ι) (x : Space ι) :
    testDerivative ι (cutoff ι n) i x =
      ((n : ℝ) + 1)⁻¹ * testDerivative ι (unitBump ι) i (((n : ℝ) + 1)⁻¹ • x) := by
  rw [cutoff_scale]
  unfold testDerivative
  have hd := (((unitBump_contDiff ι).differentiable (by simp))
    (((n : ℝ) + 1)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp

theorem exists_cutoff_derivative_bound :
    ∃ D : ι → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ n i x, ‖testDerivative ι (cutoff ι n) i x‖ ≤ D i := by
  classical
  have hb (i : ι) : ∃ C : ℝ, ∀ x, ‖testDerivative ι (unitBump ι) i x‖ ≤ C :=
    ((unitBump ι).hasCompactSupport.fderiv_apply ℝ (coordinate ι i)).exists_bound_of_continuous
      ((unitBump_contDiff ι).continuous_fderiv (by simp) |>.clm_apply continuous_const)
  choose D hD using hb
  have hD0 (i : ι) : 0 ≤ D i := (norm_nonneg _).trans (hD i 0)
  refine ⟨D, hD0, ?_⟩
  intro n i x
  rw [cutoff_derivative_scale, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * D i :=
      mul_le_mul_of_nonneg_left (hD i _) (by positivity)
    _ ≤ 1 * D i := mul_le_mul_of_nonneg_right (by
      apply inv_le_one_of_one_le₀
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)) (hD0 i)
    _ = D i := one_mul _

theorem cutoff_derivative_tendsto_zero (i : ι) (x : Space ι) :
    Tendsto (fun n ↦ testDerivative ι (cutoff ι n) i x) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb : Continuous (testDerivative ι (unitBump ι) i) :=
    (unitBump_contDiff ι).continuous_fderiv (by simp) |>.clm_apply continuous_const
  have ht := hs.mul (hb.continuousAt.tendsto.comp (hs.smul_const x))
  simpa only [zero_mul, cutoff_derivative_scale] using ht

def boundedMul (w : Space ι → ℝ) (hw : Continuous w)
    (M : ℝ) (hM : ∀ x, ‖w x‖ ≤ M) (u : Physical ι) : Physical ι := by
  have hm : MemLp (fun x ↦ w x • u x) 2 volume :=
    (Lp.memLp u).of_le_mul (hw.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable)
      (.of_forall (fun x ↦ by simpa only [norm_smul] using
        mul_le_mul_of_nonneg_right (hM x) (norm_nonneg (u x))))
  exact hm.toLp (fun x ↦ w x • u x)

theorem boundedMul_coe (w : Space ι → ℝ) (hw : Continuous w)
    (M : ℝ) (hM : ∀ x, ‖w x‖ ≤ M) (u : Physical ι) :
    boundedMul ι w hw M hM u =ᵐ[volume] fun x ↦ w x • u x := by
  unfold boundedMul
  exact MemLp.coeFn_toLp _

/-- Bounded pointwise multiplier convergence is strong L² convergence, proved
by dominated convergence on the actual squared-norm Lebesgue integrals. -/
theorem boundedMul_tendsto (w : ℕ → Space ι → ℝ) (hw : ∀ n, Continuous (w n))
    (M : ℝ) (hM : ∀ n x, ‖w n x‖ ≤ M) (c : ℝ)
    (ht : ∀ x, Tendsto (fun n ↦ w n x) atTop (𝓝 c)) (u : Physical ι) :
    Tendsto (fun n ↦ boundedMul ι (w n) (hw n) M (hM n) u) atTop (𝓝 (c • u)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hbound (n : ℕ) (x : Space ι) :
      ‖(w n x - c) • u x‖ ^ 2 ≤ (M + ‖c‖) ^ 2 * ‖u x‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add_right (hM n x) _)) 2) (sq_nonneg _)
  have hconv : Tendsto (fun n ↦ ∫ x, ‖(w n x - c) • u x‖ ^ 2) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable
        (fun x ↦ ‖(w n x - c) • u x‖ ^ 2) volume :=
      (((hw n).aestronglyMeasurable.sub aestronglyMeasurable_const).smul
        (Lp.memLp u).aestronglyMeasurable).norm.pow 2
    have hdct := tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ ‖(w n x - c) • u x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (M + ‖c‖) ^ 2 * ‖u x‖ ^ 2)
      hmeas
      (((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul ((M + ‖c‖) ^ 2))
      (fun n ↦ .of_forall (fun x ↦ by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound n x))
      (.of_forall (fun x ↦ by
        simpa using (((ht x).sub_const c).smul_const (u x)).norm.pow 2))
    simpa only [integral_zero] using hdct
  have hnorm (n : ℕ) :
      ‖boundedMul ι (w n) (hw n) M (hM n) u - c • u‖ ^ 2 =
        ∫ x, ‖(w n x - c) • u x‖ ^ 2 := by
    rw [physical_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (boundedMul ι (w n) (hw n) M (hM n) u) (c • u),
      boundedMul_coe ι (w n) (hw n) M (hM n) u, Lp.coeFn_smul c u] with x hs hm hc
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hm, hc]
    simp only [Pi.smul_apply, sub_smul]
  have hn : Tendsto (fun n ↦ ‖boundedMul ι (w n) (hw n) M (hM n) u - c • u‖ ^ 2)
      atTop (𝓝 0) := by simpa only [hnorm] using hconv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn.sqrt

open Research.HFLocalization.Distributional

def derivativeBound : ι → ℝ := (exists_cutoff_derivative_bound ι).choose

theorem derivativeBound_spec (n : ℕ) (i : ι) (x : Space ι) :
    ‖testDerivative ι (cutoff ι n) i x‖ ≤ derivativeBound ι i :=
  (exists_cutoff_derivative_bound ι).choose_spec.2 n i x

theorem cutoff_derivative_continuous (n : ℕ) (i : ι) :
    Continuous (testDerivative ι (cutoff ι n) i) :=
  (cutoff_contDiff ι n).continuous_fderiv (by simp) |>.clm_apply continuous_const

def cutoffDomain (u : FormDomain ι) (n : ℕ) : FormDomain ι :=
  smoothMul (cutoff ι n) (cutoff_contDiff ι n) 1 (cutoff_bound ι n)
    (derivativeBound ι) (derivativeBound_spec ι n) u

theorem cutoffDomain_physical (u : FormDomain ι) (n : ℕ) :
    physical ι (cutoffDomain ι u n) =
      boundedMul ι (cutoff ι n) (cutoff_contDiff ι n).continuous 1
        (cutoff_bound ι n) (physical ι u) := by
  apply Lp.ext
  exact (smoothMul_physical _ _ _ _ _ _ _).trans
    (boundedMul_coe ι _ _ _ _ _).symm

theorem cutoffDomain_gradient (u : FormDomain ι) (n : ℕ) (i : ι) :
    gradient ι i (cutoffDomain ι u n) =
      boundedMul ι (cutoff ι n) (cutoff_contDiff ι n).continuous 1
        (cutoff_bound ι n) (gradient ι i u) +
      boundedMul ι (testDerivative ι (cutoff ι n) i) (cutoff_derivative_continuous ι n i)
        (derivativeBound ι i) (derivativeBound_spec ι n i) (physical ι u) := by
  apply Lp.ext
  filter_upwards [smoothMul_gradient (cutoff ι n) (cutoff_contDiff ι n) 1 (cutoff_bound ι n)
    (derivativeBound ι) (derivativeBound_spec ι n) u i,
    Lp.coeFn_add
      (boundedMul ι (cutoff ι n) (cutoff_contDiff ι n).continuous 1
        (cutoff_bound ι n) (gradient ι i u))
      (boundedMul ι (testDerivative ι (cutoff ι n) i) (cutoff_derivative_continuous ι n i)
        (derivativeBound ι i) (derivativeBound_spec ι n i) (physical ι u)),
    boundedMul_coe ι (cutoff ι n) (cutoff_contDiff ι n).continuous 1
      (cutoff_bound ι n) (gradient ι i u),
    boundedMul_coe ι (testDerivative ι (cutoff ι n) i) (cutoff_derivative_continuous ι n i)
      (derivativeBound ι i) (derivativeBound_spec ι n i) (physical ι u)] with x hg ha h₁ h₂
  rw [ha]
  simp only [Pi.add_apply]
  rw [h₁, h₂]
  exact hg

/-- Compact support truncation converges strongly in the complete, actual
distributional H¹ Hilbert space. -/
theorem cutoffDomain_tendsto (u : FormDomain ι) :
    Tendsto (cutoffDomain ι u) atTop (𝓝 u) := by
  have hp : Tendsto (fun n ↦ physical ι (cutoffDomain ι u n)) atTop (𝓝 (physical ι u)) := by
    simpa only [cutoffDomain_physical, one_smul] using
      boundedMul_tendsto ι (cutoff ι) (fun n ↦ (cutoff_contDiff ι n).continuous)
        1 (cutoff_bound ι) 1 (cutoff_tendsto_one ι) (physical ι u)
  have hg (i : ι) : Tendsto (fun n ↦ gradient ι i (cutoffDomain ι u n)) atTop
      (𝓝 (gradient ι i u)) := by
    have h₁ := boundedMul_tendsto ι (cutoff ι) (fun n ↦ (cutoff_contDiff ι n).continuous)
      1 (cutoff_bound ι) 1 (cutoff_tendsto_one ι) (gradient ι i u)
    have h₂ := boundedMul_tendsto ι (fun n ↦ testDerivative ι (cutoff ι n) i)
      (fun n ↦ cutoff_derivative_continuous ι n i) (derivativeBound ι i)
      (fun n ↦ derivativeBound_spec ι n i) 0 (cutoff_derivative_tendsto_zero ι i) (physical ι u)
    simpa only [cutoffDomain_gradient, one_smul, zero_smul, add_zero] using h₁.add h₂
  apply tendsto_subtype_rng.mpr
  have hfun : Tendsto (fun n ↦ fun k : Option ι ↦ (cutoffDomain ι u n).1 k)
      atTop (𝓝 (fun k : Option ι ↦ u.1 k)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    cases k with
    | none => exact hp
    | some i => exact hg i
  exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hfun

def cutoffFunction (u : FormDomain ι) (n : ℕ) : Space ι → ℂ :=
  fun x ↦ cutoff ι n x • physical ι u x

def cutoffGradient (u : FormDomain ι) (n : ℕ) : ι → Space ι → ℂ :=
  productGradient (cutoff ι n) (physical ι u) (fun i ↦ gradient ι i u)

theorem cutoff_data (u : FormDomain ι) (n : ℕ) :
    MemLp (cutoffFunction ι u n) 2 volume ∧
      (∀ i, MemLp (cutoffGradient ι u n i) 2 volume) ∧
      HasWeakGradient ι (cutoffFunction ι u n) (cutoffGradient ι u n) :=
  smooth_bounded_mul (Lp.memLp (physical ι u)) (fun i ↦ Lp.memLp (gradient ι i u))
    (formDomain_hasWeakGradient ι u) (cutoff_contDiff ι n) (cutoff_bound ι n)
    (derivativeBound_spec ι n)

theorem cutoffFunction_hasCompactSupport (u : FormDomain ι) (n : ℕ) :
    HasCompactSupport (cutoffFunction ι u n) :=
  (cutoff_hasCompactSupport ι n).smul_right

theorem cutoffGradient_hasCompactSupport (u : FormDomain ι) (n : ℕ) (i : ι) :
    HasCompactSupport (cutoffGradient ι u n i) :=
  (cutoff_hasCompactSupport ι n).smul_right.add
    ((cutoff_hasCompactSupport ι n).fderiv_apply ℝ (coordinate ι i)).smul_right

theorem cutoffDomain_eq_ofWeakGradient (u : FormDomain ι) (n : ℕ) :
    cutoffDomain ι u n = ofWeakGradient ι (cutoffFunction ι u n) (cutoffGradient ι u n)
      (cutoff_data ι u n).1 (cutoff_data ι u n).2.1 (cutoff_data ι u n).2.2 := rfl

/-- Every weak H¹ vector has genuine compactly supported weak H¹ approximants,
including compact support of each weak derivative. -/
theorem compact_weak_approximation (u : FormDomain ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Space ι → ℂ, ∃ Dv : ι → Space ι → ℂ,
      ∃ hv : MemLp v 2 volume, ∃ hDv : ∀ i, MemLp (Dv i) 2 volume,
      ∃ hw : HasWeakGradient ι v Dv,
        HasCompactSupport v ∧ (∀ i, HasCompactSupport (Dv i)) ∧
        ‖ofWeakGradient ι v Dv hv hDv hw - u‖ < ε := by
  obtain ⟨n, hn⟩ := ((cutoffDomain_tendsto ι u).eventually (Metric.ball_mem_nhds _ hε)).exists
  refine ⟨cutoffFunction ι u n, cutoffGradient ι u n, (cutoff_data ι u n).1,
    (cutoff_data ι u n).2.1, (cutoff_data ι u n).2.2,
    cutoffFunction_hasCompactSupport ι u n, cutoffGradient_hasCompactSupport ι u n, ?_⟩
  rw [← cutoffDomain_eq_ofWeakGradient]
  exact hn

end Research.HFCutoff
