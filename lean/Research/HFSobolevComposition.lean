import Research.HFDiamagnetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounded derivatives and limits of actual H¹ compositions

These lemmas support the reciprocal and logarithmic test functions used for
strict positivity.  The complete distributional graph is kept throughout.
-/

noncomputable section

namespace Research.HFSobolevComposition

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFDiamagnetic
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

variable (ι : Type*) [Fintype ι]

theorem normalized_bound {M : ℝ} (hM : 0 < M) (A : ℂ →L[ℝ] ℂ) (hA : ‖A‖ ≤ M) :
    ‖M⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
  exact (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hM.le)).trans_eq (inv_mul_cancel₀ hM.ne')

def boundedActionM (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (M : ℝ) (hM : 0 < M) (hb : ∀ x, ‖A x‖ ≤ M) :
    Physical ι →L[ℝ] Physical ι :=
  M • boundedAction ι (fun x => M⁻¹ • A x) (hA.const_smul M⁻¹)
    (fun x => normalized_bound hM (A x) (hb x))

theorem boundedActionM_ae (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (M : ℝ) (hM : 0 < M) (hb : ∀ x, ‖A x‖ ≤ M)
    (v : Physical ι) : boundedActionM ι A hA M hM hb v =ᵐ[volume] fun x => A x (v x) := by
  change (M • boundedAction ι (fun x => M⁻¹ • A x) (hA.const_smul M⁻¹)
    (fun x => normalized_bound hM (A x) (hb x)) v : Physical ι) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul M
    (boundedAction ι (fun x => M⁻¹ • A x) (hA.const_smul M⁻¹)
      (fun x => normalized_bound hM (A x) (hb x)) v),
    boundedAction_ae ι (fun x => M⁻¹ • A x) (hA.const_smul M⁻¹)
      (fun x => normalized_bound hM (A x) (hb x)) v] with x hs ha
  simp only [hs, Pi.smul_apply, ha, ContinuousLinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ hM.ne', one_smul]

theorem boundedActionM_norm_le (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (M : ℝ) (hM : 0 < M) (hb : ∀ x, ‖A x‖ ≤ M)
    (v : Physical ι) : ‖boundedActionM ι A hA M hM hb v‖ ≤ M * ‖v‖ := by
  simp only [boundedActionM, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hM.le]
  exact mul_le_mul_of_nonneg_left (boundedAction_norm_le ι _ _ _ v) hM.le

theorem boundedActionM_tendsto (A : ℕ → Space ι → ℂ →L[ℝ] ℂ)
    (B : Space ι → ℂ →L[ℝ] ℂ) (hA : ∀ n, AEStronglyMeasurable (A n) volume)
    (hB : AEStronglyMeasurable B volume) (M : ℝ) (hM : 0 < M)
    (hAb : ∀ n x, ‖A n x‖ ≤ M) (hBb : ∀ x, ‖B x‖ ≤ M)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => A n x) atTop (𝓝 (B x))) (v : Physical ι) :
    Tendsto (fun n => boundedActionM ι (A n) (hA n) M hM (hAb n) v) atTop
      (𝓝 (boundedActionM ι B hB M hM hBb v)) := by
  exact (boundedAction_tendsto ι (fun n x => M⁻¹ • A n x) (fun x => M⁻¹ • B x)
    (fun n => (hA n).const_smul M⁻¹) (hB.const_smul M⁻¹)
    (fun n x => normalized_bound hM _ (hAb n x)) (fun x => normalized_bound hM _ (hBb x))
    (ht.mono (fun x hx => hx.const_smul M⁻¹)) v).const_smul M

def normalizedFunction (F : ℂ → ℂ) (M : ℝ) : ℂ → ℂ := fun z => M⁻¹ • F z

theorem normalizedFunction_contDiff (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (M : ℝ) :
    ContDiff ℝ ∞ (normalizedFunction F M) := hF.const_smul M⁻¹

theorem normalizedFunction_zero (F : ℂ → ℂ) (hF0 : F 0 = 0) (M : ℝ) :
    normalizedFunction F M 0 = 0 := by simp only [normalizedFunction, hF0, smul_zero]

theorem normalizedFunction_fderiv (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (M : ℝ) (z : ℂ) :
    fderiv ℝ (normalizedFunction F M) z = M⁻¹ • fderiv ℝ F z :=
  (((hF.differentiable (by simp)) z).hasFDerivAt.const_smul M⁻¹).fderiv

theorem normalizedFunction_fderiv_bound (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (M : ℝ) (hM : 0 < M) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M) (z : ℂ) :
    ‖fderiv ℝ (normalizedFunction F M) z‖ ≤ 1 := by
  rw [normalizedFunction_fderiv F hF M z]
  exact normalized_bound hM _ (hb z)

def chainDomainM (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (M : ℝ) (hM : 0 < M) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M) (u : FormDomain ι) : FormDomain ι :=
  M • chainDomain ι (normalizedFunction F M) (normalizedFunction_contDiff F hF M)
    (normalizedFunction_zero F hF0 M) (normalizedFunction_fderiv_bound F hF M hM hb) u

theorem chainDomainM_physical (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (M : ℝ) (hM : 0 < M) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M) (u : FormDomain ι) :
    physical ι (chainDomainM ι F hF hF0 M hM hb u) =ᵐ[volume] fun x => F (physical ι u x) := by
  let w := chainDomain ι (normalizedFunction F M) (normalizedFunction_contDiff F hF M)
    (normalizedFunction_zero F hF0 M) (normalizedFunction_fderiv_bound F hF M hM hb) u
  change physical ι (M • w) =ᵐ[volume] _
  have hscale : physical ι (M • w) = M • physical ι w :=
    ((physical ι).restrictScalars ℝ).map_smul M w
  rw [hscale]
  filter_upwards [Lp.coeFn_smul M (physical ι w),
    chainDomain_physical ι (normalizedFunction F M) (normalizedFunction_contDiff F hF M)
      (normalizedFunction_zero F hF0 M) (normalizedFunction_fderiv_bound F hF M hM hb) u] with x hs hw
  change physical ι w x = normalizedFunction F M (physical ι u x) at hw
  simp only [hs, Pi.smul_apply, hw, normalizedFunction, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

theorem chainDomainM_gradient (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (M : ℝ) (hM : 0 < M) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M) (u : FormDomain ι) (i : ι) :
    gradient ι i (chainDomainM ι F hF hF0 M hM hb u) =
      boundedActionM ι (fun x => fderiv ℝ F (physical ι u x))
        ((hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.memLp (physical ι u)).1)
        M hM (fun x => hb (physical ι u x)) (gradient ι i u) := by
  let w := chainDomain ι (normalizedFunction F M) (normalizedFunction_contDiff F hF M)
    (normalizedFunction_zero F hF0 M) (normalizedFunction_fderiv_bound F hF M hM hb) u
  change gradient ι i (M • w) = _
  have hscale : gradient ι i (M • w) = M • gradient ι i w :=
    ((gradient ι i).restrictScalars ℝ).map_smul M w
  rw [hscale]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul M (gradient ι i w),
    boundedAction_ae ι
      (fun x => fderiv ℝ (normalizedFunction F M) (physical ι u x))
      (((normalizedFunction_contDiff F hF M).continuous_fderiv (by simp)).comp_aestronglyMeasurable
        (Lp.memLp (physical ι u)).1)
      (fun x => normalizedFunction_fderiv_bound F hF M hM hb (physical ι u x)) (gradient ι i u),
    boundedActionM_ae ι (fun x => fderiv ℝ F (physical ι u x))
      ((hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.memLp (physical ι u)).1)
      M hM (fun x => hb (physical ι u x)) (gradient ι i u)] with x hs ha hright
  change gradient ι i w x = _ at ha
  rw [hs]
  simp only [Pi.smul_apply, ha, hright, normalizedFunction_fderiv F hF M,
    ContinuousLinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

theorem bounded_function_norm (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (M : ℝ) (hM : 0 < M) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M) (z : ℂ) : ‖F z‖ ≤ M * ‖z‖ := by
  have hL : LipschitzWith ⟨M, hM.le⟩ F :=
    lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp)) (fun z => hb z)
  simpa only [hF0, dist_zero_right, NNReal.coe_mk] using hL.dist_le_mul z 0

/-- Explicit smooth approximations with a uniform derivative bound and an
actual pointwise derivative limit.  Reciprocal and logarithmic profiles below
supply each field by direct calculations. -/
structure CompositionApproximation where
  value : ℂ → ℂ
  derivative : ℂ → ℂ →L[ℝ] ℂ
  approx : ℕ → ℂ → ℂ
  smooth : ∀ n, ContDiff ℝ ∞ (approx n)
  zero : ∀ n, approx n 0 = 0
  bound : ℝ
  bound_pos : 0 < bound
  derivative_bound : ∀ n z, ‖fderiv ℝ (approx n) z‖ ≤ bound
  value_limit : ∀ z, Tendsto (fun n => approx n z) atTop (𝓝 (value z))
  derivative_limit : ∀ z, Tendsto (fun n => fderiv ℝ (approx n) z) atTop (𝓝 (derivative z))

namespace CompositionApproximation

theorem value_norm_le (P : CompositionApproximation) (z : ℂ) : ‖P.value z‖ ≤ P.bound * ‖z‖ :=
  le_of_tendsto ((P.value_limit z).norm) (.of_forall (fun n =>
    bounded_function_norm (P.approx n) (P.smooth n) (P.zero n) P.bound P.bound_pos (P.derivative_bound n) z))

theorem limit_derivative_bound (P : CompositionApproximation) (z : ℂ) : ‖P.derivative z‖ ≤ P.bound :=
  le_of_tendsto ((P.derivative_limit z).norm) (.of_forall (fun n => P.derivative_bound n z))

theorem value_memLp (P : CompositionApproximation) (u : FormDomain ι) :
    MemLp (fun x => P.value (physical ι u x)) 2 volume := by
  apply (Lp.memLp (physical ι u)).of_le_mul
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (P.smooth n).continuous.comp_aestronglyMeasurable (Lp.memLp (physical ι u)).1)
      (.of_forall (fun x => P.value_limit (physical ι u x)))
  · exact .of_forall (fun x => P.value_norm_le (physical ι u x))

def valueLp (P : CompositionApproximation) (u : FormDomain ι) : Physical ι :=
  (value_memLp ι P u).toLp (fun x => P.value (physical ι u x))

theorem derivative_measurable (P : CompositionApproximation) (u : FormDomain ι) :
    AEStronglyMeasurable (fun x => P.derivative (physical ι u x)) volume :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((P.smooth n).continuous_fderiv (by simp)).comp_aestronglyMeasurable
      (Lp.memLp (physical ι u)).1)
    (.of_forall (fun x => P.derivative_limit (physical ι u x)))

def action (P : CompositionApproximation) (u : FormDomain ι) : Physical ι →L[ℝ] Physical ι :=
  boundedActionM ι (fun x => P.derivative (physical ι u x)) (derivative_measurable ι P u)
    P.bound P.bound_pos (fun x => P.limit_derivative_bound (physical ι u x))

def approxDomain (P : CompositionApproximation) (u : FormDomain ι) (n : ℕ) : FormDomain ι :=
  chainDomainM ι (P.approx n) (P.smooth n) (P.zero n) P.bound P.bound_pos (P.derivative_bound n) u

theorem physical_tendsto (P : CompositionApproximation) (u : FormDomain ι) :
    Tendsto (fun n => physical ι (approxDomain ι P u n)) atTop (𝓝 (valueLp ι P u)) := by
  have hf (n : ℕ) : MemLp (fun x => P.approx n (physical ι u x)) 2 volume :=
    (Lp.memLp (physical ι u)).of_le_mul
      ((P.smooth n).continuous.comp_aestronglyMeasurable (Lp.memLp (physical ι u)).1)
      (.of_forall (fun x => bounded_function_norm (P.approx n) (P.smooth n) (P.zero n)
        P.bound P.bound_pos (P.derivative_bound n) (physical ι u x)))
  have ht := toLp_tendsto_of_dominated ι (fun n x => P.approx n (physical ι u x))
    (fun x => P.value (physical ι u x)) hf (value_memLp ι P u)
    (fun x => (4 * P.bound ^ 2) * ‖physical ι u x‖ ^ 2)
    (((Lp.memLp (physical ι u)).integrable_norm_pow (by norm_num)).const_mul (4 * P.bound ^ 2))
    (fun n => .of_forall (fun x => by
      have hn := bounded_function_norm (P.approx n) (P.smooth n) (P.zero n)
        P.bound P.bound_pos (P.derivative_bound n) (physical ι u x)
      have hv := P.value_norm_le (physical ι u x)
      have hb : ‖P.approx n (physical ι u x) - P.value (physical ι u x)‖ ≤
          2 * P.bound * ‖physical ι u x‖ := by
        have ht := norm_sub_le (P.approx n (physical ι u x)) (P.value (physical ι u x))
        linarith only [ht, hn, hv]
      calc
        _ ≤ (2 * P.bound * ‖physical ι u x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = _ := by ring))
    (.of_forall (fun x => P.value_limit (physical ι u x)))
  apply ht.congr'
  exact .of_forall (fun n => Lp.ext ((hf n).coeFn_toLp.trans
    (chainDomainM_physical ι (P.approx n) (P.smooth n) (P.zero n) P.bound P.bound_pos
      (P.derivative_bound n) u).symm))

theorem gradient_tendsto (P : CompositionApproximation) (u : FormDomain ι) (i : ι) :
    Tendsto (fun n => gradient ι i (approxDomain ι P u n)) atTop
      (𝓝 (action ι P u (gradient ι i u))) := by
  simp only [approxDomain, chainDomainM_gradient]
  exact boundedActionM_tendsto ι (fun n x => fderiv ℝ (P.approx n) (physical ι u x))
    (fun x => P.derivative (physical ι u x))
    (fun n => ((P.smooth n).continuous_fderiv (by simp)).comp_aestronglyMeasurable
      (Lp.memLp (physical ι u)).1)
    (derivative_measurable ι P u) P.bound P.bound_pos
    (fun n x => P.derivative_bound n (physical ι u x))
    (fun x => P.limit_derivative_bound (physical ι u x))
    (.of_forall (fun x => P.derivative_limit (physical ι u x))) (gradient ι i u)

def jet (P : CompositionApproximation) (u : FormDomain ι) : Jet ι :=
  WithLp.toLp 2 (fun k => k.elim (valueLp ι P u) (fun i => action ι P u (gradient ι i u)))

theorem jet_mem_weakGraph (P : CompositionApproximation) (u : FormDomain ι) :
    jet ι P u ∈ weakGraph ι := by
  have ht : Tendsto (fun n => (approxDomain ι P u n).val) atTop (𝓝 (jet ι P u)) := by
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    cases k with
    | none => exact physical_tendsto ι P u
    | some i => exact gradient_tendsto ι P u i
  exact (weakGraph_isClosed ι).mem_of_tendsto ht (.of_forall (fun n => (approxDomain ι P u n).property))

def domain (P : CompositionApproximation) (u : FormDomain ι) : FormDomain ι :=
  ⟨jet ι P u, jet_mem_weakGraph ι P u⟩

theorem domain_physical (P : CompositionApproximation) (u : FormDomain ι) :
    physical ι (domain ι P u) =ᵐ[volume] fun x => P.value (physical ι u x) :=
  (value_memLp ι P u).coeFn_toLp

theorem domain_gradient (P : CompositionApproximation) (u : FormDomain ι) (i : ι) :
    gradient ι i (domain ι P u) =ᵐ[volume] fun x => P.derivative (physical ι u x) (gradient ι i u x) :=
  boundedActionM_ae ι (fun x => P.derivative (physical ι u x)) (derivative_measurable ι P u)
    P.bound P.bound_pos (fun x => P.limit_derivative_bound (physical ι u x)) (gradient ι i u)

end CompositionApproximation

end Research.HFSobolevComposition
