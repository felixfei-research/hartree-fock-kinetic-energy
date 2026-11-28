import Research.HFMollification
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Locally integrable functions with zero distributional gradient

The conclusion is on the full Euclidean space with Lebesgue measure.  No
global integrability or boundedness condition is imposed on the function.
-/

noncomputable section

namespace Research.HFZeroGradient

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff BigOperators

variable (ι : Type*) [Fintype ι]

abbrev Space := HFSobolev.Space ι

def ZeroWeakGradient (f : Space ι → ℝ) : Prop :=
  ∀ (φ : HFSobolev.TestFunction ι) (i : ι),
    (∫ x, HFSobolev.testDerivative ι φ.1 i x * f x) = 0

theorem reflected_derivative (ψ : Space ι → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (a y : Space ι) (i : ι) :
    HFSobolev.testDerivative ι (fun x => ψ (a - x)) i y =
      -HFSobolev.testDerivative ι ψ i (a - y) := by
  have h := (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_const a y).sub (hasFDerivAt_id y))
  have he := congrArg (fun L : Space ι →L[ℝ] ℝ => L (HFSobolev.coordinate ι i)) h.fderiv
  simpa [HFSobolev.testDerivative] using he

theorem convolution_fderiv_eq_zero {f : Space ι → ℝ}
    (hf : LocallyIntegrable f volume) (hzero : ZeroWeakGradient ι f)
    {ψ : Space ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (a : Space ι) : fderiv ℝ (f ⋆[mul ℝ ℝ, volume] ψ) a = 0 := by
  classical
  have hd := hcψ.hasFDerivAt_convolution_right (mul ℝ ℝ) hf
    (hψ.of_le (by simp)) a
  rw [hd.fderiv]
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro i
  change (f ⋆[(mul ℝ ℝ).precompR (Space ι), volume] fderiv ℝ ψ) a
    (EuclideanSpace.basisFun ι ℝ i) = 0
  rw [EuclideanSpace.basisFun_apply]
  change (f ⋆[(mul ℝ ℝ).precompR (Space ι), volume] fderiv ℝ ψ) a
    (HFSobolev.coordinate ι i) = 0
  rw [convolution_precompR_apply (mul ℝ ℝ) hf (hcψ.fderiv ℝ)
    (hψ.continuous_fderiv (by simp))]
  let φ : HFSobolev.TestFunction ι := ⟨fun x => ψ (a - x),
    hψ.comp (contDiff_const.sub contDiff_id),
    hcψ.comp_homeomorph (Homeomorph.subLeft a)⟩
  have hz := hzero φ i
  have hz' : (∫ x, -(f x * HFSobolev.testDerivative ι ψ i (a - x))) = 0 := by
    convert hz using 1
    apply integral_congr_ae
    exact .of_forall fun x => by
      change -(f x * HFSobolev.testDerivative ι ψ i (a - x)) =
        HFSobolev.testDerivative ι (fun x => ψ (a - x)) i x * f x
      rw [reflected_derivative ι ψ hψ]
      ring
  simpa only [integral_neg, neg_eq_zero, convolution_def, mul_apply',
    HFSobolev.testDerivative] using hz'

theorem convolution_constant {f : Space ι → ℝ}
    (hf : LocallyIntegrable f volume) (hzero : ZeroWeakGradient ι f)
    {ψ : Space ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    f ⋆[mul ℝ ℝ, volume] ψ = fun _ => (f ⋆[mul ℝ ℝ, volume] ψ) 0 := by
  funext a
  exact is_const_of_fderiv_eq_zero
    ((hcψ.contDiff_convolution_right (mul ℝ ℝ) hf hψ).differentiable (by simp))
    (convolution_fderiv_eq_zero ι hf hzero hψ hcψ) a 0

theorem convolution_assoc_compact {f g k : Space ι → ℝ}
    (hf : LocallyIntegrable f volume) (hg : Continuous g) (hcg : HasCompactSupport g)
    (hk : Continuous k) (hck : HasCompactSupport k) :
    (f ⋆[mul ℝ ℝ, volume] g) ⋆[mul ℝ ℝ, volume] k =
      f ⋆[mul ℝ ℝ, volume] (g ⋆[mul ℝ ℝ, volume] k) := by
  funext x
  exact convolution_assoc (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ)
    (fun a b c => by simp only [mul_apply']; ring)
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    (.of_forall (hcg.convolutionExists_right (mul ℝ ℝ) hf hg))
    (.of_forall (hck.norm.convolutionExists_right (mul ℝ ℝ)
      hg.norm.locallyIntegrable hk.norm))
    ((hcg.norm.convolution (mul ℝ ℝ) hck.norm).convolutionExists_right (mul ℝ ℝ)
      (fun x => (hf x).norm) (hck.norm.continuous_convolution_right (mul ℝ ℝ)
        hg.norm.locallyIntegrable hk.norm) x)

theorem real_convolution_comm (g k : Space ι → ℝ) :
    g ⋆[mul ℝ ℝ, volume] k = k ⋆[mul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_mul_swap]
  simp only [convolution_def, mul_apply']
  apply integral_congr_ae
  exact .of_forall fun t => mul_comm _ _

theorem const_convolution (c : ℝ) (g : Space ι → ℝ) (x : Space ι) :
    ((fun _ : Space ι => c) ⋆[mul ℝ ℝ, volume] g) x = c * ∫ t, g t := by
  rw [convolution_mul_swap, integral_const_mul]

theorem exists_ae_constant {f : Space ι → ℝ}
    (hf : LocallyIntegrable f volume) (hzero : ZeroWeakGradient ι f) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  let b : ContDiffBump (0 : Space ι) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let k := b.normed volume
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hck : HasCompactSupport k := b.hasCompactSupport_normed
  have hik : (∫ x, k x) = 1 := b.integral_normed
  let c := (f ⋆[mul ℝ ℝ, volume] k) 0
  have hpair (ψ : Space ι → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hcψ : HasCompactSupport ψ) :
      (f ⋆[mul ℝ ℝ, volume] ψ) 0 = c * ∫ x, ψ x := by
    have hc1 := convolution_constant ι hf hzero hψ hcψ
    have hc2 := convolution_constant ι hf hzero hk hck
    calc
      (f ⋆[mul ℝ ℝ, volume] ψ) 0 =
          ((f ⋆[mul ℝ ℝ, volume] ψ) ⋆[mul ℝ ℝ, volume] k) 0 := by
        rw [hc1, const_convolution, hik, mul_one]
      _ = (f ⋆[mul ℝ ℝ, volume] (ψ ⋆[mul ℝ ℝ, volume] k)) 0 :=
        congrFun (convolution_assoc_compact ι hf hψ.continuous hcψ hk.continuous hck) 0
      _ = (f ⋆[mul ℝ ℝ, volume] (k ⋆[mul ℝ ℝ, volume] ψ)) 0 := by
        rw [real_convolution_comm ι ψ k]
      _ = ((f ⋆[mul ℝ ℝ, volume] k) ⋆[mul ℝ ℝ, volume] ψ) 0 :=
        (congrFun (convolution_assoc_compact ι hf hk.continuous hck hψ.continuous hcψ) 0).symm
      _ = c * ∫ x, ψ x := by rw [hc2, const_convolution]
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hf continuous_const.locallyIntegrable ?_⟩
  intro φ hφ hcφ
  have h := hpair (fun x => φ (-x)) (hφ.comp contDiff_neg)
    (hcφ.comp_homeomorph (Homeomorph.neg (Space ι)))
  simp only [convolution_def, mul_apply', zero_sub, neg_neg, integral_neg_eq_self] at h
  simpa only [smul_eq_mul, mul_comm, integral_mul_const] using h

end Research.HFZeroGradient
