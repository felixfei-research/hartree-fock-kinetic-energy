import Research.HFFormExtension
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Local compactness of the actual distributional H¹ domain

The estimates use Lebesgue functions on Euclidean space.  Finite spatial
coordinate sets do not truncate the infinite-dimensional function space.
-/

noncomputable section

namespace Research.HFSobolevCompactness

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff InnerProductSpace
open scoped BoundedContinuousFunction
open Research.HFSobolev Research.HFMollification

variable (ι : Type*) [Fintype ι]

private abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private instance unitMeasure_probability : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure]

private theorem smooth_segment_bound (u : HFSobolev.Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (x h : HFSobolev.Space ι) :
    ‖u (h + x) - u x‖ ^ 2 ≤
      ‖h‖ ^ 2 * ∫ t, ‖fderiv ℝ u (t • h + x)‖ ^ 2 ∂unitMeasure := by
  let g : ℝ → ℂ := fun t => fderiv ℝ u (t • h + x) h
  have hg : Continuous g :=
    (hu.continuous_fderiv (by simp)).comp
      ((continuous_id.smul continuous_const).add continuous_const) |>.clm_apply continuous_const
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => u (t • h + x)) (g t) t := by
    exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const h).add_const x))
  have heq : (∫ t, g t ∂unitMeasure) = u (h + x) - u x := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, zero_add]
      using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hf t) (hg.intervalIntegrable 0 1)
  have hj : ‖∫ t, g t ∂unitMeasure‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 ∂unitMeasure := by
    exact ((convexOn_univ_norm : ConvexOn ℝ univ (fun z : ℂ => ‖z‖)).pow
      (fun _ _ => norm_nonneg _) 2).map_integral_le
      (continuous_norm.pow 2).continuousOn isClosed_univ (.of_forall (fun _ => mem_univ _))
      (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [heq] at hj
  apply hj.trans
  rw [← integral_const_mul]
  apply integral_mono
    ((hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((continuous_const.mul (((hu.continuous_fderiv (by simp)).comp
      ((continuous_id.smul continuous_const).add continuous_const)).norm.pow 2))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  intro t
  have hb := (fderiv ℝ u (t • h + x)).le_opNorm h
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
  simpa only [g, mul_pow, mul_comm] using hs

private theorem smooth_translation_integral_bound (u : HFSobolev.Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (h : HFSobolev.Space ι) :
    (∫ x, ‖u (h + x) - u x‖ ^ 2) ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have hDcont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hDint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume :=
    hDcont.integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left
        (g := fun L : HFSobolev.Space ι →L[ℝ] ℂ => ‖L‖ ^ 2) (by simp))
  let F : ℝ × HFSobolev.Space ι → ℝ := fun p => ‖fderiv ℝ u (p.1 • h + p.2)‖ ^ 2
  have hFcont : Continuous F :=
    hDcont.comp ((continuous_fst.smul continuous_const).add continuous_snd)
  have hs (t : ℝ) : Integrable (fun x => F (t, x)) volume :=
    (measurePreserving_add_left volume (t • h)).integrable_comp_emb
      (Homeomorph.addLeft (t • h)).isClosedEmbedding.measurableEmbedding |>.mpr hDint
  have heq (t : ℝ) : (∫ x, F (t, x)) = ∫ x, ‖fderiv ℝ u x‖ ^ 2 :=
    (measurePreserving_add_left volume (t • h)).integral_comp
      (Homeomorph.addLeft (t • h)).isClosedEmbedding.measurableEmbedding
      (fun x => ‖fderiv ℝ u x‖ ^ 2)
  have hFint : Integrable F (unitMeasure.prod volume) := by
    apply (integrable_prod_iff hFcont.aestronglyMeasurable).mpr
    refine ⟨.of_forall hs, ?_⟩
    simp_rw [show ∀ p, ‖F p‖ = F p from fun p => Real.norm_of_nonneg (sq_nonneg _), heq]
    exact integrable_const _
  have hdiff : MemLp (fun x => u (h + x) - u x) 2 volume :=
    ((hu.continuous.memLp_of_hasCompactSupport hc).comp_measurePreserving
      (measurePreserving_add_left volume h)).sub
        (hu.continuous.memLp_of_hasCompactSupport hc)
  calc
    _ ≤ ∫ x, ‖h‖ ^ 2 * ∫ t, F (t, x) ∂unitMeasure :=
      integral_mono (hdiff.integrable_norm_pow (by norm_num))
        (hFint.integral_prod_right.const_mul _) (smooth_segment_bound ι u hu · h)
    _ = _ := by
      rw [integral_const_mul, ← integral_integral_swap hFint]
      simp [heq]

private theorem smooth_derivative_integral_bound (u : HFSobolev.Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤ ‖ofSmooth ι u hu hc‖ ^ 2 := by
  have hDint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume :=
    ((hu.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left
        (g := fun L : HFSobolev.Space ι →L[ℝ] ℂ => ‖L‖ ^ 2) (by simp))
  have hi (i : ι) : Integrable (fun x => ‖classicalGradient ι u i x‖ ^ 2) volume :=
    (classicalGradient_memLp ι u hu hc i).integrable_norm_pow (by norm_num)
  have hsum : (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤ ∑ i, ∫ x, ‖classicalGradient ι u i x‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun i _ => hi i)]
    exact integral_mono hDint (integrable_finset_sum Finset.univ (fun i _ => hi i))
      (fun x => HFFormExtension.derivative_norm_sq_le_coordinate_sum (fderiv ℝ u x))
  rw [formDomain_norm_sq]
  apply hsum.trans
  have heq : (∑ i, ∫ x, ‖gradient ι i (ofSmooth ι u hu hc) x‖ ^ 2) =
      ∑ i, ∫ x, ‖classicalGradient ι u i x‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae ((ofSmooth_gradient ι u hu hc i).fun_comp (fun z => ‖z‖ ^ 2))
  rw [heq]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

private theorem smooth_translation_bound (u : HFSobolev.Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (h : HFSobolev.Space ι) :
    ‖translate ι (physical ι (ofSmooth ι u hu hc)) h - physical ι (ofSmooth ι u hu hc)‖ ≤
      ‖h‖ * ‖ofSmooth ι u hu hc‖ := by
  let v := physical ι (ofSmooth ι u hu hc)
  have heq : ‖translate ι v h - v‖ ^ 2 = ∫ x, ‖u (h + x) - u x‖ ^ 2 := by
    rw [physical_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (translate ι v h) v, translate_ae ι v h,
      ofSmooth_physical ι u hu hc,
      (measurePreserving_add_left volume h).quasiMeasurePreserving.ae
        (ofSmooth_physical ι u hu hc)] with x hs ht hx ha
    dsimp only [v] at hs ht ⊢
    simp only [hs, Pi.sub_apply, ht, hx, ha]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, heq]
  exact (smooth_translation_integral_bound ι u hu hc h).trans
    (mul_le_mul_of_nonneg_left (smooth_derivative_integral_bound ι u hu hc) (sq_nonneg _))

/-- Quantitative translation control on the full distributional H¹ domain. -/
theorem translation_bound (u : FormDomain ι) (h : HFSobolev.Space ι) :
    ‖translate ι (physical ι u) h - physical ι u‖ ≤ ‖h‖ * ‖u‖ := by
  have ht : Continuous (fun v : FormDomain ι => translate ι (physical ι v) h) :=
    (Lp.isometry_compMeasurePreserving (measurePreserving_add_left volume h)).continuous.comp
      (physical ι).continuous
  have hclosed : IsClosed {v : FormDomain ι |
      ‖translate ι (physical ι v) h - physical ι v‖ ≤ ‖h‖ * ‖v‖} :=
    isClosed_le (ht.sub (physical ι).continuous).norm
      (continuous_const.mul continuous_norm)
  apply closure_minimal (t := {v : FormDomain ι |
    ‖translate ι (physical ι v) h - physical ι v‖ ≤ ‖h‖ * ‖v‖}) ?_ hclosed
      (smoothCore_dense ι u)
  rintro v ⟨w, hw, hc, rfl⟩
  exact smooth_translation_bound ι w hw hc h

/-- A uniform, quantitative mollification estimate, with no compactness premise. -/
theorem mollification_bound (φ : ContDiffBump (0 : HFSobolev.Space ι)) (u : FormDomain ι) :
    ‖smoothLp ι φ (physical ι u) - physical ι u‖ ≤ φ.rOut * ‖u‖ := by
  have h := φ.dist_normed_convolution_le (μ := (volume : Measure (HFSobolev.Space ι)))
    (translate_continuous ι (physical ι u)).aestronglyMeasurable
    (x₀ := 0) (ε := φ.rOut * ‖u‖) ?_
  · simpa only [smoothLp, translate_zero, dist_eq_norm] using h
  intro x hx
  rw [translate_zero, dist_eq_norm]
  exact (translation_bound ι u x).trans
    (mul_le_mul_of_nonneg_right (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hx))
      (norm_nonneg _))

def localMeasure (K : Set (HFSobolev.Space ι)) : Measure K :=
  volume.comap Subtype.val

abbrev LocalL2 (K : Set (HFSobolev.Space ι)) := Lp ℂ 2 (localMeasure ι K)

private theorem subtype_measurePreserving (K : Set (HFSobolev.Space ι))
    (hK : MeasurableSet K) :
    MeasurePreserving (Subtype.val : K → HFSobolev.Space ι)
      (localMeasure ι K) (volume.restrict K) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe hK volume⟩

private theorem local_memLp (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) : MemLp (fun x : K => u x) 2 (localMeasure ι K) :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (subtype_measurePreserving ι K hK)

private def localLp (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) : LocalL2 ι K :=
  (local_memLp ι K hK u).toLp (fun x : K => u x)

private theorem localLp_ae (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) :
    localLp ι K hK u =ᵐ[localMeasure ι K] (fun x : K => u x) :=
  MemLp.coeFn_toLp _

private theorem local_ae (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    {f g : HFSobolev.Space ι → ℂ} (hfg : f =ᵐ[volume] g) :
    (fun x : K => f x) =ᵐ[localMeasure ι K] (fun x : K => g x) :=
  (subtype_measurePreserving ι K hK).quasiMeasurePreserving.ae
    (hfg.filter_mono (ae_mono Measure.restrict_le_self))

private theorem localLp_norm_le (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) : ‖localLp ι K hK u‖ ≤ ‖u‖ := by
  rw [localLp, Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).2.ne
  have heq := eLpNorm_comp_measurePreserving (p := 2)
    ((Lp.memLp u).mono_measure (ν := volume.restrict K) Measure.restrict_le_self).1
    (subtype_measurePreserving ι K hK)
  exact heq.trans_le (eLpNorm_mono_measure u Measure.restrict_le_self)

/-- Restriction to an actual compact spatial region, with its induced Lebesgue measure. -/
def localRestriction (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K) :
    HFSobolev.Physical ι →L[ℂ] LocalL2 ι K :=
  LinearMap.mkContinuous
    { toFun := localLp ι K hK
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [localLp_ae ι K hK (u + v), localLp_ae ι K hK u,
          localLp_ae ι K hK v, Lp.coeFn_add (localLp ι K hK u) (localLp ι K hK v),
          local_ae ι K hK (Lp.coeFn_add u v)] with x ha hu hv hs hx
        simp only [ha, hs, Pi.add_apply, hu, hv, hx]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [localLp_ae ι K hK (c • u), localLp_ae ι K hK u,
          Lp.coeFn_smul c (localLp ι K hK u), local_ae ι K hK (Lp.coeFn_smul c u)]
          with x ha hu hs hx
        simp only [RingHom.id_apply, ha, hs, Pi.smul_apply, hu, hx] }
    1 (fun u => by simpa only [one_mul] using localLp_norm_le ι K hK u)

theorem localRestriction_norm_le (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) : ‖localRestriction ι K hK u‖ ≤ ‖u‖ :=
  localLp_norm_le ι K hK u

theorem localRestriction_ae (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    (u : HFSobolev.Physical ι) :
    localRestriction ι K hK u =ᵐ[localMeasure ι K] (fun x : K => u x) :=
  localLp_ae ι K hK u

private def kernelLp (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (x : HFSobolev.Space ι) : HFSobolev.Physical ι :=
  realTestLp ι (fun y => φ.normed volume (x - y))
    (φ.continuous_normed.comp (continuous_const.sub continuous_id))
    (φ.hasCompactSupport_normed.comp_isClosedEmbedding (Homeomorph.subLeft x).isClosedEmbedding)

private theorem kernelLp_ae (φ : ContDiffBump (0 : HFSobolev.Space ι)) (x : HFSobolev.Space ι) :
    kernelLp ι φ x =ᵐ[volume] (fun y => (φ.normed volume (x - y) : ℂ)) :=
  realTestLp_coe ι _ _ _

private theorem kernelLp_translate (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (x : HFSobolev.Space ι) : kernelLp ι φ x = translate ι (kernelLp ι φ 0) (-x) := by
  apply Lp.ext
  filter_upwards [kernelLp_ae ι φ x, translate_ae ι (kernelLp ι φ 0) (-x),
    (measurePreserving_add_left volume (-x)).quasiMeasurePreserving.ae
      (kernelLp_ae ι φ 0)] with y hx ht h0
  rw [hx, ht, h0]
  congr 2
  abel

private theorem kernelLp_continuous (φ : ContDiffBump (0 : HFSobolev.Space ι)) :
    Continuous (kernelLp ι φ) := by
  exact ((translate_continuous ι (kernelLp ι φ 0)).comp continuous_neg).congr
    (fun x => (kernelLp_translate ι φ x).symm)

private theorem kernelLp_norm (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (x : HFSobolev.Space ι) : ‖kernelLp ι φ x‖ = ‖kernelLp ι φ 0‖ := by
  rw [kernelLp_translate]
  exact Lp.norm_compMeasurePreserving _ _

private theorem localMeasure_finite (K : Set (HFSobolev.Space ι)) (hK : IsCompact K) :
    IsFiniteMeasure (localMeasure ι K) := by
  constructor
  rw [localMeasure, comap_subtype_coe_apply hK.measurableSet, image_univ, Subtype.range_coe]
  exact hK.measure_lt_top

private def kernelBCF (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    (φ : ContDiffBump (0 : HFSobolev.Space ι)) (u : HFSobolev.Physical ι) : K →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K => ⟪kernelLp ι φ x, u⟫_ℂ,
      ((kernelLp_continuous ι φ).comp continuous_subtype_val).inner continuous_const⟩

private theorem kernelBCF_lipschitz (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    (φ : ContDiffBump (0 : HFSobolev.Space ι)) :
    LipschitzWith ‖kernelLp ι φ 0‖₊ (kernelBCF ι K φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, coe_nnnorm]
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  change ‖⟪kernelLp ι φ x, u⟫_ℂ - ⟪kernelLp ι φ x, v⟫_ℂ‖ ≤ _
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [kernelLp_norm])

private theorem kernelBCF_precompact (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    (φ : ContDiffBump (0 : HFSobolev.Space ι)) (R : ℝ) :
    IsCompact (closure (kernelBCF ι K φ '' closedBall 0 R)) := by
  let A := kernelBCF ι K φ '' closedBall 0 R
  apply BoundedContinuousFunction.arzela_ascoli
    (closedBall 0 (‖kernelLp ι φ 0‖ * R)) (isCompact_closedBall _ _) A
  · intro f x hf
    obtain ⟨u, hu, rfl⟩ := hf
    simp only [mem_closedBall, dist_zero_right] at hu ⊢
    change ‖⟪kernelLp ι φ x, u⟫_ℂ‖ ≤ _
    exact (norm_inner_le_norm _ _).trans
      (by rw [kernelLp_norm]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  · intro x₀
    apply Metric.equicontinuousAt_of_continuity_modulus
      (fun x : K => ‖kernelLp ι φ x₀ - kernelLp ι φ x‖ * R)
    · have hcont : Continuous (fun x : K => ‖kernelLp ι φ x₀ - kernelLp ι φ x‖ * R) :=
        (continuous_const.sub ((kernelLp_continuous ι φ).comp continuous_subtype_val)).norm.mul
          continuous_const
      simpa using hcont.tendsto x₀
    · exact .of_forall (fun x => by
        rintro ⟨f, u, hu, rfl⟩
        simp only [mem_closedBall, dist_zero_right] at hu
        change ‖⟪kernelLp ι φ x₀, u⟫_ℂ - ⟪kernelLp ι φ x, u⟫_ℂ‖ ≤ _
        rw [← inner_sub_left]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))

private def localSmoothing (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    [IsFiniteMeasure (localMeasure ι K)] (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (u : HFSobolev.Physical ι) : LocalL2 ι K :=
  BoundedContinuousFunction.toLp 2 (localMeasure ι K) ℂ (kernelBCF ι K φ u)

private theorem localSmoothing_continuous (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    [IsFiniteMeasure (localMeasure ι K)] (φ : ContDiffBump (0 : HFSobolev.Space ι)) :
    Continuous (localSmoothing ι K φ) :=
  (BoundedContinuousFunction.toLp 2 (localMeasure ι K) ℂ).continuous.comp
    (kernelBCF_lipschitz ι K φ).continuous

private theorem localSmoothing_precompact (K : Set (HFSobolev.Space ι)) [CompactSpace K]
    [IsFiniteMeasure (localMeasure ι K)] (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (R : ℝ) :
    TotallyBounded (localSmoothing ι K φ '' closedBall 0 R) := by
  have h := (kernelBCF_precompact ι K φ R).image
    (BoundedContinuousFunction.toLp 2 (localMeasure ι K) ℂ).continuous
  apply TotallyBounded.subset (h := h.totallyBounded)
  rintro f ⟨u, hu, rfl⟩
  exact ⟨kernelBCF ι K φ u, subset_closure ⟨u, hu, rfl⟩, rfl⟩

private theorem localSmoothing_eq (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    [CompactSpace K] [IsFiniteMeasure (localMeasure ι K)]
    (φ : ContDiffBump (0 : HFSobolev.Space ι))
    (u : HFSobolev.Space ι → ℂ) (hu : MemLp u 2 volume) (hc : HasCompactSupport u) :
    localSmoothing ι K φ (hu.toLp u) =
      localRestriction ι K hK (smoothLp ι φ (hu.toLp u)) := by
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (localMeasure ι K) ℂ
      (kernelBCF ι K φ (hu.toLp u)),
    localLp_ae ι K hK (smoothLp ι φ (hu.toLp u)),
    local_ae ι K hK (smoothLp_representative ι φ hu hc)] with x hl hr he
  change (BoundedContinuousFunction.toLp 2 (localMeasure ι K) ℂ
    (kernelBCF ι K φ (hu.toLp u))) x = (localLp ι K hK (smoothLp ι φ (hu.toLp u))) x
  rw [hl, hr, he]
  change ⟪kernelLp ι φ x, hu.toLp u⟫_ℂ = smoothRepresentative ι φ u x
  rw [kernelLp, realTestLp_inner]
  rw [smoothRepresentative, MeasureTheory.convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [hy]

private theorem localSmoothing_bound (K : Set (HFSobolev.Space ι)) (hK : MeasurableSet K)
    [CompactSpace K] [IsFiniteMeasure (localMeasure ι K)]
    (φ : ContDiffBump (0 : HFSobolev.Space ι)) (u : FormDomain ι) :
    ‖localSmoothing ι K φ (physical ι u) - localRestriction ι K hK (physical ι u)‖ ≤
      φ.rOut * ‖u‖ := by
  have hclosed : IsClosed {v : FormDomain ι |
      ‖localSmoothing ι K φ (physical ι v) - localRestriction ι K hK (physical ι v)‖ ≤
        φ.rOut * ‖v‖} :=
    isClosed_le (((localSmoothing_continuous ι K φ).comp (physical ι).continuous).sub
      ((localRestriction ι K hK).continuous.comp (physical ι).continuous)).norm
        (continuous_const.mul continuous_norm)
  apply closure_minimal (t := {v : FormDomain ι |
      ‖localSmoothing ι K φ (physical ι v) - localRestriction ι K hK (physical ι v)‖ ≤
        φ.rOut * ‖v‖}) ?_ hclosed (smoothCore_dense ι u)
  rintro v ⟨w, hw, hc, rfl⟩
  change ‖localSmoothing ι K φ (physical ι (ofSmooth ι w hw hc)) -
    localRestriction ι K hK (physical ι (ofSmooth ι w hw hc))‖ ≤ φ.rOut * ‖ofSmooth ι w hw hc‖
  have heq := localSmoothing_eq ι K hK φ w (hw.continuous.memLp_of_hasCompactSupport hc) hc
  change localSmoothing ι K φ (physical ι (ofSmooth ι w hw hc)) = _ at heq
  rw [heq, ← map_sub]
  exact (localRestriction_norm_le ι K hK _).trans (mollification_bound ι φ (ofSmooth ι w hw hc))

/-- Rellich local compactness on the complete, actual distributional H¹ space.
The target is Lebesgue L² on the compact spatial region, with no compactness,
regularity, spectral, or finite-dimensional approximation hypothesis. -/
theorem local_rellich (K : Set (HFSobolev.Space ι)) (hK : IsCompact K) :
    IsCompactOperator ((localRestriction ι K hK.measurableSet).comp (physical ι)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasure (localMeasure ι K) := localMeasure_finite ι K hK
  let L := (localRestriction ι K hK.measurableSet).comp (physical ι)
  have htb : TotallyBounded (L '' closedBall 0 1) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := ((shrinkingBump_radius_tendsto ι).eventually
      (Iio_mem_nhds (half_pos hε))).exists
    let φ := shrinkingBump ι n
    have hφ : φ.rOut < ε / 2 := hn
    obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp
      (localSmoothing_precompact ι K φ ‖physical ι‖) (ε / 2) (half_pos hε)
    refine ⟨T, hT, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hp : physical ι u ∈ closedBall 0 ‖physical ι‖ := by
      simp only [mem_closedBall, dist_zero_right]
      exact ((physical ι).le_opNorm u).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu' (norm_nonneg (physical ι)))
    obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcover ⟨physical ι u, hp, rfl⟩)
    apply mem_iUnion₂.mpr
    refine ⟨z, hz, ?_⟩
    have herr : dist (L u) (localSmoothing ι K φ (physical ι u)) < ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact (localSmoothing_bound ι K hK.measurableSet φ u).trans_lt
        ((mul_le_mul_of_nonneg_left hu' φ.rOut_pos.le).trans_lt (by simpa only [mul_one] using hφ))
    exact (dist_triangle (L u) (localSmoothing ι K φ (physical ι u)) z).trans_lt
      (by simpa only [add_halves] using add_lt_add herr hdist)
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap zero_lt_one).mpr
  exact htb.closure.isCompact_of_isClosed isClosed_closure

end Research.HFSobolevCompactness
