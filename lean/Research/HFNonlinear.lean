import Research.HFGlobalCore
import Research.HFCoulombInteraction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Nonlinear regularity of the infinite-dimensional occupied graph

The occupied index has size two; the virtual form space is unrestricted.
This module works with the actual noncommuting graph trace from HFGlobalCore.
-/

namespace Research.HFNonlinear

open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace
open Research.HFGlobalCore Filter
open scoped Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def overlap (j : V →L[ℂ] H) (X : Fin 2 → V) (i k : Fin 2) : ℂ :=
  ⟪j (X i), j (X k)⟫_ℂ

noncomputable def formOverlap (X : Fin 2 → V) (i k : Fin 2) : ℂ :=
  ⟪X i, X k⟫_ℂ

noncomputable def graphDenominator (j : V →L[ℂ] H) (X : Fin 2 → V) : ℂ :=
  (1 + overlap j X 0 0) * (1 + overlap j X 1 1) -
    overlap j X 0 1 * overlap j X 1 0

noncomputable def graphNumerator (j : V →L[ℂ] H) (X : Fin 2 → V) : ℂ :=
  (1 + overlap j X 1 1) * formOverlap X 0 0 +
  (1 + overlap j X 0 0) * formOverlap X 1 1 -
  overlap j X 0 1 * formOverlap X 1 0 -
  overlap j X 1 0 * formOverlap X 0 1

/-- The determinant in the exact two-occupied-orbital chart. -/
theorem graphDenominator_eq_det (j : V →L[ℂ] H) (X : Fin 2 → V) :
    graphDenominator j X = (1 + Matrix.gram ℂ (fun i => j (X i))).det := by
  simp [graphDenominator, overlap, Matrix.det_fin_two, Matrix.gram_apply,
    Matrix.add_apply]

/-- The chart denominator never vanishes, with no virtual-space truncation. -/
theorem graphDenominator_ne_zero (j : V →L[ℂ] H) (X : Fin 2 → V) :
    graphDenominator j X ≠ 0 := by
  rw [graphDenominator_eq_det]
  exact ne_of_gt (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_gram ℂ (fun i => j (X i)))).det_pos

/-- The real chart normalization is strictly positive. -/
theorem graphDenominator_re_pos (j : V →L[ℂ] H) (X : Fin 2 → V) :
    0 < (graphDenominator j X).re := by
  rw [graphDenominator_eq_det]
  exact (Complex.pos_iff.mp (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_gram ℂ (fun i => j (X i)))).det_pos).1

/-- Adjugate expansion of the actual noncommuting graph trace. -/
theorem graphFormEnergy_eq_quotient (j : V →L[ℂ] H) (X : Fin 2 → V) :
    graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X) =
      (graphNumerator j X / graphDenominator j X).re := by
  simp only [graphFormEnergy, graphInverse, realTrace, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul]
  rw [← graphDenominator_eq_det]
  congr 1
  simp [graphNumerator, overlap, formOverlap, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.gram_apply,
    Matrix.add_apply, div_eq_mul_inv]
  ring

section SecondCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem directional_diff {f : E → ℂ} (hf : ContDiff ℝ 2 f) (Y : E) :
    Differentiable ℝ (fun X => fderiv ℝ f X Y) := by
  exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
    (by norm_num)

private theorem second_mul {f g : E → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (X Y Z : E) :
    fderiv ℝ (fun W => fderiv ℝ (fun U => f U * g U) W Y) X Z =
      fderiv ℝ f X Z * fderiv ℝ g X Y +
      f X * fderiv ℝ (fun W => fderiv ℝ g W Y) X Z +
      fderiv ℝ g X Z * fderiv ℝ f X Y +
      g X * fderiv ℝ (fun W => fderiv ℝ f W Y) X Z := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hdfe := directional_diff hf Y
  have hdge := directional_diff hg Y
  have heq : (fun W => fderiv ℝ (fun U => f U * g U) W Y) =
      fun W => f W * fderiv ℝ g W Y + g W * fderiv ℝ f W Y := by
    funext W
    simp only [fderiv_fun_mul (hfd W) (hgd W), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [heq, fderiv_fun_add ((hfd X).fun_mul (hdge X)) ((hgd X).fun_mul (hdfe X)),
    fderiv_fun_mul (hfd X) (hdge X), fderiv_fun_mul (hgd X) (hdfe X)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem first_linear_inner {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    (a b : E →L[ℝ] K) (X Y : E) :
    fderiv ℝ (fun W => ⟪a W, b W⟫_ℂ) X Y =
      ⟪a X, b Y⟫_ℂ + ⟪a Y, b X⟫_ℂ := by
  rw [fderiv_inner_apply ℂ a.differentiableAt b.differentiableAt Y]
  simp only [a.fderiv, b.fderiv]

private theorem second_linear_inner {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    (a b : E →L[ℝ] K) (X Y Z : E) :
    fderiv ℝ (fun W => fderiv ℝ (fun U => ⟪a U, b U⟫_ℂ) W Y) X Z =
      ⟪a Z, b Y⟫_ℂ + ⟪a Y, b Z⟫_ℂ := by
  have heq : (fun W => fderiv ℝ (fun U => ⟪a U, b U⟫_ℂ) W Y) =
      fun W => ⟪a W, b Y⟫_ℂ + ⟪a Y, b W⟫_ℂ := by
    funext W
    exact first_linear_inner a b W Y
  rw [heq, fderiv_fun_add (a.differentiableAt.inner ℂ (differentiableAt_const (b Y)))
    ((differentiableAt_const (a Y)).inner ℂ b.differentiableAt)]
  simp only [ContinuousLinearMap.add_apply,
    fderiv_inner_apply ℂ a.differentiableAt (differentiableAt_const (b Y)) Z,
    fderiv_inner_apply ℂ (differentiableAt_const (a Y)) b.differentiableAt Z,
    fderiv_const_apply, ContinuousLinearMap.zero_apply, a.fderiv, b.fderiv,
    inner_zero_left, inner_zero_right, add_zero, zero_add]

private theorem second_add {f g : E → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (X Y Z : E) :
    fderiv ℝ (fun W => fderiv ℝ (fun U => f U + g U) W Y) X Z =
      fderiv ℝ (fun W => fderiv ℝ f W Y) X Z +
      fderiv ℝ (fun W => fderiv ℝ g W Y) X Z := by
  have heq : (fun W => fderiv ℝ (fun U => f U + g U) W Y) =
      fun W => fderiv ℝ f W Y + fderiv ℝ g W Y := by
    funext W
    rw [fderiv_fun_add (hf.differentiable (by norm_num) W)
      (hg.differentiable (by norm_num) W)]
    rfl
  rw [heq, fderiv_fun_add (directional_diff hf Y X) (directional_diff hg Y X)]
  rfl

private theorem second_sub {f g : E → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (X Y Z : E) :
    fderiv ℝ (fun W => fderiv ℝ (fun U => f U - g U) W Y) X Z =
      fderiv ℝ (fun W => fderiv ℝ f W Y) X Z -
      fderiv ℝ (fun W => fderiv ℝ g W Y) X Z := by
  have heq : (fun W => fderiv ℝ (fun U => f U - g U) W Y) =
      fun W => fderiv ℝ f W Y - fderiv ℝ g W Y := by
    funext W
    rw [fderiv_fun_sub (hf.differentiable (by norm_num) W)
      (hg.differentiable (by norm_num) W)]
    rfl
  rw [heq, fderiv_fun_sub (directional_diff hf Y X) (directional_diff hg Y X)]
  rfl

private theorem first_real {f : E → ℂ} (hf : Differentiable ℝ f) (X Y : E) :
    fderiv ℝ (fun W => (f W).re) X Y = (fderiv ℝ f X Y).re := by
  have hh := (Complex.reCLM.hasFDerivAt.comp X (hf X).hasFDerivAt).fderiv
  exact congrArg (fun A : E →L[ℝ] ℝ => A Y) hh

private theorem second_real {f : E → ℂ} (hf : ContDiff ℝ 2 f) (X Y Z : E) :
    fderiv ℝ (fun W => fderiv ℝ (fun U => (f U).re) W Y) X Z =
      (fderiv ℝ (fun W => fderiv ℝ f W Y) X Z).re := by
  have heq : (fun W => fderiv ℝ (fun U => (f U).re) W Y) =
      fun W => (fderiv ℝ f W Y).re := by
    funext W
    exact first_real (hf.differentiable (by norm_num)) W Y
  rw [heq]
  exact first_real (directional_diff hf Y) X Z

private structure StationaryJet (f : E → ℂ) (v : ℂ) (k : E → E → ℂ) : Prop where
  smooth : ContDiff ℝ 2 f
  value : f 0 = v
  first : fderiv ℝ f 0 = 0
  second : ∀ Y Z, fderiv ℝ (fun W => fderiv ℝ f W Y) 0 Z = k Y Z

private theorem jet_const (v : ℂ) :
    StationaryJet (fun _ : E => v) v (fun _ _ => 0) := by
  refine ⟨contDiff_const, rfl, fderiv_const_apply v, ?_⟩
  intro Y Z
  simp

private theorem jet_add {f g : E → ℂ} {v w : ℂ} {k l : E → E → ℂ}
    (hf : StationaryJet f v k) (hg : StationaryJet g w l) :
    StationaryJet (fun X => f X + g X) (v + w) (fun Y Z => k Y Z + l Y Z) := by
  refine ⟨hf.smooth.add hg.smooth, by rw [hf.value, hg.value], ?_, ?_⟩
  · rw [fderiv_fun_add (hf.smooth.differentiable (by norm_num) 0)
      (hg.smooth.differentiable (by norm_num) 0), hf.first, hg.first, add_zero]
  · intro Y Z
    rw [second_add hf.smooth hg.smooth, hf.second, hg.second]

private theorem jet_sub {f g : E → ℂ} {v w : ℂ} {k l : E → E → ℂ}
    (hf : StationaryJet f v k) (hg : StationaryJet g w l) :
    StationaryJet (fun X => f X - g X) (v - w) (fun Y Z => k Y Z - l Y Z) := by
  refine ⟨hf.smooth.sub hg.smooth, by rw [hf.value, hg.value], ?_, ?_⟩
  · rw [fderiv_fun_sub (hf.smooth.differentiable (by norm_num) 0)
      (hg.smooth.differentiable (by norm_num) 0), hf.first, hg.first, sub_self]
  · intro Y Z
    rw [second_sub hf.smooth hg.smooth, hf.second, hg.second]

private theorem jet_mul {f g : E → ℂ} {v w : ℂ} {k l : E → E → ℂ}
    (hf : StationaryJet f v k) (hg : StationaryJet g w l) :
    StationaryJet (fun X => f X * g X) (v * w)
      (fun Y Z => v * l Y Z + w * k Y Z) := by
  refine ⟨hf.smooth.mul hg.smooth, by rw [hf.value, hg.value], ?_, ?_⟩
  · rw [fderiv_fun_mul (hf.smooth.differentiable (by norm_num) 0)
      (hg.smooth.differentiable (by norm_num) 0), hf.first, hg.first]
    ext Y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_zero, add_zero]
  · intro Y Z
    rw [second_mul hf.smooth hg.smooth, hf.first, hg.first, hf.value, hg.value,
      hf.second, hg.second]
    simp

private theorem jet_inner {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    (a b : E →L[ℝ] K) :
    StationaryJet (fun X => ⟪a X, b X⟫_ℂ) 0
      (fun Y Z => ⟪a Z, b Y⟫_ℂ + ⟪a Y, b Z⟫_ℂ) := by
  refine ⟨a.contDiff.inner ℂ b.contDiff, by simp, ?_, ?_⟩
  · ext Y
    rw [first_linear_inner]
    simp only [map_zero, inner_zero_left, inner_zero_right, zero_add,
      ContinuousLinearMap.zero_apply]
  · intro Y Z
    exact second_linear_inner a b 0 Y Z

private theorem hessian_add_mul {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (lam : ℝ) (X : E) :
    fderiv ℝ (fderiv ℝ (fun W => f W + lam * g W)) X =
      fderiv ℝ (fderiv ℝ f) X + lam • fderiv ℝ (fderiv ℝ g) X := by
  have hd : fderiv ℝ (fun W => f W + lam * g W) =
      fun W => fderiv ℝ f W + lam • fderiv ℝ g W := by
    funext W
    rw [fderiv_fun_add (hf.differentiable (by norm_num) W)
      ((hg.differentiable (by norm_num) W).const_mul lam),
      fderiv_const_mul (hg.differentiable (by norm_num) W) lam]
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [hd, fderiv_fun_add (hdf X) ((hdg X).fun_const_smul lam),
    fderiv_fun_const_smul (hdg X) lam]

/-- Strict positivity of a Fréchet Hessian makes every critical point the
unique minimizer on a convex domain, without compactness of that domain. -/
theorem critical_strict_min_of_positive_hessian {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {s : Set E} (hs : Convex ℝ s)
    (hpos : ∀ x ∈ s, ∀ y : E, y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x y y)
    {x : E} (hx : x ∈ s) (hcrit : fderiv ℝ f x = 0)
    {y : E} (hy : y ∈ s) (hxy : x ≠ y) : f x < f y := by
  let v := y - x
  let l : ℝ → E := AffineMap.lineMap x y
  let p : ℝ → ℝ := f ∘ l
  let q : ℝ → ℝ := fun t => fderiv ℝ f (l t) v
  have hfd := hf.differentiable (by norm_num)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl (t : ℝ) : HasDerivAt l v t := AffineMap.hasDerivAt_lineMap
  have hp (t : ℝ) : HasDerivAt p (q t) t :=
    (hfd (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hq (t : ℝ) : HasDerivAt q (fderiv ℝ (fderiv ℝ f) (l t) v v) t := by
    have hh := (hdf (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    simpa only [q, Function.comp_apply, map_zero, add_zero]
      using hh.clm_apply (hasDerivAt_const t v)
  have hpc : Continuous p :=
    (show Differentiable ℝ p from fun t => (hp t).differentiableAt).continuous
  have hqc : Continuous q :=
    (show Differentiable ℝ q from fun t => (hq t).differentiableAt).continuous
  obtain ⟨c, hc, hpcv⟩ := exists_hasDerivAt_eq_slope p q (by norm_num : (0 : ℝ) < 1)
    hpc.continuousOn (fun t _ => hp t)
  obtain ⟨d, hd, hqcv⟩ := exists_hasDerivAt_eq_slope q
    (fun t => fderiv ℝ (fderiv ℝ f) (l t) v v) hc.1
    hqc.continuousOn (fun t _ => hq t)
  have hdmem : l d ∈ s := hs.lineMap_mem hx hy ⟨hd.1.le, (hd.2.trans hc.2).le⟩
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hpositive := hpos (l d) hdmem v hv
  have hq0 : q 0 = 0 := by simp [q, l, hcrit]
  have hqpos : 0 < q c := by
    rw [hqcv, hq0, sub_zero, sub_zero] at hpositive
    exact (div_pos_iff.mp hpositive).elim (fun h => h.1) (fun h => False.elim (not_lt_of_ge hc.1.le h.2))
  have hp0 : p 0 = f x := by simp [p, l]
  have hp1 : p 1 = f y := by simp [p, l]
  rw [hpcv, hp0, hp1] at hqpos
  simpa using hqpos

/-- Differentiate the stationary equation and the optimized energy on an
actual C² branch. No quadratic coefficient is supplied as an input. -/
theorem stationary_branch_second_derivative {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {b : ℝ → E} (hb : ContDiffAt ℝ 2 b 0) (hbzero : b 0 = 0)
    (hstationary : ∀ᶠ lam in 𝓝 (0 : ℝ),
      fderiv ℝ (fun X => f X + lam * g X) (b lam) = 0) :
    (fderiv ℝ (fderiv ℝ f) 0 (deriv b 0) + fderiv ℝ g 0 = 0) ∧
    HasDerivAt (fun lam => f (b lam) + lam * g (b lam)) (g 0) 0 ∧
    deriv (deriv (fun lam => f (b lam) + lam * g (b lam))) 0 =
      -fderiv ℝ (fderiv ℝ f) 0 (deriv b 0) (deriv b 0) := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgrad : ∀ᶠ lam in 𝓝 (0 : ℝ),
      fderiv ℝ f (b lam) + lam • fderiv ℝ g (b lam) = 0 := by
    filter_upwards [hstationary] with lam hlam
    rwa [fderiv_fun_add (hfd (b lam)) ((hgd (b lam)).const_mul lam),
      fderiv_const_mul (hgd (b lam)) lam] at hlam
  have hdb : HasDerivAt b (deriv b 0) 0 :=
    (hb.differentiableAt (by norm_num)).hasDerivAt
  have hdfb := (hdf (b 0)).hasFDerivAt.comp_hasDerivAt 0 hdb
  have hdgb := (hdg (b 0)).hasFDerivAt.comp_hasDerivAt 0 hdb
  have hgradderiv := hdfb.add ((hasDerivAt_id (0 : ℝ)).fun_smul hdgb)
  have hgradEq : (fun lam => fderiv ℝ f (b lam) + lam • fderiv ℝ g (b lam)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := hgrad
  have hz := hgradderiv.congr_of_eventuallyEq hgradEq.symm
  have hresponse : fderiv ℝ (fderiv ℝ f) 0 (deriv b 0) + fderiv ℝ g 0 = 0 := by
    simpa only [Function.comp_apply, hbzero, id_eq, zero_smul, one_smul, zero_add] using
      hz.unique (hasDerivAt_const (0 : ℝ) (0 : E →L[ℝ] ℝ))
  have henvelope (lam : ℝ) (hblam : DifferentiableAt ℝ b lam)
      (hglam : fderiv ℝ f (b lam) + lam • fderiv ℝ g (b lam) = 0) :
      HasDerivAt (fun t => f (b t) + t * g (b t)) (g (b lam)) lam := by
    have hfb := (hfd (b lam)).hasFDerivAt.comp_hasDerivAt lam hblam.hasDerivAt
    have hgb := (hgd (b lam)).hasFDerivAt.comp_hasDerivAt lam hblam.hasDerivAt
    have he := hfb.add ((hasDerivAt_id lam).mul hgb)
    have heq := congrArg (fun A : E →L[ℝ] ℝ => A (deriv b lam)) hglam
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul] at heq
    convert he using 1
    simp only [Function.comp_apply, id_eq, one_mul]
    linarith
  have hzeroGrad := Filter.Eventually.self_of_nhds hgrad
  have hfirst := henvelope 0 (hb.differentiableAt (by norm_num)) hzeroGrad
  have hbevent : ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ b lam := by
    filter_upwards [hb.eventually (by norm_num)] with lam hlam
    exact hlam.differentiableAt (by norm_num)
  have henergy : deriv (fun lam => f (b lam) + lam * g (b lam)) =ᶠ[𝓝 (0 : ℝ)]
      fun lam => g (b lam) := by
    filter_upwards [hbevent, hgrad] with lam hblam hglam
    exact (henvelope lam hblam hglam).deriv
  have hsecond : deriv (deriv (fun lam => f (b lam) + lam * g (b lam))) 0 =
      fderiv ℝ g 0 (deriv b 0) := by
    rw [henergy.deriv_eq]
    simpa only [hbzero] using ((hgd (b 0)).hasFDerivAt.comp_hasDerivAt 0 hdb).deriv
  have hr := congrArg (fun A : E →L[ℝ] ℝ => A (deriv b 0)) hresponse
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at hr
  refine ⟨hresponse, ?_, ?_⟩
  · simpa only [hbzero] using hfirst
  · rw [hsecond]
    linarith


private theorem analytic_dslope_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

/-- An analytic cubic remainder is constructed from three divided slopes.
The coefficient of the quadratic term is the actual second derivative. -/
theorem analytic_cubic_factorization {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ t : ℝ,
      f t = f 0 + t * deriv f 0 + t ^ 2 / 2 * deriv (deriv f) 0 + t ^ 3 * R t := by
  let u := dslope f 0
  let v := dslope u 0
  let R := dslope v 0
  have hu : AnalyticAt ℝ u 0 := analytic_dslope_zero hf
  have hv : AnalyticAt ℝ v 0 := analytic_dslope_zero hu
  have hR : AnalyticAt ℝ R 0 := analytic_dslope_zero hv
  have hfu (t : ℝ) : t * u t = f t - f 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 t
  have huv (t : ℝ) : t * v t = u t - u 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope u 0 t
  have hvR (t : ℝ) : t * R t = v t - v 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope v 0 t
  have hu0 : u 0 = deriv f 0 := dslope_same f 0
  have hv0 : v 0 = deriv u 0 := dslope_same u 0
  have hidentity : f = fun t => f 0 + t * u t := by
    funext t
    linarith [hfu t]
  have hudiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u t := by
    have huc : ContDiffAt ℝ 1 u 0 := hu.contDiffAt
    filter_upwards [huc.eventually (by norm_num)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hfder : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => u t + t * deriv u t := by
    filter_upwards [hudiff] with t ht
    have hh := ((hasDerivAt_const t (f 0)).add
      ((hasDerivAt_id t).mul ht.hasDerivAt)).deriv
    rw [hidentity]
    simpa only [id_eq, zero_add, one_mul] using hh
  have hd := hu.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id (0 : ℝ)).mul hu.deriv.differentiableAt.hasDerivAt)
  have hsecond : deriv (deriv f) 0 = 2 * deriv u 0 := by
    rw [hfder.deriv_eq]
    simpa only [id_eq, one_mul, zero_mul, add_zero, two_mul] using hd.deriv
  refine ⟨R, hR, ?_⟩
  intro t
  have eu : u t = deriv f 0 + t * v t := by
    have hh := huv t
    rw [hu0] at hh
    linarith
  have ev : v t = deriv u 0 + t * R t := by
    have hh := hvR t
    rw [hv0] at hh
    linarith
  calc
    f t = f 0 + t * u t := by linarith [hfu t]
    _ = f 0 + t * deriv f 0 + t ^ 2 / 2 * deriv (deriv f) 0 + t ^ 3 * R t := by
      rw [eu, ev, hsecond]
      ring


end SecondCalculus

section RealCalculus
variable [NormedSpace ℝ V] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ H]

private theorem contDiff_overlap (j : V →L[ℂ] H) (i k : Fin 2)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun X : Fin 2 → V => overlap j X i k) := by
  unfold overlap
  exact (((j.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V i)).inner ℂ
    (((j.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V k))

omit [IsScalarTower ℝ ℂ V] in
private theorem contDiff_formOverlap (i k : Fin 2) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun X : Fin 2 → V => formOverlap X i k) := by
  exact (contDiff_apply ℝ V i).inner ℂ (contDiff_apply ℝ V k)

private theorem jet_overlap (j : V →L[ℂ] H) (i k : Fin 2) :
    StationaryJet (fun X : Fin 2 → V => overlap j X i k) 0
      (fun Y Z => ⟪j (Z i), j (Y k)⟫_ℂ + ⟪j (Y i), j (Z k)⟫_ℂ) := by
  exact jet_inner (E := Fin 2 → V) (K := H)
    ((j.restrictScalars ℝ).comp (ContinuousLinearMap.proj i))
    ((j.restrictScalars ℝ).comp (ContinuousLinearMap.proj k))

omit [IsScalarTower ℝ ℂ V] in
private theorem jet_formOverlap (i k : Fin 2) :
    StationaryJet (fun X : Fin 2 → V => formOverlap X i k) 0
      (fun Y Z => ⟪Z i, Y k⟫_ℂ + ⟪Y i, Z k⟫_ℂ) := by
  exact jet_inner (E := Fin 2 → V) (K := V)
    (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj k)

private theorem jet_graphNumerator (j : V →L[ℂ] H) :
    StationaryJet (graphNumerator j) 0
      (fun Y Z => (⟪Z 0, Y 0⟫_ℂ + ⟪Y 0, Z 0⟫_ℂ) +
        (⟪Z 1, Y 1⟫_ℂ + ⟪Y 1, Z 1⟫_ℂ)) := by
  have hh := jet_sub (jet_sub (jet_add
    (jet_mul (jet_add (jet_const 1) (jet_overlap j 1 1)) (jet_formOverlap 0 0))
    (jet_mul (jet_add (jet_const 1) (jet_overlap j 0 0)) (jet_formOverlap 1 1)))
    (jet_mul (jet_overlap j 0 1) (jet_formOverlap 1 0)))
    (jet_mul (jet_overlap j 1 0) (jet_formOverlap 0 1))
  simpa only [graphNumerator, add_zero, mul_zero, zero_mul, one_mul, zero_add,
    sub_zero] using hh

private theorem contDiff_graphDenominator (j : V →L[ℂ] H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (graphDenominator j) := by
  exact ((contDiff_const.add (contDiff_overlap j 0 0 n)).mul
    (contDiff_const.add (contDiff_overlap j 1 1 n))).sub
    ((contDiff_overlap j 0 1 n).mul (contDiff_overlap j 1 0 n))

/-- Smoothness of the actual nonlinear one-body chart energy is derived from
its Gram matrices and inverse, rather than assumed. -/
theorem contDiff_graphFormEnergy (j : V →L[ℂ] H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun X : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)) := by
  have hd : ContDiff ℝ n (graphDenominator j) := by
    exact ((contDiff_const.add (contDiff_overlap j 0 0 n)).mul
      (contDiff_const.add (contDiff_overlap j 1 1 n))).sub
      ((contDiff_overlap j 0 1 n).mul (contDiff_overlap j 1 0 n))
  have hn : ContDiff ℝ n (graphNumerator j) := by
    exact (((contDiff_const.add (contDiff_overlap j 1 1 n)).mul
      (contDiff_formOverlap 0 0 n)).add
      ((contDiff_const.add (contDiff_overlap j 0 0 n)).mul
      (contDiff_formOverlap 1 1 n))).sub
      ((contDiff_overlap j 0 1 n).mul (contDiff_formOverlap 1 0 n)) |>.sub
      ((contDiff_overlap j 1 0 n).mul (contDiff_formOverlap 0 1 n))
  have heq : (fun X : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)) =
      fun X => (graphNumerator j X / graphDenominator j X).re := by
    funext X
    exact graphFormEnergy_eq_quotient j X
  rw [heq]
  simpa only [div_eq_mul_inv] using
    Complex.reCLM.contDiff.comp (hn.mul (hd.inv (graphDenominator_ne_zero j)))

/-- The exact graph energy is stationary at its reference frame. -/
theorem fderiv_graphFormEnergy_zero (j : V →L[ℂ] H) :
    fderiv ℝ (fun X : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)) 0 = 0 := by
  have hn := jet_graphNumerator j
  have hg := (contDiff_graphDenominator j 2).inv (graphDenominator_ne_zero j)
  have heq : (fun X : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)) =
      fun X => (graphNumerator j X * (graphDenominator j X)⁻¹).re := by
    funext X
    rw [graphFormEnergy_eq_quotient, div_eq_mul_inv]
  rw [heq]
  ext Y
  rw [first_real ((hn.smooth.mul hg).differentiable (by norm_num)),
    fderiv_fun_mul (hn.smooth.differentiable (by norm_num) 0)
      (hg.differentiable (by norm_num) 0), hn.first, hn.value]
  simp

/-- The full second variation at zero is exactly twice the form inner product.
This is a derivative of the actual graph trace, including the inverse Gram
normalization; its Hessian is not supplied as a hypothesis. -/
theorem second_graphFormEnergy_zero (j : V →L[ℂ] H) (Y Z : Fin 2 → V) :
    fderiv ℝ (fun X : Fin 2 → V =>
      fderiv ℝ (fun W : Fin 2 → V =>
        graphFormEnergy (Matrix.gram ℂ (fun i => j (W i)))
          (Matrix.gram ℂ W)) X Y) 0 Z =
      2 * ∑ i, (⟪Y i, Z i⟫_ℂ).re := by
  have hn := jet_graphNumerator j
  have hg := (contDiff_graphDenominator j 2).inv (graphDenominator_ne_zero j)
  have heq : (fun X : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)) =
      fun X => (graphNumerator j X * (graphDenominator j X)⁻¹).re := by
    funext X
    rw [graphFormEnergy_eq_quotient, div_eq_mul_inv]
  rw [heq, second_real (hn.smooth.mul hg), second_mul hn.smooth hg,
    hn.value, hn.first, hn.second]
  simp only [ContinuousLinearMap.zero_apply, zero_mul, mul_zero, zero_add,
    graphDenominator, overlap, Pi.zero_apply, map_zero, inner_zero_left,
    zero_mul, sub_zero, add_zero, mul_one, inv_one, one_mul,
    Complex.add_re, Fin.sum_univ_two]
  rw [← inner_conj_symm (Y 0) (Z 0), ← inner_conj_symm (Y 1) (Z 1)]
  simp only [Complex.conj_re]
  ring

/-- The entire Hessian bilinear form, not only its diagonal. -/
theorem hessian_graphFormEnergy_zero_apply (j : V →L[ℂ] H) (Y Z : Fin 2 → V) :
    fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (W i)))
        (Matrix.gram ℂ W))) 0 Y Z = 2 * ∑ i, (⟪Z i, Y i⟫_ℂ).re := by
  have hd := ((contDiff_graphFormEnergy j 2).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num)
  have hh := second_graphFormEnergy_zero j Z Y
  rw [fderiv_clm_apply (hd 0) (differentiableAt_const Z)] at hh
  simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply] using hh

/-- In the form metric, the exact zero-coupling Hessian has quadratic value
`2 ∑ ‖Yᵢ‖²`; the columns can belong to any complex Hilbert form space. -/
theorem hessian_graphFormEnergy_zero (j : V →L[ℂ] H) (Y : Fin 2 → V) :
    fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (W i)))
        (Matrix.gram ℂ W))) 0 Y Y = 2 * ∑ i, ‖Y i‖ ^ 2 := by
  have hd := ((contDiff_graphFormEnergy j 2).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num)
  have hh := second_graphFormEnergy_zero j Y Y
  have hre (i : Fin 2) : (⟪Y i, Y i⟫_ℂ).re = ‖Y i‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (Y i)).symm
  rw [fderiv_clm_apply (hd 0) (differentiableAt_const Y)] at hh
  simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply, hre] using hh

omit [IsScalarTower ℝ ℂ V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] in
private theorem frame_sup_norm_sq_le (Y : Fin 2 → V) :
    ‖Y‖ ^ 2 ≤ ∑ i, ‖Y i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖Y i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : ‖Y‖ ≤ Real.sqrt (∑ i, ‖Y i‖ ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) => sq_nonneg ‖Y k‖)
      (Finset.mem_univ i))
  have hn := norm_nonneg Y
  have hr := Real.sqrt_nonneg (∑ i, ‖Y i‖ ^ 2)
  have he := Real.sq_sqrt hs
  nlinarith

/-- A genuine uniform positive Hessian bound on an open form neighborhood,
derived from the exact nonlinear graph energy. No Hessian bound, compactness
of a virtual ball, or finite-dimensional virtual space is assumed. -/
theorem exists_positive_hessian_ball (j : V →L[ℂ] H) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Fin 2 → V, ‖X‖ < r → ∀ Y : Fin 2 → V,
      (∑ i, ‖Y i‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
        graphFormEnergy (Matrix.gram ℂ (fun i => j (W i)))
          (Matrix.gram ℂ W))) X Y Y := by
  let F : (Fin 2 → V) → ℝ := fun W =>
    graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W)
  let B := fderiv ℝ (fderiv ℝ F)
  have hc : Continuous B :=
    (((contDiff_graphFormEnergy j 2).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hc0 : ContinuousAt B (0 : Fin 2 → V) := hc.continuousAt
  obtain ⟨r, hr, hball⟩ := (Metric.continuousAt_iff (f := B) (a := (0 : Fin 2 → V))).mp hc0 1 (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro X hX Y
  have hB : ‖B X - B 0‖ < 1 := by
    simpa only [dist_eq_norm, sub_zero] using hball (by simpa using hX)
  have hnorm : ‖((B X - B 0) Y) Y‖ ≤ ‖Y‖ ^ 2 := by
    calc
      ‖((B X - B 0) Y) Y‖ ≤ ‖(B X - B 0) Y‖ * ‖Y‖ :=
        ((B X - B 0) Y).le_opNorm Y
      _ ≤ (‖B X - B 0‖ * ‖Y‖) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right ((B X - B 0).le_opNorm Y) (norm_nonneg Y)
      _ ≤ ‖Y‖ ^ 2 := by nlinarith [sq_nonneg ‖Y‖, norm_nonneg Y]
  have hzero : B 0 Y Y = 2 * ∑ i, ‖Y i‖ ^ 2 := hessian_graphFormEnergy_zero j Y
  have hbound := frame_sup_norm_sq_le Y
  have hlow := neg_abs_le (B X Y Y - B 0 Y Y)
  simp only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] at hnorm
  change (∑ i, ‖Y i‖ ^ 2) ≤ B X Y Y
  linarith

section QuarticInteraction
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The normalized two-orbital interaction written as its continuous quartic
form divided by the exact determinant norm. For Coulomb, `K` is the frame
Sobolev space and `Q` is the real direct-minus-exchange four-linear form. -/
noncomputable def quarticGraphInteraction (j : V →L[ℂ] H)
    (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) (X : Fin 2 → V) : ℝ :=
  Q (U + L X) (U + L X) (U + L X) (U + L X) / (graphDenominator j X).re

/-- The exact graph one-body energy plus its normalized quartic interaction. -/
noncomputable def quarticGraphEnergy (j : V →L[ℂ] H)
    (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) (lam : ℝ) (X : Fin 2 → V) : ℝ :=
  graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X) +
    lam * quarticGraphInteraction j Q U L X

/-- The interaction chart is smooth, directly from the continuous four-linear
form and exact Gram normalization. No interaction Hessian is assumed. -/
theorem contDiff_quarticGraphInteraction (j : V →L[ℂ] H)
    (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quarticGraphInteraction j Q U L) := by
  have hU : ContDiff ℝ n (fun X => U + L X) := contDiff_const.add L.contDiff
  have hQ := (((Q.contDiff.comp hU).clm_apply hU).clm_apply hU).clm_apply hU
  have hD := Complex.reCLM.contDiff.comp (contDiff_graphDenominator j n)
  exact hQ.div hD (fun X => ne_of_gt (graphDenominator_re_pos j X))

/-- Uniform control of the actual interaction Hessian on one neighborhood.
The estimate follows from continuity at zero, not compactness of a ball. -/
theorem exists_quartic_hessian_bound (j : V →L[ℂ] H)
    (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ X : Fin 2 → V, ‖X‖ < r →
      ‖fderiv ℝ (fderiv ℝ (quarticGraphInteraction j Q U L)) X‖ ≤ C := by
  let B := fderiv ℝ (fderiv ℝ (quarticGraphInteraction j Q U L))
  have hc : Continuous B :=
    (((contDiff_quarticGraphInteraction j Q U L 2).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hc0 : ContinuousAt B (0 : Fin 2 → V) := hc.continuousAt
  obtain ⟨r, hr, hb⟩ :=
    (Metric.continuousAt_iff (f := B) (a := (0 : Fin 2 → V))).mp hc0 1 (by norm_num)
  refine ⟨r, ‖B 0‖ + 1, hr, by positivity, ?_⟩
  intro X hX
  have hnear : ‖B X - B 0‖ < 1 := by
    simpa only [dist_eq_norm, sub_zero] using hb (by simpa using hX)
  have hnorm := norm_le_norm_sub_add (B X) (B 0)
  exact le_trans hnorm (by linarith)

/-- The nonlinear interacting chart has a strictly positive Hessian for a
uniform nonnegative coupling interval and a uniform form neighborhood. Its
interaction is the displayed continuous quartic, not an arbitrary Hessian. -/
theorem exists_positive_interacting_hessian_ball (j : V →L[ℂ] H)
    (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) :
    ∃ r lam0 : ℝ, 0 < r ∧ 0 < lam0 ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 → ∀ X : Fin 2 → V, ‖X‖ < r →
        ∀ Y : Fin 2 → V, (∑ i, ‖Y i‖ ^ 2) / 2 ≤
          fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
            graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W) +
              lam * quarticGraphInteraction j Q U L W)) X Y Y := by
  obtain ⟨r0, hr0, h0⟩ := exists_positive_hessian_ball j
  obtain ⟨rJ, C, hrJ, hC, hJbound⟩ := exists_quartic_hessian_bound j Q U L
  refine ⟨min r0 rJ, 1 / (2 * C), lt_min hr0 hrJ, by positivity, ?_⟩
  intro lam hlam hsmall X hX Y
  have hX0 : ‖X‖ < r0 := lt_of_lt_of_le hX (min_le_left _ _)
  have hXJ : ‖X‖ < rJ := lt_of_lt_of_le hX (min_le_right _ _)
  have hbase := h0 X hX0 Y
  let BJ := fderiv ℝ (fderiv ℝ (quarticGraphInteraction j Q U L)) X
  have hnJ : ‖BJ‖ ≤ C := hJbound X hXJ
  have hsum : 0 ≤ ∑ i, ‖Y i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsup := frame_sup_norm_sq_le Y
  have herr : |BJ Y Y| ≤ C * (∑ i, ‖Y i‖ ^ 2) := by
    calc
      |BJ Y Y| = ‖BJ Y Y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖BJ Y‖ * ‖Y‖ := (BJ Y).le_opNorm Y
      _ ≤ (‖BJ‖ * ‖Y‖) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right (BJ.le_opNorm Y) (norm_nonneg Y)
      _ ≤ C * ‖Y‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hnJ (sq_nonneg ‖Y‖)]
      _ ≤ C * (∑ i, ‖Y i‖ ^ 2) := mul_le_mul_of_nonneg_left hsup (le_of_lt hC)
  have hcpl : lam * C ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hsmall
    nlinarith
  have hlower := mul_le_mul_of_nonneg_left (neg_le_of_abs_le herr) hlam
  have hprod := mul_le_mul_of_nonneg_right hcpl hsum
  rw [hessian_add_mul (contDiff_graphFormEnergy j 2)
    (contDiff_quarticGraphInteraction j Q U L 2)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ ≤ _ + lam * BJ Y Y
  nlinarith

end QuarticInteraction

end RealCalculus

section CompleteNonlinear
variable [CompleteSpace V]
noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
noncomputable local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

/-- The reference Hessian is an isomorphism on the full virtual frame Banach
space. Riesz representation is applied separately to each complete Hilbert
column, and the finite-frame dual is reconstructed by its coordinate maps.
The supremum-norm frame space is not treated as a Hilbert space. -/
theorem reference_hessian_bijective (j : V →L[ℂ] H) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
      graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W))) 0) := by
  let B := fderiv ℝ (fderiv ℝ (fun W : Fin 2 → V =>
    graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W))) 0
  constructor
  · intro X Y hXY
    have hzero : B (X - Y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hXY
    have hval : B (X - Y) (X - Y) = 0 := by rw [hzero]; rfl
    have hform : B (X - Y) (X - Y) = 2 * ∑ i, ‖(X - Y) i‖ ^ 2 :=
      hessian_graphFormEnergy_zero j (X - Y)
    have hsup := frame_sup_norm_sq_le (X - Y)
    have hn : ‖X - Y‖ = 0 := by nlinarith [sq_nonneg ‖X - Y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro L
    let X : Fin 2 → V := fun i =>
      (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ V).symm
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => V) i))
    refine ⟨X, ?_⟩
    ext Z
    rw [hessian_graphFormEnergy_zero_apply]
    change 2 * ∑ i, ⟪Z i, X i⟫_ℝ = L Z
    have hi (i : Fin 2) : ⟪Z i, X i⟫_ℝ =
        (1 / 2 : ℝ) * L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => V) i) (Z i) := by
      rw [real_inner_comm]
      simp only [X, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    simp_rw [hi]
    rw [← Finset.mul_sum, ContinuousLinearMap.sum_comp_single]
    ring

/-- Local existence, real analyticity and uniqueness of the nonlinear HF
graph critical branch for a continuous four-linear determinant interaction. The noninteracting
Hessian and its isomorphism are proved above, not assumed. The actual
Coulomb interaction is supplied in the `CoulombModel` section below. -/
theorem exists_unique_quartic_critical_branch
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : V →L[ℂ] H) (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) (r : ℝ) (hr : 0 < r) :
    ∃ O : Set (ℝ × (Fin 2 → V)), IsOpen O ∧ (0, 0) ∈ O ∧
      (∀ p ∈ O, ‖p.2‖ < r) ∧
      ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧
      ∃ b : ℝ → (Fin 2 → V), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun lam => quarticGraphEnergy j Q U L lam (b lam)) 0 ∧
        HasDerivAt (fun lam => quarticGraphEnergy j Q U L lam (b lam))
          (quarticGraphInteraction j Q U L 0) 0 ∧
        deriv (deriv (fun lam => quarticGraphEnergy j Q U L lam (b lam))) 0 =
          -2 * ∑ i, ‖deriv b 0 i‖ ^ 2 ∧
        ∀ lam ∈ I, (lam, b lam) ∈ O ∧
          fderiv ℝ (fun W : Fin 2 → V =>
            graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W) +
              lam * quarticGraphInteraction j Q U L W) (b lam) = 0 ∧
          ∀ X : Fin 2 → V, (lam, X) ∈ O →
            fderiv ℝ (fun W : Fin 2 → V =>
              graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W) +
                lam * quarticGraphInteraction j Q U L W) X = 0 → X = b lam := by
  let E := Fin 2 → V
  let F : E → ℝ := fun W =>
    graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W)
  let J : E → ℝ := quarticGraphInteraction j Q U L
  let B := fderiv ℝ (fderiv ℝ F) 0
  let d := fderiv ℝ J 0
  let fst := ContinuousLinearMap.fst ℝ ℝ E
  let snd := ContinuousLinearMap.snd ℝ ℝ E
  let A : (ℝ × E) →L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
    fst.prod (B.comp snd + fst.smulRight d)
  let G : (ℝ × E) → ℝ × (E →L[ℝ] ℝ) := fun p =>
    (p.1, fderiv ℝ F p.2 + p.1 • fderiv ℝ J p.2)
  have hF : ContDiff ℝ 2 F := contDiff_graphFormEnergy j 2
  have hJ : ContDiff ℝ 2 J := contDiff_quarticGraphInteraction j Q U L 2
  have hB := reference_hessian_bijective j
  have hA : Function.Bijective A := by
    constructor
    · intro p q hpq
      have hfirst : p.1 = q.1 :=
        congrArg (fun z : ℝ × (E →L[ℝ] ℝ) => z.1) hpq
      have hsecond : B p.2 + p.1 • d = B q.2 + q.1 • d :=
        congrArg (fun z : ℝ × (E →L[ℝ] ℝ) => z.2) hpq
      rw [hfirst] at hsecond
      exact Prod.ext hfirst (hB.1 (add_right_cancel hsecond))
    · intro q
      obtain ⟨x, hx⟩ := hB.2 (q.2 - q.1 • d)
      refine ⟨(q.1, x), ?_⟩
      apply Prod.ext
      · rfl
      · change B x + q.1 • d = q.2
        rw [hx, sub_add_cancel]
  let ae : (ℝ × E) ≃L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (x := 0)
    (by norm_num)
  have hDJ := (hJ.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (x := 0)
    (by norm_num)
  have hG : HasStrictFDerivAt G (ae : (ℝ × E) →L[ℝ] ℝ × (E →L[ℝ] ℝ)) (0, 0) := by
    have h1 := hDF.comp (0, 0) snd.hasStrictFDerivAt
    have h2 := fst.hasStrictFDerivAt.fun_smul (hDJ.comp (0, 0) snd.hasStrictFDerivAt)
    have h3 := fst.hasStrictFDerivAt.prodMk (h1.add h2)
    simpa only [ae, ContinuousLinearEquiv.coe_ofBijective, fst, snd, G, A, B, d,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, zero_smul, zero_add] using h3
  have hGzero : G (0, 0) = (0, 0) := by
    apply Prod.ext
    · rfl
    · change fderiv ℝ F 0 + (0 : ℝ) • fderiv ℝ J 0 = 0
      rw [zero_smul, add_zero]
      exact fderiv_graphFormEnergy_zero j
  let e0 := hG.toOpenPartialHomeomorph G
  let S : Set (ℝ × E) := {p | ‖p.2‖ < r}
  have hS : IsOpen S := isOpen_lt continuous_snd.norm continuous_const
  let e := e0.restrOpen S hS
  have hsource : (0, 0) ∈ e.source :=
    ⟨hG.mem_toOpenPartialHomeomorph_source, by simpa [S] using hr⟩
  have htarget : (0, 0) ∈ e.target := by
    rw [← hGzero]
    exact e.map_source hsource
  have hinvzero : e.symm (0, 0) = (0, 0) := by
    rw [← hGzero]
    exact e.left_inv hsource
  have hFanalytic : ContDiff ℝ ⊤ F := contDiff_graphFormEnergy j ⊤
  have hJanalytic : ContDiff ℝ ⊤ J := contDiff_quarticGraphInteraction j Q U L ⊤
  have hGanalytic : ContDiff ℝ ⊤ G := by
    exact contDiff_fst.prodMk
      (((hFanalytic.fderiv_right (m := ⊤) le_top).comp contDiff_snd).add
        (contDiff_fst.smul ((hJanalytic.fderiv_right (m := ⊤) le_top).comp contDiff_snd)))
  have hinvanalytic : ContDiffAt ℝ ⊤ e.symm (0, 0) := by
    apply e.contDiffAt_symm htarget (f₀' := ae)
    · simpa only [hinvzero] using hG.hasFDerivAt
    · simpa only [hinvzero] using hGanalytic.contDiffAt
  let b : ℝ → E := fun lam => (e.symm (lam, (0 : E →L[ℝ] ℝ))).2
  have hmap : ContDiffAt ℝ ⊤ (fun lam : ℝ => (lam, (0 : E →L[ℝ] ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp : ContDiffAt ℝ ⊤ (fun lam : ℝ => e.symm (lam, (0 : E →L[ℝ] ℝ))) 0 :=
    hinvanalytic.comp (f := fun lam : ℝ => (lam, (0 : E →L[ℝ] ℝ))) 0 hmap
  have hbanalytic : ContDiffAt ℝ ⊤ b 0 := contDiffAt_snd.comp 0 hcomp
  have hbzero : b 0 = 0 := by simp only [b, hinvzero]
  have henergy : ContDiffAt ℝ ⊤ (fun lam => quarticGraphEnergy j Q U L lam (b lam)) 0 := by
    exact (hFanalytic.contDiffAt.comp 0 hbanalytic).add
      (contDiffAt_id.mul (hJanalytic.contDiffAt.comp 0 hbanalytic))
  let I : Set ℝ := {lam | (lam, (0 : E →L[ℝ] ℝ)) ∈ e.target}
  have hcrit (lam : ℝ) (X : E) :
      fderiv ℝ (fun W => F W + lam * J W) X =
        fderiv ℝ F X + lam • fderiv ℝ J X := by
    rw [fderiv_fun_add (hF.differentiable (by norm_num) X)
      ((hJ.differentiable (by norm_num) X).const_mul lam),
      fderiv_const_mul (hJ.differentiable (by norm_num) X) lam]
  have hbranch (lam : ℝ) (hlam : lam ∈ I) :
      (lam, b lam) ∈ e.source ∧
      fderiv ℝ (fun W => F W + lam * J W) (b lam) = 0 ∧
      ∀ X : E, (lam, X) ∈ e.source →
        fderiv ℝ (fun W => F W + lam * J W) X = 0 → X = b lam := by
    let p := e.symm (lam, (0 : E →L[ℝ] ℝ))
    have hp : p ∈ e.source := e.map_target hlam
    have hgp : G p = (lam, 0) := e.right_inv hlam
    have hpfirst : p.1 = lam := congrArg Prod.fst hgp
    have hpderiv : fderiv ℝ F p.2 + lam • fderiv ℝ J p.2 = 0 := by
      have hh := congrArg Prod.snd hgp
      change fderiv ℝ F p.2 + p.1 • fderiv ℝ J p.2 = 0 at hh
      rwa [hpfirst] at hh
    refine ⟨?_, ?_, ?_⟩
    · change (lam, p.2) ∈ e.source
      simpa only [← hpfirst, Prod.mk.eta] using hp
    · change fderiv ℝ (fun W => F W + lam * J W) p.2 = 0
      rw [hcrit]
      exact hpderiv
    · intro X hX hXcrit
      have hXg : G (lam, X) = (lam, 0) := by
        apply Prod.ext
        · rfl
        · change fderiv ℝ F X + lam • fderiv ℝ J X = 0
          rw [← hcrit]
          exact hXcrit
      have heq : (lam, X) = p := e.injOn hX hp (hXg.trans hgp.symm)
      exact congrArg Prod.snd heq
  have hIopen : IsOpen I :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hstationary : ∀ᶠ lam in 𝓝 (0 : ℝ),
      fderiv ℝ (fun W => F W + lam * J W) (b lam) = 0 := by
    filter_upwards [hIopen.mem_nhds htarget] with lam hlam
    exact (hbranch lam hlam).2.1
  have hresponse := stationary_branch_second_derivative hF hJ
    (hbanalytic.of_le (show (2 : WithTop ℕ∞) ≤ ⊤ from le_top)) hbzero hstationary
  have hsecond : deriv (deriv (fun lam => quarticGraphEnergy j Q U L lam (b lam))) 0 =
      -2 * ∑ i, ‖deriv b 0 i‖ ^ 2 := by
    change deriv (deriv (fun lam => F (b lam) + lam * J (b lam))) 0 = _
    rw [hresponse.2.2, hessian_graphFormEnergy_zero]
    ring
  exact ⟨e.source, e.open_source, hsource, (fun p hp => hp.2), I, hIopen, htarget,
    b, hbanalytic, hbzero, henergy, hresponse.2.1, hsecond, hbranch⟩

/-- Uniform small-coupling existence of a critical point that is the strict
minimum on a common convex form ball. Both existence and Hessian positivity
are conclusions for the displayed nonlinear graph functional. -/
theorem exists_quartic_strict_minimum_on_ball
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : V →L[ℂ] H) (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K) :
    ∃ r lam0 : ℝ, 0 < r ∧ 0 < lam0 ∧
      ∃ b : ℝ → (Fin 2 → V), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun lam => quarticGraphEnergy j Q U L lam (b lam)) 0 ∧
        HasDerivAt (fun lam => quarticGraphEnergy j Q U L lam (b lam))
          (quarticGraphInteraction j Q U L 0) 0 ∧
        deriv (deriv (fun lam => quarticGraphEnergy j Q U L lam (b lam))) 0 =
          -2 * ∑ i, ‖deriv b 0 i‖ ^ 2 ∧
        ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 → ‖b lam‖ < r ∧
        fderiv ℝ (fun W : Fin 2 → V =>
          graphFormEnergy (Matrix.gram ℂ (fun i => j (W i))) (Matrix.gram ℂ W) +
            lam * quarticGraphInteraction j Q U L W) (b lam) = 0 ∧
        ∀ Y : Fin 2 → V, ‖Y‖ < r → b lam ≠ Y →
          graphFormEnergy (Matrix.gram ℂ (fun i => j (b lam i))) (Matrix.gram ℂ (b lam)) +
              lam * quarticGraphInteraction j Q U L (b lam) <
            graphFormEnergy (Matrix.gram ℂ (fun i => j (Y i))) (Matrix.gram ℂ Y) +
              lam * quarticGraphInteraction j Q U L Y := by
  obtain ⟨r, lamH, hr, hlamH, hH⟩ := exists_positive_interacting_hessian_ball j Q U L
  obtain ⟨O, _, _, hOball, I, hI, hIzero, b, hba, hbzero, hE, hfirst, hsecond, hbranch⟩ :=
    exists_unique_quartic_critical_branch j Q U L r hr
  obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hI 0 hIzero
  refine ⟨r, min lamH (d / 2), hr, lt_min hlamH (by positivity), b, hba, hbzero, hE, hfirst, hsecond, ?_⟩
  intro lam hlam hsmall
  have hlamH' : lam ≤ lamH := hsmall.trans (min_le_left _ _)
  have hlamd : lam < d := lt_of_le_of_lt (hsmall.trans (min_le_right _ _)) (by linarith)
  have hlamI : lam ∈ I := hdball (by simpa [Real.dist_eq, abs_of_nonneg hlam] using hlamd)
  let X := b lam
  have hX := hbranch lam hlamI
  have hXball := hOball (lam, X) hX.1
  refine ⟨hXball, hX.2.1, ?_⟩
  intro Y hY hXY
  apply critical_strict_min_of_positive_hessian
    ((contDiff_graphFormEnergy j 2).add
      (contDiff_const.mul (contDiff_quarticGraphInteraction j Q U L 2)))
    (convex_ball (0 : Fin 2 → V) r) ?_
    (by simpa using hXball) hX.2.1 (by simpa using hY) hXY
  intro W hW Z hZ
  have hbound := hH lam hlam hlamH' W (by simpa using hW) Z
  have hnorm := norm_pos_iff.mpr hZ
  have hsum := frame_sup_norm_sq_le Z
  have hspos : 0 < ∑ i, ‖Z i‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hnorm) hsum
  exact lt_of_lt_of_le (by positivity : 0 < (∑ i, ‖Z i‖ ^ 2) / 2) hbound

/-- Global existence and uniqueness over the full infinite-dimensional graph
space for a nonnegative continuous quartic interaction. Competitive graphs
enter the strict-convexity ball by the previously proved form-energy budget;
neither an attained infimum nor a critical point is assumed.

The `CoulombModel` section supplies the actual continuous Coulomb quartic
and its normalization identity. Matching the virtual spectral form space
to the actual one-body ground state remains a separate task. -/
theorem exists_unique_nonnegative_quartic_graph_minimizer
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : V →L[ℂ] H) (Q : K →L[ℝ] K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : (Fin 2 → V) →L[ℝ] K)
    (hQ : ∀ u : K, 0 ≤ Q u u u u) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∃ b : ℝ → (Fin 2 → V), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun lam => quarticGraphEnergy j Q U L lam (b lam)) 0 ∧
        HasDerivAt (fun lam => quarticGraphEnergy j Q U L lam (b lam))
          (quarticGraphInteraction j Q U L 0) 0 ∧
        deriv (deriv (fun lam => quarticGraphEnergy j Q U L lam (b lam))) 0 =
          -2 * ∑ i, ‖deriv b 0 i‖ ^ 2 ∧
        ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧
          (∀ lam : ℝ, quarticGraphEnergy j Q U L lam (b lam) =
            lam * quarticGraphInteraction j Q U L 0 -
              lam ^ 2 * (∑ i, ‖deriv b 0 i‖ ^ 2) + lam ^ 3 * R lam) ∧
        ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
          (∀ Y : Fin 2 → V, quarticGraphEnergy j Q U L lam (b lam) ≤
            quarticGraphEnergy j Q U L lam Y) ∧
          ∀ X : Fin 2 → V, (∀ Y : Fin 2 → V,
            quarticGraphEnergy j Q U L lam X ≤ quarticGraphEnergy j Q U L lam Y) →
            X = b lam := by
  obtain ⟨r, lamL, hr, hlamL, b, hba, hbzero, hE, hfirst, hsecond, hlocal⟩ :=
    exists_quartic_strict_minimum_on_ball j Q U L
  let J := quarticGraphInteraction j Q U L
  let F := quarticGraphEnergy j Q U L
  have hJ (X : Fin 2 → V) : 0 ≤ J X :=
    div_nonneg (hQ (U + L X)) (le_of_lt (graphDenominator_re_pos j X))
  let a := J 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [hJ 0]
  have hden : 0 < 4 * a := by positivity
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let lamB := min lamL (min (g / (4 * a)) (r ^ 2 / (4 * a)))
  have hlamB : 0 < lamB := lt_min hlamL (lt_min (by positivity) (by positivity))
  obtain ⟨R, hR, hfactor⟩ := analytic_cubic_factorization hE.analyticAt
  have hEzero : quarticGraphEnergy j Q U L 0 (b 0) = 0 := by
    rw [hbzero]
    simp only [quarticGraphEnergy, zero_mul, add_zero]
    rw [graphFormEnergy_eq_quotient]
    simp [graphNumerator, formOverlap]
  have hfactor' (lam : ℝ) : quarticGraphEnergy j Q U L lam (b lam) =
      lam * quarticGraphInteraction j Q U L 0 -
        lam ^ 2 * (∑ i, ‖deriv b 0 i‖ ^ 2) + lam ^ 3 * R lam := by
    rw [hfactor, hEzero, hfirst.deriv, hsecond]
    ring
  refine ⟨lamB, hlamB, b, hba, hbzero, hE, hfirst, hsecond,
    R, hR.contDiffAt, hfactor', ?_⟩
  intro lam hlam hsmall
  have hlamL' : lam ≤ lamL := hsmall.trans (min_le_left _ _)
  have hlamg : lam ≤ g / (4 * a) :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlamr : lam ≤ r ^ 2 / (4 * a) :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  let eps := lam * J 0
  have heps0 : 0 ≤ eps := mul_nonneg hlam (hJ 0)
  have hepsa : eps ≤ lam * a := by
    apply mul_le_mul_of_nonneg_left _ hlam
    dsimp [a]
    linarith
  have hepsg : eps ≤ g / 4 := by
    have hh := (le_div_iff₀ hden).mp hlamg
    nlinarith
  have hepsr : eps ≤ r ^ 2 / 4 := by
    have hh := (le_div_iff₀ hden).mp hlamr
    nlinarith
  have hepssmall : eps < g := by linarith
  have hepsratio : eps / g ≤ 1 / 2 := (div_le_iff₀ hg).mpr (by linarith)
  have hweight : 0 < 1 - eps / g := by linarith
  have hepsbound : eps / (1 - eps / g) ≤ 2 * eps := by
    apply (div_le_iff₀ hweight).mpr
    have hh := mul_le_mul_of_nonneg_left hepsratio heps0
    nlinarith
  have hFzero : F lam 0 = eps := by
    change graphFormEnergy (Matrix.gram ℂ (fun i => j ((0 : Fin 2 → V) i)))
      (Matrix.gram ℂ (0 : Fin 2 → V)) + eps = eps
    rw [graphFormEnergy_eq_quotient]
    simp [graphNumerator, formOverlap]
  have hcompetitive (Y : Fin 2 → V) (hY : F lam Y ≤ F lam 0) : ‖Y‖ < r := by
    have hbudget : graphFormEnergy (Matrix.gram ℂ (fun i => j (Y i)))
        (Matrix.gram ℂ Y) ≤ eps := by
      have hnonneg := mul_nonneg hlam (hJ Y)
      rw [hFzero] at hY
      change graphFormEnergy (Matrix.gram ℂ (fun i => j (Y i)))
        (Matrix.gram ℂ Y) + lam * J Y ≤ eps at hY
      linarith
    have hbound := (competitive_hilbert_graph_form_control j Y hg hepssmall hgap hbudget).2.2
    have hsup := frame_sup_norm_sq_le Y
    nlinarith [norm_nonneg Y]
  let X := b lam
  obtain ⟨hX, _, hminimum⟩ := hlocal lam hlam hlamL'
  have hXref : F lam X ≤ F lam 0 := by
    by_cases hXzero : X = 0
    · rw [hXzero]
    · exact (hminimum 0 (by simpa using hr) hXzero).le
  have hstrict (Y : Fin 2 → V) (hXY : X ≠ Y) : F lam X < F lam Y := by
    by_cases hY : F lam Y ≤ F lam 0
    · exact hminimum Y (hcompetitive Y hY) hXY
    · exact lt_of_le_of_lt hXref (lt_of_not_ge hY)
  refine ⟨?_, ?_⟩
  · intro Y
    by_cases hXY : X = Y
    · subst Y
      exact le_rfl
    · exact (hstrict Y hXY).le
  · intro Y hY
    by_contra hYX
    exact not_lt_of_ge (hY X) (hstrict Y (Ne.symm hYX))

end CompleteNonlinear

section PhysicalInteraction

open scoped BigOperators Matrix InnerProductSpace
open Research.HFGlobalCore

/-- The antisymmetric pair transforms by the occupied determinant, for
arbitrary complex spin components. -/
theorem occupied_wedge_rightMul (a b : Fin 2 → ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    frameRightMul a S 0 * frameRightMul b S 1 -
      frameRightMul a S 1 * frameRightMul b S 0 =
      S.det * (a 0 * b 1 - a 1 * b 0) := by
  simp only [frameRightMul, Fin.sum_univ_two, smul_eq_mul, Matrix.det_fin_two]
  ring


/-- Every complex occupied-frame normalizer gives the same determinant
weight. No positive square root or chosen orthonormalizing gauge is needed. -/
theorem normalizing_matrix_det_normSq (j : V →L[ℂ] H) (X : Fin 2 → V)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.conjTranspose * (1 + Matrix.gram ℂ (fun i => j (X i))) * S = 1) :
    Complex.normSq S.det = (graphDenominator j X).re⁻¹ := by
  have hd := congrArg Matrix.det hS
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  rw [← graphDenominator_eq_det] at hd
  change star S.det * graphDenominator j X * S.det = 1 at hd
  have he : graphDenominator j X * (Complex.normSq S.det : ℂ) = 1 := by
    rw [← Complex.mul_conj]
    change graphDenominator j X * (S.det * star S.det) = 1
    calc
      _ = star S.det * graphDenominator j X * S.det := by ring
      _ = 1 := hd
  have hre := congrArg Complex.re he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.one_re] at hre
  rw [inv_eq_one_div]
  apply (eq_div_iff (ne_of_gt (graphDenominator_re_pos j X))).mpr
  linarith


namespace CoulombModel

noncomputable section
open Research.HFCoulombInteraction Research.HFSobolev MeasureTheory

/-- Right multiplication of the occupied orbitals, preserving all complex
spin components in the actual full spatial H¹ domain. -/
def mixedFrame (A : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) : SpinFrame :=
  fun iσ => S 0 iσ.1 • A (0, iσ.2) + S 1 iσ.1 • A (1, iσ.2)

abbrev PhysicalSpin := PiLp 2 (fun _ : Fin 2 => Physical (Fin 3))

def occupiedOrbitals (A : SpinFrame) : Fin 2 → PhysicalSpin :=
  fun i => WithLp.toLp 2 (fun σ => physical (Fin 3) (A (i, σ)))

def occupiedGram (A : SpinFrame) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.gram ℂ (occupiedOrbitals A)

private theorem occupiedOrbitals_mixedFrame (A : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    occupiedOrbitals (mixedFrame A S) = frameRightMul (occupiedOrbitals A) S := by
  funext i
  ext σ
  simp [occupiedOrbitals, mixedFrame, frameRightMul, Fin.sum_univ_two]

/-- The actual L² spin Gram matrix transforms by occupied congruence. -/
theorem occupiedGram_mixedFrame (A : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    occupiedGram (mixedFrame A S) = S.conjTranspose * occupiedGram A * S := by
  unfold occupiedGram
  rw [occupiedOrbitals_mixedFrame]
  ext i k
  simp only [Matrix.gram_apply, frameRightMul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [starRingEnd_apply]
  ring

private theorem orbital_mixedFrame_ae (A : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (iσ : Fin 2 × Fin 2) :
    orbital (mixedFrame A S iσ) =ᵐ[volume] fun x =>
      S 0 iσ.1 * orbital (A (0, iσ.2)) x + S 1 iσ.1 * orbital (A (1, iσ.2)) x := by
  have h0 := Lp.coeFn_smul (S 0 iσ.1) (physical (Fin 3) (A (0, iσ.2)))
  have h1 := Lp.coeFn_smul (S 1 iσ.1) (physical (Fin 3) (A (1, iσ.2)))
  have ha := Lp.coeFn_add (S 0 iσ.1 • physical (Fin 3) (A (0, iσ.2)))
    (S 1 iσ.1 • physical (Fin 3) (A (1, iσ.2)))
  filter_upwards [h0, h1, ha] with x hx0 hx1 hxa
  simpa only [mixedFrame, orbital, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hx0, hx1] using hxa

private theorem orbital_mixedFrame_product (A : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (iσ : Fin 2 × Fin 2) :
    ∀ᵐ p : Position × Position ∂(volume.prod volume),
      orbital (mixedFrame A S iσ) p.1 =
        S 0 iσ.1 * orbital (A (0, iσ.2)) p.1 + S 1 iσ.1 * orbital (A (1, iσ.2)) p.1 ∧
      orbital (mixedFrame A S iσ) p.2 =
        S 0 iσ.1 * orbital (A (0, iσ.2)) p.2 + S 1 iσ.1 * orbital (A (1, iσ.2)) p.2 := by
  have h := orbital_mixedFrame_ae A S iσ
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp h,
     (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp h] with p hp hq
  exact ⟨hp, hq⟩

private theorem exchangeDensity_mixedFrame (A : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Fin 2) :
    exchangeDensity 0 (mixedFrame A S (0, σ)) (mixedFrame A S (1, σ))
        (mixedFrame A S (0, τ)) (mixedFrame A S (1, τ)) =ᵐ[volume.prod volume]
      fun p => Complex.normSq S.det * exchangeDensity 0
        (A (0, σ)) (A (1, σ)) (A (0, τ)) (A (1, τ)) p := by
  filter_upwards [orbital_mixedFrame_product A S (0, σ),
    orbital_mixedFrame_product A S (1, σ), orbital_mixedFrame_product A S (0, τ),
    orbital_mixedFrame_product A S (1, τ)] with p h0σ h1σ h0τ h1τ
  have hw : orbital (mixedFrame A S (0, σ)) p.1 * orbital (mixedFrame A S (1, τ)) p.2 -
      orbital (mixedFrame A S (1, σ)) p.1 * orbital (mixedFrame A S (0, τ)) p.2 =
      S.det * (orbital (A (0, σ)) p.1 * orbital (A (1, τ)) p.2 -
        orbital (A (1, σ)) p.1 * orbital (A (0, τ)) p.2) := by
    rw [h0σ.1, h1τ.2, h1σ.1, h0τ.2, Matrix.det_fin_two]
    ring
  unfold exchangeDensity
  rw [hw, norm_mul, mul_pow, Complex.normSq_eq_norm_sq]
  ring

/-- Covariance of the actual Coulomb integral under every complex occupied
frame change. Representatives are related only almost everywhere. -/
theorem physicalQuartic_mixedFrame (A : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    physicalQuartic (mixedFrame A S) (mixedFrame A S) (mixedFrame A S) (mixedFrame A S) =
      Complex.normSq S.det * physicalQuartic A A A A := by
  have hi (σ τ : Fin 2) :
      (∫ p, exchangeDensity 0 (mixedFrame A S (0, σ)) (mixedFrame A S (1, σ))
        (mixedFrame A S (0, τ)) (mixedFrame A S (1, τ)) p ∂(volume.prod volume)) =
        Complex.normSq S.det * ∫ p, exchangeDensity 0
          (A (0, σ)) (A (1, σ)) (A (0, τ)) (A (1, τ)) p ∂(volume.prod volume) := by
    rw [integral_congr_ae (exchangeDensity_mixedFrame A S σ τ)]
    exact integral_const_mul _ _
  have hcalc : (1 / 2 : ℝ) * (∑ σ : Fin 2, ∑ τ : Fin 2,
      ∫ p, exchangeDensity 0 (mixedFrame A S (0, σ)) (mixedFrame A S (1, σ))
        (mixedFrame A S (0, τ)) (mixedFrame A S (1, τ)) p ∂(volume.prod volume)) =
      Complex.normSq S.det * ((1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ p, exchangeDensity 0 (A (0, σ)) (A (1, σ)) (A (0, τ)) (A (1, τ)) p
          ∂(volume.prod volume)) := by
    simp_rw [hi, ← Finset.mul_sum]
    ring
  exact (physicalQuartic_integral (mixedFrame A S)).trans
    (hcalc.trans (congrArg (fun t : ℝ => Complex.normSq S.det * t)
      (physicalQuartic_integral A)).symm)

/-- Exact Gram-determinant quotient for the true Coulomb interaction after
an arbitrary complex normalizing occupied-frame change. -/
theorem physicalQuartic_normalization_weight
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →L[ℂ] H) (X : Fin 2 → V) (A : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.conjTranspose * (1 + Matrix.gram ℂ (fun i => j (X i))) * S = 1) :
    physicalQuartic (mixedFrame A S) (mixedFrame A S) (mixedFrame A S) (mixedFrame A S) =
      physicalQuartic A A A A / (graphDenominator j X).re := by
  calc
    _ = Complex.normSq S.det * physicalQuartic A A A A := physicalQuartic_mixedFrame A S
    _ = (graphDenominator j X).re⁻¹ * physicalQuartic A A A A :=
      congrArg (fun t : ℝ => t * physicalQuartic A A A A)
        (normalizing_matrix_det_normSq j X S hS)
    _ = _ := (mul_comm ((graphDenominator j X).re⁻¹) (physicalQuartic A A A A)).trans
      (div_eq_mul_inv (physicalQuartic A A A A) (graphDenominator j X).re).symm

/-- If the physical affine orbitals have the graph Gram matrix, every
normalizing matrix gives an orthonormal L² spin frame and exactly the actual
Coulomb interaction used in the nonlinear graph functional. -/
theorem actual_graph_interaction_identity
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ V]
    (j : V →L[ℂ] H) (U : SpinFrame) (L : (Fin 2 → V) →L[ℝ] SpinFrame)
    (X : Fin 2 → V) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hgram : occupiedGram (U + L X) = 1 + Matrix.gram ℂ (fun i => j (X i)))
    (hS : S.conjTranspose * occupiedGram (U + L X) * S = 1) :
    occupiedGram (mixedFrame (U + L X) S) = 1 ∧
      physicalQuartic (mixedFrame (U + L X) S) (mixedFrame (U + L X) S)
        (mixedFrame (U + L X) S) (mixedFrame (U + L X) S) =
          quarticGraphInteraction j physicalQuartic U L X := by
  constructor
  · rw [occupiedGram_mixedFrame]
    exact hS
  · exact physicalQuartic_normalization_weight j X (U + L X) S (by rwa [← hgram])

section CompleteCoulomb
variable [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

/-- The actual continuum Coulomb quartic now supplies both the interaction
and its nonnegativity, including arbitrary complex spin mixing. The remaining
one-body data are the form-space embedding, its gap, and the affine reference
frame; no abstract interaction, local minimizer, Hessian, or energy expansion
is an input. -/
theorem exists_unique_coulomb_graph_minimizer
    (j : V →L[ℂ] H)
    (U : SpinFrame) (L : (Fin 2 → V) →L[ℝ] SpinFrame)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∃ b : ℝ → (Fin 2 → V), ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun lam => quarticGraphEnergy j physicalQuartic U L lam (b lam)) 0 ∧
        HasDerivAt (fun lam => quarticGraphEnergy j physicalQuartic U L lam (b lam))
          (quarticGraphInteraction j physicalQuartic U L 0) 0 ∧
        deriv (deriv (fun lam => quarticGraphEnergy j physicalQuartic U L lam (b lam))) 0 =
          -2 * ∑ i, ‖deriv b 0 i‖ ^ 2 ∧
        ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧
          (∀ lam : ℝ, quarticGraphEnergy j physicalQuartic U L lam (b lam) =
            lam * quarticGraphInteraction j physicalQuartic U L 0 -
              lam ^ 2 * (∑ i, ‖deriv b 0 i‖ ^ 2) + lam ^ 3 * R lam) ∧
        ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
          (∀ Y : Fin 2 → V, quarticGraphEnergy j physicalQuartic U L lam (b lam) ≤
            quarticGraphEnergy j physicalQuartic U L lam Y) ∧
          ∀ X : Fin 2 → V, (∀ Y : Fin 2 → V,
            quarticGraphEnergy j physicalQuartic U L lam X ≤ quarticGraphEnergy j physicalQuartic U L lam Y) →
            X = b lam := by
  exact exists_unique_nonnegative_quartic_graph_minimizer j physicalQuartic U L
    physicalQuartic_nonneg hg hgap

end CompleteCoulomb

end
end CoulombModel

end PhysicalInteraction

end Research.HFNonlinear
