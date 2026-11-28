import Research.HFTwoElectronForms
import Research.HFPhysicalClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Finite-kinetic Slater determinants have genuine H¹ orbitals

The partial contraction is an actual L² adjoint of multiplication on the
product Lebesgue space. Distributional derivatives commute with it by
compact smooth tensor tests and distributional separation, without requiring
the contracted L² orbital to have any derivative in advance.
-/

noncomputable section

namespace Research.HFSlaterDomain

open MeasureTheory Filter Research.HFSobolev Research.HFDilation Research.HFTwoElectronForms
open scoped Topology ENNReal ContDiff InnerProductSpace BigOperators

abbrev OneL2 := Research.HFSobolev.Physical (Fin 3)
abbrev TwoL2 := Research.HFSobolev.Physical Coord

private theorem position_join_zero (p : Position × Position) :
    position (joinPositions p) 0 = p.1 := congrArg Prod.fst (split_joinPositions p)

private theorem position_join_one (p : Position × Position) :
    position (joinPositions p) 1 = p.2 := congrArg Prod.snd (split_joinPositions p)

private theorem position_ae_eq {f g : Position → ℂ} (h : f =ᵐ[volume] g) (i : Fin 2) :
    (fun x : Configuration => f (position x i)) =ᵐ[volume]
      fun x => g (position x i) := by
  fin_cases i
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)

private theorem tensor_memLp (f g : OneL2) :
    MemLp (fun x : Configuration => f (position x 0) * g (position x 1)) 2 volume := by
  have hm : AEStronglyMeasurable (fun p : Position × Position => f p.1 * g p.2)
      (volume.prod volume) :=
    (Lp.memLp f).aestronglyMeasurable.comp_fst.mul (Lp.memLp g).aestronglyMeasurable.comp_snd
  have hi : Integrable (fun p : Position × Position => ‖f p.1 * g p.2‖ ^ 2)
      (volume.prod volume) := by
    simpa only [norm_mul, mul_pow] using
      ((Lp.memLp f).integrable_norm_pow (by norm_num)).mul_prod
        ((Lp.memLp g).integrable_norm_pow (by norm_num))
  exact ((memLp_two_iff_integrable_sq_norm hm).mpr hi).comp_measurePreserving split_measurePreserving

/-- Actual product wavefunctions in six-dimensional Lebesgue L². -/
def tensor (f g : OneL2) : TwoL2 :=
  (tensor_memLp f g).toLp (fun x : Configuration => f (position x 0) * g (position x 1))

theorem tensor_ae (f g : OneL2) : tensor f g =ᵐ[volume]
    fun x : Configuration => f (position x 0) * g (position x 1) :=
  (tensor_memLp f g).coeFn_toLp

theorem tensor_inner (f g a b : OneL2) :
    ⟪tensor f g, tensor a b⟫_ℂ = ⟪f, a⟫_ℂ * ⟪g, b⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x : Configuration,
        ⟪f (position x 0) * g (position x 1), a (position x 0) * b (position x 1)⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [tensor_ae f g, tensor_ae a b] with x hx hy
      rw [hx, hy]
    _ = ∫ p : Position × Position, ⟪f p.1 * g p.2, a p.1 * b p.2⟫_ℂ
        ∂(volume.prod volume) := by
      rw [← integral_split]
      simp only [position_join_zero, position_join_one]
    _ = ∫ p : Position × Position, ⟪f p.1, a p.1⟫_ℂ * ⟪g p.2, b p.2⟫_ℂ
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = _ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      exact integral_prod_mul (fun x : Position => ⟪f x, a x⟫_ℂ)
        (fun y : Position => ⟪g y, b y⟫_ℂ)

theorem tensor_norm (f g : OneL2) : ‖tensor f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have h := congrArg Complex.re (tensor_inner f g f g)
  have hsq : ‖tensor f g‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re, Complex.mul_im] using h
  nlinarith [hsq]

theorem tensor_add_left (f a g : OneL2) : tensor (f + a) g = tensor f g + tensor a g := by
  apply Lp.ext
  filter_upwards [tensor_ae (f + a) g, tensor_ae f g, tensor_ae a g,
    position_ae_eq (Lp.coeFn_add f a) 0, Lp.coeFn_add (tensor f g) (tensor a g)]
      with x hfa hf ha hs ht
  simp only [Pi.add_apply] at hs ht
  rw [hfa, ht, hf, ha, hs]
  exact add_mul _ _ _

theorem tensor_smul_left (c : ℂ) (f g : OneL2) : tensor (c • f) g = c • tensor f g := by
  apply Lp.ext
  filter_upwards [tensor_ae (c • f) g, tensor_ae f g,
    position_ae_eq (Lp.coeFn_smul c f) 0, Lp.coeFn_smul c (tensor f g)]
      with x hc hf hs ht
  simp only [Pi.smul_apply] at hs ht
  rw [hc, ht, hf, hs]
  simp only [smul_eq_mul]
  ring

theorem tensor_add_right (f g b : OneL2) : tensor f (g + b) = tensor f g + tensor f b := by
  apply Lp.ext
  filter_upwards [tensor_ae f (g + b), tensor_ae f g, tensor_ae f b,
    position_ae_eq (Lp.coeFn_add g b) 1, Lp.coeFn_add (tensor f g) (tensor f b)]
      with x hgb hg hb hs ht
  simp only [Pi.add_apply] at hs ht
  rw [hgb, ht, hg, hb, hs]
  exact mul_add _ _ _

theorem tensor_smul_right (c : ℂ) (f g : OneL2) : tensor f (c • g) = c • tensor f g := by
  apply Lp.ext
  filter_upwards [tensor_ae f (c • g), tensor_ae f g,
    position_ae_eq (Lp.coeFn_smul c g) 1, Lp.coeFn_smul c (tensor f g)]
      with x hc hf hs ht
  simp only [Pi.smul_apply] at hs ht
  rw [hc, ht, hf, hs]
  simp only [smul_eq_mul]
  ring

/-- Multiplication by a fixed arbitrary L² factor is bounded into actual R⁶ L². -/
def tensorRight (g : OneL2) : OneL2 →L[ℂ] TwoL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => tensor f g
      map_add' := fun f a => tensor_add_left f a g
      map_smul' := fun c f => tensor_smul_left c f g }
    ‖g‖ (fun f => by
      change ‖tensor f g‖ ≤ ‖g‖ * ‖f‖
      rw [tensor_norm]; exact le_of_eq (mul_comm _ _))

def tensorLeft (f : OneL2) : OneL2 →L[ℂ] TwoL2 :=
  LinearMap.mkContinuous
    { toFun := fun g => tensor f g
      map_add' := fun g b => tensor_add_right f g b
      map_smul' := fun c g => tensor_smul_right c f g }
    ‖f‖ (fun g => by
      change ‖tensor f g‖ ≤ ‖f‖ * ‖g‖
      rw [tensor_norm])

/-- The genuine Hilbert-space partial contraction with the second L² factor. -/
def contractRight (g : OneL2) : TwoL2 →L[ℂ] OneL2 := (tensorRight g).adjoint

def contractLeft (f : OneL2) : TwoL2 →L[ℂ] OneL2 := (tensorLeft f).adjoint

theorem contractRight_tensor (g a b : OneL2) :
    contractRight g (tensor a b) = ⟪g, b⟫_ℂ • a := by
  apply ext_inner_left ℂ
  intro f
  rw [inner_smul_right]
  change ⟪f, (tensorRight g).adjoint (tensor a b)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (tensor_inner f g a b).trans (mul_comm _ _)


private def tensorTest (φ ψ : Position → ℝ) (x : Configuration) : ℝ :=
  φ (position x 0) * ψ (position x 1)

private theorem tensorTest_contDiff {φ ψ : Position → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (tensorTest φ ψ) :=
  ((hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)).comp splitEquiv.contDiff

private theorem tensorTest_compact {φ ψ : Position → ℝ}
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (tensorTest φ ψ) := by
  have hprod : HasCompactSupport (fun p : Position × Position => φ p.1 * ψ p.2) := by
    apply HasCompactSupport.intro (hφ.isCompact.prod hψ.isCompact)
    intro p hp
    by_cases hpx : p.1 ∈ tsupport φ
    · have hpy : p.2 ∉ tsupport ψ := fun h => hp ⟨hpx, h⟩
      rw [image_eq_zero_of_notMem_tsupport hpy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hpx, zero_mul]
  exact hprod.comp_homeomorph splitEquiv.toHomeomorph

private def firstProjection : Configuration →L[ℝ] Position :=
  (ContinuousLinearMap.fst ℝ Position Position).comp splitEquiv.toContinuousLinearMap

private def secondProjection : Configuration →L[ℝ] Position :=
  (ContinuousLinearMap.snd ℝ Position Position).comp splitEquiv.toContinuousLinearMap

private theorem firstProjection_coordinate (i : Fin 3) :
    firstProjection (coordinate Coord (0, i)) = coordinate (Fin 3) i := by
  ext j
  simp [firstProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]

private theorem secondProjection_coordinate (i : Fin 3) :
    secondProjection (coordinate Coord (0, i)) = 0 := by
  ext j
  simp [secondProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]

private theorem tensorTest_derivative {φ ψ : Position → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) (x : Configuration) :
    testDerivative Coord (tensorTest φ ψ) (0, i) x =
      testDerivative (Fin 3) φ i (position x 0) * ψ (position x 1) := by
  have hφd := ((hφ.differentiable (by simp)) (firstProjection x)).hasFDerivAt.comp x
    firstProjection.hasFDerivAt
  have hψd := ((hψ.differentiable (by simp)) (secondProjection x)).hasFDerivAt.comp x
    secondProjection.hasFDerivAt
  have hd := (hφd.mul hψd).fderiv
  change fderiv ℝ ((φ ∘ firstProjection) * (ψ ∘ secondProjection)) x
    (coordinate Coord (0, i)) = _
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, firstProjection_coordinate, secondProjection_coordinate,
    map_zero, smul_eq_mul, mul_zero, zero_add]
  change ψ (position x 1) * testDerivative (Fin 3) φ i (position x 0) = _
  ring

private theorem inner_tensor_realTest (φ ψ : Position → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) (u : TwoL2) :
    ⟪tensor (realTestLp (Fin 3) φ hφ hcφ) (realTestLp (Fin 3) ψ hψ hcψ), u⟫_ℂ =
      ∫ x, tensorTest φ ψ x • u x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensor_ae (realTestLp (Fin 3) φ hφ hcφ) (realTestLp (Fin 3) ψ hψ hcψ),
    position_ae_eq (realTestLp_coe (Fin 3) φ hφ hcφ) 0,
    position_ae_eq (realTestLp_coe (Fin 3) ψ hψ hcψ) 1] with x ht hx hy
  rw [ht, hx, hy]
  simp [tensorTest, RCLike.inner_apply, Complex.real_smul, mul_assoc, mul_comm]

private theorem oneL2_eq_zero_of_tests (u : OneL2)
    (h : ∀ φ : Position → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, ∀ hc : HasCompactSupport φ,
      ⟪realTestLp (Fin 3) φ hφ.continuous hc, u⟫_ℂ = 0) : u = 0 := by
  apply Lp.ext
  have he : u =ᵐ[volume] fun _ => (0 : ℂ) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp u).locallyIntegrable (by norm_num))
    intro φ hφ hc
    rw [← realTestLp_inner]
    exact h φ hφ hc
  exact he.trans (Lp.coeFn_zero ℂ 2 volume).symm

set_option maxHeartbeats 1200000 in
/-- Partial L² contraction commutes with actual weak derivatives in the
uncontracted spatial variable. The contracting factor is only L². -/
theorem contractRight_hasWeakGradient (u : TwoL2) (Du : Coord → TwoL2)
    (hw : HasWeakGradient Coord u (fun i => Du i)) (g : OneL2) :
    HasWeakGradient (Fin 3) (contractRight g u)
      (fun i => contractRight g (Du (0, i))) := by
  intro φ hφ hc i
  let φT : TestFunction (Fin 3) := ⟨φ, hφ, hc⟩
  let F := realTestLp (Fin 3) φ hφ.continuous hc
  let Fd := realTestLp (Fin 3) (testDerivative (Fin 3) φ i)
    (partial_continuous (Fin 3) φT i) (partial_hasCompactSupport (Fin 3) φT i)
  have hz : contractLeft Fd u + contractLeft F (Du (0, i)) = 0 := by
    apply oneL2_eq_zero_of_tests
    intro ψ hψ hcψ
    rw [inner_add_right]
    change ⟪realTestLp (Fin 3) ψ hψ.continuous hcψ, (tensorLeft Fd).adjoint u⟫_ℂ +
      ⟪realTestLp (Fin 3) ψ hψ.continuous hcψ, (tensorLeft F).adjoint (Du (0, i))⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪tensor Fd (realTestLp (Fin 3) ψ hψ.continuous hcψ), u⟫_ℂ +
      ⟪tensor F (realTestLp (Fin 3) ψ hψ.continuous hcψ), Du (0, i)⟫_ℂ = 0
    rw [inner_tensor_realTest, inner_tensor_realTest]
    have he := hw (tensorTest φ ψ) (tensorTest_contDiff hφ hψ) (tensorTest_compact hc hcψ) (0, i)
    have heq : (fun x => testDerivative Coord (tensorTest φ ψ) (0, i) x • u x) =
        (fun x => tensorTest (testDerivative (Fin 3) φ i) ψ x • u x) := by
      funext x
      rw [tensorTest_derivative hφ hψ]
      rfl
    rw [heq] at he
    exact add_eq_zero_iff_eq_neg.mpr he
  have hh := congrArg (fun z : OneL2 => ⟪g, z⟫_ℂ) hz
  simp only [inner_add_right, inner_zero_right] at hh
  change ⟪g, (tensorLeft Fd).adjoint u⟫_ℂ +
      ⟪g, (tensorLeft F).adjoint (Du (0, i))⟫_ℂ = 0 at hh
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at hh
  rw [← realTestLp_inner (Fin 3) _ (partial_continuous (Fin 3) φT i)
      (partial_hasCompactSupport (Fin 3) φT i),
    ← realTestLp_inner (Fin 3) φ hφ.continuous hc]
  change ⟪Fd, (tensorRight g).adjoint u⟫_ℂ = -⟪F, (tensorRight g).adjoint (Du (0, i))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  exact eq_neg_of_add_eq_zero_left hh

/-- The contraction of every genuine six-dimensional H¹ state is a genuine
three-dimensional H¹ function, without any derivative assumption on g. -/
def contractRightDomain (g : OneL2) (u : FormDomain Coord) : FormDomain (Fin 3) :=
  ofWeakGradient (Fin 3) (contractRight g (physical Coord u))
    (fun i => contractRight g (gradient Coord (0, i) u))
    (Lp.memLp _) (fun _ => Lp.memLp _)
    (contractRight_hasWeakGradient (physical Coord u) (fun i => gradient Coord i u)
      (formDomain_hasWeakGradient Coord u) g)

theorem contractRightDomain_physical (g : OneL2) (u : FormDomain Coord) :
    physical (Fin 3) (contractRightDomain g u) = contractRight g (physical Coord u) := by
  change (Lp.memLp (contractRight g (physical Coord u))).toLp _ = _
  exact Lp.toLp_coeFn _ _

theorem contractRightDomain_gradient (g : OneL2) (u : FormDomain Coord) (i : Fin 3) :
    gradient (Fin 3) i (contractRightDomain g u) = contractRight g (gradient Coord (0, i) u) := by
  change (Lp.memLp (contractRight g (gradient Coord (0, i) u))).toLp _ = _
  exact Lp.toLp_coeFn _ _


/-- The four actual L² spin components of a normalized two-orbital wedge. -/
def slaterLp (f g : Fin 2 → OneL2) (στ : Fin 2 × Fin 2) : TwoL2 :=
  (Real.sqrt 2 : ℂ)⁻¹ • (tensor (f στ.1) (g στ.2) - tensor (g στ.1) (f στ.2))

private theorem sqrt_two_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

/-- Contracting an actual H¹ wedge gives an actual H¹ orbital candidate. -/
def factorExtraction (w : Fin 2 → OneL2) (U : (Fin 2 × Fin 2) → FormDomain Coord)
    (σ : Fin 2) : FormDomain (Fin 3) :=
  (Real.sqrt 2 : ℂ) • ∑ τ : Fin 2, contractRightDomain (w τ) (U (σ, τ))

theorem factorExtraction_physical (f g w : Fin 2 → OneL2)
    (U : (Fin 2 × Fin 2) → FormDomain Coord)
    (hU : ∀ στ, physical Coord (U στ) = slaterLp f g στ) (σ : Fin 2) :
    physical (Fin 3) (factorExtraction w U σ) =
      (∑ τ, ⟪w τ, g τ⟫_ℂ) • f σ - (∑ τ, ⟪w τ, f τ⟫_ℂ) • g σ := by
  simp only [factorExtraction, map_smul, map_sum, contractRightDomain_physical,
    hU, slaterLp, map_sub, contractRight_tensor]
  rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ sqrt_two_complex_ne_zero, one_smul,
    Finset.sum_sub_distrib, Finset.sum_smul, Finset.sum_smul]

/-- Actual componentwise H¹ recovery from an orthonormal complex L² wedge.
No derivative of either original orbital is an assumption. -/
theorem slaterLp_factors_in_formDomain (f g : Fin 2 → OneL2)
    (hf : (∑ σ, ⟪f σ, f σ⟫_ℂ) = 1)
    (hg : (∑ σ, ⟪g σ, g σ⟫_ℂ) = 1)
    (hfg : (∑ σ, ⟪f σ, g σ⟫_ℂ) = 0)
    (U : (Fin 2 × Fin 2) → FormDomain Coord)
    (hU : ∀ στ, physical Coord (U στ) = slaterLp f g στ) :
    ∃ F G : Fin 2 → FormDomain (Fin 3),
      (∀ σ, physical (Fin 3) (F σ) = f σ) ∧ (∀ σ, physical (Fin 3) (G σ) = g σ) := by
  have hgf : (∑ σ, ⟪g σ, f σ⟫_ℂ) = 0 := by
    have h := congrArg (starRingEnd ℂ) hfg
    simpa only [map_sum, inner_conj_symm, map_zero] using h
  refine ⟨factorExtraction g U, fun σ => -factorExtraction f U σ, ?_, ?_⟩
  · intro σ
    rw [factorExtraction_physical f g g U hU σ, hg, hgf, one_smul, zero_smul, sub_zero]
  · intro σ
    rw [map_neg, factorExtraction_physical f g f U hU σ, hfg, hf,
      zero_smul, one_smul, zero_sub, neg_neg]

open Research.HFPhysicalClass

/-- The actual L² equivalence class of one physical spin component. -/
def componentLp (φ : Position → Spinor) (hφ : MemLp φ 2 volume) (σ : Fin 2) : OneL2 :=
  (hφ.continuousLinearMap_comp (spinProjection σ)).toLp (fun x => φ x σ)

theorem componentLp_ae (φ : Position → Spinor) (hφ : MemLp φ 2 volume) (σ : Fin 2) :
    componentLp φ hφ σ =ᵐ[volume] fun x => φ x σ :=
  MemLp.coeFn_toLp _

theorem orbitalOverlap_components (φ χ : Position → Spinor)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume) :
    (∑ σ : Fin 2, ⟪componentLp φ hφ σ, componentLp χ hχ σ⟫_ℂ) = orbitalOverlap φ χ := by
  have heq (σ : Fin 2) :
      (fun x => ⟪componentLp φ hφ σ x, componentLp χ hχ σ x⟫_ℂ) =ᵐ[volume]
        fun x => ⟪φ x σ, χ x σ⟫_ℂ := by
    filter_upwards [componentLp_ae φ hφ σ, componentLp_ae χ hχ σ] with x hx hy
    rw [hx, hy]
  have hi (σ : Fin 2) : Integrable (fun x => ⟪φ x σ, χ x σ⟫_ℂ) volume :=
    (MeasureTheory.L2.integrable_inner (componentLp φ hφ σ) (componentLp χ hχ σ)).congr (heq σ)
  unfold orbitalOverlap
  simp_rw [PiLp.inner_apply]
  rw [integral_finset_sum Finset.univ (fun σ _ => hi σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (heq σ)

private theorem slaterLp_components_ae (φ χ : Position → Spinor)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume) (στ : Fin 2 × Fin 2) :
    slaterLp (componentLp φ hφ) (componentLp χ hχ) στ =ᵐ[volume]
      fun x => slater φ χ x στ := by
  let f := componentLp φ hφ
  let g := componentLp χ hχ
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ)⁻¹
      (tensor (f στ.1) (g στ.2) - tensor (g στ.1) (f στ.2)),
    Lp.coeFn_sub (tensor (f στ.1) (g στ.2)) (tensor (g στ.1) (f στ.2)),
    tensor_ae (f στ.1) (g στ.2), tensor_ae (g στ.1) (f στ.2),
    position_ae_eq (componentLp_ae φ hφ στ.1) 0,
    position_ae_eq (componentLp_ae χ hχ στ.2) 1,
    position_ae_eq (componentLp_ae χ hχ στ.1) 0,
    position_ae_eq (componentLp_ae φ hφ στ.2) 1] with x hc hs ht₁ ht₂ hf₀ hg₁ hg₀ hf₁
  change ((Real.sqrt 2 : ℂ)⁻¹ • (tensor (f στ.1) (g στ.2) - tensor (g στ.1) (f στ.2))) x = _
  simp only [Pi.smul_apply, Pi.sub_apply] at hc hs
  rw [hc, hs, ht₁, ht₂]
  change (Real.sqrt 2 : ℂ)⁻¹ •
      (componentLp φ hφ στ.1 (position x 0) * componentLp χ hχ στ.2 (position x 1) -
        componentLp χ hχ στ.1 (position x 0) * componentLp φ hφ στ.2 (position x 1)) = _
  rw [hf₀, hg₁, hg₀, hf₁]
  rfl

/-- The hard implication of the physical finite-energy determinant-domain
lemma: every original complex spin orbital of a finite-kinetic orthonormal
Slater determinant has an actual full weak-H¹ representative in each spin
component. The result covers arbitrary noncollinear complex spinors. -/
theorem slater_orbitals_have_H1_representatives
    (φ χ : Position → Spinor) (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume)
    (hnφ : orbitalOverlap φ φ = 1) (hnχ : orbitalOverlap χ χ = 1)
    (ho : orbitalOverlap φ χ = 0)
    {u : Configuration → PairSpin} {Du : Coord → Configuration → PairSpin}
    (hu : WeakH1 u Du) (hslater : u =ᵐ[volume] slater φ χ) :
    ∃ F G : Fin 2 → FormDomain (Fin 3),
      (∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ) ∧
      (∀ σ, physical (Fin 3) (G σ) =ᵐ[volume] fun x => χ x σ) := by
  let U : (Fin 2 × Fin 2) → FormDomain Coord := spinComponentDomain hu
  have hU (στ : Fin 2 × Fin 2) : physical Coord (U στ) =
      slaterLp (componentLp φ hφ) (componentLp χ hχ) στ := by
    apply Lp.ext
    exact (spinComponentDomain_physical hu στ).trans
      ((hslater.fun_comp (fun v : PairSpin => v στ)).trans
        (slaterLp_components_ae φ χ hφ hχ στ).symm)
  obtain ⟨F, G, hF, hG⟩ := slaterLp_factors_in_formDomain
    (componentLp φ hφ) (componentLp χ hχ)
    ((orbitalOverlap_components φ φ hφ hφ).trans hnφ)
    ((orbitalOverlap_components χ χ hχ hχ).trans hnχ)
    ((orbitalOverlap_components φ χ hφ hχ).trans ho) U hU
  refine ⟨F, G, ?_, ?_⟩
  · intro σ
    rw [hF σ]
    exact componentLp_ae φ hφ σ
  · intro σ
    rw [hG σ]
    exact componentLp_ae χ hχ σ

end Research.HFSlaterDomain
