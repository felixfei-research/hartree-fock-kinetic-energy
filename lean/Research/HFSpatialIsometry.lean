import Research.HFTranslation
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Genuine Euclidean spatial actions on the complete weak H¹ domain

The spatial map is an arbitrary real Euclidean isometry. Pullback is
constructed on full distributional Sobolev functions, including all weak
derivatives, rather than assumed as an action on an abstract form domain.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFSpatialIsometry

open MeasureTheory Set Filter
open Research.HFSobolev
open scoped Topology InnerProductSpace BigOperators ContDiff

variable (ι : Type*) [Fintype ι]

theorem coordinate_expansion (v : Space ι) : (∑ i, v i • coordinate ι i) = v := by
  classical
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, coordinate] using
    (EuclideanSpace.basisFun ι ℝ).sum_repr v

theorem derivative_expansion (φ : Space ι → ℝ) (x v : Space ι) :
    fderiv ℝ φ x v = ∑ i, v i * testDerivative ι φ i x := by
  calc
    _ = fderiv ℝ φ x (∑ i, v i • coordinate ι i) :=
      congrArg (fderiv ℝ φ x) (coordinate_expansion ι v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, testDerivative]

/-- The distributional identity in every actual Euclidean direction. -/
theorem directional_distribution_equation (u : FormDomain ι) (φ : Space ι → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Space ι) :
    (∫ x, fderiv ℝ φ x v • physical ι u x) =
      -∫ x, φ x • (∑ i, v i • gradient ι i u x) := by
  classical
  have hl (i : ι) : Integrable (fun x => v i • (testDerivative ι φ i x • physical ι u x)) volume :=
    (partial_test_pairing_integrable ι (physical ι u) ⟨φ, hφ, hc⟩ i).smul (v i)
  have hr (i : ι) : Integrable (fun x => v i • (φ x • gradient ι i u x)) volume :=
    (test_pairing_integrable ι (gradient ι i u) φ hφ.continuous hc).smul (v i)
  have hright (x : Space ι) : φ x • (∑ i, v i • gradient ι i u x) =
      ∑ i, v i • (φ x • gradient ι i u x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  simp only [derivative_expansion, Finset.sum_smul, mul_smul, hright]
  rw [integral_finset_sum _ (fun i _ => hl i), integral_finset_sum _ (fun i _ => hr i)]
  simp only [integral_smul, distribution_equation ι u φ hφ hc, smul_neg, Finset.sum_neg_distrib]

variable (O : Space ι ≃ₗᵢ[ℝ] Space ι)

theorem inverse_test_direction (φ : Space ι → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : ι) (x : Space ι) :
    fderiv ℝ (fun y => φ (O.symm y)) (O x) (O (coordinate ι i)) =
      testDerivative ι φ i x := by
  have h := ((hφ.differentiable (by simp)) (O.symm (O x))).hasFDerivAt.comp (O x)
    O.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  dsimp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply, testDerivative]

/-- Actual rotation/reflection covariance of all weak derivatives. -/
theorem hasWeakGradient_pullback (u : FormDomain ι) :
    HasWeakGradient ι (fun x => physical ι u (O x))
      (fun i x => ∑ j, (O (coordinate ι i)) j • gradient ι j u (O x)) := by
  intro φ hφ hc i
  let ψ : Space ι → ℝ := fun y => φ (O.symm y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp O.symm.toContinuousLinearEquiv.contDiff
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph O.symm.toHomeomorph
  have h := directional_distribution_equation ι u ψ hψ hcψ (O (coordinate ι i))
  have hcomp (f : Space ι → ℂ) : (∫ x, f (O x)) = ∫ x, f x :=
    O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding f
  have he : (∫ x, fderiv ℝ ψ (O x) (O (coordinate ι i)) • physical ι u (O x)) =
      -∫ x, ψ (O x) • (∑ j, (O (coordinate ι i)) j • gradient ι j u (O x)) := by
    rw [hcomp (fun x => fderiv ℝ ψ x (O (coordinate ι i)) • physical ι u x),
      hcomp (fun x => ψ x • (∑ j, (O (coordinate ι i)) j • gradient ι j u x)), h]
  simpa only [ψ, inverse_test_direction ι O φ hφ, LinearIsometryEquiv.symm_apply_apply] using he

def pullback (u : FormDomain ι) : FormDomain ι :=
  ofWeakGradient ι (fun x => physical ι u (O x))
    (fun i x => ∑ j, (O (coordinate ι i)) j • gradient ι j u (O x))
    ((Lp.memLp (physical ι u)).comp_measurePreserving O.measurePreserving)
    (fun i => memLp_finset_sum _ (fun j _ =>
      ((Lp.memLp (gradient ι j u)).comp_measurePreserving O.measurePreserving).const_smul
        ((O (coordinate ι i)) j)))
    (hasWeakGradient_pullback ι O u)

theorem pullback_physical_ae (u : FormDomain ι) :
    physical ι (pullback ι O u) =ᵐ[volume] fun x => physical ι u (O x) := by
  simp only [pullback, physical_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem pullback_gradient_ae (u : FormDomain ι) (i : ι) :
    gradient ι i (pullback ι O u) =ᵐ[volume]
      fun x => ∑ j, (O (coordinate ι i)) j • gradient ι j u (O x) := by
  simp only [pullback, gradient_ofWeakGradient]
  exact MemLp.coeFn_toLp _

def physicalPullback : Physical ι →ₗᵢ[ℂ] Physical ι :=
  Lp.compMeasurePreservingₗᵢ ℂ O O.measurePreserving

theorem pullback_physical (u : FormDomain ι) :
    physical ι (pullback ι O u) = physicalPullback ι O (physical ι u) := by
  apply Lp.ext
  exact (pullback_physical_ae ι O u).trans (Lp.coeFn_compMeasurePreserving _ _).symm

theorem pullback_mass (u : FormDomain ι) :
    ‖physical ι (pullback ι O u)‖ = ‖physical ι u‖ := by
  rw [pullback_physical]
  exact LinearIsometry.norm_map _ _

theorem rotation_coefficient (v : Space ι) (i : ι) :
    (∑ j, (O (coordinate ι i)) j * v j) = (O.symm v) i := by
  classical
  calc
    _ = ⟪O (coordinate ι i), v⟫_ℝ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    _ = ⟪coordinate ι i, O.symm v⟫_ℝ := O.inner_map_eq_flip _ _
    _ = _ := by simp [coordinate, EuclideanSpace.inner_single_left]

theorem rotation_real_norm_sq (v : Space ι) :
    (∑ i, (∑ j, (O (coordinate ι i)) j * v j) ^ 2) = ∑ i, (v i) ^ 2 := by
  simp only [rotation_coefficient]
  have h := congrArg (fun t : ℝ => t ^ 2) (O.symm.norm_map v)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- The real orthogonal coordinate matrix preserves the full complex
Euclidean gradient norm, including real and imaginary parts. -/
theorem rotation_complex_norm_sq (v : ι → ℂ) :
    (∑ i, ‖∑ j, (O (coordinate ι i)) j • v j‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  have hr := rotation_real_norm_sq ι O (WithLp.toLp 2 (fun i => (v i).re))
  have hi := rotation_real_norm_sq ι O (WithLp.toLp 2 (fun i => (v i).im))
  simp only [PiLp.toLp_apply] at hr hi
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, ← pow_two, Finset.sum_add_distrib]
  exact congrArg₂ (fun a b : ℝ => a + b) hr hi

theorem pullback_gradient_norm_sq (u : FormDomain ι) :
    (∑ i, ‖gradient ι i (pullback ι O u)‖ ^ 2) = ∑ i, ‖gradient ι i u‖ ^ 2 := by
  classical
  simp only [physical_norm_sq_eq_integral]
  rw [← integral_finset_sum _ (fun i _ =>
    (Lp.memLp (gradient ι i (pullback ι O u))).integrable_norm_pow (by norm_num))]
  calc
    _ = ∫ x, ∑ i, ‖gradient ι i u (O x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => pullback_gradient_ae ι O u i)] with x hx
      simp only [hx]
      exact rotation_complex_norm_sq ι O (fun i => gradient ι i u (O x))
    _ = ∫ x, ∑ i, ‖gradient ι i u x‖ ^ 2 :=
      O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
        (fun x : Space ι => ∑ i, ‖gradient ι i u x‖ ^ 2)
    _ = _ := integral_finset_sum _ (fun i _ =>
      (Lp.memLp (gradient ι i u)).integrable_norm_pow (by norm_num))

theorem pullback_norm (u : FormDomain ι) : ‖pullback ι O u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formDomain_norm_sq, formDomain_norm_sq]
  simp only [← physical_norm_sq_eq_integral, pullback_mass, pullback_gradient_norm_sq]


omit O in
theorem affine_apply (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (x : Space ι) :
    T x = T 0 + T.linearIsometryEquiv x := by
  have h := T.map_vadd (0 : Space ι) x
  simpa only [vadd_eq_add, add_zero, add_comm] using h

omit O in
theorem affine_measurePreserving (T : Space ι ≃ᵃⁱ[ℝ] Space ι) :
    MeasurePreserving T (volume : Measure (Space ι)) volume := by
  have h := (measurePreserving_add_left (volume : Measure (Space ι)) (T 0)).comp
    T.linearIsometryEquiv.measurePreserving
  have he : ((fun x : Space ι => T 0 + x) ∘ T.linearIsometryEquiv) = T :=
    funext (fun x => (affine_apply ι T x).symm)
  rwa [he] at h

omit O in
def affinePullback (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) : FormDomain ι :=
  pullback ι T.linearIsometryEquiv (Research.HFTranslation.translate ι (T 0) u)

omit O in
theorem affinePullback_physical_ae (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    physical ι (affinePullback ι T u) =ᵐ[volume] fun x => physical ι u (T x) := by
  filter_upwards [pullback_physical_ae ι T.linearIsometryEquiv (Research.HFTranslation.translate ι (T 0) u),
    T.linearIsometryEquiv.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Research.HFTranslation.translate_physical_ae ι (T 0) u)] with x hx hy
  exact hx.trans (hy.trans (congrArg (physical ι u) (affine_apply ι T x).symm))

omit O in
theorem affinePullback_mass (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    ‖physical ι (affinePullback ι T u)‖ = ‖physical ι u‖ := by
  rw [affinePullback, pullback_mass, Research.HFTranslation.translate_physical_norm]

omit O in
theorem affinePullback_gradient_norm_sq (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    (∑ i, ‖gradient ι i (affinePullback ι T u)‖ ^ 2) = ∑ i, ‖gradient ι i u‖ ^ 2 := by
  rw [affinePullback, pullback_gradient_norm_sq]
  simp only [Research.HFTranslation.translate_gradient_norm]

omit O in
theorem affinePullback_norm (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    ‖affinePullback ι T u‖ = ‖u‖ := by
  rw [affinePullback, pullback_norm, Research.HFTranslation.translate_norm]

omit O in
def affinePhysicalPullback (T : Space ι ≃ᵃⁱ[ℝ] Space ι) : Physical ι →ₗᵢ[ℂ] Physical ι :=
  Lp.compMeasurePreservingₗᵢ ℂ T (affine_measurePreserving ι T)

omit O in
theorem affinePullback_physical (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    physical ι (affinePullback ι T u) = affinePhysicalPullback ι T (physical ι u) := by
  apply Lp.ext
  exact (affinePullback_physical_ae ι T u).trans (Lp.coeFn_compMeasurePreserving _ _).symm

omit O in
theorem affinePullback_add (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u v : FormDomain ι) :
    affinePullback ι T (u + v) = affinePullback ι T u + affinePullback ι T v := by
  apply physical_injective ι
  simp only [affinePullback_physical, map_add]

omit O in
theorem affinePullback_smul (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (c : ℂ) (u : FormDomain ι) :
    affinePullback ι T (c • u) = c • affinePullback ι T u := by
  apply physical_injective ι
  simp only [affinePullback_physical, map_smul]

omit O in
theorem affinePullback_symm (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    affinePullback ι T.symm (affinePullback ι T u) = u := by
  apply physical_injective ι
  apply Lp.ext
  filter_upwards [affinePullback_physical_ae ι T.symm (affinePullback ι T u),
    (affine_measurePreserving ι T.symm).quasiMeasurePreserving.ae_eq_comp
      (affinePullback_physical_ae ι T u)] with x hx hy
  exact hx.trans (hy.trans (congrArg (physical ι u) (T.apply_symm_apply x)))

omit O in
/-- A genuine complex-linear isometric equivalence on the full H¹ domain
for every Euclidean affine isometry, with actual pointwise pullback. -/
def affineDomainEquiv (T : Space ι ≃ᵃⁱ[ℝ] Space ι) : FormDomain ι ≃ₗᵢ[ℂ] FormDomain ι where
  toFun := affinePullback ι T
  invFun := affinePullback ι T.symm
  map_add' := affinePullback_add ι T
  map_smul' := affinePullback_smul ι T
  left_inv := affinePullback_symm ι T
  right_inv := affinePullback_symm ι T.symm
  norm_map' := affinePullback_norm ι T

omit O in
theorem affineDomainEquiv_apply (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (u : FormDomain ι) :
    affineDomainEquiv ι T u = affinePullback ι T u := rfl

omit O in
theorem weighted_integral_affine (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (K : Space ι → ℝ)
    (u : FormDomain ι) :
    (∫ x, K x * ‖physical ι (affineDomainEquiv ι T u) x‖ ^ 2) =
      ∫ x, K (T.symm x) * ‖physical ι u x‖ ^ 2 := by
  calc
    _ = ∫ x, K x * ‖physical ι u (T x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [affinePullback_physical_ae ι T u] with x hx
      rw [affineDomainEquiv_apply, hx]
    _ = ∫ x, K (T.symm (T x)) * ‖physical ι u (T x)‖ ^ 2 := by
      simp only [AffineIsometryEquiv.symm_apply_apply]
    _ = _ := (affine_measurePreserving ι T).integral_comp T.toHomeomorph.measurableEmbedding
      (fun x : Space ι => K (T.symm x) * ‖physical ι u x‖ ^ 2)

omit O in
theorem kernel_affine (T : Space ι ≃ᵃⁱ[ℝ] Space ι) (a x : Space ι) :
    ‖T.symm x - a‖⁻¹ = ‖x - T a‖⁻¹ := by
  have h := (T.dist_map (T.symm x) a).symm
  simpa only [dist_eq_norm, AffineIsometryEquiv.apply_symm_apply] using congrArg Inv.inv h

section OneBody

open Research.HFFormExtension Research.HFCoulombOperator

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

variable {N : Type*} [Fintype N]

omit ι O in
theorem nuclear_integral_affine (T : Position ≃ᵃⁱ[ℝ] Position) (a : Position) (u : Domain) :
    (∫ x, nuclearDensity a (affineDomainEquiv (Fin 3) T u) x) =
      ∫ x, nuclearDensity (T a) u x := by
  change (∫ x, Research.HFCoulombForm.coulomb (x - a) *
    ‖physical (Fin 3) (affineDomainEquiv (Fin 3) T u) x‖ ^ 2) = _
  rw [weighted_integral_affine]
  simp only [nuclearDensity, Research.HFCoulombForm.coulomb, kernel_affine]

omit ι O in
theorem massSquared_affine (T : Position ≃ᵃⁱ[ℝ] Position) (u : Domain) :
    massSquared (affineDomainEquiv (Fin 3) T u) = massSquared u := by
  simp only [massSquared, affineDomainEquiv_apply, affinePullback_mass]

omit ι O in
theorem gradientSquared_affine (T : Position ≃ᵃⁱ[ℝ] Position) (u : Domain) :
    gradientSquared (affineDomainEquiv (Fin 3) T u) = gradientSquared u :=
  affinePullback_gradient_norm_sq (Fin 3) T u

omit ι O in
/-- Covariance of the genuine continuous one-electron Coulomb form for
arbitrary Euclidean translations, rotations and reflections. -/
theorem coulombForm_affine (T : Position ≃ᵃⁱ[ℝ] Position) (s : ℝ) (Z : N → ℝ)
    (A : N → Position) (u : Domain) :
    coulombForm s Z A (affineDomainEquiv (Fin 3) T u) (affineDomainEquiv (Fin 3) T u) =
      coulombForm s Z (fun j => T (A j)) u u := by
  simp only [coulombForm_diagonal, gradientSquared_affine, nuclear_integral_affine]

end OneBody

end Research.HFSpatialIsometry
