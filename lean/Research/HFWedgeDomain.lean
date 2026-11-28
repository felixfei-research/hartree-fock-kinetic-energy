import Research.HFSlaterDomain
import Research.HFMollification
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Genuine H¹ tensor products and Slater kinetic identities -/

noncomputable section

namespace Research.HFWedgeDomain

open MeasureTheory Filter Research.HFSobolev Research.HFDilation Research.HFTwoElectronForms
open Research.HFSlaterDomain
open scoped Topology ENNReal ContDiff InnerProductSpace BigOperators

abbrev OneDomain := FormDomain (Fin 3)
abbrev TwoDomain := FormDomain Coord

private theorem position_ae_eq {E : Type*} {f g : Position → E} (h : f =ᵐ[volume] g) (i : Fin 2) :
    (fun x : Configuration => f (position x i)) =ᵐ[volume]
      fun x => g (position x i) := by
  fin_cases i
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)

private def tensorFunction (f g : Position → ℂ) (x : Configuration) : ℂ :=
  f (position x 0) * g (position x 1)

private theorem tensorFunction_contDiff {f g : Position → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (tensorFunction f g) :=
  ((hf.comp contDiff_fst).mul (hg.comp contDiff_snd)).comp splitEquiv.contDiff

private theorem tensorFunction_compact {f g : Position → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (tensorFunction f g) := by
  have hprod : HasCompactSupport (fun p : Position × Position => f p.1 * g p.2) := by
    apply HasCompactSupport.intro (hf.isCompact.prod hg.isCompact)
    intro p hp
    by_cases hpx : p.1 ∈ tsupport f
    · have hpy : p.2 ∉ tsupport g := fun h => hp ⟨hpx, h⟩
      rw [image_eq_zero_of_notMem_tsupport hpy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hpx, zero_mul]
  exact hprod.comp_homeomorph splitEquiv.toHomeomorph

private def firstProjection : Configuration →L[ℝ] Position :=
  (ContinuousLinearMap.fst ℝ Position Position).comp splitEquiv.toContinuousLinearMap

private def secondProjection : Configuration →L[ℝ] Position :=
  (ContinuousLinearMap.snd ℝ Position Position).comp splitEquiv.toContinuousLinearMap

private theorem projection_coordinates (i : Fin 3) :
    firstProjection (coordinate Coord (0, i)) = coordinate (Fin 3) i ∧
    secondProjection (coordinate Coord (0, i)) = 0 ∧
    firstProjection (coordinate Coord (1, i)) = 0 ∧
    secondProjection (coordinate Coord (1, i)) = coordinate (Fin 3) i := by
  constructor
  · ext j
    simp [firstProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]
  constructor
  · ext j
    simp [secondProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]
  constructor
  · ext j
    simp [firstProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]
  · ext j
    simp [secondProjection, splitEquiv, splitLinearEquiv, splitPositions, position, coordinate]

private theorem tensorFunction_derivative_first {f g : Position → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Configuration) :
    classicalGradient Coord (tensorFunction f g) (0, i) x =
      tensorFunction (classicalGradient (Fin 3) f i) g x := by
  have hfd := ((hf.differentiable (by simp)) (firstProjection x)).hasFDerivAt.comp x
    firstProjection.hasFDerivAt
  have hgd := ((hg.differentiable (by simp)) (secondProjection x)).hasFDerivAt.comp x
    secondProjection.hasFDerivAt
  change fderiv ℝ ((f ∘ firstProjection) * (g ∘ secondProjection)) x
    (coordinate Coord (0, i)) = _
  rw [(hfd.mul hgd).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, (projection_coordinates i).1,
    (projection_coordinates i).2.1, map_zero, smul_eq_mul, mul_zero, zero_add]
  change g (position x 1) * classicalGradient (Fin 3) f i (position x 0) = _
  exact mul_comm _ _

private theorem tensorFunction_derivative_second {f g : Position → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Configuration) :
    classicalGradient Coord (tensorFunction f g) (1, i) x =
      tensorFunction f (classicalGradient (Fin 3) g i) x := by
  have hfd := ((hf.differentiable (by simp)) (firstProjection x)).hasFDerivAt.comp x
    firstProjection.hasFDerivAt
  have hgd := ((hg.differentiable (by simp)) (secondProjection x)).hasFDerivAt.comp x
    secondProjection.hasFDerivAt
  change fderiv ℝ ((f ∘ firstProjection) * (g ∘ secondProjection)) x
    (coordinate Coord (1, i)) = _
  rw [(hfd.mul hgd).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, (projection_coordinates i).2.2.1,
    (projection_coordinates i).2.2.2, map_zero, smul_eq_mul, mul_zero, add_zero]
  rfl

private theorem tensor_of_ae (a b : OneL2) {f g : Position → ℂ}
    (ha : a =ᵐ[volume] f) (hb : b =ᵐ[volume] g) :
    tensor a b =ᵐ[volume] tensorFunction f g := by
  filter_upwards [tensor_ae a b, position_ae_eq ha 0, position_ae_eq hb 1] with x ht hx hy
  rw [ht, hx, hy]
  rfl

/-- A concrete candidate jet consisting of an actual L² tensor product and
its expected six distributional derivatives. Membership is proved below. -/
def tensorJet (f g : OneDomain) : Jet Coord :=
  WithLp.toLp 2 (fun k => match k with
    | none => tensor (physical (Fin 3) f) (physical (Fin 3) g)
    | some ij => if ij.1 = 0 then tensor (gradient (Fin 3) ij.2 f) (physical (Fin 3) g)
      else tensor (physical (Fin 3) f) (gradient (Fin 3) ij.2 g))

private theorem tensorJet_continuous_left (g : OneDomain) : Continuous (fun f => tensorJet f g) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  cases k with
  | none => exact (tensorRight (physical (Fin 3) g)).continuous.comp (physical (Fin 3)).continuous
  | some ij =>
    rcases ij with ⟨j, i⟩
    fin_cases j
    · exact (tensorRight (physical (Fin 3) g)).continuous.comp (gradient (Fin 3) i).continuous
    · exact (tensorRight (gradient (Fin 3) i g)).continuous.comp (physical (Fin 3)).continuous

private theorem tensorJet_continuous_right (f : OneDomain) : Continuous (tensorJet f) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  cases k with
  | none => exact (tensorLeft (physical (Fin 3) f)).continuous.comp (physical (Fin 3)).continuous
  | some ij =>
    rcases ij with ⟨j, i⟩
    fin_cases j
    · exact (tensorLeft (gradient (Fin 3) i f)).continuous.comp (physical (Fin 3)).continuous
    · exact (tensorLeft (physical (Fin 3) f)).continuous.comp (gradient (Fin 3) i).continuous

private theorem tensorJet_smooth (f g : Position → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    tensorJet (ofSmooth (Fin 3) f hf hcf) (ofSmooth (Fin 3) g hg hcg) =
      (ofSmooth Coord (tensorFunction f g) (tensorFunction_contDiff hf hg)
        (tensorFunction_compact hcf hcg)).1 := by
  apply PiLp.ext
  intro k
  cases k with
  | none =>
    change tensor (physical (Fin 3) (ofSmooth (Fin 3) f hf hcf))
      (physical (Fin 3) (ofSmooth (Fin 3) g hg hcg)) =
      physical Coord (ofSmooth Coord (tensorFunction f g) (tensorFunction_contDiff hf hg)
          (tensorFunction_compact hcf hcg))
    apply Lp.ext
    exact (tensor_of_ae _ _ (ofSmooth_physical (Fin 3) f hf hcf)
      (ofSmooth_physical (Fin 3) g hg hcg)).trans (ofSmooth_physical Coord _ _ _).symm
  | some ij =>
    rcases ij with ⟨j, i⟩
    fin_cases j
    · change tensor (gradient (Fin 3) i (ofSmooth (Fin 3) f hf hcf))
        (physical (Fin 3) (ofSmooth (Fin 3) g hg hcg)) =
        gradient Coord (0, i) (ofSmooth Coord (tensorFunction f g) (tensorFunction_contDiff hf hg)
          (tensorFunction_compact hcf hcg))
      apply Lp.ext
      filter_upwards [tensor_of_ae _ _ (ofSmooth_gradient (Fin 3) f hf hcf i)
        (ofSmooth_physical (Fin 3) g hg hcg), ofSmooth_gradient Coord
          (tensorFunction f g) (tensorFunction_contDiff hf hg) (tensorFunction_compact hcf hcg) (0, i)]
          with x ht hd
      rw [ht, hd, tensorFunction_derivative_first hf hg]
    · change tensor (physical (Fin 3) (ofSmooth (Fin 3) f hf hcf))
        (gradient (Fin 3) i (ofSmooth (Fin 3) g hg hcg)) =
        gradient Coord (1, i) (ofSmooth Coord (tensorFunction f g) (tensorFunction_contDiff hf hg)
          (tensorFunction_compact hcf hcg))
      apply Lp.ext
      filter_upwards [tensor_of_ae _ _ (ofSmooth_physical (Fin 3) f hf hcf)
        (ofSmooth_gradient (Fin 3) g hg hcg i), ofSmooth_gradient Coord
          (tensorFunction f g) (tensorFunction_contDiff hf hg) (tensorFunction_compact hcf hcg) (1, i)]
          with x ht hd
      rw [ht, hd, tensorFunction_derivative_second hf hg]

/-- Actual closed weak-gradient graph membership follows from the proved
C∞ density, not from an assumed tensor-product Sobolev theorem. -/
theorem tensorJet_mem_weakGraph (f g : OneDomain) : tensorJet f g ∈ weakGraph Coord := by
  have hsmooth (f g : OneDomain) (hf : f ∈ Research.HFMollification.SmoothCore (Fin 3))
      (hg : g ∈ Research.HFMollification.SmoothCore (Fin 3)) :
      tensorJet f g ∈ weakGraph Coord := by
    obtain ⟨a, ha, hca, rfl⟩ := hf
    obtain ⟨b, hb, hcb, rfl⟩ := hg
    rw [tensorJet_smooth]
    exact Subtype.property _
  have hleft (g : OneDomain) (hg : g ∈ Research.HFMollification.SmoothCore (Fin 3))
      (f : OneDomain) : tensorJet f g ∈ weakGraph Coord := by
    apply (closure_minimal (fun a ha => hsmooth a g ha hg)
      ((weakGraph_isClosed Coord).preimage (tensorJet_continuous_left g)))
    exact Research.HFMollification.smoothCore_dense (Fin 3) f
  apply (closure_minimal (fun b hb => hleft b hb f)
    ((weakGraph_isClosed Coord).preimage (tensorJet_continuous_right f)))
  exact Research.HFMollification.smoothCore_dense (Fin 3) g

/-- Full actual H¹ tensor product on R³×R³. -/
def tensorDomain (f g : OneDomain) : TwoDomain := ⟨tensorJet f g, tensorJet_mem_weakGraph f g⟩

theorem tensorDomain_physical (f g : OneDomain) :
    physical Coord (tensorDomain f g) = tensor (physical (Fin 3) f) (physical (Fin 3) g) := rfl

theorem tensorDomain_gradient_first (f g : OneDomain) (i : Fin 3) :
    gradient Coord (0, i) (tensorDomain f g) = tensor (gradient (Fin 3) i f) (physical (Fin 3) g) := by
  rfl

theorem tensorDomain_gradient_second (f g : OneDomain) (i : Fin 3) :
    gradient Coord (1, i) (tensorDomain f g) = tensor (physical (Fin 3) f) (gradient (Fin 3) i g) := by
  rfl


/-- Exact spin L² mass and overlap, with the entire spatial L² space in each component. -/
def spinMass (f : Fin 2 → OneL2) : ℝ := ∑ σ, ‖f σ‖ ^ 2

def spinInner (f g : Fin 2 → OneL2) : ℂ := ∑ σ, ⟪f σ, g σ⟫_ℂ

theorem spinMass_eq_re_inner (f : Fin 2 → OneL2) : spinMass f = (spinInner f f).re := by
  simp only [spinMass, spinInner, Complex.re_sum]
  exact Finset.sum_congr rfl (fun σ _ => norm_sq_eq_re_inner (𝕜 := ℂ) (f σ))

theorem spinInner_conj (f g : Fin 2 → OneL2) :
    starRingEnd ℂ (spinInner f g) = spinInner g f := by
  simp only [spinInner, map_sum, inner_conj_symm]

private theorem inverse_sqrt_two_norm_sq : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, inv_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def tensorDifference (f g a b : Fin 2 → OneL2) (στ : Fin 2 × Fin 2) : TwoL2 :=
  (Real.sqrt 2 : ℂ)⁻¹ • (tensor (f στ.1) (g στ.2) - tensor (a στ.1) (b στ.2))

theorem tensorDifference_norm_sum (f g a b : Fin 2 → OneL2) :
    (∑ στ : Fin 2 × Fin 2, ‖tensorDifference f g a b στ‖ ^ 2) =
      (spinMass f * spinMass g + spinMass a * spinMass b -
        2 * (spinInner f a * spinInner g b).re) / 2 := by
  simp only [tensorDifference, norm_smul, mul_pow, inverse_sqrt_two_norm_sq,
    norm_sub_sq (𝕜 := ℂ), tensor_norm, tensor_inner, spinMass, spinInner,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    Complex.add_im, RCLike.re_eq_complex_re]
  ring

/-- The actual normalized exterior product lies in the entire six-dimensional H¹ domain. -/
def wedgeDomain (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) : TwoDomain :=
  (Real.sqrt 2 : ℂ)⁻¹ • (tensorDomain (f στ.1) (g στ.2) - tensorDomain (g στ.1) (f στ.2))

theorem wedgeDomain_physical (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    physical Coord (wedgeDomain f g στ) =
      slaterLp (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) στ := by
  simp only [wedgeDomain, map_smul, map_sub, tensorDomain_physical, slaterLp]

private theorem wedge_gradient_first (f g : Fin 2 → OneDomain) (i : Fin 3) (στ : Fin 2 × Fin 2) :
    gradient Coord (0, i) (wedgeDomain f g στ) =
      tensorDifference (fun σ => gradient (Fin 3) i (f σ)) (fun σ => physical (Fin 3) (g σ))
        (fun σ => gradient (Fin 3) i (g σ)) (fun σ => physical (Fin 3) (f σ)) στ := by
  simp only [wedgeDomain, map_smul, map_sub, tensorDomain_gradient_first, tensorDifference]

private theorem wedge_gradient_second (f g : Fin 2 → OneDomain) (i : Fin 3) (στ : Fin 2 × Fin 2) :
    gradient Coord (1, i) (wedgeDomain f g στ) =
      tensorDifference (fun σ => physical (Fin 3) (f σ)) (fun σ => gradient (Fin 3) i (g σ))
        (fun σ => physical (Fin 3) (g σ)) (fun σ => gradient (Fin 3) i (f σ)) στ := by
  simp only [wedgeDomain, map_smul, map_sub, tensorDomain_gradient_second, tensorDifference]

/-- True six-dimensional wedge mass, not an imposed normalization. -/
theorem wedge_mass_one (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ στ : Fin 2 × Fin 2, ‖physical Coord (wedgeDomain f g στ)‖ ^ 2) = 1 := by
  simp only [wedgeDomain_physical]
  change (∑ στ, ‖tensorDifference (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) (fun σ => physical (Fin 3) (g σ))
      (fun σ => physical (Fin 3) (f σ)) στ‖ ^ 2) = 1
  rw [tensorDifference_norm_sum, hf, hg, ho, zero_mul, Complex.zero_re]
  norm_num

set_option maxHeartbeats 1200000 in
private theorem wedge_gradient_first_sum (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0)
    (i : Fin 3) :
    (∑ στ : Fin 2 × Fin 2, ‖gradient Coord (0, i) (wedgeDomain f g στ)‖ ^ 2) =
      (spinMass (fun σ => gradient (Fin 3) i (f σ)) +
        spinMass (fun σ => gradient (Fin 3) i (g σ))) / 2 := by
  have hrev : spinInner (fun σ => physical (Fin 3) (g σ))
      (fun σ => physical (Fin 3) (f σ)) = 0 := by
    rw [← spinInner_conj, ho, map_zero]
  simp only [wedge_gradient_first]
  rw [tensorDifference_norm_sum, hf, hg, hrev, mul_zero, Complex.zero_re,
    mul_one, mul_one, mul_zero, sub_zero]

set_option maxHeartbeats 1200000 in
private theorem wedge_gradient_second_sum (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0)
    (i : Fin 3) :
    (∑ στ : Fin 2 × Fin 2, ‖gradient Coord (1, i) (wedgeDomain f g στ)‖ ^ 2) =
      (spinMass (fun σ => gradient (Fin 3) i (f σ)) +
        spinMass (fun σ => gradient (Fin 3) i (g σ))) / 2 := by
  simp only [wedge_gradient_second]
  rw [tensorDifference_norm_sum, hf, hg, ho, zero_mul, Complex.zero_re,
    one_mul, one_mul, mul_zero, sub_zero, add_comm]

def orbitalGradientSquared (f : Fin 2 → OneDomain) : ℝ :=
  ∑ i : Fin 3, spinMass (fun σ => gradient (Fin 3) i (f σ))

/-- The exact determinant kinetic identity in actual distributional gradient
L² norms, for arbitrary orthonormal complex spin orbitals. -/
theorem wedge_gradient_squared (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ στ : Fin 2 × Fin 2, ∑ i : Coord, ‖gradient Coord i (wedgeDomain f g στ)‖ ^ 2) =
      orbitalGradientSquared f + orbitalGradientSquared g := by
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [wedge_gradient_first_sum f g hf hg ho, wedge_gradient_second_sum f g hf hg ho]
  simp only [orbitalGradientSquared, Fin.sum_univ_three]
  ring


open Research.HFPhysicalClass

/-- The original four complex spin components assembled as a genuine wavefunction. -/
def assemble (U : (Fin 2 × Fin 2) → TwoDomain) (x : Configuration) : PairSpin :=
  WithLp.toLp 2 (fun στ => physical Coord (U στ) x)

def assembleGradient (U : (Fin 2 × Fin 2) → TwoDomain) (i : Coord) (x : Configuration) : PairSpin :=
  WithLp.toLp 2 (fun στ => gradient Coord i (U στ) x)

theorem assemble_memLp (U : (Fin 2 × Fin 2) → TwoDomain) : MemLp (assemble U) 2 volume := by
  apply MemLp.of_eval_piLp
  intro στ
  exact Lp.memLp (physical Coord (U στ))

theorem assembleGradient_memLp (U : (Fin 2 × Fin 2) → TwoDomain) (i : Coord) :
    MemLp (assembleGradient U i) 2 volume := by
  apply MemLp.of_eval_piLp
  intro στ
  exact Lp.memLp (gradient Coord i (U στ))

/-- Componentwise Sobolev data give the actual four-spin distributional H¹ state. -/
theorem assemble_weakH1 (U : (Fin 2 × Fin 2) → TwoDomain) :
    WeakH1 (assemble U) (assembleGradient U) := by
  refine ⟨assemble_memLp U, assembleGradient_memLp U, ?_⟩
  intro φ hφ hc i
  apply PiLp.ext
  intro στ
  change (spinProjection στ) (∫ x, testPartial φ i x • assemble U x) =
    (spinProjection στ) (-∫ x, φ x • assembleGradient U i x)
  rw [map_neg, ← (spinProjection στ).integral_comp_comm
      (weak_derivative_test_integrable (assemble_memLp U) hφ hc i),
    ← (spinProjection στ).integral_comp_comm
      (weak_test_integrable (assembleGradient_memLp U i) hφ.continuous hc)]
  have he : basisVector i = coordinate Coord i := by
    ext j
    simp [basisVector, coordinate]
  simpa only [map_smul, spinProjection, PiLp.proj_apply, assemble, assembleGradient,
    PiLp.toLp_apply, testPartial, testDerivative, he] using
      distribution_equation Coord (U στ) φ hφ hc i

theorem assemble_mass (U : (Fin 2 × Fin 2) → TwoDomain) :
    mass (assemble U) = ∑ στ : Fin 2 × Fin 2, ‖physical Coord (U στ)‖ ^ 2 := by
  unfold mass assemble
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  rw [integral_finset_sum Finset.univ (fun στ _ =>
    (Lp.memLp (physical Coord (U στ))).integrable_norm_pow (by norm_num))]
  exact Finset.sum_congr rfl (fun στ _ => (physical_norm_sq_eq_integral Coord (physical Coord (U στ))).symm)

theorem assemble_kinetic (U : (Fin 2 × Fin 2) → TwoDomain) :
    kinetic (assembleGradient U) =
      (1 / 2 : ℝ) * ∑ στ : Fin 2 × Fin 2, ∑ i : Coord, ‖gradient Coord i (U στ)‖ ^ 2 := by
  unfold kinetic assembleGradient
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  simp_rw [integral_finset_sum Finset.univ (fun στ _ =>
    (Lp.memLp (gradient Coord _ (U στ))).integrable_norm_pow (by norm_num))]
  simp_rw [← physical_norm_sq_eq_integral]
  rw [Finset.sum_comm]

/-- Genuine arbitrary complex spin-orbital representative of H¹ component data. -/
def orbitalRepresentative (f : Fin 2 → OneDomain) (x : Position) : Spinor :=
  WithLp.toLp 2 (fun σ => physical (Fin 3) (f σ) x)

theorem orbitalRepresentative_memLp (f : Fin 2 → OneDomain) :
    MemLp (orbitalRepresentative f) 2 volume := by
  apply MemLp.of_eval_piLp
  intro σ
  exact Lp.memLp (physical (Fin 3) (f σ))

private theorem wedge_component_ae (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    physical Coord (wedgeDomain f g στ) =ᵐ[volume]
      fun x => slater (orbitalRepresentative f) (orbitalRepresentative g) x στ := by
  rw [wedgeDomain_physical]
  let a := fun σ => physical (Fin 3) (f σ)
  let b := fun σ => physical (Fin 3) (g σ)
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ)⁻¹
      (tensor (a στ.1) (b στ.2) - tensor (b στ.1) (a στ.2)),
    Lp.coeFn_sub (tensor (a στ.1) (b στ.2)) (tensor (b στ.1) (a στ.2)),
    tensor_ae (a στ.1) (b στ.2), tensor_ae (b στ.1) (a στ.2)] with x hc hs ht₁ ht₂
  change ((Real.sqrt 2 : ℂ)⁻¹ •
      (tensor (a στ.1) (b στ.2) - tensor (b στ.1) (a στ.2))) x = _
  simp only [Pi.smul_apply, Pi.sub_apply] at hc hs
  rw [hc, hs, ht₁, ht₂]
  rfl

theorem wedge_assemble_ae (f g : Fin 2 → OneDomain) :
    assemble (wedgeDomain f g) =ᵐ[volume] slater (orbitalRepresentative f) (orbitalRepresentative g) := by
  have h : ∀ᵐ x ∂volume, ∀ στ : Fin 2 × Fin 2,
      physical Coord (wedgeDomain f g στ) x =
        slater (orbitalRepresentative f) (orbitalRepresentative g) x στ :=
    ae_all_iff.mpr (fun στ => wedge_component_ae f g στ)
  filter_upwards [h] with x hx
  exact PiLp.ext (fun στ => hx στ)

theorem weakH1_congr {u v : Configuration → PairSpin} {Du : Coord → Configuration → PairSpin}
    (hu : WeakH1 u Du) (h : u =ᵐ[volume] v) : WeakH1 v Du := by
  refine ⟨MemLp.ae_eq h hu.1, hu.2.1, ?_⟩
  intro φ hφ hc i
  calc
    _ = ∫ x, testPartial φ i x • u x := integral_congr_ae (by
      filter_upwards [h] with x hx
      rw [hx])
    _ = _ := hu.2.2 φ hφ hc i

/-- The reverse domain implication, now on the actual four-spin wedge representative. -/
theorem slater_weakH1 (f g : Fin 2 → OneDomain) :
    WeakH1 (slater (orbitalRepresentative f) (orbitalRepresentative g))
      (assembleGradient (wedgeDomain f g)) :=
  weakH1_congr (assemble_weakH1 _) (wedge_assemble_ae f g)

/-- The exact physical kinetic energy with its 1/2 normalization. -/
theorem slater_kinetic (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0) :
    kinetic (assembleGradient (wedgeDomain f g)) =
      (1 / 2 : ℝ) * (orbitalGradientSquared f + orbitalGradientSquared g) := by
  rw [assemble_kinetic, wedge_gradient_squared f g hf hg ho]


/-- Componentwise full Sobolev representatives of an arbitrary actual spinor. -/
def SpinH1 (φ : Position → Spinor) : Prop :=
  ∃ F : Fin 2 → OneDomain, ∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ

private theorem orbitalRepresentative_ae {φ : Position → Spinor} (F : Fin 2 → OneDomain)
    (hF : ∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ) :
    orbitalRepresentative F =ᵐ[volume] φ := by
  have h : ∀ᵐ x ∂volume, ∀ σ : Fin 2, physical (Fin 3) (F σ) x = φ x σ :=
    ae_all_iff.mpr hF
  filter_upwards [h] with x hx
  exact PiLp.ext (fun σ => hx σ)

/-- Almost-everywhere changes of the original spin orbitals preserve the
actual six-dimensional Slater representative almost everywhere. -/
theorem slater_congr_ae {φ φ' χ χ' : Position → Spinor}
    (hφ : φ =ᵐ[volume] φ') (hχ : χ =ᵐ[volume] χ') :
    slater φ χ =ᵐ[volume] slater φ' χ' := by
  filter_upwards [position_ae_eq hφ 0, position_ae_eq hφ 1,
    position_ae_eq hχ 0, position_ae_eq hχ 1] with x hφ₀ hφ₁ hχ₀ hχ₁
  apply PiLp.ext
  intro στ
  change (Real.sqrt 2 : ℂ)⁻¹ *
      (φ (position x 0) στ.1 * χ (position x 1) στ.2 -
        χ (position x 0) στ.1 * φ (position x 1) στ.2) = _
  rw [hφ₀, hχ₁, hχ₀, hφ₁]
  rfl

/-- The full finite-kinetic domain equivalence for the original arbitrary
orthonormal complex two-spinors. This is the domain assertion of
`lem:slaterdomain`, proved by weak derivatives rather than spectral truncation. -/
theorem slater_hasWeakH1_iff (φ χ : Position → Spinor)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume)
    (hnφ : orbitalOverlap φ φ = 1) (hnχ : orbitalOverlap χ χ = 1)
    (ho : orbitalOverlap φ χ = 0) :
    (∃ Du : Coord → Configuration → PairSpin, WeakH1 (slater φ χ) Du) ↔ SpinH1 φ ∧ SpinH1 χ := by
  constructor
  · rintro ⟨Du, hu⟩
    obtain ⟨F, G, hF, hG⟩ := slater_orbitals_have_H1_representatives φ χ hφ hχ hnφ hnχ ho hu
      Filter.EventuallyEq.rfl
    exact ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
  · rintro ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
    exact ⟨assembleGradient (wedgeDomain F G), weakH1_congr (slater_weakH1 F G)
      (slater_congr_ae (orbitalRepresentative_ae F hF) (orbitalRepresentative_ae G hG))⟩

private theorem spinInner_of_representatives {φ χ : Position → Spinor}
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume)
    (F G : Fin 2 → OneDomain)
    (hF : ∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ)
    (hG : ∀ σ, physical (Fin 3) (G σ) =ᵐ[volume] fun x => χ x σ) :
    spinInner (fun σ => physical (Fin 3) (F σ)) (fun σ => physical (Fin 3) (G σ)) =
      orbitalOverlap φ χ := by
  have heF (σ : Fin 2) : physical (Fin 3) (F σ) = componentLp φ hφ σ :=
    Lp.ext ((hF σ).trans (componentLp_ae φ hφ σ).symm)
  have heG (σ : Fin 2) : physical (Fin 3) (G σ) = componentLp χ hχ σ :=
    Lp.ext ((hG σ).trans (componentLp_ae χ hχ σ).symm)
  simpa only [spinInner, heF, heG] using orbitalOverlap_components φ χ hφ hχ

/-- The exact physical kinetic identity for every finite-kinetic Slater
representative, including the originally supplied weak gradient. The orbital
H¹ representatives and the identity are conclusions, not hypotheses. -/
theorem finite_energy_slater_kinetic (φ χ : Position → Spinor)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume)
    (hnφ : orbitalOverlap φ φ = 1) (hnχ : orbitalOverlap χ χ = 1)
    (ho : orbitalOverlap φ χ = 0)
    {u : Configuration → PairSpin} {Du : Coord → Configuration → PairSpin}
    (hu : WeakH1 u Du) (hslater : u =ᵐ[volume] slater φ χ) :
    ∃ F G : Fin 2 → OneDomain,
      (∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ) ∧
      (∀ σ, physical (Fin 3) (G σ) =ᵐ[volume] fun x => χ x σ) ∧
      kinetic Du = (1 / 2 : ℝ) * (orbitalGradientSquared F + orbitalGradientSquared G) := by
  obtain ⟨F, G, hF, hG⟩ := slater_orbitals_have_H1_representatives φ χ hφ hχ hnφ hnχ ho hu hslater
  have hf : spinMass (fun σ => physical (Fin 3) (F σ)) = 1 := by
    rw [spinMass_eq_re_inner, spinInner_of_representatives hφ hφ F F hF hF, hnφ, Complex.one_re]
  have hg : spinMass (fun σ => physical (Fin 3) (G σ)) = 1 := by
    rw [spinMass_eq_re_inner, spinInner_of_representatives hχ hχ G G hG hG, hnχ, Complex.one_re]
  have hfg : spinInner (fun σ => physical (Fin 3) (F σ))
      (fun σ => physical (Fin 3) (G σ)) = 0 :=
    (spinInner_of_representatives hφ hχ F G hF hG).trans ho
  have hw : WeakH1 u (assembleGradient (wedgeDomain F G)) :=
    weakH1_congr (slater_weakH1 F G)
      ((slater_congr_ae (orbitalRepresentative_ae F hF) (orbitalRepresentative_ae G hG)).trans
        hslater.symm)
  exact ⟨F, G, hF, hG, (hu.kinetic_unique hw).trans (slater_kinetic F G hf hg hfg)⟩

/-- Every Slater wedge has the physical exchange antisymmetry. -/
theorem slater_antisymmetric (φ χ : Position → Spinor) : Antisymmetric (slater φ χ) := by
  apply Filter.Eventually.of_forall
  intro x
  apply PiLp.ext
  intro στ
  have hzero : position (exchange x) 0 = position x 1 := by ext i; rfl
  have hone : position (exchange x) 1 = position x 0 := by ext i; rfl
  simp only [slater, spinExchange, PiLp.toLp_apply, PiLp.neg_apply, hzero, hone]
  ring

end Research.HFWedgeDomain
