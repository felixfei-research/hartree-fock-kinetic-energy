import Research.HFVirtualSpace
import Research.HFSlaterDomain
import Research.HFTwoElectronOperator

/-!
# Actual two-particle tensor projections and form spectral bounds

All tensor and partial-contraction maps act on the genuine Lebesgue L² spaces
on R³ and R⁶. No virtual eigenbasis or finite-dimensional replacement is used.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTensorSpectral

open MeasureTheory Research.HFSobolev Research.HFSlaterDomain Research.HFTwoElectronForms
open scoped InnerProductSpace BigOperators Topology ENNReal ComplexConjugate ContDiff

abbrev Position := Research.HFDilation.Position
abbrev Configuration := Research.HFDilation.Configuration

/-- The second partial contraction acts on genuine product wavefunctions. -/
theorem contractLeft_tensor (f a b : OneL2) :
    contractLeft f (tensor a b) = ⟪f, a⟫_ℂ • b := by
  apply ext_inner_left ℂ
  intro g
  rw [inner_smul_right]
  change ⟪g, (tensorLeft f).adjoint (tensor a b)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact tensor_inner f g a b

theorem contractLeft_norm_le (f : OneL2) (u : TwoL2) :
    ‖contractLeft f u‖ ≤ ‖f‖ * ‖u‖ := by
  have ht : ‖tensorLeft f‖ ≤ ‖f‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (by
    intro g
    exact le_of_eq (tensor_norm f g))
  calc
    _ ≤ ‖contractLeft f‖ * ‖u‖ := (contractLeft f).le_opNorm u
    _ = ‖tensorLeft f‖ * ‖u‖ := by rw [contractLeft, LinearIsometryEquiv.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (norm_nonneg u)

theorem contractRight_norm_le (f : OneL2) (u : TwoL2) :
    ‖contractRight f u‖ ≤ ‖f‖ * ‖u‖ := by
  have ht : ‖tensorRight f‖ ≤ ‖f‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (by
    intro g
    change ‖tensor g f‖ ≤ ‖f‖ * ‖g‖
    rw [tensor_norm, mul_comm])
  calc
    _ ≤ ‖contractRight f‖ * ‖u‖ := (contractRight f).le_opNorm u
    _ = ‖tensorRight f‖ * ‖u‖ := by rw [contractRight, LinearIsometryEquiv.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (norm_nonneg u)

def projectFirst (f : OneL2) : TwoL2 →L[ℂ] TwoL2 := (tensorLeft f).comp (contractLeft f)
def projectSecond (f : OneL2) : TwoL2 →L[ℂ] TwoL2 := (tensorRight f).comp (contractRight f)

theorem contractLeft_overlap (f : OneL2) (u : TwoL2) :
    ⟪f, contractLeft f u⟫_ℂ = ⟪tensor f f, u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (tensorLeft f) f u

theorem contractRight_overlap (f : OneL2) (u : TwoL2) :
    ⟪f, contractRight f u⟫_ℂ = ⟪tensor f f, u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (tensorRight f) f u

/-- The two physical factor projections commute, and their product is the
rank-one projection onto the genuine spatial product f(x)f(y). -/
theorem factor_projections_product (f : OneL2) (u : TwoL2) :
    projectFirst f (projectSecond f u) = ⟪tensor f f, u⟫_ℂ • tensor f f ∧
      projectSecond f (projectFirst f u) = ⟪tensor f f, u⟫_ℂ • tensor f f := by
  constructor
  · change tensor f (contractLeft f (tensor (contractRight f u) f)) = _
    rw [contractLeft_tensor, contractRight_overlap, tensor_smul_right]
  · change tensor (contractRight f (tensor f (contractLeft f u))) f = _
    rw [contractRight_tensor, contractLeft_overlap, tensor_smul_left]

section RankOne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem rank_one_remainder_norm (f u : E) (hf : ‖f‖ = 1) :
    ‖u - ⟪f, u⟫_ℂ • f‖ ^ 2 = ‖u‖ ^ 2 - ‖⟪f, u⟫_ℂ‖ ^ 2 := by
  have hi : (⟪u, ⟪f, u⟫_ℂ • f⟫_ℂ).re = ‖⟪f, u⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm u f]
    change (⟪f, u⟫_ℂ * starRingEnd ℂ ⟪f, u⟫_ℂ).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖u‖ ^ 2 - 2 * (⟪u, ⟪f, u⟫_ℂ • f⟫_ℂ).re + ‖⟪f, u⟫_ℂ • f‖ ^ 2 = _
  rw [hi, norm_smul, hf, mul_one]
  ring
end RankOne

theorem first_remainder_norm (f : OneL2) (hf : ‖f‖ = 1) (u : TwoL2) :
    ‖u - projectFirst f u‖ ^ 2 = ‖u‖ ^ 2 - ‖contractLeft f u‖ ^ 2 := by
  have hi : (⟪u, projectFirst f u⟫_ℂ).re = ‖contractLeft f u‖ ^ 2 := by
    have h := ContinuousLinearMap.adjoint_inner_left (tensorLeft f) (contractLeft f u) u
    change ⟪contractLeft f u, contractLeft f u⟫_ℂ = ⟪u, projectFirst f u⟫_ℂ at h
    rw [← h]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (contractLeft f u)).symm
  have hn : ‖projectFirst f u‖ = ‖contractLeft f u‖ := by
    change ‖tensor f (contractLeft f u)‖ = _
    rw [tensor_norm, hf, one_mul]
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖u‖ ^ 2 - 2 * (⟪u, projectFirst f u⟫_ℂ).re + ‖projectFirst f u‖ ^ 2 = _
  rw [hi, hn]
  ring

/-- Inclusion–exclusion for the two actual infinite-dimensional factor
projections. This converts the sum of the two one-electron gaps into the
correct two-electron product-state gap. -/
theorem factor_projection_norm_bound (f : OneL2) (hf : ‖f‖ = 1) (u : TwoL2) :
    ‖contractLeft f u‖ ^ 2 + ‖contractRight f u‖ ^ 2 ≤
      ‖u‖ ^ 2 + ‖⟪tensor f f, u⟫_ℂ‖ ^ 2 := by
  have hc := contractRight_norm_le f (u - projectFirst f u)
  rw [hf, one_mul] at hc
  have hc2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hc
  have he : contractRight f (u - projectFirst f u) =
      contractRight f u - ⟪f, contractRight f u⟫_ℂ • f := by
    rw [map_sub]
    change contractRight f u - contractRight f (tensor f (contractLeft f u)) = _
    rw [contractRight_tensor, contractLeft_overlap, contractRight_overlap]
  rw [he, rank_one_remainder_norm f _ hf, first_remainder_norm f hf u,
    contractRight_overlap] at hc2
  linarith


/-- Fubini gives genuine L² spatial slices for every six-dimensional L² state. -/
theorem left_slice_memLp_ae (u : TwoL2) :
    ∀ᵐ y : Position ∂volume, MemLp (fun x : Position => u (joinPositions (x, y))) 2 volume := by
  have hp : MemLp (fun p : Position × Position => u (joinPositions p)) 2 (volume.prod volume) :=
    (Lp.memLp u).comp_measurePreserving join_measurePreserving
  have hi := hp.integrable_norm_pow (by norm_num)
  filter_upwards [hp.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

def leftSliceIntegral (f : OneL2) (u : TwoL2) (y : Position) : ℂ :=
  ∫ x : Position, ⟪f x, u (joinPositions (x, y))⟫_ℂ

theorem leftSliceIntegral_measurable (f : OneL2) (u : TwoL2) :
    AEStronglyMeasurable (leftSliceIntegral f u) volume := by
  have hp : MemLp (fun p : Position × Position => u (joinPositions p)) 2 (volume.prod volume) :=
    (Lp.memLp u).comp_measurePreserving join_measurePreserving
  have hm : AEStronglyMeasurable
      (fun p : Position × Position => ⟪f p.1, u (joinPositions p)⟫_ℂ) (volume.prod volume) :=
    (Lp.memLp f).aestronglyMeasurable.comp_fst.inner hp.aestronglyMeasurable
  exact hm.prod_swap.integral_prod_right'

theorem leftSliceIntegral_eq_inner (f : OneL2) (u : TwoL2) (y : Position)
    (hy : MemLp (fun x : Position => u (joinPositions (x, y))) 2 volume) :
    leftSliceIntegral f u y = ⟪f, hy.toLp (fun x => u (joinPositions (x, y)))⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy.coeFn_toLp] with x hx
  rw [hx]

theorem left_slice_norm_sq (u : TwoL2) (y : Position)
    (hy : MemLp (fun x : Position => u (joinPositions (x, y))) 2 volume) :
    ‖hy.toLp (fun x => u (joinPositions (x, y)))‖ ^ 2 =
      ∫ x : Position, ‖u (joinPositions (x, y))‖ ^ 2 := by
  rw [Research.HFSobolev.physical_norm_sq_eq_integral (Fin 3)]
  apply integral_congr_ae
  filter_upwards [hy.coeFn_toLp] with x hx
  rw [hx]

/-- The genuine fiber integral is L², with its pointwise Cauchy–Schwarz bound.
This identifies the actual adjoint contraction without any fiber regularity
assumption on an original six-dimensional state. -/
theorem leftSliceIntegral_memLp (f : OneL2) (u : TwoL2) :
    MemLp (leftSliceIntegral f u) 2 volume := by
  have hp : MemLp (fun p : Position × Position => u (joinPositions p)) 2 (volume.prod volume) :=
    (Lp.memLp u).comp_measurePreserving join_measurePreserving
  have hi := hp.integrable_norm_pow (by norm_num)
  have hm := leftSliceIntegral_measurable f u
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (hi.integral_prod_right.const_mul (‖f‖ ^ 2)).mono' (hm.norm.pow 2)
  filter_upwards [left_slice_memLp_ae u] with y hy
  change ‖‖leftSliceIntegral f u y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), leftSliceIntegral_eq_inner f u y hy]
  have hb := norm_inner_le_norm (𝕜 := ℂ) f (hy.toLp (fun x => u (joinPositions (x, y))))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, left_slice_norm_sq u y hy] at hsq
  exact hsq

def leftSliceLp (f : OneL2) (u : TwoL2) : OneL2 :=
  (leftSliceIntegral_memLp f u).toLp (leftSliceIntegral f u)

theorem leftSliceLp_coe (f : OneL2) (u : TwoL2) :
    leftSliceLp f u =ᵐ[volume] leftSliceIntegral f u :=
  (leftSliceIntegral_memLp f u).coeFn_toLp


private theorem position_join_zero (p : Position × Position) :
    Research.HFDilation.position (joinPositions p) 0 = p.1 :=
  congrArg Prod.fst (split_joinPositions p)

private theorem position_join_one (p : Position × Position) :
    Research.HFDilation.position (joinPositions p) 1 = p.2 :=
  congrArg Prod.snd (split_joinPositions p)

theorem tensor_pairing_integrable (f g : OneL2) (u : TwoL2) :
    Integrable (fun p : Position × Position => ⟪f p.1 * g p.2, u (joinPositions p)⟫_ℂ)
      (volume.prod volume) := by
  have hi := (integrable_split_iff (fun x : Configuration => ⟪tensor f g x, u x⟫_ℂ)).mpr
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (tensor f g) u)
  apply hi.congr
  have hae := join_measurePreserving.quasiMeasurePreserving.ae_eq_comp (tensor_ae f g)
  filter_upwards [hae] with p hp
  change tensor f g (joinPositions p) =
    f (Research.HFDilation.position (joinPositions p) 0) *
      g (Research.HFDilation.position (joinPositions p) 1) at hp
  rw [hp, position_join_zero, position_join_one]

theorem tensor_pairing_integral (f g : OneL2) (u : TwoL2) :
    ⟪tensor f g, u⟫_ℂ =
      ∫ p : Position × Position, ⟪f p.1 * g p.2, u (joinPositions p)⟫_ℂ ∂(volume.prod volume) := by
  rw [MeasureTheory.L2.inner_def, ← integral_split]
  apply integral_congr_ae
  have hae := join_measurePreserving.quasiMeasurePreserving.ae_eq_comp (tensor_ae f g)
  filter_upwards [hae] with p hp
  change tensor f g (joinPositions p) =
    f (Research.HFDilation.position (joinPositions p) 0) *
      g (Research.HFDilation.position (joinPositions p) 1) at hp
  rw [hp, position_join_zero, position_join_one]

theorem leftSliceIntegrand_integrable (f : OneL2) (u : TwoL2) (y : Position)
    (hy : MemLp (fun x : Position => u (joinPositions (x, y))) 2 volume) :
    Integrable (fun x : Position => ⟪f x, u (joinPositions (x, y))⟫_ℂ) volume := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f (hy.toLp _)).congr
  filter_upwards [hy.coeFn_toLp] with x hx
  rw [hx]

/-- The partial contraction already used in the full Slater-domain proof is
exactly the genuine Fubini fiber integral, for every original L² wavefunction. -/
theorem leftSliceLp_eq_contractLeft (f : OneL2) (u : TwoL2) :
    leftSliceLp f u = contractLeft f u := by
  apply ext_inner_left ℂ
  intro g
  calc
    ⟪g, leftSliceLp f u⟫_ℂ = ∫ y : Position, ⟪g y, leftSliceIntegral f u y⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [leftSliceLp_coe f u] with y hy
      rw [hy]
    _ = ∫ y : Position, ∫ x : Position, ⟪f x * g y, u (joinPositions (x, y))⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [left_slice_memLp_ae u] with y hy
      change ⟪g y, ∫ x : Position, ⟪f x, u (joinPositions (x, y))⟫_ℂ⟫_ℂ = _
      rw [← integral_inner (leftSliceIntegrand_integrable f u y hy) (g y)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simp only [RCLike.inner_apply, map_mul]
        ring)
    _ = ∫ p : Position × Position, ⟪f p.1 * g p.2, u (joinPositions p)⟫_ℂ ∂(volume.prod volume) :=
      (integral_prod_symm _ (tensor_pairing_integrable f g u)).symm
    _ = ⟪tensor f g, u⟫_ℂ := (tensor_pairing_integral f g u).symm
    _ = ⟪g, contractLeft f u⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (tensorLeft f) g u).symm

theorem contractLeft_ae_integral (f : OneL2) (u : TwoL2) :
    contractLeft f u =ᵐ[volume] fun y : Position =>
      ∫ x : Position, ⟪f x, u (joinPositions (x, y))⟫_ℂ := by
  rw [← leftSliceLp_eq_contractLeft]
  exact leftSliceLp_coe f u

theorem contractLeft_norm_sq_integral (f : OneL2) (u : TwoL2) :
    ‖contractLeft f u‖ ^ 2 =
      ∫ y : Position, ‖∫ x : Position, ⟪f x, u (joinPositions (x, y))⟫_ℂ‖ ^ 2 := by
  rw [Research.HFSobolev.physical_norm_sq_eq_integral (Fin 3)]
  apply integral_congr_ae
  filter_upwards [contractLeft_ae_integral f u] with y hy
  rw [hy]


/-- Actual electron interchange on six-dimensional L². -/
def swapL2 : TwoL2 →ₗᵢ[ℂ] TwoL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ swapIsometry swapIsometry.measurePreserving

theorem swapL2_coe (u : TwoL2) : swapL2 u =ᵐ[volume] fun x => u (swapIsometry x) :=
  Lp.coeFn_compMeasurePreserving u swapIsometry.measurePreserving

theorem swapIsometry_involutive (x : Configuration) : swapIsometry (swapIsometry x) = x := by
  apply splitLinearEquiv.injective
  apply Prod.ext
  · exact (position_swap_zero _).trans (position_swap_one x)
  · exact (position_swap_one _).trans (position_swap_zero x)

theorem swapL2_involutive (u : TwoL2) : swapL2 (swapL2 u) = u := by
  apply Lp.ext
  filter_upwards [swapL2_coe (swapL2 u),
    swapIsometry.measurePreserving.quasiMeasurePreserving.ae_eq_comp (swapL2_coe u)] with x hx hy
  rw [hx]
  change swapL2 u (swapIsometry x) = u (swapIsometry (swapIsometry x)) at hy
  rw [hy, swapIsometry_involutive]

theorem swapL2_tensor (f g : OneL2) : swapL2 (tensor f g) = tensor g f := by
  apply Lp.ext
  filter_upwards [swapL2_coe (tensor f g), tensor_ae g f,
    swapIsometry.measurePreserving.quasiMeasurePreserving.ae_eq_comp (tensor_ae f g)] with x hs ht hp
  change tensor f g (swapIsometry x) =
    f (Research.HFDilation.position (swapIsometry x) 0) *
      g (Research.HFDilation.position (swapIsometry x) 1) at hp
  rw [hs, hp, ht, position_swap_zero, position_swap_one, mul_comm]

theorem swapL2_inner (u v : TwoL2) : ⟪swapL2 u, v⟫_ℂ = ⟪u, swapL2 v⟫_ℂ := by
  have h := swapL2.inner_map_map u (swapL2 v)
  rw [swapL2_involutive] at h
  exact h

theorem contractLeft_swap (f : OneL2) (u : TwoL2) :
    contractLeft f (swapL2 u) = contractRight f u := by
  apply ext_inner_left ℂ
  intro g
  rw [show ⟪g, contractLeft f (swapL2 u)⟫_ℂ = ⟪tensor f g, swapL2 u⟫_ℂ from
    ContinuousLinearMap.adjoint_inner_right (tensorLeft f) g (swapL2 u)]
  rw [← swapL2_inner, swapL2_tensor]
  exact (ContinuousLinearMap.adjoint_inner_right (tensorRight f) g u).symm

section Coulomb

abbrev OneDomain := FormDomain (Fin 3)
abbrev TwoDomain := FormDomain Research.HFDilation.Coord

local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}

/-- The existing physical orthogonal one-body gap, written for every H¹
orbital with its actual ground overlap explicitly subtracted. -/
theorem one_body_gap_with_overlap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : OneDomain) :
    G.value * (‖physical (Fin 3) u‖ ^ 2 -
      ‖⟪physical (Fin 3) r.orbital, physical (Fin 3) u⟫_ℂ‖ ^ 2) ≤
      Research.HFCoulombOperator.coulombForm s Z A u u - r.energy * ‖physical (Fin 3) u‖ ^ 2 := by
  let a := Research.HFVirtualSpace.massOverlap r.orbital u
  let w : OneDomain := u - a • r.orbital
  have hw : ⟪physical (Fin 3) r.orbital, physical (Fin 3) w⟫_ℂ = 0 := by
    change Research.HFVirtualSpace.massOverlap r.orbital (u - a • r.orbital) = 0
    rw [map_sub, map_smul, r.massOverlap_self, smul_eq_mul, mul_one]
    exact sub_self _
  have hφ : ‖physical (Fin 3) r.orbital‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)).mp
    simpa only [one_pow] using r.physical_norm_sq
  have hm : ‖physical (Fin 3) w‖ ^ 2 = ‖physical (Fin 3) u‖ ^ 2 - ‖a‖ ^ 2 := by
    change ‖physical (Fin 3) (u - a • r.orbital)‖ ^ 2 = _
    rw [map_sub, map_smul]
    exact rank_one_remainder_norm _ _ hφ
  have hg := G.bound w hw
  have he := r.affine_oneBody_domain a w
  have hrec : a • r.orbital + w = u := by dsimp only [w]; abel
  rw [hrec] at he
  rw [hm] at hg he
  change G.value * (‖physical (Fin 3) u‖ ^ 2 - ‖a‖ ^ 2) ≤ _
  linarith

def electronGradientForm (i : Fin 2) : TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ :=
  ∑ k : Fin 3, Research.HFTwoElectronOperator.pullbackInner (gradient Research.HFDilation.Coord (i, k))

def electronForm (s : ℝ) (Z : N → ℝ) (A : N → Position) (i : Fin 2) :
    TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ :=
  (s / 2) • electronGradientForm i -
    ∑ j, Z j • Research.HFTwoElectronOperator.nuclearForm (A j) i

theorem electronForm_diagonal (s : ℝ) (Z : N → ℝ) (A : N → Position) (i : Fin 2)
    (u : TwoDomain) :
    electronForm s Z A i u u =
      (s / 2) * (∑ k : Fin 3, ‖gradient Research.HFDilation.Coord (i, k) u‖ ^ 2) -
        ∑ j, Z j * ∫ x : Configuration, Research.HFDilation.nuclearKernel (A j) i x * ‖physical Research.HFDilation.Coord u x‖ ^ 2 := by
  simp only [electronForm, electronGradientForm, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    Research.HFTwoElectronOperator.pullbackInner_diagonal,
    Research.HFTwoElectronOperator.nuclearForm_diagonal]

/-- The sum of the two actual one-electron forms is exactly the original
noninteracting six-dimensional Coulomb form. -/
theorem freeForm_eq_electron_sum (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    Research.HFTwoElectronOperator.coulombForm s 0 Z A =
      electronForm s Z A 0 + electronForm s Z A 1 := by
  ext u v
  simp only [Research.HFTwoElectronOperator.coulombForm,
    Research.HFTwoElectronOperator.gradientForm, electronForm, electronGradientForm,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, zero_smul, add_zero,
    Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  ring


private theorem firstEmbedding_coordinate (k : Fin 3) :
    firstEmbedding (coordinate (Fin 3) k) = coordinate Research.HFDilation.Coord (0, k) := by
  ext p
  rcases p with ⟨i, j⟩
  fin_cases i <;>
    simp [firstEmbedding, splitLinearEquiv, joinPositions, coordinate]

theorem classicalGradient_left_slice (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (k : Fin 3) (x y : Position) :
    classicalGradient (Fin 3) (fun z => u (joinPositions (z, y))) k x =
      classicalGradient Research.HFDilation.Coord u (0, k) (joinPositions (x, y)) := by
  simp only [classicalGradient, slice_derivative u hu, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ u (joinPositions (x, y))) (firstEmbedding (coordinate (Fin 3) k)) = _
  rw [firstEmbedding_coordinate]

def smoothSlice (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (y : Position) : OneDomain :=
  ofSmooth (Fin 3) (fun x => u (joinPositions (x, y))) (slice_contDiff u hu y)
    (slice_hasCompactSupport u hc y)

def sliceMass (u : Configuration → ℂ) (y : Position) : ℝ :=
  ∫ x : Position, ‖u (joinPositions (x, y))‖ ^ 2

def sliceKinetic (u : Configuration → ℂ) (k : Fin 3) (y : Position) : ℝ :=
  ∫ x : Position, ‖classicalGradient Research.HFDilation.Coord u (0, k) (joinPositions (x, y))‖ ^ 2

def sliceNuclear (a : Position) (u : Configuration → ℂ) (y : Position) : ℝ :=
  ∫ x : Position, Research.HFDilation.nuclearKernel a 0 (joinPositions (x, y)) *
    ‖u (joinPositions (x, y))‖ ^ 2

def sliceOverlap (f : OneL2) (u : Configuration → ℂ) (y : Position) : ℂ :=
  ∫ x : Position, ⟪f x, u (joinPositions (x, y))⟫_ℂ

theorem smoothSlice_mass (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (y : Position) : ‖physical (Fin 3) (smoothSlice u hu hc y)‖ ^ 2 = sliceMass u y :=
  Research.HFFormExtension.ofSmooth_massSquared _ _ _

theorem smoothSlice_gradient (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : Fin 3) (y : Position) :
    ‖gradient (Fin 3) k (smoothSlice u hu hc y)‖ ^ 2 = sliceKinetic u k y := by
  rw [physical_norm_sq_eq_integral (Fin 3)]
  apply integral_congr_ae
  filter_upwards [ofSmooth_gradient (Fin 3) (fun x => u (joinPositions (x, y)))
    (slice_contDiff u hu y) (slice_hasCompactSupport u hc y) k] with x hx
  change gradient (Fin 3) k (smoothSlice u hu hc y) x =
    classicalGradient (Fin 3) (fun z => u (joinPositions (z, y))) k x at hx
  rw [hx, classicalGradient_left_slice u hu]

theorem smoothSlice_nuclear (a : Position) (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (y : Position) :
    Research.HFCoulombOperator.nuclearForm a (smoothSlice u hu hc y) (smoothSlice u hu hc y) =
      sliceNuclear a u y := by
  rw [Research.HFCoulombOperator.nuclearForm_diagonal]
  apply integral_congr_ae
  filter_upwards [ofSmooth_physical (Fin 3) (fun x => u (joinPositions (x, y)))
    (slice_contDiff u hu y) (slice_hasCompactSupport u hc y)] with x hx
  change Research.HFCoulombForm.coulomb (x - a) *
    ‖physical (Fin 3) (smoothSlice u hu hc y) x‖ ^ 2 = _
  change physical (Fin 3) (smoothSlice u hu hc y) x = u (joinPositions (x, y)) at hx
  rw [hx]
  change _ = ‖Research.HFDilation.position (joinPositions (x, y)) 0 - a‖⁻¹ * _
  rw [position_join_zero]
  rfl

theorem smoothSlice_overlap (f : OneL2) (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (y : Position) :
    ⟪f, physical (Fin 3) (smoothSlice u hu hc y)⟫_ℂ = sliceOverlap f u y := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ofSmooth_physical (Fin 3) (fun x => u (joinPositions (x, y)))
    (slice_contDiff u hu y) (slice_hasCompactSupport u hc y)] with x hx
  change physical (Fin 3) (smoothSlice u hu hc y) x = u (joinPositions (x, y)) at hx
  rw [hx]

theorem smoothSlice_energy (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (y : Position) :
    Research.HFCoulombOperator.coulombForm s Z A (smoothSlice u hu hc y) (smoothSlice u hu hc y) =
      (s / 2) * (∑ k : Fin 3, sliceKinetic u k y) - ∑ j, Z j * sliceNuclear (A j) u y := by
  simp only [Research.HFCoulombOperator.coulombForm, Research.HFCoulombOperator.gradientForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, Research.HFCoulombOperator.pullbackInner_diagonal,
    smoothSlice_gradient u hu hc, smoothSlice_nuclear]

/-- The actual nuclear density of a smooth state is integrable on R⁶. -/
theorem smooth_nuclearDensity_integrable (a : Position) (i : Fin 2)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x : Configuration => Research.HFDilation.nuclearKernel a i x * ‖u x‖ ^ 2) volume := by
  have hi := Research.HFTwoElectronOperator.weightedDensity_integrable
    (Research.HFTwoElectronOperator.nuclear a i) (ofSmooth Research.HFDilation.Coord u hu hc)
  apply hi.congr
  filter_upwards [ofSmooth_physical Research.HFDilation.Coord u hu hc] with x hx
  change Research.HFDilation.nuclearKernel a i x *
    ‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc) x‖ ^ 2 = _
  rw [hx]

theorem electronForm_ofSmooth (s : ℝ) (Z : N → ℝ) (A : N → Position) (i : Fin 2)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    electronForm s Z A i (ofSmooth Research.HFDilation.Coord u hu hc)
      (ofSmooth Research.HFDilation.Coord u hu hc) =
      (s / 2) * (∑ k : Fin 3, ∫ x : Configuration, ‖classicalGradient Research.HFDilation.Coord u (i, k) x‖ ^ 2) -
        ∑ j, Z j * ∫ x : Configuration, Research.HFDilation.nuclearKernel (A j) i x * ‖u x‖ ^ 2 := by
  rw [electronForm_diagonal]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [physical_norm_sq_eq_integral Research.HFDilation.Coord]
    exact integral_congr_ae ((ofSmooth_gradient Research.HFDilation.Coord u hu hc (i, k)).fun_comp
      (fun z : ℂ => ‖z‖ ^ 2))
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply integral_congr_ae
    filter_upwards [ofSmooth_physical Research.HFDilation.Coord u hu hc] with x hx
    rw [hx]


private theorem left_slices_integrable {f : Configuration → ℝ} (hf : Integrable f volume) :
    Integrable (fun y : Position => ∫ x : Position, f (joinPositions (x, y))) volume :=
  ((integrable_split_iff f).mpr hf).integral_prod_right

private theorem integral_left_slices {f : Configuration → ℝ} (hf : Integrable f volume) :
    (∫ y : Position, ∫ x : Position, f (joinPositions (x, y))) = ∫ z : Configuration, f z :=
  (integral_prod_symm _ ((integrable_split_iff f).mpr hf)).symm.trans (integral_split f)

theorem sliceMass_integrable (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (sliceMass u) volume :=
  left_slices_integrable ((hu.continuous.memLp_of_hasCompactSupport hc : MemLp u 2 volume).integrable_norm_pow (by norm_num))

theorem sliceKinetic_integrable (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : Fin 3) : Integrable (sliceKinetic u k) volume :=
  left_slices_integrable ((classicalGradient_memLp Research.HFDilation.Coord u hu hc (0, k)).integrable_norm_pow (by norm_num))

theorem sliceNuclear_integrable (a : Position) (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (sliceNuclear a u) volume :=
  left_slices_integrable (smooth_nuclearDensity_integrable a 0 u hu hc)

theorem integral_sliceMass (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : (∫ y : Position, sliceMass u y) =
      ‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 := by
  have hi := (hu.continuous.memLp_of_hasCompactSupport hc : MemLp u 2 volume).integrable_norm_pow (by norm_num)
  exact (integral_left_slices hi).trans (ofSmooth_massSquared u hu hc).symm

theorem integral_sliceKinetic (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : Fin 3) : (∫ y : Position, sliceKinetic u k y) =
      ∫ x : Configuration, ‖classicalGradient Research.HFDilation.Coord u (0, k) x‖ ^ 2 :=
  integral_left_slices ((classicalGradient_memLp Research.HFDilation.Coord u hu hc (0, k)).integrable_norm_pow (by norm_num))

theorem integral_sliceNuclear (a : Position) (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : (∫ y : Position, sliceNuclear a u y) =
      ∫ x : Configuration, Research.HFDilation.nuclearKernel a 0 x * ‖u x‖ ^ 2 :=
  integral_left_slices (smooth_nuclearDensity_integrable a 0 u hu hc)

theorem leftSliceIntegral_ofSmooth (f : OneL2) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    leftSliceIntegral f (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc))
      =ᵐ[volume] sliceOverlap f u := by
  have hp := join_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (ofSmooth_physical Research.HFDilation.Coord u hu hc)
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure Position))
    (ν := (volume : Measure Position))).quasiMeasurePreserving.ae_eq_comp hp
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  change physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)
    (joinPositions (x, y)) = u (joinPositions (x, y)) at hx
  rw [hx]

theorem sliceOverlap_memLp (f : OneL2) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : MemLp (sliceOverlap f u) 2 volume :=
  (memLp_congr_ae (leftSliceIntegral_ofSmooth f u hu hc)).mp
    (leftSliceIntegral_memLp f (physical Research.HFDilation.Coord
      (ofSmooth Research.HFDilation.Coord u hu hc)))

theorem integral_sliceOverlap_norm_sq (f : OneL2) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ y : Position, ‖sliceOverlap f u y‖ ^ 2) =
      ‖contractLeft f (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc))‖ ^ 2 := by
  rw [contractLeft_norm_sq_integral]
  apply integral_congr_ae
  exact (leftSliceIntegral_ofSmooth f u hu hc).symm.fun_comp (fun z : ℂ => ‖z‖ ^ 2)

theorem smoothSlice_energy_integrable (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun y : Position => Research.HFCoulombOperator.coulombForm s Z A
      (smoothSlice u hu hc y) (smoothSlice u hu hc y)) volume := by
  have hK := (integrable_finset_sum Finset.univ
    (fun k _ => sliceKinetic_integrable u hu hc k)).const_mul (s / 2)
  have hV := integrable_finset_sum Finset.univ
    (fun j _ => (sliceNuclear_integrable (A j) u hu hc).const_mul (Z j))
  exact (hK.sub hV).congr (.of_forall (fun y => (smoothSlice_energy s Z A u hu hc y).symm))

/-- Exact Fubini identity for the first real Coulomb form on a smooth compact
state; every term is an actual integral and all integral interchanges have
proved integrability. -/
theorem firstForm_eq_integral_slices (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    electronForm s Z A 0 (ofSmooth Research.HFDilation.Coord u hu hc)
      (ofSmooth Research.HFDilation.Coord u hu hc) =
      ∫ y : Position, Research.HFCoulombOperator.coulombForm s Z A
        (smoothSlice u hu hc y) (smoothSlice u hu hc y) := by
  have hK := integrable_finset_sum Finset.univ (fun k _ => sliceKinetic_integrable u hu hc k)
  have hV := integrable_finset_sum Finset.univ
    (fun j _ => (sliceNuclear_integrable (A j) u hu hc).const_mul (Z j))
  rw [electronForm_ofSmooth]
  symm
  calc
    _ = ∫ y : Position, (s / 2) * (∑ k : Fin 3, sliceKinetic u k y) -
        ∑ j, Z j * sliceNuclear (A j) u y :=
      integral_congr_ae (.of_forall (fun y => smoothSlice_energy s Z A u hu hc y))
    _ = _ := by
      rw [integral_sub (hK.const_mul (s / 2)) hV, integral_const_mul,
        integral_finset_sum Finset.univ (fun k _ => sliceKinetic_integrable u hu hc k),
        integral_finset_sum Finset.univ (fun j _ => (sliceNuclear_integrable (A j) u hu hc).const_mul (Z j))]
      simp only [integral_const_mul, integral_sliceKinetic u hu hc, integral_sliceNuclear _ u hu hc]

/-- The actual first-electron form gap for every C∞ compact six-dimensional
wavefunction, retaining the genuine partial projection correction. -/
theorem smooth_first_electron_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    G.value * (‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 -
      ‖contractLeft (physical (Fin 3) r.orbital)
        (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc))‖ ^ 2) ≤
      electronForm s Z A 0 (ofSmooth Research.HFDilation.Coord u hu hc)
        (ofSmooth Research.HFDilation.Coord u hu hc) -
      r.energy * ‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 := by
  let f := physical (Fin 3) r.orbital
  have hM := sliceMass_integrable u hu hc
  have hO := (sliceOverlap_memLp f u hu hc).integrable_norm_pow (by norm_num)
  have hE := smoothSlice_energy_integrable s Z A u hu hc
  have hp (y : Position) : G.value * (sliceMass u y - ‖sliceOverlap f u y‖ ^ 2) ≤
      Research.HFCoulombOperator.coulombForm s Z A (smoothSlice u hu hc y) (smoothSlice u hu hc y) -
        r.energy * sliceMass u y := by
    have h := one_body_gap_with_overlap r G (smoothSlice u hu hc y)
    rw [smoothSlice_mass, smoothSlice_overlap] at h
    exact h
  have h := integral_mono ((hM.sub hO).const_mul G.value) (hE.sub (hM.const_mul r.energy)) hp
  change (∫ y : Position, G.value * (sliceMass u y - ‖sliceOverlap f u y‖ ^ 2)) ≤
    ∫ y : Position, Research.HFCoulombOperator.coulombForm s Z A
      (smoothSlice u hu hc y) (smoothSlice u hu hc y) - r.energy * sliceMass u y at h
  rw [integral_const_mul, integral_sub hM hO, integral_sub hE (hM.const_mul r.energy),
    integral_const_mul, integral_sliceMass u hu hc, integral_sliceOverlap_norm_sq f u hu hc,
    ← firstForm_eq_integral_slices s Z A u hu hc] at h
  exact h


private theorem swap_first_coordinate (k : Fin 3) :
    swapIsometry (coordinate Research.HFDilation.Coord (0, k)) =
      coordinate Research.HFDilation.Coord (1, k) := by
  ext p
  rcases p with ⟨i, j⟩
  fin_cases i <;>
    simp [swapIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
      coordinate, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem classicalGradient_swap_first (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (k : Fin 3) (x : Configuration) :
    classicalGradient Research.HFDilation.Coord (fun z => u (swapIsometry z)) (0, k) x =
      classicalGradient Research.HFDilation.Coord u (1, k) (swapIsometry x) := by
  have hd := ((hu.differentiable (by simp)) (swapIsometry x)).hasFDerivAt.comp x
    swapIsometry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  change (fderiv ℝ (u ∘ swapIsometry) x) (coordinate Research.HFDilation.Coord (0, k)) = _
  rw [hd.fderiv]
  change (fderiv ℝ u (swapIsometry x)) (swapIsometry (coordinate Research.HFDilation.Coord (0, k))) = _
  rw [swap_first_coordinate]
  rfl

def swappedSmooth (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : TwoDomain :=
  ofSmooth Research.HFDilation.Coord (fun x => u (swapIsometry x))
    (hu.comp swapIsometry.toContinuousLinearEquiv.contDiff)
    (hc.comp_homeomorph swapIsometry.toHomeomorph)

theorem swappedSmooth_physical (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    physical Research.HFDilation.Coord (swappedSmooth u hu hc) =
      swapL2 (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)) := by
  apply Lp.ext
  filter_upwards [ofSmooth_physical Research.HFDilation.Coord (fun x => u (swapIsometry x))
    (hu.comp swapIsometry.toContinuousLinearEquiv.contDiff) (hc.comp_homeomorph swapIsometry.toHomeomorph),
    swapL2_coe (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)),
    swapIsometry.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (ofSmooth_physical Research.HFDilation.Coord u hu hc)] with x hw hs hux
  change physical Research.HFDilation.Coord (swappedSmooth u hu hc) x = u (swapIsometry x) at hw
  change physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)
    (swapIsometry x) = u (swapIsometry x) at hux
  exact hw.trans (hux.symm.trans hs.symm)

/-- Exchanging the actual spatial coordinates exchanges the two Coulomb
one-body forms, with no assumed tensor expansion. -/
theorem firstForm_swappedSmooth (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    electronForm s Z A 0 (swappedSmooth u hu hc) (swappedSmooth u hu hc) =
      electronForm s Z A 1 (ofSmooth Research.HFDilation.Coord u hu hc)
        (ofSmooth Research.HFDilation.Coord u hu hc) := by
  unfold swappedSmooth
  rw [electronForm_ofSmooth, electronForm_ofSmooth]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [classicalGradient_swap_first u hu]
    exact swapIsometry.measurePreserving.integral_comp swapIsometry.toHomeomorph.measurableEmbedding
      (fun x : Configuration => ‖classicalGradient Research.HFDilation.Coord u (1, k) x‖ ^ 2)
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    calc
      _ = ∫ x : Configuration, Research.HFDilation.nuclearKernel (A j) 1 (swapIsometry x) *
          ‖u (swapIsometry x)‖ ^ 2 := by
        apply integral_congr_ae
        exact .of_forall (fun x => by
          simp only [Research.HFDilation.nuclearKernel, position_swap_one])
      _ = _ := swapIsometry.measurePreserving.integral_comp
        swapIsometry.toHomeomorph.measurableEmbedding
        (fun x : Configuration => Research.HFDilation.nuclearKernel (A j) 1 x * ‖u x‖ ^ 2)

theorem smooth_second_electron_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    G.value * (‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 -
      ‖contractRight (physical (Fin 3) r.orbital)
        (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc))‖ ^ 2) ≤
      electronForm s Z A 1 (ofSmooth Research.HFDilation.Coord u hu hc)
        (ofSmooth Research.HFDilation.Coord u hu hc) -
      r.energy * ‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 := by
  have h := smooth_first_electron_gap r G (fun x => u (swapIsometry x))
    (hu.comp swapIsometry.toContinuousLinearEquiv.contDiff)
    (hc.comp_homeomorph swapIsometry.toHomeomorph)
  change G.value * (‖physical Research.HFDilation.Coord (swappedSmooth u hu hc)‖ ^ 2 -
    ‖contractLeft (physical (Fin 3) r.orbital)
      (physical Research.HFDilation.Coord (swappedSmooth u hu hc))‖ ^ 2) ≤
    electronForm s Z A 0 (swappedSmooth u hu hc) (swappedSmooth u hu hc) -
      r.energy * ‖physical Research.HFDilation.Coord (swappedSmooth u hu hc)‖ ^ 2 at h
  rw [firstForm_swappedSmooth, swappedSmooth_physical, swapL2.norm_map, contractLeft_swap] at h
  exact h

/-- The complete six-dimensional scalar free two-electron gap on smooth
compact functions, derived from actual slicing and commuting factor projections. -/
theorem smooth_free_two_particle_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    G.value * (‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 -
      ‖⟪tensor (physical (Fin 3) r.orbital) (physical (Fin 3) r.orbital),
        physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)⟫_ℂ‖ ^ 2) ≤
      Research.HFTwoElectronOperator.coulombForm s 0 Z A
        (ofSmooth Research.HFDilation.Coord u hu hc) (ofSmooth Research.HFDilation.Coord u hu hc) -
      2 * r.energy * ‖physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc)‖ ^ 2 := by
  have hφ : ‖physical (Fin 3) r.orbital‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)).mp
    simpa only [one_pow] using r.physical_norm_sq
  have hL := smooth_first_electron_gap r G u hu hc
  have hR := smooth_second_electron_gap r G u hu hc
  have hP := factor_projection_norm_bound (physical (Fin 3) r.orbital) hφ
    (physical Research.HFDilation.Coord (ofSmooth Research.HFDilation.Coord u hu hc))
  have hGP := mul_le_mul_of_nonneg_left hP G.positive.le
  rw [freeForm_eq_electron_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
  nlinarith

/-- The actual tensor gap on the entire distributional H¹(R⁶) form domain.
No regularity of the original state's slices or a tensor-basis expansion is
assumed; extension uses the already proved actual C∞c density in H¹. -/
theorem free_two_particle_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : TwoDomain) :
    G.value * (‖physical Research.HFDilation.Coord u‖ ^ 2 -
      ‖⟪tensor (physical (Fin 3) r.orbital) (physical (Fin 3) r.orbital),
        physical Research.HFDilation.Coord u⟫_ℂ‖ ^ 2) ≤
      Research.HFTwoElectronOperator.coulombForm s 0 Z A u u -
        2 * r.energy * ‖physical Research.HFDilation.Coord u‖ ^ 2 := by
  let T := tensor (physical (Fin 3) r.orbital) (physical (Fin 3) r.orbital)
  let C := (innerSL ℂ T).comp (physical Research.HFDilation.Coord)
  let S : Set TwoDomain := {v | G.value * (‖physical Research.HFDilation.Coord v‖ ^ 2 - ‖C v‖ ^ 2) ≤
    Research.HFTwoElectronOperator.coulombForm s 0 Z A v v -
      2 * r.energy * ‖physical Research.HFDilation.Coord v‖ ^ 2}
  have hM : Continuous (fun v : TwoDomain => ‖physical Research.HFDilation.Coord v‖ ^ 2) :=
    (physical Research.HFDilation.Coord).continuous.norm.pow 2
  have hC : Continuous (fun v : TwoDomain => ‖C v‖ ^ 2) := C.continuous.norm.pow 2
  have hE : Continuous (fun v : TwoDomain => Research.HFTwoElectronOperator.coulombForm s 0 Z A v v) :=
    (Research.HFTwoElectronOperator.coulombForm s 0 Z A).continuous.clm_apply continuous_id
  have hclosed : IsClosed S := isClosed_le
    (continuous_const.mul (hM.sub hC)) (hE.sub (continuous_const.mul hM))
  have hcore : Research.HFMollification.SmoothCore Research.HFDilation.Coord ⊆ S := by
    rintro v ⟨w, hw, hc, rfl⟩
    exact smooth_free_two_particle_gap r G w hw hc
  exact (closure_minimal hcore hclosed) ((Research.HFMollification.smoothCore_dense Research.HFDilation.Coord) u)


/-- The first form on an arbitrary actual H¹ tensor acts on the first factor. -/
theorem electronForm_tensor_first (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : OneDomain) :
    electronForm s Z A 0 (Research.HFWedgeDomain.tensorDomain f g)
      (Research.HFWedgeDomain.tensorDomain f g) =
      Research.HFCoulombOperator.coulombForm s Z A f f * ‖physical (Fin 3) g‖ ^ 2 := by
  simp only [electronForm, electronGradientForm,
    Research.HFTwoElectronOperator.nuclearForm, Research.HFTwoElectronOperator.potentialForm,
    Research.HFCoulombOperator.coulombForm, Research.HFCoulombOperator.gradientForm,
    Research.HFCoulombOperator.nuclearForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, Research.HFTwoElectronOperator.pullbackInner_diagonal,
    Research.HFCoulombOperator.pullbackInner_diagonal,
    Research.HFWedgeDomain.tensorDomain_gradient_first,
    Research.HFSlaterEnergy.weighted_tensor_first, tensor_norm, mul_pow,
    ← Finset.sum_mul]
  rw [sub_mul]
  congr 1
  · ring
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The second form acts on the other factor, for the full H¹ tensor map. -/
theorem electronForm_tensor_second (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : OneDomain) :
    electronForm s Z A 1 (Research.HFWedgeDomain.tensorDomain f g)
      (Research.HFWedgeDomain.tensorDomain f g) =
      ‖physical (Fin 3) f‖ ^ 2 * Research.HFCoulombOperator.coulombForm s Z A g g := by
  simp only [electronForm, electronGradientForm,
    Research.HFTwoElectronOperator.nuclearForm, Research.HFTwoElectronOperator.potentialForm,
    Research.HFCoulombOperator.coulombForm, Research.HFCoulombOperator.gradientForm,
    Research.HFCoulombOperator.nuclearForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, Research.HFTwoElectronOperator.pullbackInner_diagonal,
    Research.HFCoulombOperator.pullbackInner_diagonal,
    Research.HFWedgeDomain.tensorDomain_gradient_second,
    Research.HFSlaterEnergy.weighted_tensor_second, tensor_norm, mul_pow]
  rw [← Finset.mul_sum]
  simp_rw [mul_left_comm (Z _) (‖physical (Fin 3) f‖ ^ 2)]
  rw [← Finset.mul_sum]
  ring

/-- The true product of the physical one-body ground state, as an H¹(R⁶) state. -/
def productGround (r : Research.HFVirtualSpace.GroundReference s Z A) : TwoDomain :=
  Research.HFWedgeDomain.tensorDomain r.orbital r.orbital

theorem productGround_physical (r : Research.HFVirtualSpace.GroundReference s Z A) :
    physical Research.HFDilation.Coord (productGround r) =
      tensor (physical (Fin 3) r.orbital) (physical (Fin 3) r.orbital) := rfl

theorem productGround_mass (r : Research.HFVirtualSpace.GroundReference s Z A) :
    ‖physical Research.HFDilation.Coord (productGround r)‖ ^ 2 = 1 := by
  rw [productGround_physical, tensor_norm, mul_pow, r.physical_norm_sq, one_mul]

theorem productGround_energy (r : Research.HFVirtualSpace.GroundReference s Z A) :
    Research.HFTwoElectronOperator.coulombForm s 0 Z A (productGround r) (productGround r) =
      2 * r.energy := by
  have he : Research.HFCoulombOperator.coulombForm s Z A r.orbital r.orbital = r.energy := by
    rw [r.equation, Research.HFCoulombOperator.massForm_diagonal, r.normalized, mul_one]
  rw [freeForm_eq_electron_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
  change electronForm s Z A 0 (Research.HFWedgeDomain.tensorDomain r.orbital r.orbital)
    (Research.HFWedgeDomain.tensorDomain r.orbital r.orbital) +
      electronForm s Z A 1 (Research.HFWedgeDomain.tensorDomain r.orbital r.orbital)
        (Research.HFWedgeDomain.tensorDomain r.orbital r.orbital) = _
  rw [electronForm_tensor_first, electronForm_tensor_second, r.physical_norm_sq, he]
  ring

/-- The actual noninteracting form has bottom 2ε on the whole scalar H¹(R⁶),
with no slice hypothesis and no finite tensor expansion premise. -/
theorem free_two_particle_lower (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (u : TwoDomain) :
    2 * r.energy * ‖physical Research.HFDilation.Coord u‖ ^ 2 ≤
      Research.HFTwoElectronOperator.coulombForm s 0 Z A u u := by
  have h := free_two_particle_gap r G u
  have hi := norm_inner_le_norm (𝕜 := ℂ)
    (physical Research.HFDilation.Coord (productGround r)) (physical Research.HFDilation.Coord u)
  have hs := mul_self_le_mul_self (norm_nonneg _) hi
  rw [← pow_two, ← pow_two, mul_pow, productGround_mass, one_mul, productGround_physical] at hs
  have hn := mul_nonneg G.positive.le (sub_nonneg.mpr hs)
  linarith

end Coulomb

end Research.HFTensorSpectral
