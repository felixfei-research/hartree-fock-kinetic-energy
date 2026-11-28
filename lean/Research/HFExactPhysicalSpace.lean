import Research.HFTensorSpectral
import Research.HFActualGround
import Research.HFExactResponse

/-!
# The complete physical fermionic two-electron energy space

The spatial domain is the actual distributional H¹(R⁶), with all four complex
spin components. Antisymmetry is imposed by the true coordinate exchange on
Lebesgue L², and every physical weak-H¹ representative will be identified with
this closed subspace. The virtual norm is constructed from the free Coulomb
form, rather than postulated.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactPhysicalSpace

open MeasureTheory Research.HFSobolev Research.HFTensorSpectral Research.HFSlaterDomain
open scoped InnerProductSpace ComplexConjugate BigOperators Topology

abbrev Coord := Research.HFDilation.Coord
abbrev SpinIndex := Fin 2 × Fin 2
abbrev SpinDomain := SpinIndex → TwoDomain
abbrev SpinPhysical := PiLp 2 (fun _ : SpinIndex => TwoL2)

local instance : InnerProductSpace ℝ SpinPhysical := InnerProductSpace.rclikeToReal ℂ SpinPhysical
local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (TwoDomain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (SpinDomain →L[ℂ] ℂ) := inferInstance

def spinPhysical : SpinDomain →L[ℂ] SpinPhysical :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : SpinIndex => TwoL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun st => (physical Coord).comp (ContinuousLinearMap.proj st)))

theorem spinPhysical_apply (U : SpinDomain) (st : SpinIndex) :
    spinPhysical U st = physical Coord (U st) := rfl

theorem spinPhysical_norm_sq (U : SpinDomain) :
    ‖spinPhysical U‖ ^ 2 = ∑ st, ‖physical Coord (U st)‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem spin_inner_self_re (U : SpinDomain) :
    (⟪spinPhysical U, spinPhysical U⟫_ℂ).re = ‖spinPhysical U‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) (spinPhysical U)).symm

theorem spinPhysical_injective : Function.Injective spinPhysical := by
  intro U V h
  funext st
  exact physical_injective Coord (congrArg (fun x : SpinPhysical => x st) h)

/-- The actual fermionic exchange defect; its kernel is closed in full H¹. -/
def exchangeDefect : SpinDomain →L[ℂ] (SpinIndex → TwoL2) :=
  ContinuousLinearMap.pi (fun st =>
    (physical Coord).comp (ContinuousLinearMap.proj st) +
      swapL2.toContinuousLinearMap.comp ((physical Coord).comp (ContinuousLinearMap.proj (st.2, st.1))))

def fermionicSpace : Submodule ℂ SpinDomain := LinearMap.ker exchangeDefect.toLinearMap

theorem mem_fermionicSpace (U : SpinDomain) : U ∈ fermionicSpace ↔
    ∀ st : SpinIndex, physical Coord (U st) + swapL2 (physical Coord (U (st.2, st.1))) = 0 := by
  change exchangeDefect U = 0 ↔ _
  exact funext_iff

instance fermionic_completeSpace : CompleteSpace fermionicSpace :=
  (ContinuousLinearMap.isClosed_ker exchangeDefect).completeSpace_coe

local instance : NormedAddCommGroup fermionicSpace := inferInstance
local instance : NormedSpace ℂ fermionicSpace := inferInstance

theorem fermionic_swap (U : fermionicSpace) (st : SpinIndex) :
    swapL2 (physical Coord (U.val st)) = -physical Coord (U.val (st.2, st.1)) := by
  have h := (mem_fermionicSpace U.val).mp U.property (st.2, st.1)
  change physical Coord (U.val (st.2, st.1)) + swapL2 (physical Coord (U.val st)) = 0 at h
  apply eq_neg_of_add_eq_zero_left
  exact (add_comm _ _).trans h

/-- The coefficient is the physical 1/√2 normalization of the spin singlet. -/
def singletScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem singletScale_conj : starRingEnd ℂ singletScale = singletScale := by
  simp [singletScale]

theorem singletScale_norm_sq : ‖singletScale‖ ^ 2 = (1 / 2 : ℝ) := by
  simp only [singletScale, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def singletCoefficient (st : SpinIndex) : ℂ :=
  if st = (0, 1) then singletScale else if st = (1, 0) then -singletScale else 0

theorem singletCoefficient_swap (st : SpinIndex) :
    singletCoefficient (st.2, st.1) = -singletCoefficient st := by
  rcases st with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [singletCoefficient]

theorem singletCoefficient_norm_sum : (∑ st : SpinIndex, ‖singletCoefficient st‖ ^ 2) = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [singletCoefficient, singletScale_norm_sq]

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}

/-- The actual noninteracting two-electron singlet ground vector. -/
def groundSpin (r : Research.HFVirtualSpace.GroundReference s Z A) : SpinDomain :=
  fun st => singletCoefficient st • productGround r

theorem groundSpin_mem (r : Research.HFVirtualSpace.GroundReference s Z A) :
    groundSpin r ∈ fermionicSpace := by
  rw [mem_fermionicSpace]
  intro st
  change physical Coord (singletCoefficient st • productGround r) +
    swapL2 (physical Coord (singletCoefficient (st.2, st.1) • productGround r)) = 0
  simp only [map_smul, singletCoefficient_swap]
  rw [productGround_physical, swapL2_tensor, neg_smul, add_neg_cancel]

def ground (r : Research.HFVirtualSpace.GroundReference s Z A) : fermionicSpace :=
  ⟨groundSpin r, groundSpin_mem r⟩

theorem groundSpin_mass (r : Research.HFVirtualSpace.GroundReference s Z A) :
    ‖spinPhysical (groundSpin r)‖ ^ 2 = 1 := by
  rw [spinPhysical_norm_sq]
  simp only [groundSpin, map_smul, norm_smul, mul_pow, productGround_mass, mul_one]
  exact singletCoefficient_norm_sum

def spatialOverlap (r : Research.HFVirtualSpace.GroundReference s Z A) (U : SpinDomain)
    (st : SpinIndex) : ℂ := ⟪physical Coord (productGround r), physical Coord (U st)⟫_ℂ

theorem spatialOverlap_swap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (U : fermionicSpace) (st : SpinIndex) :
    spatialOverlap r U.val (st.2, st.1) = -spatialOverlap r U.val st := by
  have h := congrArg (fun v : TwoL2 => ⟪physical Coord (productGround r), v⟫_ℂ)
    (fermionic_swap U st)
  dsimp only at h
  rw [inner_neg_right, ← swapL2_inner, productGround_physical, swapL2_tensor] at h
  change spatialOverlap r U.val st = -spatialOverlap r U.val (st.2, st.1) at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem spatialOverlap_diagonal (r : Research.HFVirtualSpace.GroundReference s Z A)
    (U : fermionicSpace) (i : Fin 2) : spatialOverlap r U.val (i, i) = 0 := by
  have h := spatialOverlap_swap r U (i, i)
  have h2 : (2 : ℂ) * spatialOverlap r U.val (i, i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem groundSpin_overlap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (U : fermionicSpace) :
    ⟪spinPhysical (groundSpin r), spinPhysical U.val⟫_ℂ =
      (2 : ℂ) * singletScale * spatialOverlap r U.val (0, 1) := by
  rw [PiLp.inner_apply]
  simp only [spinPhysical_apply, groundSpin, map_smul, inner_smul_left,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have h10 := spatialOverlap_swap r U (0, 1)
  dsimp only [spatialOverlap] at h10
  norm_num [singletCoefficient, singletScale_conj]
  rw [h10]
  dsimp only [spatialOverlap]
  ring

/-- Antisymmetry removes the three spurious spatial-product spin directions:
the complete physical ground coefficient is exactly the singlet coefficient. -/
theorem fermionic_overlap_identity (r : Research.HFVirtualSpace.GroundReference s Z A)
    (U : fermionicSpace) :
    (∑ st : SpinIndex, ‖spatialOverlap r U.val st‖ ^ 2) =
      ‖⟪spinPhysical (groundSpin r), spinPhysical U.val⟫_ℂ‖ ^ 2 := by
  rw [groundSpin_overlap, norm_mul, norm_mul, mul_pow, mul_pow, singletScale_norm_sq]
  have h10 := spatialOverlap_swap r U (0, 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, spatialOverlap_diagonal, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), h10, norm_neg, zero_add, add_zero]
  norm_num
  ring

def spinFreeForm (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  ∑ st : SpinIndex, (Research.HFTwoElectronOperator.coulombForm s 0 Z A).bilinearComp
    (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem spinFreeForm_apply (s : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    spinFreeForm s Z A U V = ∑ st, Research.HFTwoElectronOperator.coulombForm s 0 Z A (U st) (V st) := by
  simp only [spinFreeForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply]

/-- The full fermionic free spectral gap, derived on the actual closed
antisymmetric H¹(R⁶;ℂ⁴) space from the true one-body gap and Fubini. -/
theorem fermionic_free_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (U : fermionicSpace) :
    G.value * (‖spinPhysical U.val‖ ^ 2 -
      ‖⟪spinPhysical (groundSpin r), spinPhysical U.val⟫_ℂ‖ ^ 2) ≤
      spinFreeForm s Z A U.val U.val - 2 * r.energy * ‖spinPhysical U.val‖ ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun st _ => free_two_particle_gap r G (U.val st))
  simp only [← productGround_physical] at h
  change (∑ st : SpinIndex, G.value * (‖physical Coord (U.val st)‖ ^ 2 -
    ‖spatialOverlap r U.val st‖ ^ 2)) ≤ _ at h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← spinPhysical_norm_sq,
    fermionic_overlap_identity] at h
  rw [Finset.sum_sub_distrib, ← spinFreeForm_apply, ← Finset.mul_sum, ← spinPhysical_norm_sq] at h
  exact h


/-- Complex sesquilinear Coulomb forms retain both real and imaginary
variations of every actual spatial state. -/
def scalarComplexPullback (L : TwoDomain →L[ℂ] TwoL2) :
    TwoDomain →L⋆[ℂ] TwoDomain →L[ℂ] ℂ := (innerSL ℂ).bilinearComp L L

theorem scalarComplexPullback_re (L : TwoDomain →L[ℂ] TwoL2) (u v : TwoDomain) :
    (scalarComplexPullback L u v).re = Research.HFTwoElectronOperator.pullbackInner L u v := by
  rw [Research.HFTwoElectronOperator.pullbackInner_apply]
  change (⟪L u, L v⟫_ℂ).re = ⟪L u, L v⟫_ℝ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  exact (integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (L u) (L v))).symm

def scalarComplexFree (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    TwoDomain →L⋆[ℂ] TwoDomain →L[ℂ] ℂ :=
  ((s / 2 : ℝ) : ℂ) • (∑ k : Coord, scalarComplexPullback (gradient Coord k)) -
    ∑ ji : N × Fin 2, (Z ji.1 : ℂ) • scalarComplexPullback
      (Research.HFTwoElectronOperator.weightedMap (Research.HFTwoElectronOperator.nuclear (A ji.1) ji.2))

theorem scalarComplexFree_re (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : TwoDomain) :
    (scalarComplexFree s Z A u v).re = Research.HFTwoElectronOperator.coulombForm s 0 Z A u v := by
  simp only [scalarComplexFree, Research.HFTwoElectronOperator.coulombForm,
    Research.HFTwoElectronOperator.gradientForm, Research.HFTwoElectronOperator.nuclearForm,
    Research.HFTwoElectronOperator.potentialForm,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    add_zero, smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, scalarComplexPullback_re]

theorem scalarComplexFree_hermitian (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : TwoDomain) :
    starRingEnd ℂ (scalarComplexFree s Z A v u) = scalarComplexFree s Z A u v := by
  simp only [scalarComplexFree, scalarComplexPullback,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply,
    smul_eq_mul, map_sub, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]

def spinComplexFree (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ :=
  ∑ st : SpinIndex, (scalarComplexFree s Z A).bilinearComp
    (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem spinComplexFree_apply (s : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    spinComplexFree s Z A U V = ∑ st, scalarComplexFree s Z A (U st) (V st) := by
  simp only [spinComplexFree, ContinuousLinearMap.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply]

theorem spinComplexFree_re (s : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    (spinComplexFree s Z A U V).re = spinFreeForm s Z A U V := by
  simp only [spinComplexFree_apply, Complex.re_sum, scalarComplexFree_re, spinFreeForm_apply]

def spinMassForm : SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp spinPhysical spinPhysical

theorem spinMassForm_apply (U V : SpinDomain) :
    spinMassForm U V = ⟪spinPhysical U, spinPhysical V⟫_ℂ := rfl

def shiftedComplex (s ε : ℝ) (Z : N → ℝ) (A : N → Position) :
    SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ := spinComplexFree s Z A - (ε : ℂ) • spinMassForm

theorem shiftedComplex_re (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    (shiftedComplex s ε Z A U V).re = spinFreeForm s Z A U V -
      ε * (⟪spinPhysical U, spinPhysical V⟫_ℂ).re := by
  simp only [shiftedComplex, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, spinComplexFree_re, spinMassForm_apply]

theorem shiftedComplex_diagonal (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (U : SpinDomain) :
    (shiftedComplex s ε Z A U U).re = spinFreeForm s Z A U U - ε * ‖spinPhysical U‖ ^ 2 :=
  (shiftedComplex_re s ε Z A U U).trans
    (congrArg (fun t : ℝ => spinFreeForm s Z A U U - ε * t) (spin_inner_self_re U))

theorem shiftedComplex_hermitian (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    starRingEnd ℂ (shiftedComplex s ε Z A V U) = shiftedComplex s ε Z A U V := by
  simp only [shiftedComplex, spinComplexFree_apply, spinMassForm_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    map_sub, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm, scalarComplexFree_hermitian]

theorem scalar_free_complex_smul (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (c : ℂ) (u : TwoDomain) :
    Research.HFTwoElectronOperator.coulombForm s 0 Z A (c • u) (c • u) =
      ‖c‖ ^ 2 * Research.HFTwoElectronOperator.coulombForm s 0 Z A u u := by
  rw [← scalarComplexFree_re, ← scalarComplexFree_re]
  simp only [map_smulₛₗ, ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem groundSpin_energy (r : Research.HFVirtualSpace.GroundReference s Z A) :
    spinFreeForm s Z A (groundSpin r) (groundSpin r) = 2 * r.energy := by
  rw [spinFreeForm_apply]
  simp only [groundSpin, scalar_free_complex_smul, productGround_energy, ← Finset.sum_mul,
    singletCoefficient_norm_sum, one_mul]

theorem spin_free_lower (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (U : SpinDomain) :
    2 * r.energy * ‖spinPhysical U‖ ^ 2 ≤ spinFreeForm s Z A U U := by
  rw [spinPhysical_norm_sq, Finset.mul_sum, spinFreeForm_apply]
  exact Finset.sum_le_sum (fun st _ => free_two_particle_lower r G (U st))

/-- The actual null direction of a nonnegative complex form has zero pairing
with every complex test direction. This uses the proved real quadratic lemma. -/
theorem shiftedComplex_ground_zero (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (V : SpinDomain) :
    shiftedComplex s (2 * r.energy) Z A (groundSpin r) V = 0 := by
  let M : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (spinPhysical.restrictScalars ℝ) (spinPhysical.restrictScalars ℝ)
  let B : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ := spinFreeForm s Z A - (2 * r.energy) • M
  have hB (U V : SpinDomain) : B U V = (shiftedComplex s (2 * r.energy) Z A U V).re := by
    rw [shiftedComplex_re]
    change spinFreeForm s Z A U V - 2 * r.energy * ⟪spinPhysical U, spinPhysical V⟫_ℝ = _
    congr 1
  have hsym (U V : SpinDomain) : B U V = B V U := by
    rw [hB, hB, ← shiftedComplex_hermitian s (2 * r.energy) Z A V U]
    exact (Complex.conj_re _).symm
  have hpos (U : SpinDomain) : 0 ≤ B U U := by
    rw [hB, shiftedComplex_re, spin_inner_self_re]
    exact sub_nonneg.mpr (spin_free_lower r G U)
  have hzero : B (groundSpin r) (groundSpin r) = 0 := by
    rw [hB, shiftedComplex_re, spin_inner_self_re, groundSpin_energy, groundSpin_mass]
    ring
  have hre (W : SpinDomain) : (shiftedComplex s (2 * r.energy) Z A (groundSpin r) W).re = 0 := by
    rw [← hB]
    exact Research.HFCoulombPositivity.nonnegativeForm_vanishes_of_diagonal_zero B hsym hpos _ hzero W
  apply Complex.ext
  · exact hre V
  · have hi := hre (Complex.I • V)
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at hi
    simp only [zero_mul, one_mul, zero_sub] at hi
    change (shiftedComplex s (2 * r.energy) Z A (groundSpin r) V).im = 0
    linarith

/-- Actual L² overlap on the complete fermionic form domain. -/
def rawOverlap (r : Research.HFVirtualSpace.GroundReference s Z A) : SpinDomain →L[ℂ] ℂ :=
  (innerSL ℂ (spinPhysical (groundSpin r))).comp spinPhysical

def overlap (r : Research.HFVirtualSpace.GroundReference s Z A) : fermionicSpace →L[ℂ] ℂ :=
  (rawOverlap r).comp fermionicSpace.subtypeL

theorem overlap_ground (r : Research.HFVirtualSpace.GroundReference s Z A) :
    overlap r (ground r) = 1 := by
  change ⟪spinPhysical (groundSpin r), spinPhysical (groundSpin r)⟫_ℂ = 1
  apply Complex.ext
  · exact (spin_inner_self_re (groundSpin r)).trans (groundSpin_mass r)
  · exact inner_self_im (𝕜 := ℂ) (spinPhysical (groundSpin r))

def complement (r : Research.HFVirtualSpace.GroundReference s Z A) : Submodule ℂ SpinDomain :=
  fermionicSpace ⊓ LinearMap.ker (rawOverlap r).toLinearMap

instance complement_completeSpace (r : Research.HFVirtualSpace.GroundReference s Z A) :
    CompleteSpace (complement r) :=
  ((ContinuousLinearMap.isClosed_ker exchangeDefect).inter
    (ContinuousLinearMap.isClosed_ker (rawOverlap r))).completeSpace_coe

local instance (r : Research.HFVirtualSpace.GroundReference s Z A) :
    NormedAddCommGroup (complement r) := inferInstance
local instance (r : Research.HFVirtualSpace.GroundReference s Z A) :
    NormedSpace ℂ (complement r) := inferInstance
local instance (r : Research.HFVirtualSpace.GroundReference s Z A) :
    NormedAddCommGroup (complement r →L[ℂ] ℂ) := inferInstance
local instance (r : Research.HFVirtualSpace.GroundReference s Z A) :
    NormedSpace ℂ (complement r →L[ℂ] ℂ) := inferInstance

def original (r : Research.HFVirtualSpace.GroundReference s Z A) : complement r →L[ℂ] SpinDomain :=
  (complement r).subtypeL

theorem original_norm (r : Research.HFVirtualSpace.GroundReference s Z A) (v : complement r) :
    ‖original r v‖ = ‖v‖ := rfl

def restrictedShifted (r : Research.HFVirtualSpace.GroundReference s Z A) :
    complement r →L⋆[ℂ] complement r →L[ℂ] ℂ :=
  (shiftedComplex s (2 * r.energy) Z A).bilinearComp (original r) (original r)

theorem restrictedShifted_re (r : Research.HFVirtualSpace.GroundReference s Z A)
    (v : complement r) :
    (restrictedShifted r v v).re = spinFreeForm s Z A (original r v) (original r v) -
      2 * r.energy * ‖spinPhysical (original r v)‖ ^ 2 := by
  exact shiftedComplex_diagonal s (2 * r.energy) Z A (original r v)

theorem original_gap (r : Research.HFVirtualSpace.GroundReference s Z A)
    (G : r.OrthogonalGap) (v : complement r) :
    G.value * ‖spinPhysical (original r v)‖ ^ 2 ≤ (restrictedShifted r v v).re := by
  have h := fermionic_free_gap r G ⟨v.val, v.property.1⟩
  have hz : ⟪spinPhysical (groundSpin r), spinPhysical (original r v)⟫_ℂ = 0 := v.property.2
  have hz2 : ‖⟪spinPhysical (groundSpin r), spinPhysical (original r v)⟫_ℂ‖ ^ 2 = 0 := by
    rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have he := restrictedShifted_re r v
  change G.value * (‖spinPhysical (original r v)‖ ^ 2 -
    ‖⟪spinPhysical (groundSpin r), spinPhysical (original r v)⟫_ℂ‖ ^ 2) ≤
    spinFreeForm s Z A (original r v) (original r v) - 2 * r.energy * ‖spinPhysical (original r v)‖ ^ 2 at h
  rw [hz2, sub_zero] at h
  exact h.trans_eq he.symm


theorem norm_sq_le_sum (U : SpinDomain) : ‖U‖ ^ 2 ≤ ∑ st, ‖U st‖ ^ 2 := by
  let W : PiLp 2 (fun _ : SpinIndex => TwoDomain) := WithLp.toLp 2 U
  have h : ‖U‖ ≤ ‖W‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg W)).mpr
    (fun st => PiLp.norm_apply_le W st)
  have hh := mul_self_le_mul_self (norm_nonneg U) h
  simpa only [← pow_two, PiLp.norm_sq_eq_of_L2] using hh

/-- The true six-dimensional coercive shift and the proved fermionic gap
supply the full H¹ coercivity of the virtual energy form. -/
theorem restrictedShifted_lower (r : Research.HFVirtualSpace.GroundReference s Z A)
    (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : complement r, c * ‖v‖ ^ 2 ≤ (restrictedShifted r v v).re := by
  have hg := G.positive
  let C := Research.HFTwoElectronOperator.coerciveShift s hs Z hZ
  have hC : 0 < C := (Research.HFTwoElectronOperator.exists_uniform_coercive_shift s hs Z hZ).choose_spec.1
  obtain ⟨c, hc, hb⟩ := Research.HFTwoElectronOperator.baseForm_coercive s hs Z hZ A
  have hb' (w : TwoDomain) : c * ‖w‖ ^ 2 ≤
      Research.HFTwoElectronOperator.coulombForm s 0 Z A w w + C * ‖physical Coord w‖ ^ 2 := by
    have h := hb w
    simpa only [Research.HFTwoElectronOperator.baseForm, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Research.HFTwoElectronOperator.massForm_diagonal,
      Research.HFTwoElectronForms.massSquared, mul_assoc, ← pow_two] using h
  refine ⟨c * G.value / (G.value + C), by positivity, ?_⟩
  intro v
  let q := (restrictedShifted r v v).re
  have hbasic : c * ‖v‖ ^ 2 ≤ q + C * ‖spinPhysical (original r v)‖ ^ 2 := by
    have hsum : c * (∑ st : SpinIndex, ‖original r v st‖ ^ 2) ≤
        spinFreeForm s Z A (original r v) (original r v) + C * ‖spinPhysical (original r v)‖ ^ 2 := by
      simpa only [spinFreeForm_apply, spinPhysical_norm_sq, Finset.mul_sum,
        Finset.sum_add_distrib] using
        Finset.sum_le_sum (s := Finset.univ) (fun st _ => hb' (original r v st))
    have hn := mul_le_mul_of_nonneg_left (norm_sq_le_sum (original r v)) hc.le
    rw [original_norm r v] at hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0 : ℝ) ≤ 2) r.energy_neg.le) (sq_nonneg ‖spinPhysical (original r v)‖)
    dsimp only [q]
    rw [restrictedShifted_re r v]
    linarith
  have hgap := original_gap r G v
  calc
    c * G.value / (G.value + C) * ‖v‖ ^ 2 =
        (c * ‖v‖ ^ 2 * G.value) / (G.value + C) := by ring
    _ ≤ q := (div_le_iff₀ (by positivity : 0 < G.value + C)).mpr (by
      have h1 := mul_le_mul_of_nonneg_right hbasic G.positive.le
      have h2 := mul_le_mul_of_nonneg_right hgap hC.le
      nlinarith)

def energyForm (r : Research.HFVirtualSpace.GroundReference s Z A)
    (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap) :
    Research.HFVirtualSpace.CoerciveHermitianForm (complement r) where
  form := restrictedShifted r
  hermitian u v := shiftedComplex_hermitian s (2 * r.energy) Z A (original r u) (original r v)
  lower := restrictedShifted_lower r hs hZ G

/-- The entire physical virtual form space, with its actual Coulomb energy norm. -/
abbrev Virtual (r : Research.HFVirtualSpace.GroundReference s Z A)
    (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap) :=
  Research.HFVirtualSpace.EnergySpace (energyForm r hs hZ G)

variable (r : Research.HFVirtualSpace.GroundReference s Z A)
    (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (Virtual r hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (Virtual r hs hZ G) := inferInstance
local instance : NormedSpace ℂ (Virtual r hs hZ G) := inferInstance
local instance : CompleteSpace (Virtual r hs hZ G) := inferInstance

def virtualToSpin : Virtual r hs hZ G →L[ℂ] SpinDomain :=
  (original r).comp (Research.HFVirtualSpace.EnergySpace.toOriginal (energyForm r hs hZ G))

def virtualToL2 : Virtual r hs hZ G →L[ℂ] SpinPhysical := spinPhysical.comp (virtualToSpin r hs hZ G)

theorem virtual_norm_sq (x : Virtual r hs hZ G) :
    ‖x‖ ^ 2 = spinFreeForm s Z A (virtualToSpin r hs hZ G x) (virtualToSpin r hs hZ G x) -
      2 * r.energy * ‖virtualToL2 r hs hZ G x‖ ^ 2 := by
  rw [Research.HFVirtualSpace.EnergySpace.norm_sq (energyForm r hs hZ G) x]
  exact restrictedShifted_re r x.val

theorem virtual_gap (x : Virtual r hs hZ G) :
    G.value * ‖virtualToL2 r hs hZ G x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [Research.HFVirtualSpace.EnergySpace.norm_sq (energyForm r hs hZ G) x]
  exact original_gap r G x.val

theorem virtual_orthogonal (x : Virtual r hs hZ G) :
    ⟪spinPhysical (groundSpin r), virtualToL2 r hs hZ G x⟫_ℂ = 0 := x.val.property.2

theorem virtual_fermionic (x : Virtual r hs hZ G) : virtualToSpin r hs hZ G x ∈ fermionicSpace :=
  x.val.property.1

def complementProjection (U : fermionicSpace) : complement r :=
  ⟨U.val - overlap r U • groundSpin r, by
    constructor
    · exact fermionicSpace.sub_mem U.property (fermionicSpace.smul_mem _ (groundSpin_mem r))
    · change rawOverlap r (U.val - overlap r U • groundSpin r) = 0
      have hself : rawOverlap r (groundSpin r) = 1 := overlap_ground r
      change rawOverlap r (U.val - rawOverlap r U.val • groundSpin r) = 0
      rw [map_sub, map_smul, hself, smul_eq_mul, mul_one, sub_self]⟩

def virtualCoordinate (U : fermionicSpace) : Virtual r hs hZ G :=
  Research.HFVirtualSpace.EnergySpace.fromOriginal (energyForm r hs hZ G) (complementProjection r U)

theorem every_state_decomposes (U : fermionicSpace) :
    overlap r U • groundSpin r + virtualToSpin r hs hZ G (virtualCoordinate r hs hZ G U) = U.val := by
  change overlap r U • groundSpin r + (U.val - overlap r U • groundSpin r) = U.val
  abel

def affineState (a : ℂ) (x : Virtual r hs hZ G) : SpinDomain :=
  a • groundSpin r + virtualToSpin r hs hZ G x

theorem affineState_fermionic (a : ℂ) (x : Virtual r hs hZ G) :
    affineState r hs hZ G a x ∈ fermionicSpace :=
  fermionicSpace.add_mem (fermionicSpace.smul_mem a (groundSpin_mem r)) (virtual_fermionic r hs hZ G x)

theorem affineState_mass (a : ℂ) (x : Virtual r hs hZ G) :
    ‖spinPhysical (affineState r hs hZ G a x)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖virtualToL2 r hs hZ G x‖ ^ 2 := by
  simp only [affineState, map_add, map_smul]
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, groundSpin_mass r, mul_one,
    inner_smul_left]
  have ho : ⟪spinPhysical (groundSpin r), spinPhysical (virtualToSpin r hs hZ G x)⟫_ℂ = 0 :=
    virtual_orthogonal r hs hZ G x
  rw [ho, mul_zero]
  simp only [map_zero, mul_zero, add_zero]
  rfl

theorem shiftedComplex_affine (a : ℂ) (x : Virtual r hs hZ G) :
    shiftedComplex s (2 * r.energy) Z A (affineState r hs hZ G a x) (affineState r hs hZ G a x) =
      shiftedComplex s (2 * r.energy) Z A (virtualToSpin r hs hZ G x) (virtualToSpin r hs hZ G x) := by
  have hz := shiftedComplex_ground_zero r G (virtualToSpin r hs hZ G x)
  have hr := shiftedComplex_hermitian s (2 * r.energy) Z A (virtualToSpin r hs hZ G x) (groundSpin r)
  rw [hz, map_zero] at hr
  simp only [affineState, map_add, map_smulₛₗ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, shiftedComplex_ground_zero r G,
    hr.symm, mul_zero, zero_add, add_zero]

theorem affineState_free_energy (a : ℂ) (x : Virtual r hs hZ G) :
    spinFreeForm s Z A (affineState r hs hZ G a x) (affineState r hs hZ G a x) =
      2 * r.energy * (‖a‖ ^ 2 + ‖virtualToL2 r hs hZ G x‖ ^ 2) + ‖x‖ ^ 2 := by
  have hn := virtual_norm_sq r hs hZ G x
  have he : spinFreeForm s Z A (affineState r hs hZ G a x) (affineState r hs hZ G a x) -
      2 * r.energy * ‖spinPhysical (affineState r hs hZ G a x)‖ ^ 2 = ‖x‖ ^ 2 :=
    (shiftedComplex_diagonal s (2 * r.energy) Z A (affineState r hs hZ G a x)).symm.trans
      ((congrArg Complex.re (shiftedComplex_affine r hs hZ G a x)).trans
        ((shiftedComplex_diagonal s (2 * r.energy) Z A (virtualToSpin r hs hZ G x)).trans hn.symm))
  have hm := congrArg (fun t : ℝ => 2 * r.energy * t) (affineState_mass r hs hZ G a x)
  linarith

/-- The exchange in the original physical admissibility definition is the
same actual Lebesgue-measure-preserving coordinate isometry. -/
theorem exchange_eq_swapIsometry : Research.HFPhysicalClass.exchange = Research.HFTwoElectronForms.swapIsometry := by
  funext x
  apply Research.HFTwoElectronForms.splitLinearEquiv.injective
  apply Prod.ext
  · change Research.HFDilation.position (Research.HFPhysicalClass.exchange x) 0 =
      Research.HFDilation.position (Research.HFTwoElectronForms.swapIsometry x) 0
    rw [Research.HFTwoElectronForms.position_swap_zero]
    rfl
  · change Research.HFDilation.position (Research.HFPhysicalClass.exchange x) 1 =
      Research.HFDilation.position (Research.HFTwoElectronForms.swapIsometry x) 1
    rw [Research.HFTwoElectronForms.position_swap_one]
    rfl


theorem assemble_antisymmetric_iff (U : SpinDomain) :
    Research.HFPhysicalClass.Antisymmetric (Research.HFWedgeDomain.assemble U) ↔ U ∈ fermionicSpace := by
  constructor
  · intro h
    rw [mem_fermionicSpace]
    intro st
    have he : swapL2 (physical Coord (U (st.2, st.1))) = -physical Coord (U st) := by
      apply Lp.ext
      filter_upwards [swapL2_coe (physical Coord (U (st.2, st.1))),
        Lp.coeFn_neg (physical Coord (U st)), h] with x hs hn ha
      have hc := congrArg (fun v : Research.HFPhysicalClass.PairSpin => v (st.2, st.1)) ha
      change physical Coord (U (st.2, st.1)) (Research.HFPhysicalClass.exchange x) =
        -physical Coord (U st) x at hc
      rw [exchange_eq_swapIsometry] at hc
      rw [hs, hn]
      exact hc
    rw [he, add_neg_cancel]
  · intro h
    have hc (st : SpinIndex) :
        (fun x => physical Coord (U st) (Research.HFTwoElectronForms.swapIsometry x)) =ᵐ[volume]
          fun x => -physical Coord (U (st.2, st.1)) x := by
      have hs := swapL2_coe (physical Coord (U st))
      rw [fermionic_swap ⟨U, h⟩ st] at hs
      exact hs.symm.trans (Lp.coeFn_neg _)
    filter_upwards [ae_all_iff.mpr hc] with x hx
    apply PiLp.ext
    intro st
    change physical Coord (U st) (Research.HFPhysicalClass.exchange x) =
      -physical Coord (U (st.2, st.1)) x
    rw [exchange_eq_swapIsometry]
    exact hx st

theorem antisymmetric_congr_ae {u v : Configuration → Research.HFPhysicalClass.PairSpin}
    (h : u =ᵐ[volume] v) : Research.HFPhysicalClass.Antisymmetric u ↔
      Research.HFPhysicalClass.Antisymmetric v := by
  have hc := Research.HFTwoElectronForms.swapIsometry.measurePreserving.quasiMeasurePreserving.ae_eq_comp h
  rw [← exchange_eq_swapIsometry] at hc
  constructor <;> intro ha <;> filter_upwards [h, hc, ha] with x hx he hanti
  · exact he.symm.trans (hanti.trans (congrArg (fun w => -Research.HFPhysicalClass.spinExchange w) hx))
  · exact he.trans (hanti.trans (congrArg (fun w => -Research.HFPhysicalClass.spinExchange w) hx.symm))

/-- The continuous four-spin form is exactly the original kinetic, nuclear,
and electron-repulsion integral for every assembled H¹ representative. -/
theorem assemble_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (U : SpinDomain) :
    Research.HFDilation.coulombEnergy Z A s lam (Research.HFWedgeDomain.assemble U)
      (Research.HFWedgeDomain.assembleGradient U) =
      spinFreeForm s Z A U U + lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm U U := by
  have hn : (∑ st : SpinIndex, ∑ ji : N × Fin 2,
      Z ji.1 * Research.HFTwoElectronOperator.nuclearForm (A ji.1) ji.2 (U st) (U st)) =
      ∑ j, Z j * ∑ i : Fin 2, ∑ st : SpinIndex,
        Research.HFTwoElectronOperator.nuclearForm (A j) i (U st) (U st) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
  have hfree : spinFreeForm s Z A U U =
      (s / 2) * (∑ st : SpinIndex, ∑ k : Coord, ‖gradient Coord k (U st)‖ ^ 2) -
      ∑ j, Z j * ∑ i : Fin 2, ∑ st : SpinIndex,
        Research.HFTwoElectronOperator.nuclearForm (A j) i (U st) (U st) := by
    rw [spinFreeForm_apply]
    simp only [Research.HFTwoElectronOperator.coulombForm,
      Research.HFTwoElectronOperator.gradientForm, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      Research.HFTwoElectronOperator.pullbackInner_diagonal, smul_eq_mul, zero_mul, add_zero,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hn]
  unfold Research.HFDilation.coulombEnergy
  rw [Research.HFWedgeDomain.assemble_kinetic, hfree]
  simp only [Research.HFSlaterEnergy.assemble_nuclear_expectation]
  have hw := Research.HFSlaterEnergy.assemble_kernel_expectation Research.HFTwoElectronOperator.repulsion U
  change Research.HFDilation.weightedMass Research.HFDilation.repulsionKernel
    (Research.HFWedgeDomain.assemble U) =
      Research.HFExactResponse.CoulombModel.spinRepulsionForm U U at hw
  rw [hw]
  ring

def normalizedState (U : fermionicSpace) (hU : ‖spinPhysical U.val‖ ^ 2 = 1) :
    Research.HFDilationVariational.CorrelatedState := by
  refine ⟨(Research.HFWedgeDomain.assemble U.val, Research.HFWedgeDomain.assembleGradient U.val),
    Research.HFWedgeDomain.assemble_weakH1 U.val, ?_, (assemble_antisymmetric_iff U.val).mpr U.property⟩
  rw [Research.HFWedgeDomain.assemble_mass, ← spinPhysical_norm_sq, hU]

theorem normalizedState_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (U : fermionicSpace) (hU : ‖spinPhysical U.val‖ ^ 2 = 1) :
    Research.HFDilationVariational.correlatedEnergy Z A s lam (normalizedState U hU) =
      spinFreeForm s Z A U.val U.val +
        lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm U.val U.val :=
  assemble_energy s lam Z A U.val

def stateComponents (p : Research.HFDilationVariational.CorrelatedState) : SpinDomain :=
  fun st => Research.HFTwoElectronForms.spinComponentDomain p.property.1 st

theorem stateComponents_representative (p : Research.HFDilationVariational.CorrelatedState) :
    Research.HFWedgeDomain.assemble (stateComponents p) =ᵐ[volume] p.val.1 := by
  have h := ae_all_iff.mpr (fun st : SpinIndex =>
    Research.HFTwoElectronForms.spinComponentDomain_physical p.property.1 st)
  filter_upwards [h] with x hx
  exact PiLp.ext (fun st => hx st)

theorem stateComponents_fermionic (p : Research.HFDilationVariational.CorrelatedState) :
    stateComponents p ∈ fermionicSpace := by
  apply (assemble_antisymmetric_iff _).mp
  exact (antisymmetric_congr_ae (stateComponents_representative p)).mpr p.property.2.2

def stateDomain (p : Research.HFDilationVariational.CorrelatedState) : fermionicSpace :=
  ⟨stateComponents p, stateComponents_fermionic p⟩

theorem stateDomain_mass (p : Research.HFDilationVariational.CorrelatedState) :
    ‖spinPhysical (stateDomain p).val‖ ^ 2 = 1 := by
  rw [spinPhysical_norm_sq]
  exact (Research.HFTwoElectronForms.spin_mass_decomposition p.property.1).trans p.property.2.1

theorem stateDomain_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (p : Research.HFDilationVariational.CorrelatedState) :
    Research.HFDilationVariational.correlatedEnergy Z A s lam p =
      spinFreeForm s Z A (stateDomain p).val (stateDomain p).val +
        lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm (stateDomain p).val (stateDomain p).val := by
  have heq := stateComponents_representative p
  have hw := Research.HFWedgeDomain.weakH1_congr (Research.HFWedgeDomain.assemble_weakH1 (stateComponents p)) heq
  have hk := p.property.1.kinetic_unique hw
  change Research.HFDilation.coulombEnergy Z A s lam p.val.1 p.val.2 = _
  calc
    _ = Research.HFDilation.coulombEnergy Z A s lam p.val.1
        (Research.HFWedgeDomain.assembleGradient (stateComponents p)) := by
      simp only [Research.HFDilation.coulombEnergy, hk]
    _ = Research.HFDilation.coulombEnergy Z A s lam
        (Research.HFWedgeDomain.assemble (stateComponents p))
        (Research.HFWedgeDomain.assembleGradient (stateComponents p)) :=
      (Research.HFSlaterEnergy.coulombEnergy_ae_congr s lam Z A _ heq).symm
    _ = _ := assemble_energy s lam Z A (stateComponents p)

theorem stateDomain_normalizedState (U : fermionicSpace) (hU : ‖spinPhysical U.val‖ ^ 2 = 1) :
    stateDomain (normalizedState U hU) = U := by
  apply Subtype.ext
  funext st
  apply physical_injective Coord
  apply Lp.ext
  exact Research.HFTwoElectronForms.spinComponentDomain_physical
    (normalizedState U hU).property.1 st

end Research.HFExactPhysicalSpace
