import Research.HFExactProtection
import Research.HFDetunedResponse
import Research.HFUnboundedCoulomb
import Research.HFFormRepresentation

/-!
# The actual fermionic two-electron self-adjoint Coulomb operator

The physical space is the closed antisymmetric subspace of the actual
four-spin L²(R⁶). The form domain is the full distributional fermionic H¹
space, and its inclusion is proved dense using actual smooth test functions.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactOperator

open MeasureTheory Function Set
open Research.HFSobolev Research.HFExactPhysicalSpace Research.HFTensorSpectral
open scoped InnerProductSpace BigOperators Topology ContDiff ComplexConjugate ENNReal

abbrev Configuration := Research.HFDilation.Configuration
abbrev Coord := Research.HFDilation.Coord
abbrev TwoDomain := Research.HFTensorSpectral.TwoDomain
abbrev TwoL2 := Research.HFSlaterDomain.TwoL2
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain
abbrev SpinPhysical := Research.HFExactPhysicalSpace.SpinPhysical

def exchangeLinear : SpinPhysical →ₗ[ℂ] SpinPhysical where
  toFun F := WithLp.toLp 2 (fun st : SpinIndex => swapL2 (F (st.2, st.1)))
  map_add' F G := by apply PiLp.ext; intro st; exact map_add swapL2 _ _
  map_smul' c F := by apply PiLp.ext; intro st; exact map_smul swapL2 c _

theorem exchangeLinear_apply (F : SpinPhysical) (st : SpinIndex) :
    exchangeLinear F st = swapL2 (F (st.2, st.1)) := rfl

theorem exchangeLinear_norm (F : SpinPhysical) : ‖exchangeLinear F‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, exchangeLinear_apply, swapL2.norm_map,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

def exchange : SpinPhysical →ₗᵢ[ℂ] SpinPhysical :=
  ⟨exchangeLinear, exchangeLinear_norm⟩

theorem exchange_apply (F : SpinPhysical) (st : SpinIndex) :
    exchange F st = swapL2 (F (st.2, st.1)) := rfl

theorem exchange_involutive (F : SpinPhysical) : exchange (exchange F) = F := by
  apply PiLp.ext
  intro st
  simp only [exchange_apply, swapL2_involutive]

theorem exchange_inner (F G : SpinPhysical) : ⟪exchange F, G⟫_ℂ = ⟪F, exchange G⟫_ℂ := by
  have h := exchange.inner_map_map F (exchange G)
  rw [exchange_involutive] at h
  exact h

def physicalDefect : SpinPhysical →L[ℂ] SpinPhysical :=
  ContinuousLinearMap.id ℂ SpinPhysical + exchange.toContinuousLinearMap

/-- Exactly the original antisymmetric four-spin L² space. -/
def physicalSpace : Submodule ℂ SpinPhysical := LinearMap.ker physicalDefect.toLinearMap

theorem mem_physicalSpace (F : SpinPhysical) : F ∈ physicalSpace ↔
    ∀ st : SpinIndex, F st + swapL2 (F (st.2, st.1)) = 0 := by
  change physicalDefect F = 0 ↔ _
  constructor
  · intro h st
    exact congrArg (fun G : SpinPhysical => G st) h
  · intro h
    exact PiLp.ext h

instance physical_completeSpace : CompleteSpace physicalSpace :=
  (ContinuousLinearMap.isClosed_ker physicalDefect).completeSpace_coe

abbrev Physical := physicalSpace

local instance : NormedAddCommGroup Physical := inferInstance
local instance : InnerProductSpace ℂ Physical := inferInstance
local instance : CompleteSpace Physical := inferInstance

theorem physical_swap (F : Physical) (st : SpinIndex) :
    swapL2 (F.val (st.2, st.1)) = -F.val st := by
  have h := (mem_physicalSpace F.val).mp F.property st
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem spinPhysical_mem (U : fermionicSpace) : spinPhysical U.val ∈ physicalSpace := by
  rw [mem_physicalSpace]
  exact (mem_fermionicSpace U.val).mp U.property

/-- The actual inclusion of the entire fermionic H¹ form domain. -/
def inclusion : fermionicSpace →L[ℂ] Physical :=
  (spinPhysical.comp fermionicSpace.subtypeL).codRestrict physicalSpace spinPhysical_mem

theorem inclusion_coe (U : fermionicSpace) : (inclusion U : SpinPhysical) = spinPhysical U.val := rfl

theorem inclusion_norm (U : fermionicSpace) : ‖inclusion U‖ = ‖spinPhysical U.val‖ := rfl

theorem inclusion_injective : Injective inclusion := by
  intro U V h
  apply Subtype.ext
  apply spinPhysical_injective
  exact congrArg Subtype.val h

private theorem single_spin_inner (st : SpinIndex) (u : TwoDomain) (F : SpinPhysical) :
    ⟪spinPhysical (Pi.single st u), F⟫_ℂ = ⟪physical Coord u, F st⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [spinPhysical_apply, Pi.single_apply]
  simp only [apply_ite (physical Coord), map_zero]
  calc
    _ = ∑ j : SpinIndex, if j = st then ⟪physical Coord u, F j⟫_ℂ else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = st <;> simp only [hj, ite_true, ite_false, inner_zero_left]
    _ = _ := by simp

/-- An actual antisymmetrized compact smooth spatial test in an arbitrary
spin component. Both spatial terms belong to the full genuine H¹ domain. -/
def antisymmetricSmooth (st : SpinIndex) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : SpinDomain :=
  Pi.single st (ofSmooth Coord u hu hc) - Pi.single (st.2, st.1) (swappedSmooth u hu hc)

theorem antisymmetricSmooth_mem (st : SpinIndex) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    antisymmetricSmooth st u hu hc ∈ fermionicSpace := by
  rw [mem_fermionicSpace]
  intro ij
  rcases st with ⟨i, j⟩
  rcases ij with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [antisymmetricSmooth, swappedSmooth_physical, swapL2_involutive]

theorem antisymmetricSmooth_inner (st : SpinIndex) (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (F : Physical) :
    ⟪spinPhysical (antisymmetricSmooth st u hu hc), F.val⟫_ℂ =
      2 * ⟪physical Coord (ofSmooth Coord u hu hc), F.val st⟫_ℂ := by
  rw [antisymmetricSmooth, map_sub, inner_sub_left, single_spin_inner, single_spin_inner,
    swappedSmooth_physical, swapL2_inner, physical_swap, inner_neg_right]
  ring

private theorem scalar_eq_zero_of_smooth_orthogonal (f : TwoL2)
    (hf : ∀ (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u),
      ⟪physical Coord (ofSmooth Coord u hu hc), f⟫_ℂ = 0) : f = 0 := by
  apply Lp.ext
  have hloc := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hae : f =ᵐ[volume] fun _ => (0 : ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq hloc
      (locallyIntegrable_zero : LocallyIntegrable (fun _ : Configuration => (0 : ℂ)) volume)
    intro φ hφ hc
    let u : Configuration → ℂ := fun x => (φ x : ℂ)
    have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hφ
    have huc : HasCompactSupport u := hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    have heq : physical Coord (ofSmooth Coord u hu huc) = realTestLp Coord φ hφ.continuous hc := by
      apply Lp.ext
      exact (ofSmooth_physical Coord _ _ _).trans (realTestLp_coe Coord φ hφ.continuous hc).symm
    have h := hf u hu huc
    rw [heq, realTestLp_inner] at h
    simpa only [smul_zero, integral_zero] using h
  exact hae.trans (Lp.coeFn_zero _ _ _).symm

/-- Actual compact C∞ antisymmetric tests separate the entire original
fermionic L² space. In particular the physical form domain is dense. -/
theorem physical_eq_zero_of_orthogonal (F : Physical)
    (hF : ∀ U : fermionicSpace, ⟪inclusion U, F⟫_ℂ = 0) : F = 0 := by
  apply Subtype.ext
  apply PiLp.ext
  intro st
  apply scalar_eq_zero_of_smooth_orthogonal
  intro u hu hc
  let U : fermionicSpace := ⟨antisymmetricSmooth st u hu hc, antisymmetricSmooth_mem st u hu hc⟩
  have h := hF U
  change ⟪spinPhysical (antisymmetricSmooth st u hu hc), F.val⟫_ℂ = 0 at h
  rw [antisymmetricSmooth_inner] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem inclusion_denseRange : DenseRange inclusion := by
  have hz : (LinearMap.range inclusion.toLinearMap)ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro F hF
    change F = 0
    apply physical_eq_zero_of_orthogonal F
    intro U
    exact hF (inclusion U) ⟨U, rfl⟩
  have h := (LinearMap.range inclusion.toLinearMap).topologicalClosure_eq_top_iff.mpr hz
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun S : Submodule ℂ Physical => (S : Set Physical)) h

local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup fermionicSpace := inferInstance
local instance : NormedSpace ℂ fermionicSpace := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (SpinDomain →L[ℂ] ℂ) := inferInstance

/-- Actual complex sesquilinear repulsion on all four spin components. -/
def complexRepulsion : SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ :=
  ∑ st : SpinIndex,
    (scalarComplexPullback (Research.HFTwoElectronOperator.weightedMap
      Research.HFTwoElectronOperator.repulsion)).bilinearComp
        (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem complexRepulsion_re (U V : SpinDomain) :
    (complexRepulsion U V).re =
      Research.HFExactResponse.CoulombModel.spinRepulsionForm U V := by
  simp only [complexRepulsion, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply, Complex.re_sum,
    scalarComplexPullback_re, Research.HFExactResponse.CoulombModel.spinRepulsionForm_apply]
  rfl

theorem complexRepulsion_hermitian (U V : SpinDomain) :
    starRingEnd ℂ (complexRepulsion V U) = complexRepulsion U V := by
  simp only [complexRepulsion, scalarComplexPullback, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply, innerSL_apply,
    map_sum, inner_conj_symm]

variable {N : Type*} [Fintype N]

def complexForm (s lam : ℝ) (Z : N → ℝ) (A : N → Position) :
    SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ :=
  spinComplexFree s Z A + (lam : ℂ) • complexRepulsion

theorem complexForm_re (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    (complexForm s lam Z A U V).re = Research.HFExactProtection.physicalForm s lam Z A U V := by
  simp only [complexForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, spinComplexFree_re, complexRepulsion_re]
  rfl

theorem complexForm_hermitian (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    starRingEnd ℂ (complexForm s lam Z A V U) = complexForm s lam Z A U V := by
  have hfree : starRingEnd ℂ (spinComplexFree s Z A V U) = spinComplexFree s Z A U V := by
    simp only [spinComplexFree_apply, map_sum, scalarComplexFree_hermitian]
  simp only [complexForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, hfree, complexRepulsion_hermitian]

def formShift (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) : ℝ :=
  (Research.HFDetunedResponse.uniform_spin_coercivity s hs Z hZ).choose

theorem formShift_pos (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) :
    0 < formShift s hs Z hZ :=
  (Research.HFDetunedResponse.uniform_spin_coercivity s hs Z hZ).choose_spec.choose_spec.1

def shiftedComplexForm (s lam C : ℝ) (Z : N → ℝ) (A : N → Position) :
    SpinDomain →L⋆[ℂ] SpinDomain →L[ℂ] ℂ :=
  complexForm s lam Z A + (C : ℂ) • spinMassForm

theorem shiftedComplexForm_re (s lam C : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    (shiftedComplexForm s lam C Z A U V).re =
      Research.HFExactProtection.physicalForm s lam Z A U V +
        C * (⟪spinPhysical U, spinPhysical V⟫_ℂ).re := by
  simp only [shiftedComplexForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, complexForm_re, spinMassForm_apply]

theorem shiftedComplexForm_hermitian (s lam C : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    starRingEnd ℂ (shiftedComplexForm s lam C Z A V U) = shiftedComplexForm s lam C Z A U V := by
  simp only [shiftedComplexForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, complexForm_hermitian,
    spinMassForm_apply, inner_conj_symm]

def fermionicForm (s lam C : ℝ) (Z : N → ℝ) (A : N → Position) :
    fermionicSpace →L⋆[ℂ] fermionicSpace →L[ℂ] ℂ :=
  (shiftedComplexForm s lam C Z A).bilinearComp
    fermionicSpace.subtypeL fermionicSpace.subtypeL

theorem fermionicForm_re (s lam C : ℝ) (Z : N → ℝ) (A : N → Position)
    (U V : fermionicSpace) :
    (fermionicForm s lam C Z A U V).re =
      Research.HFExactProtection.physicalForm s lam Z A U.val V.val +
        C * (⟪inclusion U, inclusion V⟫_ℂ).re :=
  shiftedComplexForm_re s lam C Z A U.val V.val

private theorem fermionicForm_lower (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : fermionicSpace,
      c * ‖U‖ ^ 2 ≤ (fermionicForm s lam (formShift s hs Z hZ) Z A U U).re := by
  have hbound : ∃ c : ℝ, 0 < formShift s hs Z hZ ∧ 0 < c ∧
      ∀ (A : N → Position) (U : SpinDomain), c * ‖U‖ ^ 2 ≤
        spinFreeForm s Z A U U + formShift s hs Z hZ * ‖spinPhysical U‖ ^ 2 :=
    (Research.HFDetunedResponse.uniform_spin_coercivity s hs Z hZ).choose_spec
  obtain ⟨c, _, hc, hb⟩ := hbound
  refine ⟨c, hc, ?_⟩
  intro U
  rw [fermionicForm_re]
  have h := hb A U.val
  have hw := mul_nonneg hlam
    (Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative U.val)
  change c * ‖U.val‖ ^ 2 ≤ spinFreeForm s Z A U.val U.val +
    lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm U.val U.val +
      formShift s hs Z hZ * (⟪spinPhysical U.val, spinPhysical U.val⟫_ℂ).re
  rw [spin_inner_self_re]
  exact h.trans (by linarith only [hw])

/-- The full physical Coulomb form, shifted by a position-uniform positive
mass term, is a genuine coercive Hermitian form on the complete actual
fermionic H¹ space. The repulsion coefficient may be any nonnegative real. -/
def coulombEnergyForm (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    Research.HFVirtualSpace.CoerciveHermitianForm fermionicSpace where
  form := fermionicForm s lam (formShift s hs Z hZ) Z A
  hermitian U V := shiftedComplexForm_hermitian s lam (formShift s hs Z hZ) Z A U.val V.val
  lower := fermionicForm_lower s hs lam hlam Z hZ A

theorem coulombEnergyForm_re (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (U V : fermionicSpace) :
    ((coulombEnergyForm s hs lam hlam Z hZ A).form U V).re =
      Research.HFExactProtection.physicalForm s lam Z A U.val V.val +
        formShift s hs Z hZ * (⟪inclusion U, inclusion V⟫_ℂ).re :=
  fermionicForm_re s lam (formShift s hs Z hZ) Z A U V

/-- The actual self-adjoint Coulomb Hamiltonian on the complete original
four-spin antisymmetric L² space. Its form includes the full repulsion for
any nonnegative coupling. -/
def coulombOperator (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) : Physical →ₗ.[ℂ] Physical :=
  Research.HFFormRepresentation.operator (coulombEnergyForm s hs lam hlam Z hZ A)
    inclusion inclusion_injective inclusion_denseRange (formShift s hs Z hZ)

theorem coulombOperator_selfAdjoint (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    IsSelfAdjoint (coulombOperator s hs lam hlam Z hZ A) :=
  Research.HFFormRepresentation.operator_selfAdjoint _ _ _ _ _

theorem coulombOperator_denseDomain (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    Dense ((coulombOperator s hs lam hlam Z hZ A).domain : Set Physical) :=
  (coulombOperator_selfAdjoint s hs lam hlam Z hZ A).dense_domain

theorem coulombOperator_closed (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    (coulombOperator s hs lam hlam Z hZ A).IsClosed :=
  (coulombOperator_selfAdjoint s hs lam hlam Z hZ A).isClosed

/-- Both directions of the full operator-domain characterization. Every
complex antisymmetric H¹ test is present in the displayed real equation. -/
theorem coulombOperator_domain_iff (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (x : Physical) :
    x ∈ (coulombOperator s hs lam hlam Z hZ A).domain ↔
      ∃ (U : fermionicSpace) (f : Physical), inclusion U = x ∧
        ∀ V : fermionicSpace,
          Research.HFExactProtection.physicalForm s lam Z A U.val V.val =
            (⟪f, inclusion V⟫_ℂ).re := by
  simpa only [coulombEnergyForm_re, add_sub_cancel_right] using
    Research.HFFormRepresentation.operator_domain_iff_real
      (coulombEnergyForm s hs lam hlam Z hZ A) inclusion inclusion_injective
      inclusion_denseRange (formShift s hs Z hZ) x

theorem coulombOperator_of_weak_representation (s : ℝ) (hs : 0 < s)
    (lam : ℝ) (hlam : 0 ≤ lam) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (U : fermionicSpace) (f : Physical)
    (hf : ∀ V : fermionicSpace,
      Research.HFExactProtection.physicalForm s lam Z A U.val V.val =
        (⟪f, inclusion V⟫_ℂ).re) :
    ∃ hx : inclusion U ∈ (coulombOperator s hs lam hlam Z hZ A).domain,
      coulombOperator s hs lam hlam Z hZ A ⟨inclusion U, hx⟩ = f := by
  apply Research.HFFormRepresentation.operator_of_weak_representation_real
    (coulombEnergyForm s hs lam hlam Z hZ A) inclusion inclusion_injective
    inclusion_denseRange (formShift s hs Z hZ) U f
  intro V
  rw [coulombEnergyForm_re, add_sub_cancel_right]
  exact hf V

theorem coulombOperator_form (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position)
    (x : (coulombOperator s hs lam hlam Z hZ A).domain) :
    ∃ U : fermionicSpace, inclusion U = (x : Physical) ∧ ∀ V : fermionicSpace,
      Research.HFExactProtection.physicalForm s lam Z A U.val V.val =
        (⟪coulombOperator s hs lam hlam Z hZ A x, inclusion V⟫_ℂ).re := by
  obtain ⟨U, hU, h⟩ := Research.HFFormRepresentation.operator_form
    (coulombEnergyForm s hs lam hlam Z hZ A) inclusion inclusion_injective
    inclusion_denseRange (formShift s hs Z hZ) x
  refine ⟨U, hU, ?_⟩
  intro V
  have he := congrArg Complex.re (h V)
  simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, coulombEnergyForm_re, add_sub_cancel_right] using he

variable {s lam E gap : ℝ} {Z : N → ℝ} {A : N → Position}

/-- The already constructed original global minimum is an actual eigenvector
of the unbounded self-adjoint Hamiltonian, not merely a formal weak solution. -/
theorem protectedMinimum_eigen (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Research.HFExactProtection.ProtectedMinimum s lam E gap Z A) :
    ∃ hx : inclusion (stateDomain p.state) ∈ (coulombOperator s hs lam hlam Z hZ A).domain,
      coulombOperator s hs lam hlam Z hZ A ⟨inclusion (stateDomain p.state), hx⟩ =
        (E : ℂ) • inclusion (stateDomain p.state) := by
  apply coulombOperator_of_weak_representation
  intro V
  simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact p.equation V

theorem protectedMinimum_mass
    (p : Research.HFExactProtection.ProtectedMinimum s lam E gap Z A) :
    ‖inclusion (stateDomain p.state)‖ ^ 2 = 1 := stateDomain_mass p.state

theorem protectedMinimum_form_lower
    (p : Research.HFExactProtection.ProtectedMinimum s lam E gap Z A) (U : fermionicSpace) :
    E * ‖inclusion U‖ ^ 2 ≤ Research.HFExactProtection.physicalEnergy s lam Z A U.val := by
  have hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p.state ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q := by
    intro q
    rw [p.value]
    exact p.lower q
  have h := Research.HFExactProtection.actual_minimum_lower lam p.state hmin U
  rw [p.value] at h
  exact h

theorem protectedMinimum_operator_lower (hs : 0 < s) (hlam : 0 ≤ lam)
    (hZ : ∀ j, 0 ≤ Z j)
    (p : Research.HFExactProtection.ProtectedMinimum s lam E gap Z A)
    (x : (coulombOperator s hs lam hlam Z hZ A).domain) :
    E * ‖(x : Physical)‖ ^ 2 ≤
      (⟪coulombOperator s hs lam hlam Z hZ A x, (x : Physical)⟫_ℂ).re := by
  obtain ⟨U, hU, he⟩ := coulombOperator_form s hs lam hlam Z hZ A x
  have h := protectedMinimum_form_lower p U
  rw [← Research.HFExactProtection.physicalForm_diagonal, he U, hU] at h
  exact h

end Research.HFExactOperator
