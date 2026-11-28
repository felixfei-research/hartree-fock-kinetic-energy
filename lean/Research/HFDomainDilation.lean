import Research.HFExactProtection

/-!
# Actual normalized dilation on the full two-electron Sobolev domain

The map is constructed from the proved distributional dilation law on R⁶.
It is complex linear, invertible, preserves the physical L² inner product,
and acts componentwise on the four genuine spin functions.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFDomainDilation

open MeasureTheory MeasureTheory.Measure Research.HFSobolev Research.HFExactPhysicalSpace
open scoped Topology BigOperators InnerProductSpace

abbrev TwoDomain := Research.HFTensorSpectral.TwoDomain
abbrev Configuration := Research.HFDilation.Configuration

theorem coordinate_eq_basis (i : Coord) : coordinate Coord i = Research.HFDilation.basisVector i := by
  ext j
  simp [coordinate, Research.HFDilation.basisVector]

theorem scalar_weakH1 (u : TwoDomain) : Research.HFDilation.WeakH1
    (physical Coord u) (fun i => gradient Coord i u) := by
  refine ⟨Lp.memLp _, (fun i => Lp.memLp _), ?_⟩
  intro φ hφ hc i
  simpa only [Research.HFDilation.testPartial, testDerivative, coordinate_eq_basis]
    using distribution_equation Coord u φ hφ hc i

def scalarDilate (q : ℝ) (hq : 0 < q) (u : TwoDomain) : TwoDomain :=
  ofWeakGradient Coord (Research.HFDilation.dilate q (physical Coord u))
    (Research.HFDilation.dilateGradient q (fun i => gradient Coord i u))
    ((scalar_weakH1 u).dilate hq.ne').1 ((scalar_weakH1 u).dilate hq.ne').2.1 (by
      intro φ hφ hc i
      simpa only [Research.HFDilation.testPartial, testDerivative, coordinate_eq_basis]
        using ((scalar_weakH1 u).dilate hq.ne').2.2 φ hφ hc i)

theorem scalarDilate_physical (q : ℝ) (hq : 0 < q) (u : TwoDomain) :
    physical Coord (scalarDilate q hq u) =ᵐ[volume] Research.HFDilation.dilate q (physical Coord u) :=
  ((scalar_weakH1 u).dilate hq.ne').1.coeFn_toLp

theorem scalarDilate_gradient (q : ℝ) (hq : 0 < q) (u : TwoDomain) (i : Coord) :
    gradient Coord i (scalarDilate q hq u) =ᵐ[volume]
      Research.HFDilation.dilateGradient q (fun i => gradient Coord i u) i :=
  (((scalar_weakH1 u).dilate hq.ne').2.1 i).coeFn_toLp

def scalarDilation (q : ℝ) (hq : 0 < q) : TwoDomain →ₗ[ℂ] TwoDomain where
  toFun := scalarDilate q hq
  map_add' u v := by
    apply physical_injective Coord
    rw [map_add]
    apply Lp.ext
    filter_upwards [scalarDilate_physical q hq (u + v), scalarDilate_physical q hq u,
      scalarDilate_physical q hq v,
      Lp.coeFn_add (physical Coord (scalarDilate q hq u)) (physical Coord (scalarDilate q hq v)),
      (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
        (Lp.coeFn_add (physical Coord u) (physical Coord v))] with x huv hu hv hout hin
    simp only [Function.comp_apply, Pi.add_apply] at hin
    simp only [huv, hout, Pi.add_apply, hu, hv, Research.HFDilation.dilate, map_add]
    rw [hin]
    exact smul_add _ _ _
  map_smul' c u := by
    apply physical_injective Coord
    rw [map_smul]
    apply Lp.ext
    filter_upwards [scalarDilate_physical q hq (c • u), scalarDilate_physical q hq u,
      Lp.coeFn_smul c (physical Coord (scalarDilate q hq u)),
      (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
        (Lp.coeFn_smul c (physical Coord u))] with x hcu hu hout hin
    simp only [Function.comp_apply, Pi.smul_apply] at hin
    simp only [hcu, hout, Pi.smul_apply, hu, Research.HFDilation.dilate, map_smul,
      RingHom.id_apply]
    rw [hin]
    exact smul_comm _ _ _

theorem scalarDilation_apply (q : ℝ) (hq : 0 < q) (u : TwoDomain) :
    scalarDilation q hq u = scalarDilate q hq u := rfl

theorem scalarDilation_norm_sq (q : ℝ) (hq : 0 < q) (u : TwoDomain) :
    ‖physical Coord (scalarDilation q hq u)‖ ^ 2 = ‖physical Coord u‖ ^ 2 := by
  rw [physical_norm_sq_eq_integral, physical_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖Research.HFDilation.dilate q (physical Coord u) x‖ ^ 2 :=
      integral_congr_ae ((scalarDilate_physical q hq u).fun_comp (fun z => ‖z‖ ^ 2))
    _ = _ := Research.HFDilation.mass_dilate (physical Coord u) hq

theorem scalarDilation_inverse (q : ℝ) (hq : 0 < q) (u : TwoDomain) :
    scalarDilation q⁻¹ (inv_pos.mpr hq) (scalarDilation q hq u) = u := by
  apply physical_injective Coord
  apply Lp.ext
  filter_upwards [scalarDilate_physical q⁻¹ (inv_pos.mpr hq) (scalarDilation q hq u),
    (quasiMeasurePreserving_smul volume (inv_ne_zero hq.ne')).ae_eq_comp
      (scalarDilate_physical q hq u)] with x hout hin
  change physical Coord (scalarDilate q⁻¹ (inv_pos.mpr hq) (scalarDilation q hq u)) x = physical Coord u x
  rw [hout]
  change q⁻¹ ^ 3 • physical Coord (scalarDilation q hq u) (q⁻¹ • x) = physical Coord u x
  simp only [Function.comp_apply] at hin
  rw [scalarDilation_apply, hin]
  simp only [Research.HFDilation.dilate, smul_smul, ← mul_pow,
    inv_mul_cancel₀ hq.ne', one_pow, one_smul, mul_inv_cancel₀ hq.ne']

def spinDilation (q : ℝ) (hq : 0 < q) : SpinDomain →ₗ[ℂ] SpinDomain :=
  LinearMap.pi (fun st => (scalarDilation q hq).comp (LinearMap.proj st))

theorem spinDilation_apply (q : ℝ) (hq : 0 < q) (U : SpinDomain) (st : SpinIndex) :
    spinDilation q hq U st = scalarDilation q hq (U st) := rfl

theorem spinDilation_inverse (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    spinDilation q⁻¹ (inv_pos.mpr hq) (spinDilation q hq U) = U := by
  funext st
  exact scalarDilation_inverse q hq (U st)

theorem spinDilation_mass (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    ‖spinPhysical (spinDilation q hq U)‖ ^ 2 = ‖spinPhysical U‖ ^ 2 := by
  simp only [spinPhysical_norm_sq, spinDilation_apply, scalarDilation_norm_sq]

theorem spinDilation_norm (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    ‖spinPhysical (spinDilation q hq U)‖ = ‖spinPhysical U‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (spinDilation_mass q hq U)

theorem spinDilation_inner (q : ℝ) (hq : 0 < q) (U V : SpinDomain) :
    ⟪spinPhysical (spinDilation q hq U), spinPhysical (spinDilation q hq V)⟫_ℂ =
      ⟪spinPhysical U, spinPhysical V⟫_ℂ := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub,
    spinDilation_norm]

theorem assemble_spinDilation (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    Research.HFWedgeDomain.assemble (spinDilation q hq U) =ᵐ[volume]
      Research.HFDilation.dilate q (Research.HFWedgeDomain.assemble U) := by
  have hh := ae_all_iff.mpr (fun st : SpinIndex => scalarDilate_physical q hq (U st))
  filter_upwards [hh] with x hx
  exact PiLp.ext (fun st => hx st)

theorem assembleGradient_spinDilation (q : ℝ) (hq : 0 < q) (U : SpinDomain) (i : Coord) :
    Research.HFWedgeDomain.assembleGradient (spinDilation q hq U) i =ᵐ[volume]
      Research.HFDilation.dilateGradient q (Research.HFWedgeDomain.assembleGradient U) i := by
  have hh := ae_all_iff.mpr (fun st : SpinIndex => scalarDilate_gradient q hq (U st) i)
  filter_upwards [hh] with x hx
  exact PiLp.ext (fun st => hx st)

theorem spinDilation_fermionic (q : ℝ) (hq : 0 < q) (U : SpinDomain) (hU : U ∈ fermionicSpace) :
    spinDilation q hq U ∈ fermionicSpace := by
  apply (assemble_antisymmetric_iff _).mp
  apply (antisymmetric_congr_ae (assemble_spinDilation q hq U)).mpr
  exact ((assemble_antisymmetric_iff U).mpr hU).dilate hq.ne'

def fermionicDilation (q : ℝ) (hq : 0 < q) : fermionicSpace ≃ₗ[ℂ] fermionicSpace where
  toFun U := ⟨spinDilation q hq U.val, spinDilation_fermionic q hq U.val U.property⟩
  invFun U := ⟨spinDilation q⁻¹ (inv_pos.mpr hq) U.val,
    spinDilation_fermionic q⁻¹ (inv_pos.mpr hq) U.val U.property⟩
  left_inv U := Subtype.ext (spinDilation_inverse q hq U.val)
  right_inv U := by
    apply Subtype.ext
    simpa only [inv_inv] using spinDilation_inverse q⁻¹ (inv_pos.mpr hq) U.val
  map_add' U V := Subtype.ext ((spinDilation q hq).map_add U.val V.val)
  map_smul' c U := Subtype.ext ((spinDilation q hq).map_smul c U.val)

theorem stateDomain_dilation (q : ℝ) (hq : 0 < q)
    (p : Research.HFDilationVariational.CorrelatedState) :
    stateDomain (Research.HFDilationVariational.correlatedDilation q hq p) =
      fermionicDilation q hq (stateDomain p) := by
  apply Subtype.ext
  funext st
  apply physical_injective Coord
  apply Lp.ext
  filter_upwards [Research.HFTwoElectronForms.spinComponentDomain_physical
      (Research.HFDilationVariational.correlatedDilation q hq p).property.1 st,
    scalarDilate_physical q hq ((stateDomain p).val st),
    (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
      (Research.HFTwoElectronForms.spinComponentDomain_physical p.property.1 st)]
      with x hleft hright hin
  change physical Coord ((stateDomain p).val st) (q • x) = p.val.1 (q • x) st at hin
  calc
    _ = (q ^ 3 • p.val.1 (q • x)) st := hleft
    _ = q ^ 3 • physical Coord ((stateDomain p).val st) (q • x) := by rw [hin]; rfl
    _ = _ := hright.symm

theorem spinDilation_singlet (q : ℝ) (hq : 0 < q) (U : SpinDomain)
    (hU : Research.HFExactSpinSymmetry.Singlet U) :
    Research.HFExactSpinSymmetry.Singlet (spinDilation q hq U) := by
  rcases hU with ⟨h₀, h₁, h₂⟩
  exact ⟨by change scalarDilation q hq (U (0, 0)) = 0; rw [h₀, map_zero],
    by change scalarDilation q hq (U (1, 1)) = 0; rw [h₁, map_zero],
    by change scalarDilation q hq (U (1, 0)) = -scalarDilation q hq (U (0, 1)); rw [h₂, map_neg]⟩

theorem kinetic_assembleDilation (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    Research.HFDilation.kinetic (Research.HFWedgeDomain.assembleGradient (spinDilation q hq U)) =
      Research.HFDilation.kinetic
        (Research.HFDilation.dilateGradient q (Research.HFWedgeDomain.assembleGradient U)) := by
  unfold Research.HFDilation.kinetic
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae ((assembleGradient_spinDilation q hq U i).fun_comp (fun v => ‖v‖ ^ 2))

variable {N : Type*} [Fintype N]

theorem physicalEnergy_dilation_as_integral (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFDilation.Position) (q : ℝ) (hq : 0 < q) (U : SpinDomain) :
    Research.HFExactProtection.physicalEnergy s lam Z A (spinDilation q hq U) =
      Research.HFDilation.coulombEnergy Z A s lam
        (Research.HFDilation.dilate q (Research.HFWedgeDomain.assemble U))
        (Research.HFDilation.dilateGradient q (Research.HFWedgeDomain.assembleGradient U)) := by
  calc
    _ = Research.HFDilation.coulombEnergy Z A s lam
        (Research.HFWedgeDomain.assemble (spinDilation q hq U))
        (Research.HFWedgeDomain.assembleGradient (spinDilation q hq U)) :=
      (assemble_energy s lam Z A (spinDilation q hq U)).symm
    _ = Research.HFDilation.coulombEnergy Z A s lam
        (Research.HFDilation.dilate q (Research.HFWedgeDomain.assemble U))
        (Research.HFWedgeDomain.assembleGradient (spinDilation q hq U)) :=
      Research.HFSlaterEnergy.coulombEnergy_ae_congr s lam Z A _ (assemble_spinDilation q hq U)
    _ = _ := by
      simp only [Research.HFDilation.coulombEnergy, kinetic_assembleDilation]

/-- Covariance on the entire unnormalized four-spin H¹ form domain. -/
theorem physicalEnergy_scaling (Z : N → ℝ) (A : N → Research.HFDilation.Position)
    {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (U : SpinDomain) :
    Research.HFExactProtection.physicalEnergy 1 1 (fun j => Z j / lam)
      (fun j => (lam / s) • A j) (spinDilation (s / lam) (div_pos hs hlam) U) =
      (s / lam ^ 2) * Research.HFExactProtection.physicalEnergy s lam Z A U := by
  rw [physicalEnergy_dilation_as_integral,
    Research.HFDilation.physical_energy_scaling Z A _ _ hs hlam,
    assemble_energy]
  rfl

theorem correlatedEnergy_scaling (Z : N → ℝ) (A : N → Research.HFDilation.Position)
    {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (p : Research.HFDilationVariational.CorrelatedState) :
    Research.HFDilationVariational.correlatedEnergy (fun j => Z j / lam)
      (fun j => (lam / s) • A j) 1 1
      (Research.HFDilationVariational.correlatedDilation (s / lam) (div_pos hs hlam) p) =
      (s / lam ^ 2) * Research.HFDilationVariational.correlatedEnergy Z A s lam p :=
  Research.HFDilation.physical_energy_scaling Z A p.val.1 p.val.2 hs hlam

end Research.HFDomainDilation
