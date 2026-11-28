import Research.HFSpatialIsometry
import Research.HFExactProtection

/-!
# Simultaneous spatial isometries of the actual two-electron Coulomb form

Both electrons move by the same arbitrary affine Euclidean isometry.
The induced maps act on the complete R⁶ Sobolev and four-spin spaces.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFSpatialCoulomb

open MeasureTheory Set Filter
open Research.HFSobolev Research.HFSpatialIsometry
open Research.HFDilation Research.HFTwoElectronForms
open scoped Topology InnerProductSpace BigOperators ContDiff

abbrev Position := Research.HFDilation.Position

abbrev OneDomain := FormDomain (Fin 3)
abbrev TwoDomain := FormDomain Coord

theorem position_add (x y : Configuration) (i : Fin 2) :
    position (x + y) i = position x i + position y i := rfl

theorem configuration_ext {x y : Configuration} (h : ∀ i, position x i = position y i) : x = y := by
  ext st
  exact congrArg (fun p : Position => p st.2) (h st.1)

theorem configuration_norm_sq (x : Configuration) :
    ‖x‖ ^ 2 = ∑ i : Fin 2, ‖position x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, position, PiLp.toLp_apply]

def pairLinearFunction (O : Position ≃ₗᵢ[ℝ] Position) (x : Configuration) : Configuration :=
  WithLp.toLp 2 (fun st => O (position x st.1) st.2)

theorem position_pairLinearFunction (O : Position ≃ₗᵢ[ℝ] Position) (x : Configuration) (i : Fin 2) :
    position (pairLinearFunction O x) i = O (position x i) := rfl

def pairLinear (O : Position ≃ₗᵢ[ℝ] Position) : Configuration ≃ₗᵢ[ℝ] Configuration where
  toFun := pairLinearFunction O
  invFun := pairLinearFunction O.symm
  map_add' := by
    intro x y
    apply configuration_ext
    intro i
    simp only [position_pairLinearFunction, position_add, map_add]
  map_smul' := by
    intro c x
    apply configuration_ext
    intro i
    simp only [position_pairLinearFunction, position_smul, map_smul]
    rfl
  left_inv := by
    intro x
    apply configuration_ext
    intro i
    simp only [position_pairLinearFunction, LinearIsometryEquiv.symm_apply_apply]
  right_inv := by
    intro x
    apply configuration_ext
    intro i
    simp only [position_pairLinearFunction, LinearIsometryEquiv.apply_symm_apply]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pairLinearFunction O x‖ ^ 2 = ‖x‖ ^ 2
    simp only [configuration_norm_sq, position_pairLinearFunction, LinearIsometryEquiv.norm_map]

def pairFunction (T : Position ≃ᵃⁱ[ℝ] Position) (x : Configuration) : Configuration :=
  WithLp.toLp 2 (fun st => T (position x st.1) st.2)

def pairMap (T : Position ≃ᵃⁱ[ℝ] Position) : Configuration ≃ᵃⁱ[ℝ] Configuration :=
  AffineIsometryEquiv.mk' (pairFunction T) (pairLinear T.linearIsometryEquiv) 0 (by
    intro x
    apply configuration_ext
    intro i
    change T (position x i) = position
      (pairLinear T.linearIsometryEquiv (x - 0) + pairFunction T 0) i
    rw [sub_zero, position_add]
    change T (position x i) = T.linearIsometryEquiv (position x i) + T 0
    rw [affine_apply]
    exact add_comm _ _)

theorem position_pairMap (T : Position ≃ᵃⁱ[ℝ] Position) (x : Configuration) (i : Fin 2) :
    position (pairMap T x) i = T (position x i) := rfl

theorem position_pairMap_symm (T : Position ≃ᵃⁱ[ℝ] Position) (x : Configuration) (i : Fin 2) :
    position ((pairMap T).symm x) i = T.symm (position x i) := by
  have h := position_pairMap T ((pairMap T).symm x) i
  rw [AffineIsometryEquiv.apply_symm_apply] at h
  have hh := congrArg T.symm h
  simpa only [AffineIsometryEquiv.symm_apply_apply] using hh.symm

theorem pairMap_swap (T : Position ≃ᵃⁱ[ℝ] Position) (x : Configuration) :
    pairMap T (swapIsometry x) = swapIsometry (pairMap T x) := by
  apply configuration_ext
  intro i
  fin_cases i
  · change position (pairMap T (swapIsometry x)) 0 = position (swapIsometry (pairMap T x)) 0
    rw [position_pairMap, position_swap_zero, position_swap_zero, position_pairMap]
  · change position (pairMap T (swapIsometry x)) 1 = position (swapIsometry (pairMap T x)) 1
    rw [position_pairMap, position_swap_one, position_swap_one, position_pairMap]

def pairDomain (T : Position ≃ᵃⁱ[ℝ] Position) : TwoDomain ≃ₗᵢ[ℂ] TwoDomain :=
  affineDomainEquiv Coord (pairMap T)

theorem pairDomain_physical_ae (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    physical Coord (pairDomain T u) =ᵐ[volume] fun x => physical Coord u (pairMap T x) :=
  affinePullback_physical_ae Coord (pairMap T) u

theorem nuclear_integral_pair (T : Position ≃ᵃⁱ[ℝ] Position) (a : Position)
    (i : Fin 2) (u : TwoDomain) :
    (∫ x, nuclearKernel a i x * ‖physical Coord (pairDomain T u) x‖ ^ 2) =
      ∫ x, nuclearKernel (T a) i x * ‖physical Coord u x‖ ^ 2 := by
  rw [pairDomain, weighted_integral_affine]
  simp only [nuclearKernel, position_pairMap_symm, kernel_affine]

theorem repulsion_kernel_pair (T : Position ≃ᵃⁱ[ℝ] Position) (x : Configuration) :
    repulsionKernel ((pairMap T).symm x) = repulsionKernel x := by
  simp only [repulsionKernel, position_pairMap_symm]
  have h := T.symm.dist_map (position x 0) (position x 1)
  simpa only [dist_eq_norm] using congrArg Inv.inv h

theorem repulsion_integral_pair (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    (∫ x, repulsionKernel x * ‖physical Coord (pairDomain T u) x‖ ^ 2) =
      ∫ x, repulsionKernel x * ‖physical Coord u x‖ ^ 2 := by
  rw [pairDomain, weighted_integral_affine]
  simp only [repulsion_kernel_pair]

theorem pairDomain_gradient_norm_sq (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    (∑ i, ‖gradient Coord i (pairDomain T u)‖ ^ 2) = ∑ i, ‖gradient Coord i u‖ ^ 2 :=
  affinePullback_gradient_norm_sq Coord (pairMap T) u

variable {N : Type*} [Fintype N]

theorem twoCoulombForm_covariant (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (u : TwoDomain) :
    Research.HFTwoElectronOperator.coulombForm s lam Z A (pairDomain T u) (pairDomain T u) =
      Research.HFTwoElectronOperator.coulombForm s lam Z (fun j => T (A j)) u u := by
  simp only [Research.HFTwoElectronOperator.coulombForm_diagonal,
    gradientSquared, pairDomain_gradient_norm_sq, nuclear_integral_pair, repulsion_integral_pair]

/-- The actual positive nuclear attraction magnitude on R³. -/
def nuclearPotential (Z : N → ℝ) (A : N → Position) (x : Position) : ℝ :=
  ∑ j, Z j * ‖x - A j‖⁻¹

/-- A spatial symmetry means preservation of the actual Coulomb potential. -/
def PreservesPotential (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ) (A : N → Position) : Prop :=
  ∀ x, nuclearPotential Z A (T x) = nuclearPotential Z A x

theorem nuclearPotential_covariant (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ)
    (A : N → Position) (x : Position) :
    nuclearPotential Z (fun j => T (A j)) x = nuclearPotential Z A (T.symm x) := by
  simp only [nuclearPotential, kernel_affine]

theorem nuclearPotential_eq_of_symmetry (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ)
    (A : N → Position) (hT : PreservesPotential T Z A) (x : Position) :
    nuclearPotential Z (fun j => T (A j)) x = nuclearPotential Z A x := by
  rw [nuclearPotential_covariant]
  have h := hT (T.symm x)
  rw [AffineIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem nuclear_sum_integral (Z : N → ℝ) (A : N → Position) (u : OneDomain) :
    (∑ j, Z j * ∫ x, Research.HFFormExtension.nuclearDensity (A j) u x) =
      ∫ x, nuclearPotential Z A x * ‖physical (Fin 3) u x‖ ^ 2 := by
  calc
    _ = ∑ j, ∫ x, Z j * Research.HFFormExtension.nuclearDensity (A j) u x := by
      simp only [integral_const_mul]
    _ = ∫ x, ∑ j, Z j * Research.HFFormExtension.nuclearDensity (A j) u x :=
      (integral_finset_sum _ (fun j _ =>
        (Research.HFCoulombOperator.nuclearDensity_integrable (A j) u).const_mul (Z j))).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall (fun x => by
        simp only [nuclearPotential, Research.HFFormExtension.nuclearDensity,
          Research.HFCoulombForm.coulomb, Finset.sum_mul, mul_assoc])

theorem oneCoulombForm_invariant (T : Position ≃ᵃⁱ[ℝ] Position) (s : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotential T Z A) (u : OneDomain) :
    Research.HFCoulombOperator.coulombForm s Z A
      (affineDomainEquiv (Fin 3) T u) (affineDomainEquiv (Fin 3) T u) =
        Research.HFCoulombOperator.coulombForm s Z A u u := by
  rw [coulombForm_affine, Research.HFCoulombOperator.coulombForm_diagonal,
    Research.HFCoulombOperator.coulombForm_diagonal,
    nuclear_sum_integral Z (fun j => T (A j)) u, nuclear_sum_integral Z A u]
  simp only [nuclearPotential_eq_of_symmetry T Z A hT]

def pairPotential (Z : N → ℝ) (A : N → Position) (x : Configuration) : ℝ :=
  ∑ ji : N × Fin 2, Z ji.1 * nuclearKernel (A ji.1) ji.2 x

theorem pairPotential_eq (Z : N → ℝ) (A : N → Position) (x : Configuration) :
    pairPotential Z A x = ∑ i : Fin 2, nuclearPotential Z A (position x i) := by
  simp only [pairPotential, nuclearPotential, nuclearKernel, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem pairPotential_eq_of_symmetry (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ)
    (A : N → Position) (hT : PreservesPotential T Z A) (x : Configuration) :
    pairPotential Z (fun j => T (A j)) x = pairPotential Z A x := by
  simp only [pairPotential_eq, nuclearPotential_eq_of_symmetry T Z A hT]

theorem pair_nuclear_sum_integral (Z : N → ℝ) (A : N → Position) (u : TwoDomain) :
    (∑ ji : N × Fin 2, Z ji.1 * ∫ x, nuclearKernel (A ji.1) ji.2 x * ‖physical Coord u x‖ ^ 2) =
      ∫ x, pairPotential Z A x * ‖physical Coord u x‖ ^ 2 := by
  calc
    _ = ∑ ji : N × Fin 2, ∫ x, Z ji.1 * (nuclearKernel (A ji.1) ji.2 x * ‖physical Coord u x‖ ^ 2) := by
      simp only [integral_const_mul]
    _ = ∫ x, ∑ ji : N × Fin 2, Z ji.1 * (nuclearKernel (A ji.1) ji.2 x * ‖physical Coord u x‖ ^ 2) :=
      (integral_finset_sum _ (fun ji _ =>
        (Research.HFTwoElectronOperator.weightedDensity_integrable
          (Research.HFTwoElectronOperator.nuclear (A ji.1) ji.2) u).const_mul (Z ji.1))).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall (fun x => by simp only [pairPotential, Finset.sum_mul, mul_assoc])

theorem twoCoulombForm_invariant (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotential T Z A) (u : TwoDomain) :
    Research.HFTwoElectronOperator.coulombForm s lam Z A (pairDomain T u) (pairDomain T u) =
      Research.HFTwoElectronOperator.coulombForm s lam Z A u u := by
  rw [twoCoulombForm_covariant, Research.HFTwoElectronOperator.coulombForm_diagonal,
    Research.HFTwoElectronOperator.coulombForm_diagonal,
    pair_nuclear_sum_integral Z (fun j => T (A j)) u, pair_nuclear_sum_integral Z A u]
  simp only [pairPotential_eq_of_symmetry T Z A hT]

def pairPhysical (T : Position ≃ᵃⁱ[ℝ] Position) : Physical Coord →ₗᵢ[ℂ] Physical Coord :=
  affinePhysicalPullback Coord (pairMap T)

theorem pairPhysical_ae (T : Position ≃ᵃⁱ[ℝ] Position) (u : Physical Coord) :
    pairPhysical T u =ᵐ[volume] fun x => u (pairMap T x) := Lp.coeFn_compMeasurePreserving _ _

theorem pairDomain_physical (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    physical Coord (pairDomain T u) = pairPhysical T (physical Coord u) :=
  affinePullback_physical Coord (pairMap T) u

theorem pairPhysical_swap (T : Position ≃ᵃⁱ[ℝ] Position) (u : Physical Coord) :
    Research.HFTensorSpectral.swapL2 (pairPhysical T u) =
      pairPhysical T (Research.HFTensorSpectral.swapL2 u) := by
  apply Lp.ext
  filter_upwards [Research.HFTensorSpectral.swapL2_coe (pairPhysical T u),
    swapIsometry.measurePreserving.quasiMeasurePreserving.ae_eq_comp (pairPhysical_ae T u),
    pairPhysical_ae T (Research.HFTensorSpectral.swapL2 u),
    (affine_measurePreserving Coord (pairMap T)).quasiMeasurePreserving.ae_eq_comp
      (Research.HFTensorSpectral.swapL2_coe u)] with x h₁ h₂ h₃ h₄
  calc
    _ = pairPhysical T u (swapIsometry x) := h₁
    _ = u (pairMap T (swapIsometry x)) := h₂
    _ = u (swapIsometry (pairMap T x)) := congrArg u (pairMap_swap T x)
    _ = Research.HFTensorSpectral.swapL2 u (pairMap T x) := h₄.symm
    _ = _ := h₃.symm

abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain

def spinAction (T : Position ≃ᵃⁱ[ℝ] Position) : SpinDomain →L[ℂ] SpinDomain :=
  ContinuousLinearMap.pi (fun st => (pairDomain T).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj st))

theorem spinAction_apply (T : Position ≃ᵃⁱ[ℝ] Position) (U : SpinDomain) (st : Fin 2 × Fin 2) :
    spinAction T U st = pairDomain T (U st) := rfl

theorem spinAction_mass (T : Position ≃ᵃⁱ[ℝ] Position) (U : SpinDomain) :
    ‖Research.HFExactPhysicalSpace.spinPhysical (spinAction T U)‖ ^ 2 =
      ‖Research.HFExactPhysicalSpace.spinPhysical U‖ ^ 2 := by
  rw [Research.HFExactPhysicalSpace.spinPhysical_norm_sq,
    Research.HFExactPhysicalSpace.spinPhysical_norm_sq]
  apply Finset.sum_congr rfl
  intro st _
  exact congrArg (fun t : ℝ => t ^ 2) (affinePullback_mass Coord (pairMap T) (U st))

theorem spinAction_inner (T : Position ≃ᵃⁱ[ℝ] Position) (U V : SpinDomain) :
    ⟪Research.HFExactPhysicalSpace.spinPhysical (spinAction T U),
      Research.HFExactPhysicalSpace.spinPhysical (spinAction T V)⟫_ℂ =
    ⟪Research.HFExactPhysicalSpace.spinPhysical U, Research.HFExactPhysicalSpace.spinPhysical V⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro st _
  change ⟪physical Coord (pairDomain T (U st)), physical Coord (pairDomain T (V st))⟫_ℂ =
    ⟪physical Coord (U st), physical Coord (V st)⟫_ℂ
  rw [pairDomain_physical, pairDomain_physical]
  exact (pairPhysical T).inner_map_map _ _

theorem spinAction_fermionic (T : Position ≃ᵃⁱ[ℝ] Position) (U : SpinDomain)
    (hU : U ∈ Research.HFExactPhysicalSpace.fermionicSpace) :
    spinAction T U ∈ Research.HFExactPhysicalSpace.fermionicSpace := by
  rw [Research.HFExactPhysicalSpace.mem_fermionicSpace] at hU ⊢
  intro st
  change physical Coord (pairDomain T (U st)) +
    Research.HFTensorSpectral.swapL2 (physical Coord (pairDomain T (U (st.2, st.1)))) = 0
  rw [pairDomain_physical, pairDomain_physical, pairPhysical_swap, ← map_add, hU st, map_zero]

theorem pairDomain_repulsion (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    Research.HFTwoElectronOperator.repulsionForm (pairDomain T u) (pairDomain T u) =
      Research.HFTwoElectronOperator.repulsionForm u u := by
  rw [Research.HFTwoElectronOperator.repulsionForm_diagonal,
    Research.HFTwoElectronOperator.repulsionForm_diagonal, repulsion_integral_pair]

theorem spinAction_energy (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotential T Z A) (U : SpinDomain) :
    Research.HFExactProtection.physicalEnergy s lam Z A (spinAction T U) =
      Research.HFExactProtection.physicalEnergy s lam Z A U := by
  simp only [Research.HFExactProtection.physicalEnergy, Research.HFExactPhysicalSpace.spinFreeForm_apply,
    Research.HFExactResponse.CoulombModel.spinRepulsionForm_apply, spinAction_apply,
    twoCoulombForm_invariant T s 0 Z A hT, pairDomain_repulsion]

/-- Lifting an actual one-particle a.e. identity to either electron coordinate. -/
theorem position_ae_eq {E : Type*} {f g : Position → E} (h : f =ᵐ[volume] g) (i : Fin 2) :
    (fun x : Configuration => f (position x i)) =ᵐ[volume] fun x => g (position x i) := by
  fin_cases i
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)

theorem pairDomain_tensor (T : Position ≃ᵃⁱ[ℝ] Position) (f g : OneDomain) :
    pairDomain T (Research.HFWedgeDomain.tensorDomain f g) =
      Research.HFWedgeDomain.tensorDomain (affineDomainEquiv (Fin 3) T f) (affineDomainEquiv (Fin 3) T g) := by
  apply physical_injective Coord
  apply Lp.ext
  have hfg : physical Coord (Research.HFWedgeDomain.tensorDomain f g) =ᵐ[volume]
      fun x => physical (Fin 3) f (position x 0) * physical (Fin 3) g (position x 1) := by
    rw [Research.HFWedgeDomain.tensorDomain_physical]
    exact Research.HFSlaterDomain.tensor_ae _ _
  have ht : physical Coord (pairDomain T (Research.HFWedgeDomain.tensorDomain f g)) =ᵐ[volume]
      fun x => physical (Fin 3) f (position (pairMap T x) 0) *
        physical (Fin 3) g (position (pairMap T x) 1) :=
    (pairDomain_physical_ae T (Research.HFWedgeDomain.tensorDomain f g)).trans
      ((affine_measurePreserving Coord (pairMap T)).quasiMeasurePreserving.ae_eq_comp hfg)
  rw [Research.HFWedgeDomain.tensorDomain_physical]
  filter_upwards [ht, Research.HFSlaterDomain.tensor_ae
      (physical (Fin 3) (affineDomainEquiv (Fin 3) T f))
      (physical (Fin 3) (affineDomainEquiv (Fin 3) T g)),
    position_ae_eq (affinePullback_physical_ae (Fin 3) T f) 0,
    position_ae_eq (affinePullback_physical_ae (Fin 3) T g) 1] with x hx hy hf hg
  simp only [affineDomainEquiv_apply] at hy ⊢
  rw [hx, hy, hf, hg, position_pairMap, position_pairMap]

theorem spinAction_ground (T : Position ≃ᵃⁱ[ℝ] Position) {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : Research.HFVirtualSpace.GroundReference s Z A)
    (hφ : affineDomainEquiv (Fin 3) T r.orbital = r.orbital) :
    spinAction T (Research.HFExactPhysicalSpace.groundSpin r) = Research.HFExactPhysicalSpace.groundSpin r := by
  funext st
  change pairDomain T (Research.HFExactPhysicalSpace.singletCoefficient st •
    Research.HFWedgeDomain.tensorDomain r.orbital r.orbital) =
      Research.HFExactPhysicalSpace.singletCoefficient st • Research.HFWedgeDomain.tensorDomain r.orbital r.orbital
  rw [map_smul, pairDomain_tensor, hφ]

theorem spinAction_repulsion (T : Position ≃ᵃⁱ[ℝ] Position) (U : SpinDomain) :
    Research.HFExactResponse.CoulombModel.spinRepulsionForm (spinAction T U) (spinAction T U) =
      Research.HFExactResponse.CoulombModel.spinRepulsionForm U U := by
  simp only [Research.HFExactResponse.CoulombModel.spinRepulsionForm_apply,
    spinAction_apply, pairDomain_repulsion]

abbrev SpinFrame := Research.HFCoulombInteraction.SpinFrame

def frameAction (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame) : SpinFrame :=
  fun st => affineDomainEquiv (Fin 3) T (F st)

def frameWedge (F : SpinFrame) : SpinDomain :=
  Research.HFWedgeDomain.wedgeDomain (fun σ => F (0, σ)) (fun σ => F (1, σ))

theorem frameWedge_action (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame) :
    frameWedge (frameAction T F) = spinAction T (frameWedge F) := by
  funext st
  simp only [frameWedge, Research.HFWedgeDomain.wedgeDomain, frameAction, spinAction_apply,
    map_smul, map_sub, pairDomain_tensor]

theorem quartic_eq_wedge_repulsion (F : SpinFrame) :
    Research.HFCoulombInteraction.physicalQuartic F F F F =
      Research.HFExactResponse.CoulombModel.spinRepulsionForm (frameWedge F) (frameWedge F) := by
  rw [Research.HFCoulombInteraction.physicalQuartic_integral,
    Research.HFExactResponse.CoulombModel.spinRepulsionForm_apply]
  simp only [frameWedge, Research.HFSlaterEnergy.wedge_repulsion_component,
    Fintype.sum_prod_type, Finset.mul_sum]

theorem frameAction_quartic (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame) :
    Research.HFCoulombInteraction.physicalQuartic (frameAction T F) (frameAction T F)
      (frameAction T F) (frameAction T F) = Research.HFCoulombInteraction.physicalQuartic F F F F := by
  exact (quartic_eq_wedge_repulsion (frameAction T F)).trans
    ((congrArg (fun U : SpinDomain => Research.HFExactResponse.CoulombModel.spinRepulsionForm U U)
      (frameWedge_action T F)).trans
      ((spinAction_repulsion T (frameWedge F)).trans (quartic_eq_wedge_repulsion F).symm))

theorem frameAction_gram (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame) :
    Research.HFNonlinear.CoulombModel.occupiedGram (frameAction T F) =
      Research.HFNonlinear.CoulombModel.occupiedGram F := by
  ext i j
  simp only [Research.HFNonlinear.CoulombModel.occupiedGram, Matrix.gram_apply,
    Research.HFNonlinear.CoulombModel.occupiedOrbitals, PiLp.inner_apply, PiLp.toLp_apply, frameAction,
    affineDomainEquiv_apply, affinePullback_physical]
  exact Finset.sum_congr rfl (fun σ _ => (affinePhysicalPullback (Fin 3) T).inner_map_map _ _)

theorem frameAction_energy (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotential T Z A) (F : SpinFrame) :
    Research.HFVirtualSpace.GroundReference.frameEnergy (s := s) (Z := Z) (A := A) lam (frameAction T F) =
      Research.HFVirtualSpace.GroundReference.frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  have h0 : (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (frameAction T F (i, σ)) (frameAction T F (i, σ))) =
      ∑ i : Fin 2, ∑ σ : Fin 2, Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun σ _ => oneCoulombForm_invariant T s Z A hT (F (i, σ)))
  exact congrArg₂ (fun x y : ℝ => x + lam * y) h0 (frameAction_quartic T F)

theorem frameAction_mixed (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    frameAction T (Research.HFNonlinear.CoulombModel.mixedFrame F S) =
      Research.HFNonlinear.CoulombModel.mixedFrame (frameAction T F) S := by
  funext st
  simp only [frameAction, Research.HFNonlinear.CoulombModel.mixedFrame, map_add, map_smul]

/-- Physical potential preservation is an a.e. property; nuclear points do
not restrict the symmetry group through the inverse-at-zero convention. -/
def PreservesPotentialAE (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ) (A : N → Position) : Prop :=
  (fun x => nuclearPotential Z A (T x)) =ᵐ[volume] nuclearPotential Z A

theorem PreservesPotential.ae {T : Position ≃ᵃⁱ[ℝ] Position} {Z : N → ℝ} {A : N → Position}
    (hT : PreservesPotential T Z A) : PreservesPotentialAE T Z A := .of_forall hT

theorem nuclearPotential_ae_of_symmetry (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ)
    (A : N → Position) (hT : PreservesPotentialAE T Z A) :
    nuclearPotential Z (fun j => T (A j)) =ᵐ[volume] nuclearPotential Z A := by
  have h : (fun x => nuclearPotential Z A (T (T.symm x))) =ᵐ[volume]
      fun x => nuclearPotential Z A (T.symm x) :=
    (affine_measurePreserving (Fin 3) T.symm).quasiMeasurePreserving.ae_eq_comp hT
  filter_upwards [h] with x hx
  rw [AffineIsometryEquiv.apply_symm_apply] at hx
  exact (nuclearPotential_covariant T Z A x).trans hx.symm

theorem oneCoulombForm_invariant_ae (T : Position ≃ᵃⁱ[ℝ] Position) (s : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotentialAE T Z A) (u : OneDomain) :
    Research.HFCoulombOperator.coulombForm s Z A
      (affineDomainEquiv (Fin 3) T u) (affineDomainEquiv (Fin 3) T u) =
        Research.HFCoulombOperator.coulombForm s Z A u u := by
  rw [coulombForm_affine, Research.HFCoulombOperator.coulombForm_diagonal,
    Research.HFCoulombOperator.coulombForm_diagonal,
    nuclear_sum_integral Z (fun j => T (A j)) u, nuclear_sum_integral Z A u]
  congr 1
  apply integral_congr_ae
  filter_upwards [nuclearPotential_ae_of_symmetry T Z A hT] with x hx
  rw [hx]

theorem pairPotential_ae_of_symmetry (T : Position ≃ᵃⁱ[ℝ] Position) (Z : N → ℝ)
    (A : N → Position) (hT : PreservesPotentialAE T Z A) :
    pairPotential Z (fun j => T (A j)) =ᵐ[volume] pairPotential Z A := by
  have hp (i : Fin 2) := position_ae_eq (nuclearPotential_ae_of_symmetry T Z A hT) i
  filter_upwards [ae_all_iff.mpr hp] with x hx
  simp only [pairPotential_eq]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem twoCoulombForm_invariant_ae (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotentialAE T Z A) (u : TwoDomain) :
    Research.HFTwoElectronOperator.coulombForm s lam Z A (pairDomain T u) (pairDomain T u) =
      Research.HFTwoElectronOperator.coulombForm s lam Z A u u := by
  rw [twoCoulombForm_covariant, Research.HFTwoElectronOperator.coulombForm_diagonal,
    Research.HFTwoElectronOperator.coulombForm_diagonal,
    pair_nuclear_sum_integral Z (fun j => T (A j)) u, pair_nuclear_sum_integral Z A u]
  congr 2
  apply integral_congr_ae
  filter_upwards [pairPotential_ae_of_symmetry T Z A hT] with x hx
  rw [hx]

theorem spinAction_energy_ae (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotentialAE T Z A) (U : SpinDomain) :
    Research.HFExactProtection.physicalEnergy s lam Z A (spinAction T U) =
      Research.HFExactProtection.physicalEnergy s lam Z A U := by
  simp only [Research.HFExactProtection.physicalEnergy, Research.HFExactPhysicalSpace.spinFreeForm_apply,
    Research.HFExactResponse.CoulombModel.spinRepulsionForm_apply, spinAction_apply,
    twoCoulombForm_invariant_ae T s 0 Z A hT, pairDomain_repulsion]

theorem frameAction_energy_ae (T : Position ≃ᵃⁱ[ℝ] Position) (s lam : ℝ)
    (Z : N → ℝ) (A : N → Position) (hT : PreservesPotentialAE T Z A) (F : SpinFrame) :
    Research.HFVirtualSpace.GroundReference.frameEnergy (s := s) (Z := Z) (A := A) lam (frameAction T F) =
      Research.HFVirtualSpace.GroundReference.frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  have h0 : (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (frameAction T F (i, σ)) (frameAction T F (i, σ))) =
      ∑ i : Fin 2, ∑ σ : Fin 2, Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun σ _ => oneCoulombForm_invariant_ae T s Z A hT (F (i, σ)))
  exact congrArg₂ (fun x y : ℝ => x + lam * y) h0 (frameAction_quartic T F)

end Research.HFSpatialCoulomb
