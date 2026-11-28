import Research.HFWedgeDomain
import Research.HFCoulombOperator
import Research.HFTwoElectronOperator
import Research.HFCoulombInteraction
import Research.HFDilationVariational

/-!
# Physical Slater nuclear and one-body energies

All functions are genuine complex H¹ functions on R³ or R⁶. The finite
indices enumerate spins, the two particles, and the finite nuclear list.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

namespace Research.HFSlaterEnergy

open MeasureTheory Filter Research.HFSobolev Research.HFDilation
open Research.HFTwoElectronForms Research.HFSlaterDomain Research.HFWedgeDomain
open scoped ENNReal BigOperators InnerProductSpace

private theorem position_ae_eq {E : Type*} {f g : Position → E}
    (h : f =ᵐ[volume] g) (i : Fin 2) :
    (fun x : Configuration => f (position x i)) =ᵐ[volume]
      fun x => g (position x i) := by
  fin_cases i
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)
  · exact split_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp h)

/-- Actual square-root nuclear multiplication acts on the first tensor factor. -/
theorem weighted_tensor_first (a : Position) (f g : OneDomain) :
    Research.HFTwoElectronOperator.weightedMap (Research.HFTwoElectronOperator.nuclear a 0)
        (tensorDomain f g) =
      tensor (Research.HFCoulombOperator.weightedMap a f) (physical (Fin 3) g) := by
  apply Lp.ext
  have hw := Research.HFTwoElectronOperator.weightedMap_coe
    (Research.HFTwoElectronOperator.nuclear a 0) (tensorDomain f g)
  rw [tensorDomain_physical] at hw
  have h₁ : Research.HFCoulombOperator.weightedMap a f =ᵐ[volume]
      Research.HFCoulombOperator.weightedRepresentative a f :=
    Research.HFCoulombOperator.weightedLp_coe a f
  filter_upwards [hw, tensor_ae (physical (Fin 3) f) (physical (Fin 3) g),
    tensor_ae (Research.HFCoulombOperator.weightedMap a f) (physical (Fin 3) g),
    position_ae_eq h₁ 0] with x hx ht hr h₁x
  rw [hx, ht, hr, h₁x]
  simp only [Research.HFTwoElectronOperator.nuclear, nuclearKernel,
    Research.HFCoulombOperator.weightedRepresentative, Research.HFCoulombForm.coulomb]
  simp only [RCLike.real_smul_eq_coe_mul]
  ring

/-- Actual square-root nuclear multiplication acts on the second tensor factor. -/
theorem weighted_tensor_second (a : Position) (f g : OneDomain) :
    Research.HFTwoElectronOperator.weightedMap (Research.HFTwoElectronOperator.nuclear a 1)
        (tensorDomain f g) =
      tensor (physical (Fin 3) f) (Research.HFCoulombOperator.weightedMap a g) := by
  apply Lp.ext
  have hw := Research.HFTwoElectronOperator.weightedMap_coe
    (Research.HFTwoElectronOperator.nuclear a 1) (tensorDomain f g)
  rw [tensorDomain_physical] at hw
  have h₁ : Research.HFCoulombOperator.weightedMap a g =ᵐ[volume]
      Research.HFCoulombOperator.weightedRepresentative a g :=
    Research.HFCoulombOperator.weightedLp_coe a g
  filter_upwards [hw, tensor_ae (physical (Fin 3) f) (physical (Fin 3) g),
    tensor_ae (physical (Fin 3) f) (Research.HFCoulombOperator.weightedMap a g),
    position_ae_eq h₁ 1] with x hx ht hr h₁x
  rw [hx, ht, hr, h₁x]
  simp only [Research.HFTwoElectronOperator.nuclear, nuclearKernel,
    Research.HFCoulombOperator.weightedRepresentative, Research.HFCoulombForm.coulomb]
  simp only [RCLike.real_smul_eq_coe_mul]
  ring

theorem weighted_wedge_first (a : Position) (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    Research.HFTwoElectronOperator.weightedMap (Research.HFTwoElectronOperator.nuclear a 0)
        (wedgeDomain f g στ) =
      tensorDifference (fun σ => Research.HFCoulombOperator.weightedMap a (f σ))
        (fun σ => physical (Fin 3) (g σ))
        (fun σ => Research.HFCoulombOperator.weightedMap a (g σ))
        (fun σ => physical (Fin 3) (f σ)) στ := by
  simp only [wedgeDomain, map_smul, map_sub, weighted_tensor_first, tensorDifference]

theorem weighted_wedge_second (a : Position) (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    Research.HFTwoElectronOperator.weightedMap (Research.HFTwoElectronOperator.nuclear a 1)
        (wedgeDomain f g στ) =
      tensorDifference (fun σ => physical (Fin 3) (f σ))
        (fun σ => Research.HFCoulombOperator.weightedMap a (g σ))
        (fun σ => physical (Fin 3) (g σ))
        (fun σ => Research.HFCoulombOperator.weightedMap a (f σ)) στ := by
  simp only [wedgeDomain, map_smul, map_sub, weighted_tensor_second, tensorDifference]

def orbitalNuclear (a : Position) (f : Fin 2 → OneDomain) : ℝ :=
  ∑ σ, Research.HFCoulombOperator.nuclearForm a (f σ) (f σ)

/-- The first electron carries half the total normalized orbital nuclear expectation. -/
theorem wedge_nuclear_first_sum (a : Position) (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ στ : Fin 2 × Fin 2,
      Research.HFTwoElectronOperator.nuclearForm a 0 (wedgeDomain f g στ) (wedgeDomain f g στ)) =
      (orbitalNuclear a f + orbitalNuclear a g) / 2 := by
  have hrev : spinInner (fun σ => physical (Fin 3) (g σ))
      (fun σ => physical (Fin 3) (f σ)) = 0 := by
    rw [← spinInner_conj, ho, map_zero]
  simp only [Research.HFTwoElectronOperator.nuclearForm,
    Research.HFTwoElectronOperator.potentialForm,
    Research.HFTwoElectronOperator.pullbackInner_diagonal, weighted_wedge_first]
  rw [tensorDifference_norm_sum, hf, hg, hrev, mul_zero, Complex.zero_re,
    mul_one, mul_one, mul_zero, sub_zero]
  simp only [orbitalNuclear, Research.HFCoulombOperator.nuclearForm,
    Research.HFCoulombOperator.pullbackInner_diagonal, spinMass]

/-- The second electron gives the same expectation, without any restriction
on the complex spin orbitals beyond actual orthonormality. -/
theorem wedge_nuclear_second_sum (a : Position) (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ στ : Fin 2 × Fin 2,
      Research.HFTwoElectronOperator.nuclearForm a 1 (wedgeDomain f g στ) (wedgeDomain f g στ)) =
      (orbitalNuclear a f + orbitalNuclear a g) / 2 := by
  simp only [Research.HFTwoElectronOperator.nuclearForm,
    Research.HFTwoElectronOperator.potentialForm,
    Research.HFTwoElectronOperator.pullbackInner_diagonal, weighted_wedge_second]
  rw [tensorDifference_norm_sum, hf, hg, ho, zero_mul, Complex.zero_re,
    one_mul, one_mul, mul_zero, sub_zero]
  unfold orbitalNuclear
  simp only [Research.HFCoulombOperator.nuclearForm,
    Research.HFCoulombOperator.pullbackInner_diagonal, spinMass]
  ring

/-- The sum of the actual two electron nuclear terms equals exactly the sum
of the two one electron orbital expectations. -/
theorem wedge_nuclear_sum (a : Position) (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ i : Fin 2, ∑ στ : Fin 2 × Fin 2,
      Research.HFTwoElectronOperator.nuclearForm a i (wedgeDomain f g στ) (wedgeDomain f g στ)) =
      orbitalNuclear a f + orbitalNuclear a g := by
  rw [Fin.sum_univ_two, wedge_nuclear_first_sum a f g hf hg ho,
    wedge_nuclear_second_sum a f g hf hg ho]
  ring


/-- The physical spin-summed kernel integral equals the continuous form on
all of the assembled H¹ components. -/
theorem assemble_kernel_expectation (K : Research.HFTwoElectronOperator.Kernel)
    (U : (Fin 2 × Fin 2) → TwoDomain) :
    weightedMass K.value (assemble U) =
      ∑ στ, Research.HFTwoElectronOperator.potentialForm K (U στ) (U στ) := by
  unfold weightedMass assemble
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Finset.mul_sum]
  change (∫ x, ∑ στ : Fin 2 × Fin 2, weightedDensity K.value (U στ) x) = _
  rw [integral_finset_sum Finset.univ (fun στ _ =>
    Research.HFTwoElectronOperator.weightedDensity_integrable K (U στ))]
  exact Finset.sum_congr rfl (fun στ _ =>
    (Research.HFTwoElectronOperator.potentialForm_diagonal K (U στ)).symm)

theorem assemble_nuclear_expectation (a : Position) (i : Fin 2)
    (U : (Fin 2 × Fin 2) → TwoDomain) :
    weightedMass (nuclearKernel a i) (assemble U) =
      ∑ στ, Research.HFTwoElectronOperator.nuclearForm a i (U στ) (U στ) :=
  assemble_kernel_expectation (Research.HFTwoElectronOperator.nuclear a i) U

theorem wedge_nuclear_integral (a : Position) (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ i : Fin 2, weightedMass (nuclearKernel a i) (assemble (wedgeDomain f g))) =
      orbitalNuclear a f + orbitalNuclear a g := by
  simp only [assemble_nuclear_expectation]
  exact wedge_nuclear_sum a f g hf hg ho

variable {N : Type*} [Fintype N]

def orbitalOneBody (s : ℝ) (Z : N → ℝ) (A : N → Position) (f : Fin 2 → OneDomain) : ℝ :=
  ∑ σ, Research.HFCoulombOperator.coulombForm s Z A (f σ) (f σ)

private theorem oneBody_diagonal (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : OneDomain) :
    Research.HFCoulombOperator.coulombForm s Z A u u =
      (s / 2) * (∑ i : Fin 3, ‖gradient (Fin 3) i u‖ ^ 2) -
        ∑ j, Z j * Research.HFCoulombOperator.nuclearForm (A j) u u := by
  simp only [Research.HFCoulombOperator.coulombForm,
    Research.HFCoulombOperator.gradientForm, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    Research.HFCoulombOperator.pullbackInner_diagonal, smul_eq_mul]

/-- One electron spinor form, expressed in its actual weak gradients and
nuclear expectations. -/
theorem orbitalOneBody_eq (s : ℝ) (Z : N → ℝ) (A : N → Position) (f : Fin 2 → OneDomain) :
    orbitalOneBody s Z A f = (s / 2) * orbitalGradientSquared f -
      ∑ j, Z j * orbitalNuclear (A j) f := by
  calc
    _ = (s / 2) * (∑ σ : Fin 2, ∑ i : Fin 3, ‖gradient (Fin 3) i (f σ)‖ ^ 2) -
        ∑ σ : Fin 2, ∑ j, Z j * Research.HFCoulombOperator.nuclearForm (A j) (f σ) (f σ) := by
      simp only [orbitalOneBody, oneBody_diagonal, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      congr 1
      · congr 1
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [orbitalNuclear, Finset.mul_sum]

private theorem twoBody_zero_diagonal (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : TwoDomain) :
    Research.HFTwoElectronOperator.coulombForm s 0 Z A u u =
      (s / 2) * (∑ i : Coord, ‖gradient Coord i u‖ ^ 2) -
        ∑ p : N × Fin 2, Z p.1 * Research.HFTwoElectronOperator.nuclearForm (A p.1) p.2 u u := by
  simp only [Research.HFTwoElectronOperator.coulombForm,
    Research.HFTwoElectronOperator.gradientForm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, Research.HFTwoElectronOperator.pullbackInner_diagonal,
    smul_eq_mul, zero_mul, add_zero]

/-- The actual zero-coupling two-electron form of an arbitrary orthonormal
complex spinor determinant is exactly its two one-electron form values. -/
theorem wedge_oneBody_form (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    (∑ στ : Fin 2 × Fin 2, Research.HFTwoElectronOperator.coulombForm s 0 Z A
      (wedgeDomain f g στ) (wedgeDomain f g στ)) =
        orbitalOneBody s Z A f + orbitalOneBody s Z A g := by
  have hn : (∑ στ : Fin 2 × Fin 2, ∑ p : N × Fin 2, Z p.1 *
      Research.HFTwoElectronOperator.nuclearForm (A p.1) p.2
        (wedgeDomain f g στ) (wedgeDomain f g στ)) =
      ∑ j, Z j * (orbitalNuclear (A j) f + orbitalNuclear (A j) g) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Finset.mul_sum]
    rw [wedge_nuclear_sum (A j) f g hf hg ho]
  simp only [twoBody_zero_diagonal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [wedge_gradient_squared f g hf hg ho, hn, orbitalOneBody_eq, orbitalOneBody_eq]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The same identity in the original physical energy functional, with its
actual 1/2 kinetic convention and both electron-nucleus terms. -/
theorem wedge_oneBody_energy (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    coulombEnergy Z A s 0 (assemble (wedgeDomain f g)) (assembleGradient (wedgeDomain f g)) =
      orbitalOneBody s Z A f + orbitalOneBody s Z A g := by
  rw [coulombEnergy, slater_kinetic f g hf hg ho]
  simp only [zero_mul, add_zero]
  simp_rw [wedge_nuclear_integral _ f g hf hg ho]
  rw [orbitalOneBody_eq, orbitalOneBody_eq]
  simp only [mul_add, Finset.sum_add_distrib]
  ring


private theorem position_join_zero (p : Position × Position) :
    position (joinPositions p) 0 = p.1 := congrArg Prod.fst (split_joinPositions p)

private theorem position_join_one (p : Position × Position) :
    position (joinPositions p) 1 = p.2 := congrArg Prod.snd (split_joinPositions p)

private theorem wedge_component_ae (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    physical Coord (wedgeDomain f g στ) =ᵐ[volume] fun x =>
      (Real.sqrt 2 : ℂ)⁻¹ *
        (physical (Fin 3) (f στ.1) (position x 0) * physical (Fin 3) (g στ.2) (position x 1) -
          physical (Fin 3) (g στ.1) (position x 0) * physical (Fin 3) (f στ.2) (position x 1)) := by
  simpa only [assemble, Research.HFPhysicalClass.slater, orbitalRepresentative,
    PiLp.toLp_apply] using
      (wedge_assemble_ae f g).fun_comp (fun v : Research.HFPhysicalClass.PairSpin => v στ)

/-- The actual R⁶ repulsion in each wedge spin component is the normalized
R³×R³ Coulomb exchange-square integral. -/
theorem wedge_repulsion_component (f g : Fin 2 → OneDomain) (στ : Fin 2 × Fin 2) :
    Research.HFTwoElectronOperator.repulsionForm (wedgeDomain f g στ) (wedgeDomain f g στ) =
      (1 / 2 : ℝ) * ∫ p, Research.HFCoulombInteraction.exchangeDensity 0
        (f στ.1) (g στ.1) (f στ.2) (g στ.2) p ∂(volume.prod volume) := by
  have hnorm : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, inv_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Research.HFTwoElectronOperator.repulsionForm_diagonal]
  calc
    _ = ∫ x : Configuration, (1 / 2 : ℝ) * (repulsionKernel x *
        ‖physical (Fin 3) (f στ.1) (position x 0) * physical (Fin 3) (g στ.2) (position x 1) -
          physical (Fin 3) (g στ.1) (position x 0) * physical (Fin 3) (f στ.2) (position x 1)‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [wedge_component_ae f g στ] with x hx
      rw [hx, norm_mul, mul_pow, hnorm]
      ring
    _ = (1 / 2 : ℝ) * ∫ x : Configuration, repulsionKernel x *
        ‖physical (Fin 3) (f στ.1) (position x 0) * physical (Fin 3) (g στ.2) (position x 1) -
          physical (Fin 3) (g στ.1) (position x 0) * physical (Fin 3) (f στ.2) (position x 1)‖ ^ 2 :=
      integral_const_mul _ _
    _ = _ := by
      congr 1
      rw [← integral_split]
      apply integral_congr_ae
      exact .of_forall (fun p => by
        simp only [repulsionKernel, position_join_zero, position_join_one,
          Research.HFCoulombInteraction.exchangeDensity, Research.HFCoulombInteraction.kernel,
          Research.HFCoulombInteraction.orbital, sub_zero])

/-- The same two arbitrary complex spin orbitals in occupied-frame notation. -/
def occupiedFrame (f g : Fin 2 → OneDomain) : Research.HFCoulombInteraction.SpinFrame :=
  fun i => if i.1 = 0 then f i.2 else g i.2

def orbitalInteraction (f g : Fin 2 → OneDomain) : ℝ :=
  Research.HFCoulombInteraction.physicalQuartic (occupiedFrame f g) (occupiedFrame f g)
    (occupiedFrame f g) (occupiedFrame f g)

/-- The actual normalized determinant interaction equals the very Coulomb
quartic used in the nonlinear HF graph theorem. -/
theorem wedge_repulsion_energy (f g : Fin 2 → OneDomain) :
    weightedMass repulsionKernel (assemble (wedgeDomain f g)) = orbitalInteraction f g := by
  have hQ : orbitalInteraction f g = (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2,
      ∫ p, Research.HFCoulombInteraction.exchangeDensity 0 (f σ) (g σ) (f τ) (g τ) p
        ∂(volume.prod volume) := by
    exact (Research.HFCoulombInteraction.physicalQuartic_integral (occupiedFrame f g)).trans (by
      simp only [occupiedFrame, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide])
  calc
    _ = ∑ στ : Fin 2 × Fin 2,
        Research.HFTwoElectronOperator.repulsionForm (wedgeDomain f g στ) (wedgeDomain f g στ) :=
      assemble_kernel_expectation Research.HFTwoElectronOperator.repulsion (wedgeDomain f g)
    _ = (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ p, Research.HFCoulombInteraction.exchangeDensity 0 (f σ) (g σ) (f τ) (g τ) p
          ∂(volume.prod volume) := by
      simp only [wedge_repulsion_component, Fintype.sum_prod_type, Finset.mul_sum]
    _ = _ := hQ.symm

def orbitalEnergy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : Fin 2 → OneDomain) : ℝ :=
  orbitalOneBody s Z A f + orbitalOneBody s Z A g + lam * orbitalInteraction f g

/-- Complete physical Coulomb energy of the genuine determinant. The
one-body terms and the interaction are the exact objects used by the graph
analysis, with no kinetic, nuclear, spin, or normalization factors omitted. -/
theorem wedge_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : Fin 2 → OneDomain)
    (hf : spinMass (fun σ => physical (Fin 3) (f σ)) = 1)
    (hg : spinMass (fun σ => physical (Fin 3) (g σ)) = 1)
    (ho : spinInner (fun σ => physical (Fin 3) (f σ))
      (fun σ => physical (Fin 3) (g σ)) = 0) :
    coulombEnergy Z A s lam (assemble (wedgeDomain f g)) (assembleGradient (wedgeDomain f g)) =
      orbitalEnergy s lam Z A f g := by
  have he : coulombEnergy Z A s lam (assemble (wedgeDomain f g)) (assembleGradient (wedgeDomain f g)) =
      coulombEnergy Z A s 0 (assemble (wedgeDomain f g)) (assembleGradient (wedgeDomain f g)) +
        lam * weightedMass repulsionKernel (assemble (wedgeDomain f g)) := by
    simp only [coulombEnergy, zero_mul, add_zero]
  rw [he, wedge_oneBody_energy s Z A f g hf hg ho, wedge_repulsion_energy]
  rfl


open Research.HFPhysicalClass Research.HFDilationVariational

private theorem orbitalRepresentative_ae {φ : Position → Spinor} (F : Fin 2 → OneDomain)
    (hF : ∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ) :
    orbitalRepresentative F =ᵐ[volume] φ := by
  have h : ∀ᵐ x ∂volume, ∀ σ : Fin 2, physical (Fin 3) (F σ) x = φ x σ := ae_all_iff.mpr hF
  filter_upwards [h] with x hx
  exact PiLp.ext (fun σ => hx σ)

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

def OrthonormalPair (f g : Fin 2 → OneDomain) : Prop :=
  spinMass (fun σ => physical (Fin 3) (f σ)) = 1 ∧
  spinMass (fun σ => physical (Fin 3) (g σ)) = 1 ∧
  spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) = 0

theorem weightedMass_ae_congr (K : Configuration → ℝ)
    {u v : Configuration → PairSpin} (h : u =ᵐ[volume] v) :
    weightedMass K u = weightedMass K v := by
  exact integral_congr_ae (by
    filter_upwards [h] with x hx
    rw [hx])

theorem coulombEnergy_ae_congr (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    {u v : Configuration → PairSpin} (Du : Coord → Configuration → PairSpin)
    (h : u =ᵐ[volume] v) : coulombEnergy Z A s lam u Du = coulombEnergy Z A s lam v Du := by
  have hh (K : Configuration → ℝ) := weightedMass_ae_congr K h
  simp only [coulombEnergy, hh]

/-- Complete energy representation for every original finite-kinetic Slater
competitor. The H¹ orbitals, their physical orthonormality, and the full energy
identity are conclusions; the supplied weak gradient is retained. -/
theorem finite_energy_slater_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (φ χ : Position → Spinor) (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume)
    (hnφ : orbitalOverlap φ φ = 1) (hnχ : orbitalOverlap χ χ = 1)
    (ho : orbitalOverlap φ χ = 0)
    {u : Configuration → PairSpin} {Du : Coord → Configuration → PairSpin}
    (hu : WeakH1 u Du) (hslater : u =ᵐ[volume] slater φ χ) :
    ∃ F G : Fin 2 → OneDomain,
      (∀ σ, physical (Fin 3) (F σ) =ᵐ[volume] fun x => φ x σ) ∧
      (∀ σ, physical (Fin 3) (G σ) =ᵐ[volume] fun x => χ x σ) ∧
      OrthonormalPair F G ∧ coulombEnergy Z A s lam u Du = orbitalEnergy s lam Z A F G := by
  obtain ⟨F, G, hF, hG⟩ :=
    slater_orbitals_have_H1_representatives φ χ hφ hχ hnφ hnχ ho hu hslater
  have hf : spinMass (fun σ => physical (Fin 3) (F σ)) = 1 := by
    rw [spinMass_eq_re_inner, spinInner_of_representatives hφ hφ F F hF hF, hnφ, Complex.one_re]
  have hg : spinMass (fun σ => physical (Fin 3) (G σ)) = 1 := by
    rw [spinMass_eq_re_inner, spinInner_of_representatives hχ hχ G G hG hG, hnχ, Complex.one_re]
  have hfg : spinInner (fun σ => physical (Fin 3) (F σ))
      (fun σ => physical (Fin 3) (G σ)) = 0 :=
    (spinInner_of_representatives hφ hχ F G hF hG).trans ho
  have heq : assemble (wedgeDomain F G) =ᵐ[volume] u :=
    (wedge_assemble_ae F G).trans
      ((slater_congr_ae (orbitalRepresentative_ae F hF) (orbitalRepresentative_ae G hG)).trans
        hslater.symm)
  have hw : WeakH1 u (assembleGradient (wedgeDomain F G)) :=
    weakH1_congr (assemble_weakH1 _) heq
  have hk := hu.kinetic_unique hw
  refine ⟨F, G, hF, hG, ⟨hf, hg, hfg⟩, ?_⟩
  calc
    _ = coulombEnergy Z A s lam u (assembleGradient (wedgeDomain F G)) := by
      simp only [coulombEnergy, hk]
    _ = coulombEnergy Z A s lam (assemble (wedgeDomain F G))
        (assembleGradient (wedgeDomain F G)) :=
      (coulombEnergy_ae_congr s lam Z A _ heq).symm
    _ = _ := wedge_energy s lam Z A F G hf hg hfg

theorem orbitalRepresentative_overlap (f g : Fin 2 → OneDomain) :
    orbitalOverlap (orbitalRepresentative f) (orbitalRepresentative g) =
      spinInner (fun σ => physical (Fin 3) (f σ)) (fun σ => physical (Fin 3) (g σ)) := by
  exact (spinInner_of_representatives (orbitalRepresentative_memLp f) (orbitalRepresentative_memLp g)
    f g (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)).symm

private theorem spinInner_self (f : Fin 2 → OneL2) : spinInner f f = (spinMass f : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using (spinMass_eq_re_inner f).symm
  · have h := congrArg Complex.im (spinInner_conj f f)
    change -(spinInner f f).im = (spinInner f f).im at h
    simp only [Complex.ofReal_im]
    linarith

/-- Every physical orthonormal H¹ orbital pair supplies an actual member of
the original admissible HF class, including normalization and antisymmetry. -/
def stateOfOrthonormalPair (f g : Fin 2 → OneDomain) (h : OrthonormalPair f g) : HFState := by
  refine ⟨(slater (orbitalRepresentative f) (orbitalRepresentative g), assembleGradient (wedgeDomain f g)), ?_⟩
  refine ⟨⟨slater_weakH1 f g, ?_, slater_antisymmetric _ _⟩, ?_⟩
  · calc
      _ = mass (assemble (wedgeDomain f g)) := integral_congr_ae
        ((wedge_assemble_ae f g).fun_comp (fun v : PairSpin => ‖v‖ ^ 2)).symm
      _ = 1 := (assemble_mass _).trans (wedge_mass_one f g h.1 h.2.1 h.2.2)
  · refine ⟨orbitalRepresentative f, orbitalRepresentative g,
      orbitalRepresentative_memLp f, orbitalRepresentative_memLp g, ?_, ?_, ?_, Filter.EventuallyEq.rfl⟩
    · rw [orbitalRepresentative_overlap, spinInner_self, h.1, Complex.ofReal_one]
    · rw [orbitalRepresentative_overlap, spinInner_self, h.2.1, Complex.ofReal_one]
    · exact (orbitalRepresentative_overlap f g).trans h.2.2

theorem stateOfOrthonormalPair_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g : Fin 2 → OneDomain) (h : OrthonormalPair f g) :
    hfEnergy Z A s lam (stateOfOrthonormalPair f g h) = orbitalEnergy s lam Z A f g := by
  change coulombEnergy Z A s lam (slater (orbitalRepresentative f) (orbitalRepresentative g))
    (assembleGradient (wedgeDomain f g)) = _
  calc
    _ = coulombEnergy Z A s lam (assemble (wedgeDomain f g)) (assembleGradient (wedgeDomain f g)) :=
      (coulombEnergy_ae_congr s lam Z A _ (wedge_assemble_ae f g)).symm
    _ = _ := wedge_energy s lam Z A f g h.1 h.2.1 h.2.2

/-- Every original HF state, not merely a chosen smooth orbital ansatz, has
exactly the complete continuous-domain orbital energy. -/
theorem hfState_energy_representation (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (p : HFState) :
    ∃ f g : Fin 2 → OneDomain, OrthonormalPair f g ∧
      hfEnergy Z A s lam p = orbitalEnergy s lam Z A f g := by
  obtain ⟨φ, χ, hφ, hχ, hnφ, hnχ, ho, hs⟩ := p.2.2
  obtain ⟨f, g, _, _, hfg, he⟩ :=
    finite_energy_slater_energy s lam Z A φ χ hφ hχ hnφ hnχ ho p.2.1.1 hs
  exact ⟨f, g, hfg, he⟩

/-- The original physical HF variational problem and the entire orthonormal
H¹ spin-orbital problem have exactly the same lower bounds. Both directions
are proved from actual state constructions and complete-domain extraction. -/
theorem hf_lower_bound_iff_orbitals (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (e : ℝ) :
    (∀ p : HFState, e ≤ hfEnergy Z A s lam p) ↔
      ∀ f g : Fin 2 → OneDomain, OrthonormalPair f g → e ≤ orbitalEnergy s lam Z A f g := by
  constructor
  · intro h f g hfg
    simpa only [stateOfOrthonormalPair_energy] using h (stateOfOrthonormalPair f g hfg)
  · intro h p
    obtain ⟨f, g, hfg, he⟩ := hfState_energy_representation s lam Z A p
    rw [he]
    exact h f g hfg

end Research.HFSlaterEnergy
