import Research.HFTwoElectronForms
import Research.HFSecondOrderCore
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual two-electron Coulomb forms and joint parameter regularity

Every spatial function lies on R⁶ with its full distributional H¹ domain.
The kernel package is instantiated below by the actual nuclear and
electron-repulsion kernels and their proved infinitesimal bounds.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTwoElectronOperator

open MeasureTheory Research.HFSobolev Research.HFDilation Research.HFTwoElectronForms
open scoped ENNReal BigOperators InnerProductSpace Topology

abbrev Physical := Research.HFSobolev.Physical Coord

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

theorem formDomain_norm_identity (u : Domain) :
    ‖u‖ ^ 2 = massSquared u + gradientSquared u := by
  rw [Research.HFSobolev.formDomain_norm_sq]
  simp only [massSquared, gradientSquared, physical_norm_sq_eq_integral]

structure Kernel where
  value : Configuration → ℝ
  measurable : Measurable value
  nonnegative : ∀ x, 0 ≤ value x
  infinitesimal : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ u : Domain,
    Integrable (weightedDensity value u) volume ∧
      (∫ x, weightedDensity value u x) ≤ ε * gradientSquared u + C * massSquared u

def repulsion : Kernel where
  value := repulsionKernel
  measurable := ((position_continuous 0).sub (position_continuous 1)).norm.measurable.inv
  nonnegative _ := inv_nonneg.mpr (norm_nonneg _)
  infinitesimal := repulsion_infinitesimal_form_bound_H1

def nuclear (a : Position) (i : Fin 2) : Kernel where
  value := nuclearKernel a i
  measurable := ((position_continuous i).sub continuous_const).norm.measurable.inv
  nonnegative _ := inv_nonneg.mpr (norm_nonneg _)
  infinitesimal ε hε := by
    obtain ⟨C, hC, hb⟩ := nuclear_infinitesimal_form_bound_H1 ε hε
    exact ⟨C, hC, hb a i⟩

private def weightedRepresentative (K : Kernel) (u : Domain) (x : Configuration) : ℂ :=
  Real.sqrt (K.value x) • physical Coord u x

private theorem weightedRepresentative_norm_sq (K : Kernel) (u : Domain) (x : Configuration) :
    ‖weightedRepresentative K u x‖ ^ 2 = weightedDensity K.value u x := by
  simp only [weightedRepresentative, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (K.nonnegative _), weightedDensity]

theorem weightedDensity_integrable (K : Kernel) (u : Domain) :
    Integrable (weightedDensity K.value u) volume := by
  obtain ⟨C, hC, hb⟩ := K.infinitesimal 1 (by norm_num)
  exact (hb u).1

private theorem weightedRepresentative_memLp (K : Kernel) (u : Domain) :
    MemLp (weightedRepresentative K u) 2 volume := by
  have hm : AEStronglyMeasurable (weightedRepresentative K u) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable K.measurable.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (physical Coord u))
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [weightedRepresentative_norm_sq] using weightedDensity_integrable K u

private def weightedLp (K : Kernel) (u : Domain) : Physical :=
  (weightedRepresentative_memLp K u).toLp (weightedRepresentative K u)

private theorem weightedLp_coe (K : Kernel) (u : Domain) :
    weightedLp K u =ᵐ[volume] weightedRepresentative K u := MemLp.coeFn_toLp _

private theorem weightedLp_norm_sq (K : Kernel) (u : Domain) :
    ‖weightedLp K u‖ ^ 2 = ∫ x, weightedDensity K.value u x := by
  rw [physical_norm_sq_eq_integral]
  exact integral_congr_ae ((weightedLp_coe K u).fun_comp (fun z => ‖z‖ ^ 2) |>.trans
    (.of_forall (weightedRepresentative_norm_sq K u)))

private def weightedLinear (K : Kernel) : Domain →ₗ[ℂ] Physical where
  toFun := weightedLp K
  map_add' u v := by
    apply Lp.ext
    filter_upwards [weightedLp_coe K (u + v), weightedLp_coe K u, weightedLp_coe K v,
      Lp.coeFn_add (weightedLp K u) (weightedLp K v),
      Lp.coeFn_add (physical Coord u) (physical Coord v)] with x huv hu hv hsum hp
    simp only [huv, hsum, Pi.add_apply, hu, hv, weightedRepresentative, map_add, hp, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [weightedLp_coe K (c • u), weightedLp_coe K u,
      Lp.coeFn_smul c (weightedLp K u), Lp.coeFn_smul c (physical Coord u)] with x hcu hu hs hp
    simp only [RingHom.id_apply, hcu, hs, Pi.smul_apply, hu, weightedRepresentative, map_smul, hp]
    exact smul_comm _ _ _

private theorem weightedLp_bound (K : Kernel) :
    ∃ B : ℝ, ∀ u, ‖weightedLp K u‖ ≤ B * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := K.infinitesimal 1 (by norm_num)
  refine ⟨Real.sqrt (1 + C), ?_⟩
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [weightedLp_norm_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + C),
    formDomain_norm_identity]
  have hg := gradientSquared_nonneg u
  have hm : 0 ≤ massSquared u := sq_nonneg _
  have h := (hb u).2
  nlinarith

/-- The actual square-root multiplier into L², including the R⁶ collision
singularity. Its boundedness follows from the proved full-domain estimates. -/
def weightedMap (K : Kernel) : Domain →L[ℂ] Physical :=
  (weightedLinear K).mkContinuousOfExistsBound (weightedLp_bound K)

theorem weightedMap_coe (K : Kernel) (u : Domain) :
    weightedMap K u =ᵐ[volume] fun x => Real.sqrt (K.value x) • physical Coord u x :=
  weightedLp_coe K u

theorem weightedMap_norm_sq (K : Kernel) (u : Domain) :
    ‖weightedMap K u‖ ^ 2 = ∫ x, weightedDensity K.value u x := weightedLp_norm_sq K u

def pullbackInner (L : Domain →L[ℂ] Physical) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (L.restrictScalars ℝ) (L.restrictScalars ℝ)

theorem pullbackInner_apply (L : Domain →L[ℂ] Physical) (u v : Domain) :
    pullbackInner L u v = ⟪L u, L v⟫_ℝ := by
  simp only [pullbackInner, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply, ContinuousLinearMap.coe_restrictScalars']

theorem pullbackInner_diagonal (L : Domain →L[ℂ] Physical) (u : Domain) :
    pullbackInner L u u = ‖L u‖ ^ 2 := by
  rw [pullbackInner_apply, real_inner_self_eq_norm_sq]

def massForm : Domain →L[ℝ] Domain →L[ℝ] ℝ := pullbackInner (physical Coord)
def gradientForm : Domain →L[ℝ] Domain →L[ℝ] ℝ := ∑ i, pullbackInner (gradient Coord i)
def potentialForm (K : Kernel) : Domain →L[ℝ] Domain →L[ℝ] ℝ := pullbackInner (weightedMap K)
def repulsionForm : Domain →L[ℝ] Domain →L[ℝ] ℝ := potentialForm repulsion
def nuclearForm (a : Position) (i : Fin 2) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  potentialForm (nuclear a i)

theorem massForm_diagonal (u : Domain) : massForm u u = massSquared u := pullbackInner_diagonal _ _
theorem gradientForm_diagonal (u : Domain) : gradientForm u u = gradientSquared u := by
  simp [gradientForm, gradientSquared, pullbackInner_diagonal]

theorem potentialForm_diagonal (K : Kernel) (u : Domain) :
    potentialForm K u u = ∫ x, weightedDensity K.value u x := by
  rw [potentialForm, pullbackInner_diagonal, weightedMap_norm_sq]

theorem repulsionForm_diagonal (u : Domain) :
    repulsionForm u u = ∫ x, repulsionKernel x * ‖physical Coord u x‖ ^ 2 :=
  potentialForm_diagonal repulsion u

theorem nuclearForm_diagonal (a : Position) (i : Fin 2) (u : Domain) :
    nuclearForm a i u u = ∫ x, nuclearKernel a i x * ‖physical Coord u x‖ ^ 2 :=
  potentialForm_diagonal (nuclear a i) u

theorem repulsionForm_symmetric (u v : Domain) : repulsionForm u v = repulsionForm v u := by
  simp only [repulsionForm, potentialForm, pullbackInner_apply]
  exact real_inner_comm _ _

theorem repulsionForm_nonnegative (u : Domain) : 0 ≤ repulsionForm u u := by
  rw [repulsionForm, potentialForm, pullbackInner_diagonal]
  exact sq_nonneg _

variable {N : Type*} [Fintype N]

/-- Actual scalar two-electron form; all four physical spin components use
the same spatial form. The index N enumerates nuclei only. -/
def coulombForm (s lam : ℝ) (Z : N → ℝ) (A : N → Position) :
    Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  (s / 2) • gradientForm - (∑ p : N × Fin 2, Z p.1 • nuclearForm (A p.1) p.2) +
    lam • repulsionForm

theorem coulombForm_diagonal (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    coulombForm s lam Z A u u = (s / 2) * gradientSquared u -
      (∑ p : N × Fin 2, Z p.1 * ∫ x, nuclearKernel (A p.1) p.2 x * ‖physical Coord u x‖ ^ 2) +
      lam * ∫ x, repulsionKernel x * ‖physical Coord u x‖ ^ 2 := by
  simp [coulombForm, gradientForm_diagonal, nuclearForm_diagonal, repulsionForm_diagonal]

theorem finite_nuclei_infinitesimal_bound (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : N → Position) (u : Domain),
      (∑ p : N × Fin 2, Z p.1 * ∫ x, weightedDensity (nuclearKernel (A p.1) p.2) u x) ≤
        ε * gradientSquared u + C * massSquared u := by
  let S : ℝ := ∑ p : N × Fin 2, Z p.1
  have hS : 0 ≤ S := Finset.sum_nonneg (fun p _ => hZ p.1)
  obtain ⟨C, hC, hb⟩ := nuclear_infinitesimal_form_bound_H1 (ε / (S + 1)) (by positivity)
  refine ⟨(S + 1) * C, by positivity, ?_⟩
  intro A u
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (N × Fin 2))) (fun p _ =>
    mul_le_mul_of_nonneg_left (hb (A p.1) p.2 u).2 (hZ p.1))
  have hfactor : (∑ p : N × Fin 2, Z p.1 *
      (ε / (S + 1) * gradientSquared u + C * massSquared u)) =
      S * (ε / (S + 1) * gradientSquared u + C * massSquared u) := by rw [← Finset.sum_mul]
  rw [hfactor] at hsum
  have he : S * (ε / (S + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < S + 1)).mpr
    nlinarith
  have hg := mul_le_mul_of_nonneg_right he (gradientSquared_nonneg u)
  have hm : 0 ≤ massSquared u := sq_nonneg _
  nlinarith

theorem exists_uniform_coercive_shift (s : ℝ) (hs : 0 < s)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : N → Position,
      IsCoercive (coulombForm s 0 Z A + C • massForm) := by
  obtain ⟨C, hC, hb⟩ := finite_nuclei_infinitesimal_bound Z hZ (s / 4) (by positivity)
  refine ⟨C + 1, by positivity, ?_⟩
  intro A
  refine ⟨min (s / 4) 1, lt_min (by positivity) (by norm_num), ?_⟩
  intro u
  have hgrad := mul_le_mul_of_nonneg_right (min_le_left (s / 4) 1) (gradientSquared_nonneg u)
  have hmass := mul_le_mul_of_nonneg_right (min_le_right (s / 4) 1) (sq_nonneg ‖physical Coord u‖)
  have h := hb A u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    massForm_diagonal, coulombForm_diagonal, zero_mul, add_zero]
  calc
    _ = min (s / 4) 1 * massSquared u + min (s / 4) 1 * gradientSquared u := by
      rw [mul_assoc, ← pow_two, formDomain_norm_identity]
      ring
    _ ≤ _ := by dsimp [weightedDensity, massSquared] at h hmass ⊢; linarith

def coerciveShift (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) : ℝ :=
  (exists_uniform_coercive_shift s hs Z hZ).choose

def baseForm (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  coulombForm s 0 Z A + coerciveShift s hs Z hZ • massForm

theorem baseForm_coercive (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : IsCoercive (baseForm s hs Z hZ A) :=
  (exists_uniform_coercive_shift s hs Z hZ).choose_spec.2 A

def inclusion : Domain →L[ℝ] Physical := (physical Coord).restrictScalars ℝ

def baseWeakInverse (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Physical →L[ℝ] Domain :=
  (baseForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    inclusion.adjoint

theorem baseWeakInverse_equation (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) (v : Domain) :
    baseForm s hs Z hZ A (baseWeakInverse s hs Z hZ A f) v =
      ⟪f, physical Coord v⟫_ℝ := by
  rw [← (baseForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin_apply]
  simp only [baseWeakInverse, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem coulombForm_joint_contDiff (Z : N → ℝ) (A : N → Position) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => coulombForm p.1 p.2 Z A) := by
  exact (((contDiff_fst.div_const 2).smul contDiff_const).sub contDiff_const).add
    (contDiff_snd.smul contDiff_const)

/-- Joint s and coupling parameter family of actual form inverses, with a
fixed form domain and a fixed shift at the base point. -/
def jointWeakInverse (s₀ : ℝ) (hs₀ : 0 < s₀) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (p : ℝ × ℝ) : Physical →L[ℝ] Domain :=
  (ContinuousLinearMap.inverse (InnerProductSpace.continuousLinearMapOfBilin
    (coulombForm p.1 p.2 Z A + coerciveShift s₀ hs₀ Z hZ • massForm))).comp inclusion.adjoint

theorem jointWeakInverse_contDiffAt (s₀ : ℝ) (hs₀ : 0 < s₀)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (jointWeakInverse s₀ hs₀ Z hZ A) (s₀, 0) := by
  have hf : ContDiff ℝ n (fun p : ℝ × ℝ =>
      InnerProductSpace.continuousLinearMapOfBilin
        (coulombForm p.1 p.2 Z A + coerciveShift s₀ hs₀ Z hZ • massForm)) :=
    contDiff_const.clm_comp ((coulombForm_joint_contDiff Z A n).add contDiff_const)
  have hi := (contDiffAt_map_inverse
    (baseForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin (n := n)).comp (s₀, 0) hf.contDiffAt
  exact hi.clm_comp contDiffAt_const

theorem jointWeakInverse_at_reference (s₀ : ℝ) (hs₀ : 0 < s₀)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    jointWeakInverse s₀ hs₀ Z hZ A (s₀, 0) = baseWeakInverse s₀ hs₀ Z hZ A := by
  have hi : ContinuousLinearMap.inverse
      (InnerProductSpace.continuousLinearMapOfBilin (baseForm s₀ hs₀ Z hZ A)) =
        (baseForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin.symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv (baseForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin
  change (ContinuousLinearMap.inverse
    (InnerProductSpace.continuousLinearMapOfBilin (baseForm s₀ hs₀ Z hZ A))).comp
      inclusion.adjoint = _
  rw [hi]
  rfl

/-- Throughout an actual open parameter neighbourhood the analytic family
solves the Coulomb weak equation, not a totalized non-invertible substitute. -/
theorem jointWeakInverse_eventually_equation (s₀ : ℝ) (hs₀ : 0 < s₀)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), ∀ (f : Physical) (v : Domain),
      (coulombForm p.1 p.2 Z A + coerciveShift s₀ hs₀ Z hZ • massForm)
        (jointWeakInverse s₀ hs₀ Z hZ A p f) v = ⟪f, physical Coord v⟫_ℝ := by
  let B := fun p : ℝ × ℝ => coulombForm p.1 p.2 Z A + coerciveShift s₀ hs₀ Z hZ • massForm
  let T := fun p : ℝ × ℝ => InnerProductSpace.continuousLinearMapOfBilin (B p)
  let e := (baseForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin
  have hf : ContDiff ℝ 1 T :=
    contDiff_const.clm_comp ((coulombForm_joint_contDiff Z A 1).add contDiff_const)
  have ht : Filter.Tendsto T (𝓝 (s₀, 0)) (𝓝 (e : Domain →L[ℝ] Domain)) :=
    hf.continuous.continuousAt.tendsto
  filter_upwards [ht (ContinuousLinearEquiv.nhds e)] with p hp
  obtain ⟨ep, hep⟩ := hp
  intro f v
  have he : T p ((ContinuousLinearMap.inverse (T p)) (inclusion.adjoint f)) =
      inclusion.adjoint f := by
    rw [← hep, ContinuousLinearMap.inverse_equiv]
    exact ep.apply_symm_apply _
  have h := congrArg (fun w : Domain => ⟪w, v⟫_ℝ) he
  change B p ((ContinuousLinearMap.inverse (T p)) (inclusion.adjoint f)) v =
    ⟪f, physical Coord v⟫_ℝ
  simpa only [T, InnerProductSpace.continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.adjoint_inner_left, inclusion,
    ContinuousLinearMap.coe_restrictScalars'] using h

end Research.HFTwoElectronOperator
