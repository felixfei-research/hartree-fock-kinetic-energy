import Research.HFFormExtension
import Research.HFSecondOrderCore
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual multi-centre Coulomb forms and their shifted weak inverses

The form domain is the entire distributional complex H¹ on Euclidean R³.
The weighted maps below represent the actual Coulomb integrals; neither
integrability nor boundedness of those integrals is an input.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombOperator

open MeasureTheory Research.HFSobolev Research.HFFormExtension
open scoped ENNReal BigOperators InnerProductSpace

abbrev Physical := Research.HFSobolev.Physical (Fin 3)

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance

theorem formDomain_norm_identity (u : Domain) :
    ‖u‖ ^ 2 = massSquared u + gradientSquared u := by
  rw [Research.HFSobolev.formDomain_norm_sq]
  simp only [massSquared, gradientSquared, physical_norm_sq_eq_integral]

theorem nuclearDensity_integrable (a : Position) (u : Domain) :
    Integrable (nuclearDensity a u) volume := by
  obtain ⟨C, hC, hb⟩ := coulomb_infinitesimal_form_bound_H1 1 (by norm_num)
  exact (hb a u).1

def weightedRepresentative (a : Position) (u : Domain) (x : Position) : ℂ :=
  Real.sqrt (Research.HFCoulombForm.coulomb (x - a)) • physical (Fin 3) u x

theorem weightedRepresentative_norm_sq (a : Position) (u : Domain) (x : Position) :
    ‖weightedRepresentative a u x‖ ^ 2 = nuclearDensity a u x := by
  simp only [weightedRepresentative, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Research.HFCoulombForm.coulomb_nonneg _), nuclearDensity]

theorem weightedRepresentative_memLp (a : Position) (u : Domain) :
    MemLp (weightedRepresentative a u) 2 volume := by
  have hm : AEStronglyMeasurable (weightedRepresentative a u) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((Research.HFCoulombForm.measurable_coulomb.comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable)).smul
          (Lp.aestronglyMeasurable (physical (Fin 3) u))
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [weightedRepresentative_norm_sq] using nuclearDensity_integrable a u

def weightedLp (a : Position) (u : Domain) : Physical :=
  (weightedRepresentative_memLp a u).toLp (weightedRepresentative a u)

theorem weightedLp_coe (a : Position) (u : Domain) :
    weightedLp a u =ᵐ[volume] weightedRepresentative a u := MemLp.coeFn_toLp _

theorem weightedLp_norm_sq (a : Position) (u : Domain) :
    ‖weightedLp a u‖ ^ 2 = ∫ x, nuclearDensity a u x := by
  rw [physical_norm_sq_eq_integral]
  exact integral_congr_ae ((weightedLp_coe a u).fun_comp (fun z => ‖z‖ ^ 2) |>.trans
    (.of_forall (weightedRepresentative_norm_sq a u)))

def weightedLinear (a : Position) : Domain →ₗ[ℂ] Physical where
  toFun := weightedLp a
  map_add' u v := by
    apply Lp.ext
    filter_upwards [weightedLp_coe a (u + v), weightedLp_coe a u, weightedLp_coe a v,
      Lp.coeFn_add (weightedLp a u) (weightedLp a v),
      Lp.coeFn_add (physical (Fin 3) u) (physical (Fin 3) v)] with x huv hu hv hsum hp
    simp only [huv, hsum, Pi.add_apply, hu, hv, weightedRepresentative, map_add, hp, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [weightedLp_coe a (c • u), weightedLp_coe a u,
      Lp.coeFn_smul c (weightedLp a u), Lp.coeFn_smul c (physical (Fin 3) u)] with x hcu hu hs hp
    simp only [RingHom.id_apply, hcu, hs, Pi.smul_apply, hu, weightedRepresentative,
      map_smul, hp]
    exact smul_comm _ _ _

theorem weightedLp_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ a u, ‖weightedLp a u‖ ≤ K * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := coulomb_infinitesimal_form_bound_H1 1 (by norm_num)
  refine ⟨Real.sqrt (1 + C), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro a u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [weightedLp_norm_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + C),
    formDomain_norm_identity]
  have hg := gradientSquared_nonneg u
  have hm := massSquared_nonneg u
  have h := (hb a u).2
  nlinarith

/-- Multiplication by the square root of the actual Coulomb singularity,
as a continuous complex-linear map from the full H¹ domain into L². -/
def weightedMap (a : Position) : Domain →L[ℂ] Physical :=
  (weightedLinear a).mkContinuousOfExistsBound (by
    obtain ⟨K, hK, hb⟩ := weightedLp_bound
    exact ⟨K, hb a⟩)

theorem weightedMap_apply (a : Position) (u : Domain) :
    weightedMap a u = weightedLp a u := rfl

/-- Realification retains all complex wave functions and both their real and
imaginary variations. -/
def pullbackInner (L : Domain →L[ℂ] Physical) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (L.restrictScalars ℝ) (L.restrictScalars ℝ)

theorem pullbackInner_apply (L : Domain →L[ℂ] Physical) (u v : Domain) :
    pullbackInner L u v = ⟪L u, L v⟫_ℝ := by
  simp only [pullbackInner, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply, ContinuousLinearMap.coe_restrictScalars']

theorem pullbackInner_diagonal (L : Domain →L[ℂ] Physical) (u : Domain) :
    pullbackInner L u u = ‖L u‖ ^ 2 := by
  rw [pullbackInner_apply, real_inner_self_eq_norm_sq]

def massForm : Domain →L[ℝ] Domain →L[ℝ] ℝ := pullbackInner (physical (Fin 3))

def gradientForm : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  ∑ i : Fin 3, pullbackInner (gradient (Fin 3) i)

def nuclearForm (a : Position) : Domain →L[ℝ] Domain →L[ℝ] ℝ := pullbackInner (weightedMap a)

theorem massForm_diagonal (u : Domain) : massForm u u = massSquared u :=
  pullbackInner_diagonal _ _

theorem gradientForm_diagonal (u : Domain) : gradientForm u u = gradientSquared u := by
  simp [gradientForm, gradientSquared, pullbackInner_diagonal]

theorem nuclearForm_diagonal (a : Position) (u : Domain) :
    nuclearForm a u u = ∫ x, nuclearDensity a u x := by
  rw [nuclearForm, pullbackInner_diagonal, weightedMap_apply, weightedLp_norm_sq]

variable {N : Type*} [Fintype N]

/-- The actual multi-centre one-electron Coulomb form s(-Δ/2)+V. -/
def coulombForm (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  (s / 2) • gradientForm - ∑ j, Z j • nuclearForm (A j)

theorem coulombForm_diagonal (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    coulombForm s Z A u u = (s / 2) * gradientSquared u -
      ∑ j, Z j * ∫ x, nuclearDensity (A j) u x := by
  simp [coulombForm, gradientForm_diagonal, nuclearForm_diagonal]

theorem coulombForm_symmetric (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : Domain) :
    coulombForm s Z A u v = coulombForm s Z A v u := by
  simp only [coulombForm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, gradientForm, nuclearForm,
    pullbackInner_apply]
  simp only [real_inner_comm]

/-- Uniform infinitesimal bound for any fixed finite list of nonnegative
nuclear charges; the nuclear positions are unrestricted. -/
theorem finite_nuclei_infinitesimal_bound (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : N → Position) (u : Domain),
      (∑ j, Z j * ∫ x, nuclearDensity (A j) u x) ≤
        ε * gradientSquared u + C * massSquared u := by
  let S : ℝ := ∑ j, Z j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hZ j)
  obtain ⟨C, hC, hb⟩ := coulomb_infinitesimal_form_bound_H1 (ε / (S + 1)) (by positivity)
  refine ⟨(S + 1) * C, by positivity, ?_⟩
  intro A u
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hb (A j) u).2 (hZ j))
  have hfactor : (∑ j, Z j * (ε / (S + 1) * gradientSquared u + C * massSquared u)) =
      S * (ε / (S + 1) * gradientSquared u + C * massSquared u) := by
    rw [← Finset.sum_mul]
  rw [hfactor] at hsum
  have he : S * (ε / (S + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < S + 1)).mpr
    nlinarith
  have hg := mul_le_mul_of_nonneg_right he (gradientSquared_nonneg u)
  have hm := massSquared_nonneg u
  nlinarith

/-- The true Coulomb form becomes coercive after a scalar L² shift.
Its shift and coercivity constant are uniform in all nuclear positions. -/
theorem exists_uniform_coercive_shift (s : ℝ) (hs : 0 < s)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : N → Position,
      IsCoercive (coulombForm s Z A + C • massForm) := by
  obtain ⟨C, hC, hb⟩ := finite_nuclei_infinitesimal_bound Z hZ (s / 4) (by positivity)
  refine ⟨C + 1, by positivity, ?_⟩
  intro A
  refine ⟨min (s / 4) 1, lt_min (by positivity) (by norm_num), ?_⟩
  intro u
  have hgrad := mul_le_mul_of_nonneg_right (min_le_left (s / 4) 1) (gradientSquared_nonneg u)
  have hmass := mul_le_mul_of_nonneg_right (min_le_right (s / 4) 1) (massSquared_nonneg u)
  have h := hb A u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    massForm_diagonal, coulombForm_diagonal]
  calc
    _ = min (s / 4) 1 * massSquared u + min (s / 4) 1 * gradientSquared u := by
      rw [mul_assoc, ← pow_two, formDomain_norm_identity]
      ring
    _ ≤ _ := by linarith

def coerciveShift (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) : ℝ :=
  (exists_uniform_coercive_shift s hs Z hZ).choose

theorem coerciveShift_pos (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) :
    0 < coerciveShift s hs Z hZ :=
  (exists_uniform_coercive_shift s hs Z hZ).choose_spec.1

def shiftedForm (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  coulombForm s Z A + coerciveShift s hs Z hZ • massForm

theorem shiftedForm_coercive (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : IsCoercive (shiftedForm s hs Z hZ A) :=
  (exists_uniform_coercive_shift s hs Z hZ).choose_spec.2 A

theorem shiftedForm_symmetric (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u v : Domain) :
    shiftedForm s hs Z hZ A u v = shiftedForm s hs Z hZ A v u := by
  simp only [shiftedForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, massForm, pullbackInner_apply, coulombForm_symmetric s Z A u v,
    real_inner_comm (physical (Fin 3) u) (physical (Fin 3) v)]

def inclusion : Domain →L[ℝ] Physical := (physical (Fin 3)).restrictScalars ℝ

/-- The actual weak inverse is constructed, rather than assumed. -/
def weakInverse (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Physical →L[ℝ] Domain :=
  (shiftedForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    inclusion.adjoint

theorem weakInverse_equation (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) (v : Domain) :
    shiftedForm s hs Z hZ A (weakInverse s hs Z hZ A f) v =
      ⟪f, physical (Fin 3) v⟫_ℝ := by
  rw [← (shiftedForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin_apply]
  simp only [weakInverse, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem weakInverse_unique (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) (u : Domain)
    (hu : ∀ v, shiftedForm s hs Z hZ A u v = ⟪f, physical (Fin 3) v⟫_ℝ) :
    u = weakInverse s hs Z hZ A f := by
  apply (shiftedForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  simp only [(shiftedForm_coercive s hs Z hZ A).continuousLinearEquivOfBilin_apply]
  rw [hu, weakInverse_equation]

def shiftedResolvent (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Physical →L[ℝ] Physical :=
  inclusion.comp (weakInverse s hs Z hZ A)

theorem shiftedResolvent_symmetric (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f g : Physical) :
    ⟪shiftedResolvent s hs Z hZ A f, g⟫_ℝ = ⟪f, shiftedResolvent s hs Z hZ A g⟫_ℝ := by
  change ⟪physical (Fin 3) (weakInverse s hs Z hZ A f), g⟫_ℝ =
    ⟪f, physical (Fin 3) (weakInverse s hs Z hZ A g)⟫_ℝ
  rw [real_inner_comm,
    ← weakInverse_equation s hs Z hZ A g (weakInverse s hs Z hZ A f),
    shiftedForm_symmetric, weakInverse_equation]

theorem shiftedResolvent_nonnegative (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) : 0 ≤ ⟪f, shiftedResolvent s hs Z hZ A f⟫_ℝ := by
  change 0 ≤ ⟪f, physical (Fin 3) (weakInverse s hs Z hZ A f)⟫_ℝ
  rw [← weakInverse_equation s hs Z hZ A f (weakInverse s hs Z hZ A f)]
  exact Research.HFSecondOrderCore.coercive_nonneg (shiftedForm_coercive s hs Z hZ A) _

theorem coulombForm_contDiff (Z : N → ℝ) (A : N → Position) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun s : ℝ => coulombForm s Z A) := by
  exact (((contDiff_id : ContDiff ℝ n (fun s : ℝ => s)).div_const 2).smul
    (contDiff_const : ContDiff ℝ n (fun _ : ℝ => gradientForm))).sub contDiff_const

/-- A fixed shift at the reference kinetic parameter gives an actual
locally analytic weak resolvent family. No spectral gap is used here. -/
def localResolventFamily (s₀ : ℝ) (hs₀ : 0 < s₀) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (s : ℝ) : Physical →L[ℝ] Physical :=
  inclusion.comp ((ContinuousLinearMap.inverse
    (InnerProductSpace.continuousLinearMapOfBilin
      (coulombForm s Z A + coerciveShift s₀ hs₀ Z hZ • massForm))).comp inclusion.adjoint)

theorem localResolventFamily_contDiffAt (s₀ : ℝ) (hs₀ : 0 < s₀)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (localResolventFamily s₀ hs₀ Z hZ A) s₀ := by
  have hf : ContDiff ℝ n (fun s : ℝ =>
      InnerProductSpace.continuousLinearMapOfBilin
        (coulombForm s Z A + coerciveShift s₀ hs₀ Z hZ • massForm)) :=
    contDiff_const.clm_comp ((coulombForm_contDiff Z A n).add contDiff_const)
  have hi := (contDiffAt_map_inverse
    (shiftedForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin (n := n)).comp s₀ hf.contDiffAt
  exact contDiffAt_const.clm_comp (hi.clm_comp contDiffAt_const)

theorem localResolventFamily_at_reference (s₀ : ℝ) (hs₀ : 0 < s₀)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) :
    localResolventFamily s₀ hs₀ Z hZ A s₀ = shiftedResolvent s₀ hs₀ Z hZ A := by
  have hi : ContinuousLinearMap.inverse
      (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm s₀ hs₀ Z hZ A)) =
        (shiftedForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin.symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv
      (shiftedForm_coercive s₀ hs₀ Z hZ A).continuousLinearEquivOfBilin
  change inclusion.comp ((ContinuousLinearMap.inverse
    (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm s₀ hs₀ Z hZ A))).comp
      inclusion.adjoint) = _
  rw [hi]
  rfl

theorem physical_real_inner_eq (f g : Physical) : ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f g)

theorem physical_I_inner (f g : Physical) :
    ⟪Complex.I • f, g⟫_ℝ = -⟪f, Complex.I • g⟫_ℝ := by
  rw [physical_real_inner_eq, physical_real_inner_eq, inner_smul_left, inner_smul_right]
  simp

theorem pullbackInner_I (L : Domain →L[ℂ] Physical) (u v : Domain) :
    pullbackInner L (Complex.I • u) v = -pullbackInner L u (Complex.I • v) := by
  simp only [pullbackInner_apply, map_smul, physical_I_inner]

theorem shiftedForm_I (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u v : Domain) :
    shiftedForm s hs Z hZ A (Complex.I • u) v =
      -shiftedForm s hs Z hZ A u (Complex.I • v) := by
  simp only [shiftedForm, coulombForm, gradientForm, massForm, nuclearForm,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    pullbackInner_I, Finset.sum_neg_distrib, mul_neg]
  ring

theorem weakInverse_I (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) :
    weakInverse s hs Z hZ A (Complex.I • f) = Complex.I • weakInverse s hs Z hZ A f := by
  symm
  apply weakInverse_unique
  intro v
  rw [shiftedForm_I, weakInverse_equation, map_smul, ← physical_I_inner]

/-- Real weak solutions respect the complex structure; no restriction to
real-valued orbitals was introduced by Lax--Milgram realification. -/
theorem shiftedResolvent_I (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) :
    shiftedResolvent s hs Z hZ A (Complex.I • f) =
      Complex.I • shiftedResolvent s hs Z hZ A f := by
  change physical (Fin 3) (weakInverse s hs Z hZ A (Complex.I • f)) =
    Complex.I • physical (Fin 3) (weakInverse s hs Z hZ A f)
  rw [weakInverse_I, map_smul]

/-- Smooth compactly supported complex tests separate every physical L²
state, proving density of the actual H¹ inclusion rather than assuming it. -/
theorem physical_eq_zero_of_orthogonal (f : Physical)
    (hf : ∀ u : Domain, ⟪physical (Fin 3) u, f⟫_ℂ = 0) : f = 0 := by
  apply Lp.ext
  have hloc := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hae : f =ᵐ[volume] fun _ => (0 : ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq hloc
      (locallyIntegrable_zero : LocallyIntegrable (fun _ : Position => (0 : ℂ)) volume)
    intro φ hφ hc
    let v := ofSmooth (Fin 3) (fun x => (φ x : ℂ))
      (Complex.ofRealCLM.contDiff.comp hφ)
      (hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp))
    have heq : physical (Fin 3) v = realTestLp (Fin 3) φ hφ.continuous hc := by
      apply Lp.ext
      exact (ofSmooth_physical (Fin 3) _ _ _).trans
        (realTestLp_coe (Fin 3) φ hφ.continuous hc).symm
    have h := hf v
    rw [heq, realTestLp_inner] at h
    simpa only [smul_zero, integral_zero] using h
  exact hae.trans (Lp.coeFn_zero _ _ _).symm

theorem physical_eq_zero_of_real_orthogonal (f : Physical)
    (hf : ∀ u : Domain, ⟪physical (Fin 3) u, f⟫_ℝ = 0) : f = 0 := by
  apply physical_eq_zero_of_orthogonal f
  intro u
  apply Complex.ext
  · simpa only [physical_real_inner_eq] using hf u
  · have h := hf (Complex.I • u)
    rw [map_smul, physical_real_inner_eq, inner_smul_left] at h
    simpa using h

theorem shiftedResolvent_injective (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Function.Injective (shiftedResolvent s hs Z hZ A) := by
  apply (shiftedResolvent s hs Z hZ A).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hu : weakInverse s hs Z hZ A f = 0 := by
    apply physical_injective (Fin 3)
    simpa only [map_zero] using hf
  apply physical_eq_zero_of_real_orthogonal f
  intro v
  have he := weakInverse_equation s hs Z hZ A f v
  rw [hu, map_zero, ContinuousLinearMap.zero_apply] at he
  exact (real_inner_comm _ _).trans he.symm

/-- The same actual weak resolvent, packaged over the physical scalar field. -/
def complexResolvent (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Physical →L[ℂ] Physical where
  toFun := shiftedResolvent s hs Z hZ A
  map_add' := map_add _
  map_smul' c f := by
    simp only [RingHom.id_apply]
    conv_lhs => rw [← Complex.re_add_im c]
    conv_rhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, shiftedResolvent_I]
  cont := (shiftedResolvent s hs Z hZ A).continuous

theorem complexResolvent_apply (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f : Physical) :
    complexResolvent s hs Z hZ A f = shiftedResolvent s hs Z hZ A f := rfl

theorem complexResolvent_symmetric (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (f g : Physical) :
    ⟪complexResolvent s hs Z hZ A f, g⟫_ℂ =
      ⟪f, complexResolvent s hs Z hZ A g⟫_ℂ := by
  simp only [complexResolvent_apply]
  apply Complex.ext
  · simpa only [physical_real_inner_eq] using shiftedResolvent_symmetric s hs Z hZ A f g
  · have h := shiftedResolvent_symmetric s hs Z hZ A f (Complex.I • g)
    rw [shiftedResolvent_I] at h
    simpa only [physical_real_inner_eq, inner_smul_right, Complex.I_mul_re, neg_inj] using h

theorem complexResolvent_selfAdjoint (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : IsSelfAdjoint (complexResolvent s hs Z hZ A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact complexResolvent_symmetric s hs Z hZ A

theorem complexResolvent_denseRange (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : DenseRange (complexResolvent s hs Z hZ A) := by
  have hk : LinearMap.ker (complexResolvent s hs Z hZ A) = ⊥ := by
    exact (complexResolvent s hs Z hZ A).ker_eq_bot.mpr
      (shiftedResolvent_injective s hs Z hZ A)
  have h := (complexResolvent s hs Z hZ A).orthogonal_ker
  rw [(complexResolvent_selfAdjoint s hs Z hZ A).adjoint_eq, hk,
    Submodule.bot_orthogonal_eq_top] at h
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun S : Submodule ℂ Physical => (S : Set Physical)) h.symm

end Research.HFCoulombOperator
