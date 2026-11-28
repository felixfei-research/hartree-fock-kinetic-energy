import Research.HFLogarithmicChain
import Research.HFCoulombReal
import Research.HFCoulombPositivity

/-!
# Reciprocal testing and the local logarithmic gradient estimate
-/

noncomputable section
set_option maxHeartbeats 800000

namespace Research.HFCoulombLogEstimate

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFDiamagnetic Research.HFLogarithmicChain
open Research.HFFormExtension Research.HFCoulombOperator
open Research.HFLocalization.Distributional
open scoped Topology ENNReal InnerProductSpace ContDiff

abbrev Position := Space (Fin 3)
abbrev Test := TestFunction (Fin 3)

theorem nonnegative_eq_modulus (u : Domain) (hu : HFCoulombReal.Nonnegative u) :
    modulusDomain (Fin 3) u = u := by
  apply physical_injective (Fin 3)
  apply Lp.ext
  filter_upwards [modulusDomain_physical (Fin 3) u, hu] with x hx hux
  have hz : physical (Fin 3) u x = ((physical (Fin 3) u x).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hux.1
  rw [hx, hz, Complex.norm_real, Real.norm_of_nonneg hux.2]

theorem modulus_gradient_fixed (u : Domain) (hu : HFCoulombReal.Nonnegative u) (i : Fin 3) :
    (fun x => modulusDerivative (physical (Fin 3) u x) (gradient (Fin 3) i u x)) =ᵐ[volume]
      gradient (Fin 3) i u := by
  have h := modulusDomain_gradient (Fin 3) u i
  rw [nonnegative_eq_modulus u hu] at h
  exact h.symm

def testBound (φ : Test) : ℝ :=
  (φ.2.2.exists_bound_of_continuous φ.2.1.continuous).choose

theorem testBound_spec (φ : Test) (x : Position) : ‖φ.1 x‖ ≤ testBound φ :=
  (φ.2.2.exists_bound_of_continuous φ.2.1.continuous).choose_spec x

def testDerivativeBound (φ : Test) (i : Fin 3) : ℝ :=
  ((partial_hasCompactSupport (Fin 3) φ i).exists_bound_of_continuous
    (partial_continuous (Fin 3) φ i)).choose

theorem testDerivativeBound_spec (φ : Test) (i : Fin 3) (x : Position) :
    ‖testDerivative (Fin 3) φ.1 i x‖ ≤ testDerivativeBound φ i :=
  ((partial_hasCompactSupport (Fin 3) φ i).exists_bound_of_continuous
    (partial_continuous (Fin 3) φ i)).choose_spec x

def compactMul (φ : Test) (u : Domain) : Domain :=
  smoothMul φ.1 φ.2.1 (testBound φ) (testBound_spec φ)
    (testDerivativeBound φ) (testDerivativeBound_spec φ) u

theorem compactMul_physical (φ : Test) (u : Domain) :
    physical (Fin 3) (compactMul φ u) =ᵐ[volume] fun x => φ.1 x • physical (Fin 3) u x :=
  smoothMul_physical φ.1 φ.2.1 (testBound φ) (testBound_spec φ)
    (testDerivativeBound φ) (testDerivativeBound_spec φ) u

theorem compactMul_gradient (φ : Test) (u : Domain) (i : Fin 3) :
    gradient (Fin 3) i (compactMul φ u) =ᵐ[volume]
      fun x => φ.1 x • gradient (Fin 3) i u x + testDerivative (Fin 3) φ.1 i x • physical (Fin 3) u x :=
  smoothMul_gradient φ.1 φ.2.1 (testBound φ) (testBound_spec φ)
    (testDerivativeBound φ) (testDerivativeBound_spec φ) u i

def squareTest (φ : Test) : Test :=
  ⟨fun x => φ.1 x ^ 2, φ.2.1.pow 2, by
    simpa only [pow_two] using φ.2.2.mul_left (f := φ.1)⟩

theorem squareTest_derivative (φ : Test) (i : Fin 3) (x : Position) :
    testDerivative (Fin 3) (squareTest φ).1 i x =
      2 * φ.1 x * testDerivative (Fin 3) φ.1 i x := by
  unfold testDerivative squareTest
  have hd := ((φ.2.1.differentiable (by simp)) x).hasFDerivAt.pow 2
  rw [hd.fderiv]
  simp

def testDomain (φ : Test) : Domain :=
  ofSmooth (Fin 3) (fun x => (φ.1 x : ℂ)) (Complex.ofRealCLM.contDiff.comp φ.2.1)
    (φ.2.2.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp))

theorem testDomain_physical (φ : Test) :
    physical (Fin 3) (testDomain φ) =ᵐ[volume] fun x => (φ.1 x : ℂ) :=
  ofSmooth_physical (Fin 3) _ _ _

theorem testDomain_gradient (φ : Test) (i : Fin 3) :
    gradient (Fin 3) i (testDomain φ) =ᵐ[volume] fun x => (testDerivative (Fin 3) φ.1 i x : ℂ) := by
  apply (ofSmooth_gradient (Fin 3) _ _ _ i).trans
  exact .of_forall (fun x => by
    unfold classicalGradient testDerivative
    have hd : HasFDerivAt (fun x => (φ.1 x : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ φ.1 x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((φ.2.1.differentiable (by simp)) x).hasFDerivAt
    rw [hd.fderiv]
    rfl)

def reciprocalTest (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) : Domain :=
  compactMul (squareTest φ) (reciprocalDomain (Fin 3) η hη u) + η⁻¹ • testDomain (squareTest φ)

theorem reciprocalTest_physical (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) :
    physical (Fin 3) (reciprocalTest η hη u φ) =ᵐ[volume]
      fun x => ((φ.1 x ^ 2 / (η + ‖physical (Fin 3) u x‖) : ℝ) : ℂ) := by
  have hscale : physical (Fin 3) (η⁻¹ • testDomain (squareTest φ)) =
      η⁻¹ • physical (Fin 3) (testDomain (squareTest φ)) :=
    ((physical (Fin 3)).restrictScalars ℝ).map_smul η⁻¹ _
  have hmap : physical (Fin 3) (reciprocalTest η hη u φ) =
      physical (Fin 3) (compactMul (squareTest φ) (reciprocalDomain (Fin 3) η hη u)) +
        η⁻¹ • physical (Fin 3) (testDomain (squareTest φ)) := by
    unfold reciprocalTest
    rw [map_add, hscale]
  rw [hmap]
  filter_upwards [Lp.coeFn_add
    (physical (Fin 3) (compactMul (squareTest φ) (reciprocalDomain (Fin 3) η hη u)))
    (η⁻¹ • physical (Fin 3) (testDomain (squareTest φ))),
    compactMul_physical (squareTest φ) (reciprocalDomain (Fin 3) η hη u),
    reciprocalDomain_physical (Fin 3) η hη u,
    Lp.coeFn_smul η⁻¹ (physical (Fin 3) (testDomain (squareTest φ))),
    testDomain_physical (squareTest φ)] with x hadd hmul hrec hsm hφ
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hmul, hrec, hsm]
  simp only [Pi.smul_apply, hφ]
  simp only [squareTest, Complex.real_smul, div_eq_mul_inv]
  push_cast
  ring

theorem reciprocalTest_nonnegative (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) :
    HFCoulombReal.Nonnegative (reciprocalTest η hη u φ) := by
  filter_upwards [reciprocalTest_physical η hη u φ] with x hx
  rw [hx]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact div_nonneg (sq_nonneg _) (add_nonneg hη.le (norm_nonneg _))

def logCoefficient (η : ℝ) (u : Domain) (φ : Test) (x : Position) : ℝ :=
  φ.1 x / (η + ‖physical (Fin 3) u x‖)

theorem reciprocalTest_gradient (η : ℝ) (hη : 0 < η) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u) (φ : Test) (i : Fin 3) :
    gradient (Fin 3) i (reciprocalTest η hη u φ) =ᵐ[volume]
      fun x => -(logCoefficient η u φ x ^ 2) • gradient (Fin 3) i u x +
        (2 * logCoefficient η u φ x) • (testDerivative (Fin 3) φ.1 i x : ℂ) := by
  have hscale : gradient (Fin 3) i (η⁻¹ • testDomain (squareTest φ)) =
      η⁻¹ • gradient (Fin 3) i (testDomain (squareTest φ)) :=
    ((gradient (Fin 3) i).restrictScalars ℝ).map_smul η⁻¹ _
  have hmap : gradient (Fin 3) i (reciprocalTest η hη u φ) =
      gradient (Fin 3) i (compactMul (squareTest φ) (reciprocalDomain (Fin 3) η hη u)) +
        η⁻¹ • gradient (Fin 3) i (testDomain (squareTest φ)) := by
    unfold reciprocalTest
    rw [map_add, hscale]
  rw [hmap]
  filter_upwards [Lp.coeFn_add
    (gradient (Fin 3) i (compactMul (squareTest φ) (reciprocalDomain (Fin 3) η hη u)))
    (η⁻¹ • gradient (Fin 3) i (testDomain (squareTest φ))),
    compactMul_gradient (squareTest φ) (reciprocalDomain (Fin 3) η hη u) i,
    reciprocalDomain_physical (Fin 3) η hη u, reciprocalDomain_gradient (Fin 3) η hη u i,
    modulus_gradient_fixed u hu i,
    Lp.coeFn_smul η⁻¹ (gradient (Fin 3) i (testDomain (squareTest φ))),
    testDomain_gradient (squareTest φ) i] with x hadd hmul hrec hrecD hfix hsm hφ
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hmul, hrec, hrecD, hfix, hsm]
  simp only [Pi.smul_apply, hφ]
  rw [squareTest_derivative]
  simp only [squareTest, logCoefficient, Complex.real_smul, div_eq_mul_inv, ← inv_pow]
  push_cast
  ring

theorem logCoefficient_measurable (η : ℝ) (u : Domain) (φ : Test) :
    AEStronglyMeasurable (logCoefficient η u φ) volume :=
  (φ.2.1.continuous.measurable.aemeasurable.div
    (aemeasurable_const.add (Lp.memLp (physical (Fin 3) u)).1.aemeasurable.norm)).aestronglyMeasurable

theorem logCoefficient_bound (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) (x : Position) :
    ‖logCoefficient η u φ x‖ ≤ testBound φ / η := by
  have hC : 0 ≤ testBound φ := (norm_nonneg _).trans (testBound_spec φ 0)
  have hd : 0 < η + ‖physical (Fin 3) u x‖ := add_pos_of_pos_of_nonneg hη (norm_nonneg _)
  simp only [logCoefficient, norm_div, Real.norm_of_nonneg hd.le]
  exact div_le_div₀ hC (testBound_spec φ x) hη (le_add_of_nonneg_right (norm_nonneg _))

theorem logGradient_memLp (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) (i : Fin 3) :
    MemLp (fun x => logCoefficient η u φ x • gradient (Fin 3) i u x) 2 volume :=
  (Lp.memLp (gradient (Fin 3) i u)).smul
    (memLp_top_of_bound (logCoefficient_measurable η u φ) (testBound φ / η)
      (.of_forall (logCoefficient_bound η hη u φ)))

def logGradient (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) (i : Fin 3) : HFSobolev.Physical (Fin 3) :=
  (logGradient_memLp η hη u φ i).toLp (fun x => logCoefficient η u φ x • gradient (Fin 3) i u x)

theorem logGradient_ae (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) (i : Fin 3) :
    logGradient η hη u φ i =ᵐ[volume] fun x => logCoefficient η u φ x • gradient (Fin 3) i u x :=
  (logGradient_memLp η hη u φ i).coeFn_toLp

theorem physical_inner_integral (f g : HFSobolev.Physical (Fin 3)) :
    ⟪f, g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ := L2.inner_def _ _

theorem reciprocalTest_gradient_inner (η : ℝ) (hη : 0 < η) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u) (φ : Test) (i : Fin 3) :
    ⟪gradient (Fin 3) i u, gradient (Fin 3) i (reciprocalTest η hη u φ)⟫_ℝ =
      -‖logGradient η hη u φ i‖ ^ 2 +
        2 * ⟪logGradient η hη u φ i, gradient (Fin 3) i (testDomain φ)⟫_ℝ := by
  let a := logGradient η hη u φ i
  let d := gradient (Fin 3) i (testDomain φ)
  have hae : (fun x => ⟪gradient (Fin 3) i u x, gradient (Fin 3) i (reciprocalTest η hη u φ) x⟫_ℝ) =ᵐ[volume]
      fun x => -‖a x‖ ^ 2 + 2 * ⟪a x, d x⟫_ℝ := by
    filter_upwards [reciprocalTest_gradient η hη u hu φ i,
      logGradient_ae η hη u φ i, testDomain_gradient φ i] with x hv ha hd
    change a x = _ at ha
    change d x = _ at hd
    rw [hv, ha, hd]
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [physical_inner_integral, integral_congr_ae hae]
  have hneg : Integrable (fun x => -‖a x‖ ^ 2) volume :=
    ((Lp.memLp a).integrable_norm_pow (by norm_num)).neg
  rw [integral_add hneg
    ((L2.integrable_inner (𝕜 := ℝ) a d).const_mul 2), integral_neg, integral_const_mul]
  rw [← physical_norm_sq_eq_integral, ← physical_inner_integral]

theorem reciprocalTest_gradientForm (η : ℝ) (hη : 0 < η) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u) (φ : Test) :
    gradientForm u (reciprocalTest η hη u φ) =
      -(∑ i : Fin 3, ‖logGradient η hη u φ i‖ ^ 2) +
        2 * ∑ i : Fin 3, ⟪logGradient η hη u φ i, gradient (Fin 3) i (testDomain φ)⟫_ℝ := by
  simp only [gradientForm, ContinuousLinearMap.sum_apply, pullbackInner_apply,
    reciprocalTest_gradient_inner η hη u hu φ, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]

theorem reciprocalTest_mass_bound (η : ℝ) (hη : 0 < η) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u) (φ : Test) :
    massForm u (reciprocalTest η hη u φ) ≤ massSquared (testDomain φ) := by
  rw [massForm, pullbackInner_apply, physical_inner_integral,
    massSquared, physical_norm_sq_eq_integral]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
    ((Lp.memLp (physical (Fin 3) (testDomain φ))).integrable_norm_pow (by norm_num))
  have huval := modulusDomain_physical (Fin 3) u
  rw [nonnegative_eq_modulus u hu] at huval
  filter_upwards [huval, reciprocalTest_physical η hη u φ, testDomain_physical φ] with x hux hvx hφ
  rw [hux, hvx, hφ]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, mul_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hd : 0 < η + ‖physical (Fin 3) u x‖ := add_pos_of_pos_of_nonneg hη (norm_nonneg _)
  have hr : ‖physical (Fin 3) u x‖ / (η + ‖physical (Fin 3) u x‖) ≤ 1 :=
    (div_le_one hd).mpr (le_add_of_nonneg_left hη.le)
  have h := mul_le_mul_of_nonneg_left hr (sq_nonneg (φ.1 x))
  convert h using 1 <;> ring

theorem young_log_gradient_bound (η : ℝ) (hη : 0 < η) (u : Domain) (φ : Test) :
    2 * (∑ i : Fin 3, ⟪logGradient η hη u φ i, gradient (Fin 3) i (testDomain φ)⟫_ℝ) ≤
      (1 / 2) * (∑ i : Fin 3, ‖logGradient η hη u φ i‖ ^ 2) +
        2 * gradientSquared (testDomain φ) := by
  have hi (i : Fin 3) :
      2 * ⟪logGradient η hη u φ i, gradient (Fin 3) i (testDomain φ)⟫_ℝ ≤
        (1 / 2) * ‖logGradient η hη u φ i‖ ^ 2 +
          2 * ‖gradient (Fin 3) i (testDomain φ)‖ ^ 2 := by
    have h := sq_nonneg ‖logGradient η hη u φ i - (2 : ℝ) • gradient (Fin 3) i (testDomain φ)‖
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (fun (i : Fin 3) (_ : i ∈ Finset.univ) => hi i)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, gradientSquared] using h

/-- The local logarithmic kinetic bound is uniform in the reciprocal
regularization parameter.  The supersolution is tested against an actual
nonnegative H¹ function, not an assumed admissible test. -/
theorem local_log_gradient_bound (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β)
    (u : Domain) (hu : HFCoulombReal.Nonnegative u)
    (hSup : ∀ v : Domain, HFCoulombReal.Nonnegative v →
      0 ≤ HFCoulombGroundState.freeForm s β u v) (φ : Test)
    (η : ℝ) (hη : 0 < η) :
    (∑ i : Fin 3, ‖logGradient η hη u φ i‖ ^ 2) ≤
      4 * (s * gradientSquared (testDomain φ) + β * massSquared (testDomain φ)) / s := by
  have hp := hSup (reciprocalTest η hη u φ) (reciprocalTest_nonnegative η hη u φ)
  change 0 ≤ (s / 2) * gradientForm u (reciprocalTest η hη u φ) +
    β * massForm u (reciprocalTest η hη u φ) at hp
  rw [reciprocalTest_gradientForm η hη u hu φ] at hp
  have hm := mul_le_mul_of_nonneg_left (reciprocalTest_mass_bound η hη u hu φ) hβ
  have hy := mul_le_mul_of_nonneg_left (young_log_gradient_bound η hη u φ)
    (div_nonneg hs.le zero_le_two)
  apply (le_div_iff₀ hs).mpr
  nlinarith only [hp, hm, hy]

end Research.HFCoulombLogEstimate
