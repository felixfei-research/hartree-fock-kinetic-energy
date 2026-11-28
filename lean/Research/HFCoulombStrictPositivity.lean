import Research.HFCoulombLogEstimate
import Research.HFZeroGradient

/-!
# Strict positivity of actual nonnegative Coulomb supersolutions

Normalized logarithms converge to the indicator of the positive set.  The
uniform local logarithmic estimate forces that indicator to have zero weak
gradient; the actual distributional constancy theorem then gives positivity.
-/

noncomputable section
set_option maxHeartbeats 800000

namespace Research.HFCoulombStrictPositivity

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFDiamagnetic Research.HFLogarithmicChain
open Research.HFFormExtension Research.HFCoulombOperator Research.HFCoulombLogEstimate
open scoped Topology ENNReal InnerProductSpace ContDiff

abbrev Position := HFSobolev.Space (Fin 3)

def smallParameter (n : ℕ) : ℝ := Real.exp (-((n : ℝ) + 1))

theorem smallParameter_pos (n : ℕ) : 0 < smallParameter n := Real.exp_pos _

theorem smallParameter_le_one (n : ℕ) : smallParameter n ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

theorem smallParameter_tendsto_zero : Tendsto smallParameter atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

def normalizedLog (n : ℕ) (t : ℝ) : ℝ :=
  (Real.log (smallParameter n + t) - Real.log (smallParameter n)) / ((n : ℝ) + 1)

theorem normalizedLog_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ normalizedLog n t := by
  apply div_nonneg
  · exact sub_nonneg.mpr (Real.log_le_log (smallParameter_pos n) (le_add_of_nonneg_right ht))
  · positivity

theorem normalizedLog_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : normalizedLog n t ≤ 1 + t := by
  have hp : 0 < smallParameter n + t := add_pos_of_pos_of_nonneg (smallParameter_pos n) ht
  have hlog : Real.log (smallParameter n + t) ≤ t :=
    (Real.log_le_sub_one_of_pos hp).trans (by linarith [smallParameter_le_one n])
  have hden : 0 < (n : ℝ) + 1 := by positivity
  unfold normalizedLog
  rw [show Real.log (smallParameter n) = -((n : ℝ) + 1) from Real.log_exp _]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hlog, mul_nonneg ht (Nat.cast_nonneg n)]

theorem normalizedLog_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => normalizedLog n t) atTop (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  by_cases hp : 0 < t
  · have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun n => Real.log (smallParameter n + t)) atTop (𝓝 (Real.log t)) := by
      have h : Tendsto (fun n => smallParameter n + t) atTop (𝓝 t) := by
        simpa only [zero_add] using smallParameter_tendsto_zero.add_const t
      exact h.log hp.ne'
    have h := (hlog.div_atTop hn).add_const 1
    have heq (n : ℕ) : normalizedLog n t = Real.log (smallParameter n + t) / ((n : ℝ) + 1) + 1 := by
      unfold normalizedLog
      rw [show Real.log (smallParameter n) = -((n : ℝ) + 1) from Real.log_exp _]
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    simpa only [heq, hp, if_pos, zero_add] using h
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    simp only [normalizedLog, add_zero, sub_self, zero_div, lt_self_iff_false, if_false]
    exact tendsto_const_nhds

def normalizedDomain (u : Domain) (n : ℕ) : Domain :=
  regularParameter n • logarithmDomain (Fin 3) (smallParameter n) (smallParameter_pos n) u

theorem normalizedDomain_physical (u : Domain) (n : ℕ) :
    physical (Fin 3) (normalizedDomain u n) =ᵐ[volume]
      fun x => (normalizedLog n ‖physical (Fin 3) u x‖ : ℂ) := by
  let w := logarithmDomain (Fin 3) (smallParameter n) (smallParameter_pos n) u
  have hscale : physical (Fin 3) (regularParameter n • w) =
      regularParameter n • physical (Fin 3) w :=
    ((physical (Fin 3)).restrictScalars ℝ).map_smul _ _
  change physical (Fin 3) (regularParameter n • w) =ᵐ[volume] _
  rw [hscale]
  filter_upwards [Lp.coeFn_smul (regularParameter n) (physical (Fin 3) w),
    logarithmDomain_physical (Fin 3) (smallParameter n) (smallParameter_pos n) u] with x hs hw
  change physical (Fin 3) w x = _ at hw
  rw [hs]
  simp only [Pi.smul_apply, hw, Complex.real_smul, regularParameter, normalizedLog, div_eq_mul_inv]
  push_cast
  ring

theorem normalizedDomain_gradient (u : Domain) (hu : HFCoulombReal.Nonnegative u)
    (n : ℕ) (i : Fin 3) :
    gradient (Fin 3) i (normalizedDomain u n) =ᵐ[volume]
      fun x => (regularParameter n * (smallParameter n + ‖physical (Fin 3) u x‖)⁻¹) •
        gradient (Fin 3) i u x := by
  let w := logarithmDomain (Fin 3) (smallParameter n) (smallParameter_pos n) u
  have hscale : gradient (Fin 3) i (regularParameter n • w) =
      regularParameter n • gradient (Fin 3) i w :=
    ((gradient (Fin 3) i).restrictScalars ℝ).map_smul _ _
  change gradient (Fin 3) i (regularParameter n • w) =ᵐ[volume] _
  rw [hscale]
  filter_upwards [Lp.coeFn_smul (regularParameter n) (gradient (Fin 3) i w),
    logarithmDomain_gradient (Fin 3) (smallParameter n) (smallParameter_pos n) u i,
    modulus_gradient_fixed u hu i] with x hs hw hfix
  change gradient (Fin 3) i w x = _ at hw
  rw [hs]
  simp only [Pi.smul_apply, hw, hfix, smul_smul]

def positiveIndicator (u : Domain) (x : Position) : ℝ :=
  if 0 < ‖physical (Fin 3) u x‖ then 1 else 0

theorem positiveIndicator_measurable (u : Domain) :
    AEStronglyMeasurable (positiveIndicator u) volume := by
  have h : Measurable (fun r : ℝ => if 0 < r then (1 : ℝ) else 0) :=
    measurable_const.piecewise (measurableSet_lt measurable_const measurable_id) measurable_const
  exact (h.comp_aemeasurable (Lp.memLp (physical (Fin 3) u)).1.aemeasurable.norm).aestronglyMeasurable

theorem positiveIndicator_bound (u : Domain) (x : Position) : ‖positiveIndicator u x‖ ≤ 1 := by
  unfold positiveIndicator
  split_ifs <;> norm_num

theorem positiveIndicator_locallyIntegrable (u : Domain) :
    LocallyIntegrable (positiveIndicator u) volume :=
  (memLp_top_of_bound (positiveIndicator_measurable u) 1
    (.of_forall (positiveIndicator_bound u))).locallyIntegrable (by simp)

theorem exists_test_cutoff (φ : Test) : ∃ χ : Test, ∀ x, φ.1 x * χ.1 x = φ.1 x := by
  obtain ⟨R, hR, hcover⟩ := φ.2.2.isBounded.subset_closedBall_lt 0 (0 : Position)
  let b : ContDiffBump (0 : Position) := ⟨R, 2 * R, hR, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport⟩, ?_⟩
  intro x
  by_cases hx : φ.1 x = 0
  · simp only [hx, zero_mul]
  · have ht : x ∈ tsupport φ.1 := subset_closure (show x ∈ Function.support φ.1 from hx)
    have hb : b x = 1 := b.one_of_mem_closedBall (hcover ht)
    simp only [hb, mul_one]

theorem normalized_gradient_pairing_tendsto
    (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u)
    (hSup : ∀ v : Domain, HFCoulombReal.Nonnegative v →
      0 ≤ HFCoulombGroundState.freeForm s β u v)
    (φ : Test) (i : Fin 3) :
    Tendsto (fun n => ∫ x, φ.1 x • gradient (Fin 3) i (normalizedDomain u n) x)
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨χ, hχ⟩ := exists_test_cutoff φ
  let C := 4 * (s * gradientSquared (testDomain χ) + β * massSquared (testDomain χ)) / s
  let A (n : ℕ) := logGradient (smallParameter n) (smallParameter_pos n) u χ i
  let φLp := realTestLp (Fin 3) φ.1 φ.2.1.continuous φ.2.2
  have hAb (n : ℕ) : ‖A n‖ ≤ C + 1 := by
    have hsum := local_log_gradient_bound s hs β hβ u hu hSup χ (smallParameter n) (smallParameter_pos n)
    have hi : ‖A n‖ ^ 2 ≤ ∑ j : Fin 3, ‖logGradient (smallParameter n) (smallParameter_pos n) u χ j‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin 3 => ‖logGradient (smallParameter n) (smallParameter_pos n) u χ j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hC : ‖A n‖ ^ 2 ≤ C := hi.trans hsum
    nlinarith only [hC, sq_nonneg (‖A n‖ - 1 / 2)]
  have hpair (n : ℕ) : (∫ x, φ.1 x • gradient (Fin 3) i (normalizedDomain u n) x) =
      regularParameter n • ⟪φLp, A n⟫_ℂ := by
    rw [realTestLp_inner]
    have heq : (fun x => φ.1 x • gradient (Fin 3) i (normalizedDomain u n) x) =ᵐ[volume]
        fun x => regularParameter n • (φ.1 x • A n x) := by
      filter_upwards [normalizedDomain_gradient u hu n i,
        logGradient_ae (smallParameter n) (smallParameter_pos n) u χ i] with x hx ha
      change A n x = _ at ha
      rw [hx, ha]
      have hc : φ.1 x * logCoefficient (smallParameter n) u χ x =
          φ.1 x / (smallParameter n + ‖physical (Fin 3) u x‖) := by
        unfold logCoefficient
        rw [← mul_div_assoc, hχ x]
      simp only [smul_smul]
      rw [hc]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    rw [integral_congr_ae heq, integral_smul]
  have hb (n : ℕ) : ‖∫ x, φ.1 x • gradient (Fin 3) i (normalizedDomain u n) x‖ ≤
      regularParameter n * (‖φLp‖ * (C + 1)) := by
    rw [hpair, norm_smul, Real.norm_of_nonneg (regularParameter_pos n).le]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hAb n) (norm_nonneg φLp))) (regularParameter_pos n).le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) hb
  simpa only [zero_mul] using regularParameter_tendsto_zero.mul_const (‖φLp‖ * (C + 1))

theorem normalizedLog_memLp (u : Domain) (n : ℕ) :
    MemLp (fun x => normalizedLog n ‖physical (Fin 3) u x‖) 2 volume := by
  have h : MemLp (fun x => (normalizedLog n ‖physical (Fin 3) u x‖ : ℂ)) 2 volume :=
    (Lp.memLp (physical (Fin 3) (normalizedDomain u n))).ae_eq (normalizedDomain_physical u n)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.comp_memLp' h

theorem normalized_log_pairing_tendsto (u : Domain) (φ : Test) (i : Fin 3) :
    Tendsto (fun n => ∫ x, testDerivative (Fin 3) φ.1 i x * normalizedLog n ‖physical (Fin 3) u x‖)
      atTop (𝓝 (∫ x, testDerivative (Fin 3) φ.1 i x * positiveIndicator u x)) := by
  let d := testDerivative (Fin 3) φ.1 i
  have hd2 : MemLp d 2 volume :=
    (partial_continuous (Fin 3) φ i).memLp_of_hasCompactSupport (partial_hasCompactSupport (Fin 3) φ i)
  have hd1 : Integrable (fun x => ‖d x‖) volume :=
    ((partial_continuous (Fin 3) φ i).integrable_of_hasCompactSupport
      (partial_hasCompactSupport (Fin 3) φ i)).norm
  have hprod : Integrable (fun x => ‖d x‖ * ‖physical (Fin 3) u x‖) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp (physical (Fin 3) u)).norm.mul hd2.norm)
  have hb : Integrable (fun x => ‖d x‖ * (1 + ‖physical (Fin 3) u x‖)) volume := by
    convert hd1.add hprod using 1
    ext x
    simp only [Pi.add_apply]
    ring
  apply tendsto_integral_of_dominated_convergence (fun x => ‖d x‖ * (1 + ‖physical (Fin 3) u x‖))
  · intro n
    exact hd2.1.mul (normalizedLog_memLp u n).1
  · exact hb
  · intro n
    exact .of_forall (fun x => by
      rw [norm_mul, Real.norm_of_nonneg (normalizedLog_nonneg n (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (normalizedLog_bound n (norm_nonneg _)) (norm_nonneg _))
  · exact .of_forall (fun x => (normalizedLog_tendsto (norm_nonneg (physical (Fin 3) u x))).const_mul (d x))

theorem positiveIndicator_zeroWeakGradient
    (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β) (u : Domain)
    (hu : HFCoulombReal.Nonnegative u)
    (hSup : ∀ v : Domain, HFCoulombReal.Nonnegative v →
      0 ≤ HFCoulombGroundState.freeForm s β u v) :
    HFZeroGradient.ZeroWeakGradient (Fin 3) (positiveIndicator u) := by
  intro φ i
  have hleft (n : ℕ) : (∫ x, testDerivative (Fin 3) φ.1 i x • physical (Fin 3) (normalizedDomain u n) x) =
      ((∫ x, testDerivative (Fin 3) φ.1 i x * normalizedLog n ‖physical (Fin 3) u x‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [normalizedDomain_physical u n] with x hx
    rw [hx]
    simp only [Complex.real_smul, Complex.ofReal_mul]
  have hz : Tendsto (fun n =>
      ((∫ x, testDerivative (Fin 3) φ.1 i x * normalizedLog n ‖physical (Fin 3) u x‖ : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hneg := (normalized_gradient_pairing_tendsto s hs β hβ u hu hSup φ i).neg
    apply (show Tendsto (fun n => -(∫ x, φ.1 x • gradient (Fin 3) i (normalizedDomain u n) x))
      atTop (𝓝 (0 : ℂ)) by simpa only [neg_zero] using hneg).congr'
    exact .of_forall (fun n => by
      have h := distribution_equation (Fin 3) (normalizedDomain u n) φ.1 φ.2.1 φ.2.2 i
      rw [hleft n] at h
      exact h.symm)
  have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp (normalized_log_pairing_tendsto u φ i)
  have heq := tendsto_nhds_unique hl hz
  simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re heq

/-- A nonzero, nonnegative supersolution of the actual positive free form is
strictly positive almost everywhere.  No regularity, Harnack inequality, or
positivity-improving resolvent assumption is supplied. -/
theorem nonnegative_supersolution_norm_pos
    (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β) (u : Domain) (hu0 : u ≠ 0)
    (hu : HFCoulombReal.Nonnegative u)
    (hSup : ∀ v : Domain, HFCoulombReal.Nonnegative v →
      0 ≤ HFCoulombGroundState.freeForm s β u v) :
    ∀ᵐ x ∂volume, 0 < ‖physical (Fin 3) u x‖ := by
  obtain ⟨c, hc⟩ := HFZeroGradient.exists_ae_constant (Fin 3)
    (positiveIndicator_locallyIntegrable u) (positiveIndicator_zeroWeakGradient s hs β hβ u hu hSup)
  have hc1 : c = 1 := by
    by_contra hne
    have hzero : physical (Fin 3) u =ᵐ[volume] (0 : Position → ℂ) := by
      filter_upwards [hc] with x hx
      have hnot : ¬ 0 < ‖physical (Fin 3) u x‖ := by
        intro hp
        have he : (1 : ℝ) = c := by simpa only [positiveIndicator, hp, if_pos] using hx
        exact hne he.symm
      exact norm_eq_zero.mp (le_antisymm (le_of_not_gt hnot) (norm_nonneg _))
    have hlp : physical (Fin 3) u = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hzero
    apply hu0
    apply physical_injective (Fin 3)
    simpa only [map_zero] using hlp
  filter_upwards [hc] with x hx
  by_contra hnot
  simp only [positiveIndicator, hnot, if_false, hc1, zero_ne_one] at hx

theorem nonnegative_supersolution_strictly_positive
    (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β) (u : Domain) (hu0 : u ≠ 0)
    (hu : HFCoulombReal.Nonnegative u)
    (hSup : ∀ v : Domain, HFCoulombReal.Nonnegative v →
      0 ≤ HFCoulombGroundState.freeForm s β u v) :
    ∀ᵐ x ∂volume, 0 < (physical (Fin 3) u x).re := by
  filter_upwards [hu, nonnegative_supersolution_norm_pos s hs β hβ u hu0 hu hSup] with x hx hp
  have heq : physical (Fin 3) u x = ((physical (Fin 3) u x).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hx.1
  rwa [heq, Complex.norm_real, Real.norm_of_nonneg hx.2] at hp

theorem nonnegative_ground_strictly_positive {N : Type*} [Fintype N]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : ε ≤ 0) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (u : Domain) (hu0 : u ≠ 0)
    (hu : HFCoulombReal.Nonnegative u)
    (heq : ∀ v : Domain, coulombForm s Z A u v = ε * massForm u v) :
    ∀ᵐ x ∂volume, 0 < (physical (Fin 3) u x).re :=
  nonnegative_supersolution_strictly_positive s hs (-ε) (neg_nonneg.mpr hε) u hu0 hu
    (HFCoulombReal.weak_ground_supersolution s ε Z hZ A u hu heq)

end Research.HFCoulombStrictPositivity
