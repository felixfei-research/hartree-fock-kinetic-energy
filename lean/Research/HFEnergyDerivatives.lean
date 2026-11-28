import Research.HFJointRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differentiated energy expansions from genuine joint analyticity

The kinetic derivative is expanded directly. Schwarz symmetry identifies
its coefficients with the kinetic-parameter derivatives of the energy
coefficients. Thus differentiability of an unspecified big-O remainder is
never assumed.
-/

noncomputable section
set_option maxHeartbeats 800000

namespace Research.HFEnergyDerivatives

open Research.HFJointRegularity Research.HFNonlinear Filter
open scoped Topology

def kineticDirection : Parameter := (1, 0)
def couplingDirection : Parameter := (0, 1)

def directional (f : Parameter → ℝ) (v : Parameter) (x : Parameter) : ℝ :=
  fderiv ℝ f x v

theorem directional_analytic {f : Parameter → ℝ} {x : Parameter}
    (hf : ContDiffAt ℝ ⊤ f x) (v : Parameter) :
    ContDiffAt ℝ ⊤ (directional f v) x :=
  (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const

theorem directional_directional {f : Parameter → ℝ} {x : Parameter}
    (hf : ContDiffAt ℝ ⊤ f x) (v w : Parameter) :
    directional (directional f v) w x = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd := (hf.fderiv_right (m := ⊤) le_top).differentiableAt (by norm_num)
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

theorem directional_commute {f : Parameter → ℝ} {x : Parameter}
    (hf : ContDiffAt ℝ ⊤ f x) (v w : Parameter) :
    directional (directional f v) w x = directional (directional f w) v x := by
  rw [directional_directional hf, directional_directional hf]
  exact (hf.isSymmSndFDerivAt le_top).eq w v

theorem third_directional_commute {f : Parameter → ℝ} {x : Parameter}
    (hf : ContDiffAt ℝ ⊤ f x) (v w : Parameter) :
    directional (directional (directional f v) w) w x =
      directional (directional (directional f w) w) v x := by
  have he : directional (directional f v) w =ᶠ[𝓝 x]
      directional (directional f w) v := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact directional_commute hy v w
  have hd : directional (directional (directional f v) w) w x =
      directional (directional (directional f w) v) w x :=
    congrArg (fun L : Parameter →L[ℝ] ℝ => L w) he.fderiv_eq
  exact hd.trans (directional_commute (directional_analytic hf w) v w)

def axis (v : Parameter) (t : ℝ) : Parameter := t • v

theorem axis_hasDerivAt (v : Parameter) (t : ℝ) : HasDerivAt (axis v) v t := by
  simpa only [axis, one_smul] using (hasDerivAt_id t).smul_const v

theorem axis_analytic (v : Parameter) : ContDiff ℝ ⊤ (axis v) :=
  contDiff_id.smul contDiff_const

theorem deriv_axis_zero {f : Parameter → ℝ}
    (hf : DifferentiableAt ℝ f 0) (v : Parameter) :
    deriv (fun t => f (axis v t)) 0 = directional f v 0 := by
  have hf' : DifferentiableAt ℝ f (axis v 0) := by simpa only [axis, zero_smul] using hf
  have hh := hf'.hasFDerivAt.comp_hasDerivAt 0 (axis_hasDerivAt v 0)
  simpa only [axis, zero_smul, directional] using hh.deriv

theorem deriv_axis_eventually {f : Parameter → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (v : Parameter) :
    deriv (fun t => f (axis v t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => directional f v (axis v t) := by
  have ht : Tendsto (axis v) (𝓝 (0 : ℝ)) (𝓝 (0 : Parameter)) := by
    have hh : ContinuousAt (axis v) (0 : ℝ) := (axis_analytic v).continuous.continuousAt
    simpa only [ContinuousAt, axis, zero_smul] using hh
  filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht
  exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (axis_hasDerivAt v t)).deriv

theorem second_deriv_axis_zero {f : Parameter → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (v : Parameter) :
    deriv (deriv (fun t => f (axis v t))) 0 =
      directional (directional f v) v 0 := by
  rw [(deriv_axis_eventually hf v).deriv_eq]
  exact deriv_axis_zero ((directional_analytic hf v).differentiableAt (by norm_num)) v

def coefficientZero (f : Parameter → ℝ) (s : ℝ) : ℝ := f (axis kineticDirection s)
def coefficientOne (f : Parameter → ℝ) (s : ℝ) : ℝ :=
  directional f couplingDirection (axis kineticDirection s)
def coefficientTwo (f : Parameter → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * directional (directional f couplingDirection) couplingDirection
    (axis kineticDirection s)
def kineticResponse (f : Parameter → ℝ) (lam : ℝ) : ℝ :=
  directional f kineticDirection (axis couplingDirection lam)

theorem coefficients_analytic {f : Parameter → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    ContDiffAt ℝ ⊤ (coefficientZero f) 0 ∧
      ContDiffAt ℝ ⊤ (coefficientOne f) 0 ∧
      ContDiffAt ℝ ⊤ (coefficientTwo f) 0 := by
  have haxis := (axis_analytic kineticDirection).contDiffAt (x := (0 : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · exact (show ContDiffAt ℝ ⊤ f (axis kineticDirection 0) by
      simpa only [axis, zero_smul] using hf).comp 0 haxis
  · exact (show ContDiffAt ℝ ⊤ (directional f couplingDirection)
      (axis kineticDirection 0) by
      simpa only [axis, zero_smul] using directional_analytic hf couplingDirection).comp 0 haxis
  · exact contDiffAt_const.mul
      ((show ContDiffAt ℝ ⊤ (directional (directional f couplingDirection) couplingDirection)
        (axis kineticDirection 0) by
        simpa only [axis, zero_smul] using directional_analytic
          (directional_analytic hf couplingDirection) couplingDirection).comp 0 haxis)

theorem kineticResponse_analytic {f : Parameter → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    ContDiffAt ℝ ⊤ (kineticResponse f) 0 := by
  exact (show ContDiffAt ℝ ⊤ (directional f kineticDirection)
    (axis couplingDirection 0) by
    simpa only [axis, zero_smul] using directional_analytic hf kineticDirection).comp 0
    (axis_analytic couplingDirection).contDiffAt

theorem energy_cubic_expansion {f : Parameter → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧ ∀ lam : ℝ,
      f (axis couplingDirection lam) = coefficientZero f 0 +
        lam * coefficientOne f 0 + lam ^ 2 * coefficientTwo f 0 + lam ^ 3 * R lam := by
  have hfa : ContDiffAt ℝ ⊤ (fun t => f (axis couplingDirection t)) 0 :=
    (show ContDiffAt ℝ ⊤ f (axis couplingDirection 0) by
      simpa only [axis, zero_smul] using hf).comp 0
      (axis_analytic couplingDirection).contDiffAt
  have h0 : f (axis couplingDirection 0) = coefficientZero f 0 := by
    simp only [coefficientZero, axis, zero_smul]
  have h1 : deriv (fun t => f (axis couplingDirection t)) 0 = coefficientOne f 0 := by
    rw [deriv_axis_zero (hf.differentiableAt (by norm_num))]
    simp only [coefficientOne, axis, zero_smul]
  have h2 : deriv (deriv (fun t => f (axis couplingDirection t))) 0 =
      2 * coefficientTwo f 0 := by
    rw [second_deriv_axis_zero hf]
    simp only [coefficientTwo, axis, zero_smul]
    ring
  obtain ⟨R, hR, hfactor⟩ := analytic_cubic_factorization hfa.analyticAt
  refine ⟨R, hR.contDiffAt, ?_⟩
  intro lam
  rw [hfactor, h0, h1, h2]
  ring

/-- The differentiated second-order expansion, with an analytic cubic
remainder and the actual derivatives of the original energy coefficients. -/
theorem kinetic_response_cubic_expansion {f : Parameter → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) :
    ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧ ∀ lam : ℝ,
      kineticResponse f lam = deriv (coefficientZero f) 0 +
        lam * deriv (coefficientOne f) 0 +
        lam ^ 2 * deriv (coefficientTwo f) 0 + lam ^ 3 * R lam := by
  have hD := directional_analytic hf couplingDirection
  have hDD := directional_analytic hD couplingDirection
  have hK := directional_analytic hf kineticDirection
  have h0 : kineticResponse f 0 = deriv (coefficientZero f) 0 := by
    change kineticResponse f 0 = deriv (fun t => f (axis kineticDirection t)) 0
    rw [deriv_axis_zero (hf.differentiableAt (by norm_num)) kineticDirection]
    simp only [kineticResponse, axis, zero_smul]
  have h1 : deriv (kineticResponse f) 0 = deriv (coefficientOne f) 0 := by
    change deriv (fun t => directional f kineticDirection (axis couplingDirection t)) 0 =
      deriv (fun t => directional f couplingDirection (axis kineticDirection t)) 0
    rw [deriv_axis_zero (hK.differentiableAt (by norm_num)) couplingDirection,
      deriv_axis_zero (hD.differentiableAt (by norm_num)) kineticDirection]
    exact directional_commute hf kineticDirection couplingDirection
  have h2c : deriv (coefficientTwo f) 0 = (1 / 2 : ℝ) *
      directional (directional (directional f couplingDirection) couplingDirection)
        kineticDirection 0 := by
    change deriv (fun t => (1 / 2 : ℝ) *
      directional (directional f couplingDirection) couplingDirection (axis kineticDirection t)) 0 = _
    rw [deriv_const_mul_field,
      deriv_axis_zero (hDD.differentiableAt (by norm_num)) kineticDirection]
  have h2 : deriv (deriv (kineticResponse f)) 0 = 2 * deriv (coefficientTwo f) 0 := by
    change deriv (deriv (fun t => directional f kineticDirection (axis couplingDirection t))) 0 = _
    rw [second_deriv_axis_zero hK couplingDirection,
      third_directional_commute hf kineticDirection couplingDirection, h2c]
    ring
  obtain ⟨R, hR, hfactor⟩ := analytic_cubic_factorization (kineticResponse_analytic hf).analyticAt
  refine ⟨R, hR.contDiffAt, ?_⟩
  intro lam
  rw [hfactor, h0, h1, h2]
  ring

/-- Variational Hellmann--Feynman: an attained minimum and its actual
parameter-affine comparison energy determine the derivative. No regularity
of a selected minimizing state is an input. -/
theorem minimum_value_derivative {E : ℝ → ℝ} {B K : ℝ}
    (hE : DifferentiableAt ℝ E 0) (hvalue : E 0 = B)
    (hupper : ∀ᶠ t in 𝓝 (0 : ℝ), E t ≤ B + t * K) : deriv E 0 = K := by
  have hmax : IsLocalMax (fun t => E t - (B + t * K)) 0 := by
    filter_upwards [hupper] with t ht
    change E t - (B + t * K) ≤ E 0 - (B + 0 * K)
    rw [hvalue]
    linarith
  have hd : HasDerivAt (fun t => E t - (B + t * K)) (deriv E 0 - K) 0 := by
    simpa only [zero_add, one_mul] using hE.hasDerivAt.sub
      ((hasDerivAt_const (0 : ℝ) B).add ((hasDerivAt_id (0 : ℝ)).mul_const K))
  exact sub_eq_zero.mp (hd.deriv.symm.trans hmax.deriv_eq_zero)

theorem cubic_remainder_bound {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℝ, |t| < δ →
      |t ^ 3 * R t| ≤ C * |t| ^ 3 := by
  obtain ⟨δ, hδ, hb⟩ := (Metric.continuousAt_iff (f := R) (a := 0)).mp hR 1 (by norm_num)
  refine ⟨δ, ‖R 0‖ + 1, hδ, by positivity, ?_⟩
  intro t ht
  have hnear : ‖R t - R 0‖ < 1 := by
    simpa only [dist_eq_norm] using hb (by simpa only [dist_zero_right, Real.norm_eq_abs] using ht)
  have hn : |R t| ≤ ‖R 0‖ + 1 := by
    have hh := norm_le_norm_sub_add (R t) (R 0)
    rw [Real.norm_eq_abs] at hh
    linarith
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

end Research.HFEnergyDerivatives
