import Research.HFTrialResponse
import Research.HFAnalyticOrbital
import Research.HFIntrinsicCoefficient
import Research.HFExactMinimum

/-!
# Actual correlation-coefficient bounds in the complete continuum model

The lower bound uses the full exact response. The upper bound adds a genuine
orthogonal double excitation to the actual unrestricted HF minimizing state.
The coefficient is intrinsically defined from the original two minima.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCorrelationBounds

open Filter Set
open Research.HFSobolev Research.HFVirtualSpace Research.HFClosedShellResponse
open Research.HFReferenceInteraction Research.HFTrialResponse Research.HFPhysicalTrial
open Research.HFDoubleExcitation Research.HFExactPhysicalSpace
open Research.HFIntrinsicCoefficient Research.HFTaylorUniqueness Research.HFVariationalCoefficient
open Research.HFDilationVariational
open scoped Topology InnerProductSpace BigOperators

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev Position := Research.HFDilation.Position
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (HFExactPhysicalSpace.Virtual r hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (HFExactPhysicalSpace.Virtual r hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (HFExactPhysicalSpace.Virtual r hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (HFExactPhysicalSpace.Virtual r hs hZ G)
local instance : NormedSpace ℝ (HFExactPhysicalSpace.Virtual r hs hZ G) := inferInstance
local instance : CompleteSpace (HFExactPhysicalSpace.Virtual r hs hZ G) := inferInstance

private theorem near_interval (d : ℝ) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ∧ t ≤ d := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t < d := Iio_mem_nhds hd
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp
  exact ⟨le_of_lt hp, ht.le⟩

private theorem exact_reference_eq :
    HFExactMinimum.referenceInteraction r = HFPhysicalMinimum.referenceInteraction r :=
  reference_repulsion r

/-- The intrinsic coefficient is the actual full exact response coefficient
minus a nonpositive genuine unrestricted HF response coefficient. -/
theorem exists_actual_coefficient_difference :
    ∃ ch : ℝ, ch ≤ 0 ∧ correlationCoefficient Z A s =
      -‖HFExactMinimum.forcing r hs hZ G‖ ^ 2 - ch := by
  obtain ⟨le, hle, _, Re, _, hRe, _, _, hminE⟩ :=
    HFExactMinimum.exists_global_exact_minimum_and_expansion r hs hZ G
  obtain ⟨lh, hlh, ch, hch, H, Rh, _, _, hRh, _, _, hH, hminH⟩ :=
    HFAnalyticOrbital.exists_analytic_spatial_minimum r hs hZ G
  refine ⟨ch, hch, correlationCoefficient_eq_of_expansions Z A s (2 * r.energy)
    (HFPhysicalMinimum.referenceInteraction r) (-‖HFExactMinimum.forcing r hs hZ G‖ ^ 2) ch
      Re Rh hRe.continuousAt hRh.continuousAt ?_ ?_⟩
  · filter_upwards [near_interval le hle] with lam hl
    obtain ⟨p, hp, he, _⟩ := hminE lam hl.1 hl.2
    refine ⟨p, hp, ?_⟩
    rw [he, exact_reference_eq]
    unfold cubic
    ring
  · filter_upwards [near_interval lh hlh] with lam hl
    obtain ⟨_, _, p, hp, hmin⟩ := hminH lam hl.1 hl.2
    exact ⟨p, fun q => hp.trans_le (hmin q), hp.trans (hH lam)⟩

theorem correlationCoefficient_lower :
    -‖HFExactMinimum.forcing r hs hZ G‖ ^ 2 ≤ correlationCoefficient Z A s := by
  obtain ⟨ch, hch, he⟩ := exists_actual_coefficient_difference r hs hZ G
  rw [he]
  linarith

include hs hZ G in
/-- An arbitrary normalized physically orthogonal full-H¹ orbital gives a
rigorous double-excitation bound for the intrinsic correlation coefficient. -/
theorem correlationCoefficient_upper (v : OneDomain) (hv : orbitalMass v = 1)
    (ho : massOverlap r.orbital v = 0) :
    correlationCoefficient Z A s ≤
      -(HFCoulombMixing.coupling r.orbital v ^ 2 /
        (2 * (HFCoulombOperator.coulombForm s Z A v v - r.energy))) := by
  obtain ⟨le, hle, _, Re, _, hRe, _, _, hminE⟩ :=
    HFExactMinimum.exists_global_exact_minimum_and_expansion r hs hZ G
  obtain ⟨lh, hlh, ch, hch, H, Rh, w, hHanalytic, hRh, hw, hw0, hH, hminH⟩ :=
    HFAnalyticOrbital.exists_analytic_spatial_minimum r hs hZ G
  let ce : ℝ := -‖HFExactMinimum.forcing r hs hZ G‖ ^ 2
  let E : ℝ → ℝ := cubic (2 * r.energy) (HFPhysicalMinimum.referenceInteraction r) ce Re
  have hEmin (lam : ℝ) (hl : 0 ≤ lam) (hsmall : lam ≤ le) :
      ∃ p : CorrelatedState, (∀ q, correlatedEnergy Z A s lam p ≤ correlatedEnergy Z A s lam q) ∧
        correlatedEnergy Z A s lam p = E lam := by
    obtain ⟨p, hp, he, _⟩ := hminE lam hl hsmall
    refine ⟨p, hp, ?_⟩
    rw [he, exact_reference_eq]
    dsimp only [E, cubic, ce]
    ring
  have hC : correlationCoefficient Z A s = ce - ch := by
    apply correlationCoefficient_eq_of_expansions Z A s (2 * r.energy)
      (HFPhysicalMinimum.referenceInteraction r) ce ch Re Rh hRe.continuousAt hRh.continuousAt
    · filter_upwards [near_interval le hle] with lam hl
      exact hEmin lam hl.1 hl.2
    · filter_upwards [near_interval lh hlh] with lam hl
      obtain ⟨_, _, p, hp, hmin⟩ := hminH lam hl.1 hl.2
      exact ⟨p, fun q => hp.trans_le (hmin q), hp.trans (hH lam)⟩
  let m : ℝ → ℝ := fun lam => massCross (w lam) v
  let h : ℝ → ℝ := fun lam => freeCross s Z A (w lam) v
  let b : ℝ → ℝ := fun lam => repulsionCross (w lam) v
  let d : ℝ := 2 * HFCoulombOperator.coulombForm s Z A v v
  let W : ℝ := HFCoulombMixing.coupling v v
  obtain ⟨hm0, hm⟩ := massCross_first_zero r w hw hw0 v ho
  obtain ⟨hh0, hh⟩ := freeCross_first_zero r w hw hw0 v ho
  have hb := repulsionCross_continuous r w hw hw0 v
  have hb0 : b 0 = HFCoulombMixing.coupling r.orbital v := by
    dsimp only [b]
    rw [hw0, repulsionCross_reference]
  have hgap : 0 < HFCoulombOperator.coulombForm s Z A v v - r.energy := by
    have hg := G.bound v ho
    change G.value * orbitalMass v ≤ HFCoulombOperator.coulombForm s Z A v v - r.energy * orbitalMass v at hg
    rw [hv, mul_one, mul_one] at hg
    exact G.positive.trans_le hg
  have hk : 0 < d - 2 * r.energy := by dsimp only [d]; linarith
  let t : ℝ := -b 0 / (d - 2 * r.energy)
  have hdenC : ContinuousAt (fun lam : ℝ => 1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2) 0 :=
    (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hm.continuousAt)).add
      (continuousAt_const.mul (continuousAt_id.pow 2))
  have hden : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < 1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2 :=
    (hdenC.tendsto.eventually (Ioi_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have htrial : ∀ᶠ lam in 𝓝[>] (0 : ℝ), E lam ≤ trialValue H m h b d W t lam := by
    filter_upwards [near_interval le hle, near_interval lh hlh, hden] with lam hlE hlH hd
    obtain ⟨p, hp, he⟩ := hEmin lam hlE.1 hlE.2
    obtain ⟨hwne, hclosed, _⟩ := hminH lam hlH.1 hlH.2
    have hM1 : spinMassReal (normalizedSpin (w lam)) (normalizedSpin (w lam)) = 1 := by
      rw [spinMassReal_diagonal]
      exact normalizedSpin_mass _ hwne
    have hM2 : spinMassReal (closedSpin v) (closedSpin v) = 1 := by
      rw [spinMassReal_diagonal, closedSpin_physical_mass, hv, one_pow]
    have hfree : spinFreeForm s Z A (closedSpin v) (closedSpin v) = d := by
      rw [spinFreeForm_apply, closedSpin_form, double_free_energy]
      change 2 * HFCoulombOperator.coulombForm s Z A v v * orbitalMass v = d
      rw [hv, mul_one]
    have hrep : HFExactResponse.CoulombModel.spinRepulsionForm (closedSpin v) (closedSpin v) = W :=
      closedSpin_repulsion v v
    have heH : spinFreeForm s Z A (normalizedSpin (w lam)) (normalizedSpin (w lam)) +
        lam * HFExactResponse.CoulombModel.spinRepulsionForm (normalizedSpin (w lam)) (normalizedSpin (w lam)) = H lam :=
      (normalizedSpin_energy s lam Z A (w lam)).trans hclosed.symm
    have ht := physical_double_trial_bound s lam Z A (E lam) (fun q => he.symm.trans_le (hp q))
      (normalizedSpin (w lam)) (closedSpin v) (normalizedSpin_fermionic _) (closedSpin_fermionic _)
      hM1 hM2 t hd
    have hnum := congrArg₂
      (fun x y : ℝ => x + 2 * t * lam * h lam + 2 * t * lam ^ 2 * b lam +
        t ^ 2 * lam ^ 2 * y) heH hfree
    have hvalue := congrArg₂
      (fun x y : ℝ => (x + t ^ 2 * lam ^ 3 * y) /
        (1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2)) hnum hrep
    exact ht.trans_eq hvalue
  have hc := correlation_coefficient_le_trial E H Re Rh m h b (2 * r.energy)
    (HFPhysicalMinimum.referenceInteraction r) ce ch d W t (fun _ => rfl) hH
    hRe.continuousAt hRh.continuousAt hHanalytic.continuousAt hb hm0 hh0 hm hh htrial
  rw [← hC] at hc
  have heval : 2 * t * b 0 + t ^ 2 * (d - 2 * r.energy) =
      -(HFCoulombMixing.coupling r.orbital v ^ 2 /
        (2 * (HFCoulombOperator.coulombForm s Z A v v - r.energy))) := by
    rw [show 2 * t * b 0 + t ^ 2 * (d - 2 * r.energy) = -(b 0 ^ 2 / (d - 2 * r.energy)) from
      optimal_double_trial (b 0) (d - 2 * r.energy) hk]
    rw [hb0]
    congr 2
    dsimp only [d]
    ring
  exact hc.trans_eq heval

end Research.HFCorrelationBounds
