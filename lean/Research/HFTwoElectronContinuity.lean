import Research.HFNuclearContinuity
import Research.HFTwoElectronOperator

/-!
# Actual two-electron nuclear-position continuity

The genuine R³ singular near-field estimate is sliced and integrated on R⁶,
then extended to every distributional H¹ wave function. This gives operator-
norm continuity of the actual nuclear multipliers and two-electron forms.
No ground state, finite-dimensional approximation, or displacement-continuity
hypothesis is used.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTwoElectronContinuity

open MeasureTheory Set Filter Metric
open Research.HFDilation Research.HFSobolev Research.HFTwoElectronForms
open Research.HFTwoElectronOperator
open Research.HFCoulombForm Research.HFCoulombCompactness Research.HFNuclearContinuity
open scoped Topology ENNReal NNReal BigOperators ContDiff InnerProductSpace

abbrev Domain := Research.HFTwoElectronForms.Domain
abbrev Physical := Research.HFTwoElectronOperator.Physical
abbrev Position := Research.HFDilation.Position

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℂ] Physical) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

private theorem lift_smooth_bound (K : Position → ℝ) (hK : Measurable K)
    (hK0 : ∀ x, 0 ≤ K x) {ε C : ℝ} (hε : 0 ≤ ε)
    (hcore : ∀ (w : Position → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x ↦ K x * ‖w x‖ ^ 2) volume ∧
        (∫ x, K x * ‖w x‖ ^ 2) ≤
          ε * (∫ x, ‖fderiv ℝ w x‖ ^ 2) + C * (∫ x, ‖w x‖ ^ 2))
    (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x ↦ K (position x 0) * ‖u x‖ ^ 2) volume ∧
      (∫ x, K (position x 0) * ‖u x‖ ^ 2) ≤
        ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  have hDcont : Continuous (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hDcompact : HasCompactSupport (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Configuration →L[ℝ] ℂ ↦ ‖L‖ ^ 2) (by simp)
  have hDint : Integrable (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) volume :=
    hDcont.integrable_of_hasCompactSupport hDcompact
  have hMint : Integrable (fun z ↦ ‖u z‖ ^ 2) volume :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))
  have hDp : Integrable (fun p : Position × Position ↦ ‖fderiv ℝ u (joinPositions p)‖ ^ 2)
      (volume.prod volume) :=
    (integrable_split_iff (fun z : Configuration ↦ ‖fderiv ℝ u z‖ ^ 2)).mpr hDint
  have hMp : Integrable (fun p : Position × Position ↦ ‖u (joinPositions p)‖ ^ 2)
      (volume.prod volume) :=
    (integrable_split_iff (fun z : Configuration ↦ ‖u z‖ ^ 2)).mpr hMint
  let F : Position × Position → ℝ := fun p ↦
    K p.1 * ‖u (joinPositions p)‖ ^ 2
  have hFnonneg (p : Position × Position) : 0 ≤ F p :=
    mul_nonneg (hK0 p.1) (sq_nonneg _)
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) :=
    (hK.comp measurable_fst).aestronglyMeasurable.mul
      ((hu.continuous.comp splitEquiv.symm.continuous).norm.pow 2).aestronglyMeasurable
  have hslice (y : Position) : Integrable (fun x ↦ F (x, y)) volume ∧
      (∫ x, F (x, y)) ≤ ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
        C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2) := by
    have huv := slice_contDiff u hu y
    have hcv := slice_hasCompactSupport u hc y
    obtain ⟨hi, hb⟩ := hcore (fun x ↦ u (joinPositions (x, y))) huv hcv
    refine ⟨hi, hb.trans ?_⟩
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hε
    apply integral_mono
      ((Research.HFCoulombForm.fderiv_memLp_two (huv.of_le (by simp)) hcv).integrable_norm_pow
        (by norm_num))
      ((hDcont.comp (sliceMap_isometry y).continuous).integrable_of_hasCompactSupport
        (hDcompact.comp_isClosedEmbedding (sliceMap_isometry y).isClosedEmbedding))
    intro x
    exact pow_le_pow_left₀ (norm_nonneg _) (slice_derivative_norm_le u hu x y) 2
  have hBint : Integrable (fun y ↦ ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
      C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2)) volume :=
    (hDp.integral_prod_right.const_mul ε).add (hMp.integral_prod_right.const_mul C)
  have houter : Integrable (fun y ↦ ∫ x, ‖F (x, y)‖) volume := by
    apply hBint.mono' hFmeas.prod_swap.norm.integral_prod_right'
    apply Filter.Eventually.of_forall
    intro y
    change ‖(∫ x : Position, ‖F (x, y)‖)‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg (fun x ↦ norm_nonneg (F (x, y))))]
    simpa only [Real.norm_of_nonneg (hFnonneg _)] using (hslice y).2
  have hFint : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hFmeas).mpr ⟨.of_forall (fun y ↦ (hslice y).1), houter⟩
  have hbound : (∫ p, F p ∂(volume.prod volume)) ≤
      ε * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + C * (∫ z, ‖u z‖ ^ 2) := by
    rw [integral_prod_symm F hFint]
    calc
      _ ≤ ∫ y, ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
          C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2) :=
        integral_mono hFint.integral_prod_right hBint (fun y ↦ (hslice y).2)
      _ = _ := by
        rw [integral_add (hDp.integral_prod_right.const_mul ε) (hMp.integral_prod_right.const_mul C),
          integral_const_mul, integral_const_mul, ← integral_prod_symm _ hDp,
          ← integral_prod_symm _ hMp,
          integral_split (fun z : Configuration ↦ ‖fderiv ℝ u z‖ ^ 2),
          integral_split (fun z : Configuration ↦ ‖u z‖ ^ 2)]
  have hcfg : (fun p : Position × Position ↦
      K (position (joinPositions p) 0) * ‖u (joinPositions p)‖ ^ 2) = F := by
    funext p
    change K ((splitPositions (joinPositions p)).1) * _ = _
    rw [split_joinPositions]
  refine ⟨(integrable_split_iff (fun x ↦ K (position x 0) * ‖u x‖ ^ 2)).mp ?_, ?_⟩
  · rw [hcfg]
    exact hFint
  rw [← integral_split (fun x ↦ K (position x 0) * ‖u x‖ ^ 2), hcfg]
  exact hbound



private theorem lift_smooth_bound_electron (K : Position → ℝ) (hK : Measurable K)
    (hK0 : ∀ x, 0 ≤ K x) {ε C : ℝ} (hε : 0 ≤ ε)
    (hcore : ∀ (w : Position → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x ↦ K x * ‖w x‖ ^ 2) volume ∧
        (∫ x, K x * ‖w x‖ ^ 2) ≤
          ε * (∫ x, ‖fderiv ℝ w x‖ ^ 2) + C * (∫ x, ‖w x‖ ^ 2))
    (i : Fin 2) (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x ↦ K (position x i) * ‖u x‖ ^ 2) volume ∧
      (∫ x, K (position x i) * ‖u x‖ ^ 2) ≤
        ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  fin_cases i
  · exact lift_smooth_bound K hK hK0 hε hcore u hu hc
  · let w : Configuration → ℂ := fun x ↦ u (swapIsometry x)
    have hw : ContDiff ℝ ∞ w := hu.comp swapIsometry.toContinuousLinearEquiv.contDiff
    have hcW : HasCompactSupport w := hc.comp_homeomorph swapIsometry.toHomeomorph
    obtain ⟨hi, hb⟩ := lift_smooth_bound K hK hK0 hε hcore w hw hcW
    have hkernel (x : Configuration) : K (position (swapIsometry x) 1) = K (position x 0) := by
      rw [position_swap_one]
    have hmass : (∫ x, ‖w x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 :=
      swapIsometry.measurePreserving.integral_comp swapIsometry.toHomeomorph.measurableEmbedding
        (fun x ↦ ‖u x‖ ^ 2)
    have hder (x : Configuration) : ‖fderiv ℝ w x‖ = ‖fderiv ℝ u (swapIsometry x)‖ := by
      have hd := ((hu.differentiable (by simp)) (swapIsometry x)).hasFDerivAt.comp x
        swapIsometry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      change ‖fderiv ℝ (u ∘ swapIsometry) x‖ = _
      rw [hd.fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ swapIsometry
    have hderint : (∫ x, ‖fderiv ℝ w x‖ ^ 2) = ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
      simp_rw [hder]
      exact swapIsometry.measurePreserving.integral_comp
        swapIsometry.toHomeomorph.measurableEmbedding (fun x ↦ ‖fderiv ℝ u x‖ ^ 2)
    have hpot : (∫ x, K (position x 0) * ‖w x‖ ^ 2) =
        ∫ x, K (position x 1) * ‖u x‖ ^ 2 := by
      simpa only [hkernel] using
        swapIsometry.measurePreserving.integral_comp swapIsometry.toHomeomorph.measurableEmbedding
          (fun x ↦ K (position x 1) * ‖u x‖ ^ 2)
    refine ⟨(swapIsometry.measurePreserving.integrable_comp_emb
      swapIsometry.toHomeomorph.measurableEmbedding
      (g := fun x ↦ K (position x 1) * ‖u x‖ ^ 2)).mp ?_, ?_⟩
    · simpa only [hkernel] using hi
    simpa only [hmass, hderint, hpot] using hb

private theorem near_smooth_bound (n : ℕ) (a : Position) (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (fun x => nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) volume ∧
      (∫ x, nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) ≤
        nearCoefficient n * (∫ x, ‖fderiv ℝ w x‖ ^ 2) := by
  let v : Position → ℂ := fun x => w (x + a)
  have hv : ContDiff ℝ 1 v := (hw.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have hvc : HasCompactSupport v := hc.comp_homeomorph (Homeomorph.addRight a)
  have hi := near_density_integrable (cutRadius_pos n) hv.continuous hvc
  have hb := near_density_form_bound (cutRadius_pos n) hv hvc
  rw [← integral_norm_sq_eq_Lp (fderiv_memLp_two hv hvc)] at hb
  have hD : (∫ x, ‖fderiv ℝ v x‖ ^ 2) = ∫ x, ‖fderiv ℝ w x‖ ^ 2 := by
    simpa only [v, fderiv_comp_add_right] using
      integral_add_right_eq_self (fun x : Position => ‖fderiv ℝ w x‖ ^ 2) a (μ := volume)
  have hV : (∫ x, nearCoulomb (cutRadius n) x * density v x) =
      ∫ x, nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2 := by
    simpa [v, density] using integral_add_right_eq_self
      (fun x : Position => nearCoulomb (cutRadius n) (x - a) * ‖w x‖ ^ 2) a (μ := volume)
  refine ⟨?_, ?_⟩
  · simpa [v, density, Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure Position) (-a)).integrable_comp_of_integrable hi
  rw [hV, hD] at hb
  exact hb

def nearNuclear (n : ℕ) (a : Position) (i : Fin 2) (x : Configuration) : ℝ :=
  nearCoulomb (cutRadius n) (position x i - a)

/-- A uniform small singular ball estimate on the actual complete R⁶ H¹ domain. -/
theorem near_nuclear_form_bound (n : ℕ) (a : Position) (i : Fin 2) (u : Domain) :
    Integrable (weightedDensity (nearNuclear n a i) u) volume ∧
      (∫ x, weightedDensity (nearNuclear n a i) u x) ≤ nearCoefficient n * ‖u‖ ^ 2 := by
  let K : Position → ℝ := fun x => nearCoulomb (cutRadius n) (x - a)
  have hK : Measurable K := (measurable_nearCoulomb _).comp (measurable_id.sub measurable_const)
  have hK0 (x : Position) : 0 ≤ K x := nearCoulomb_nonneg _ _
  have hcore : ∀ (w : Position → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x => K x * ‖w x‖ ^ 2) volume ∧
        (∫ x, K x * ‖w x‖ ^ 2) ≤ nearCoefficient n * (∫ x, ‖fderiv ℝ w x‖ ^ 2) +
          0 * (∫ x, ‖w x‖ ^ 2) := by
    intro w hw hc
    simpa only [zero_mul, add_zero] using near_smooth_bound n a w hw hc
  have h := form_bound_H1_of_smooth (fun x => K (position x i))
    (hK.comp (position_continuous i).measurable) (fun x => hK0 _)
    (nearCoefficient_nonneg n) (le_refl (0 : ℝ))
    (lift_smooth_bound_electron K hK hK0 (nearCoefficient_nonneg n) hcore i) u
  refine ⟨h.1, ?_⟩
  have hg : Research.HFTwoElectronForms.gradientSquared u ≤ ‖u‖ ^ 2 := by
    rw [Research.HFTwoElectronOperator.formDomain_norm_identity]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hb : (∫ x, weightedDensity (nearNuclear n a i) u x) ≤
      nearCoefficient n * Research.HFTwoElectronForms.gradientSquared u := by
    simpa only [zero_mul, add_zero] using h.2
  exact hb.trans (mul_le_mul_of_nonneg_left hg (nearCoefficient_nonneg n))


def differenceDensity (a b : Position) (i : Fin 2) (u : Domain) (x : Configuration) : ℝ :=
  |nuclearKernel a i x - nuclearKernel b i x| * ‖physical Coord u x‖ ^ 2

/-- The actual six-dimensional absolute potential difference is integrable,
and uniformly small as an H¹ quadratic form when nuclei approach each other. -/
theorem difference_form_bound (n : ℕ) (a b : Position) (i : Fin 2)
    (hab : ‖a - b‖ < cutRadius n / 2) (u : Domain) :
    Integrable (differenceDensity a b i u) volume ∧
      (∫ x, differenceDensity a b i u x) ≤ positionModulus n a b * ‖u‖ ^ 2 := by
  have hnearA := near_nuclear_form_bound n a i u
  have hnearB := near_nuclear_form_bound n b i u
  let d : ℝ := 4 * ‖a - b‖ / cutRadius n ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hmass : Integrable (fun x => ‖physical Coord u x‖ ^ 2) volume :=
    (Lp.memLp (physical Coord u)).integrable_norm_pow (by norm_num)
  have hmajor : Integrable (fun x => weightedDensity (nearNuclear n a i) u x +
      weightedDensity (nearNuclear n b i) u x + d * ‖physical Coord u x‖ ^ 2) volume :=
    (hnearA.1.add hnearB.1).add (hmass.const_mul d)
  have hmK : Measurable (fun x : Configuration => |nuclearKernel a i x - nuclearKernel b i x|) := by
    simpa only [Real.norm_eq_abs] using
      (((nuclear a i).measurable.sub (nuclear b i).measurable).norm :
        Measurable (fun x : Configuration => ‖nuclearKernel a i x - nuclearKernel b i x‖))
  have hm : AEStronglyMeasurable (differenceDensity a b i u) volume :=
    hmK.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (physical Coord u)).norm.pow 2)
  have hpoint (x : Configuration) : differenceDensity a b i u x ≤
      weightedDensity (nearNuclear n a i) u x + weightedDensity (nearNuclear n b i) u x +
        d * ‖physical Coord u x‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (kernel_difference_split (cutRadius_pos n) a b (position x i) hab)
      (sq_nonneg ‖physical Coord u x‖)
    simpa only [differenceDensity, weightedDensity, nearNuclear, nuclearKernel, coulomb,
      add_mul, d] using h
  have hi : Integrable (differenceDensity a b i u) volume := by
    apply hmajor.mono' hm
    apply Filter.Eventually.of_forall
    intro x
    have hnonneg : 0 ≤ differenceDensity a b i u x :=
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    exact hpoint x
  refine ⟨hi, ?_⟩
  have hmassle : (∫ x, ‖physical Coord u x‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← physical_norm_sq_eq_integral]
    rw [Research.HFTwoElectronOperator.formDomain_norm_identity]
    exact le_add_of_nonneg_right (Research.HFTwoElectronForms.gradientSquared_nonneg u)
  calc
    _ ≤ ∫ x, weightedDensity (nearNuclear n a i) u x + weightedDensity (nearNuclear n b i) u x +
        d * ‖physical Coord u x‖ ^ 2 := integral_mono hi hmajor hpoint
    _ = (∫ x, weightedDensity (nearNuclear n a i) u x) +
        (∫ x, weightedDensity (nearNuclear n b i) u x) +
        d * (∫ x, ‖physical Coord u x‖ ^ 2) := by
      rw [integral_add (f := fun x => weightedDensity (nearNuclear n a i) u x +
          weightedDensity (nearNuclear n b i) u x)
          (g := fun x => d * ‖physical Coord u x‖ ^ 2)
          (hnearA.1.add hnearB.1) (hmass.const_mul d),
        integral_add hnearA.1 hnearB.1, integral_const_mul]
    _ ≤ nearCoefficient n * ‖u‖ ^ 2 + nearCoefficient n * ‖u‖ ^ 2 + d * ‖u‖ ^ 2 :=
      add_le_add (add_le_add hnearA.2 hnearB.2) (mul_le_mul_of_nonneg_left hmassle hd)
    _ = _ := by unfold positionModulus; dsimp only [d]; ring

private theorem sqrt_difference_sq_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Real.sqrt s - Real.sqrt t) ^ 2 ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    have h := mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
    nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    have h := mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr (Real.sqrt_le_sqrt hts))
    nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]

/-- A quantitative operator-norm bound for actual R⁶ nuclear multipliers. -/
theorem weightedMap_difference_sq (n : ℕ) (a b : Position) (i : Fin 2)
    (hab : ‖a - b‖ < cutRadius n / 2) (u : Domain) :
    ‖(weightedMap (nuclear a i) - weightedMap (nuclear b i)) u‖ ^ 2 ≤
      positionModulus n a b * ‖u‖ ^ 2 := by
  have hi := difference_form_bound n a b i hab u
  have hleft : Integrable (fun x =>
      ‖(weightedMap (nuclear a i) u - weightedMap (nuclear b i) u) x‖ ^ 2) volume :=
    (Lp.memLp (weightedMap (nuclear a i) u - weightedMap (nuclear b i) u)).integrable_norm_pow
      (by norm_num)
  have hae : ∀ᵐ x ∂volume,
      ‖(weightedMap (nuclear a i) u - weightedMap (nuclear b i) u) x‖ ^ 2 ≤
        differenceDensity a b i u x := by
    filter_upwards [Lp.coeFn_sub (weightedMap (nuclear a i) u) (weightedMap (nuclear b i) u),
      weightedMap_coe (nuclear a i) u, weightedMap_coe (nuclear b i) u] with x hsub ha hb
    simp only [Pi.sub_apply] at hsub
    rw [hsub, ha, hb, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (sqrt_difference_sq_le ((nuclear a i).nonnegative x) ((nuclear b i).nonnegative x))
      (sq_nonneg _)
  rw [ContinuousLinearMap.sub_apply, physical_norm_sq_eq_integral]
  exact (integral_mono_ae hleft hi.1 hae).trans hi.2

theorem weightedMap_difference_bound (n : ℕ) (a b : Position) (i : Fin 2)
    (hab : ‖a - b‖ < cutRadius n / 2) :
    ‖weightedMap (nuclear a i) - weightedMap (nuclear b i)‖ ≤ Real.sqrt (positionModulus n a b) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (positionModulus_nonneg n a b)]
  exact weightedMap_difference_sq n a b i hab u

/-- Every true R⁶ nuclear multiplier is uniformly continuous in nuclear position. -/
theorem weightedMap_uniformContinuous (i : Fin 2) :
    UniformContinuous (fun a : Position => weightedMap (nuclear a i)) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have heps : 0 < ε ^ 2 / 8 := by positivity
  obtain ⟨n, hn⟩ := (nearCoefficient_tendsto_zero.eventually (Iio_mem_nhds heps)).exists
  have hr : 0 < cutRadius n := cutRadius_pos n
  let δ := min (cutRadius n / 2) (ε ^ 2 * cutRadius n ^ 2 / 16)
  have hδ : 0 < δ := lt_min (half_pos (cutRadius_pos n)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro a b hab
  have hd : ‖a - b‖ < δ := by simpa only [dist_eq_norm] using hab
  have hnear : ‖a - b‖ < cutRadius n / 2 := hd.trans_le (min_le_left _ _)
  have hsmall : 4 * ‖a - b‖ / cutRadius n ^ 2 < ε ^ 2 / 4 := by
    apply (div_lt_iff₀ (sq_pos_of_pos (cutRadius_pos n))).mpr
    have h := hd.trans_le (min_le_right _ _)
    nlinarith
  have hmod : positionModulus n a b < ε ^ 2 := by
    change nearCoefficient n < ε ^ 2 / 8 at hn
    unfold positionModulus
    nlinarith [sq_pos_of_pos hε]
  rw [dist_eq_norm]
  exact (weightedMap_difference_bound n a b i hnear).trans_lt ((Real.sqrt_lt' hε).mpr hmod)

theorem weightedMap_continuous (i : Fin 2) :
    Continuous (fun a : Position => weightedMap (nuclear a i)) :=
  (weightedMap_uniformContinuous i).continuous

/-- Actual R⁶ nuclear forms are continuous in the complete form-operator norm. -/
theorem nuclearForm_continuous (i : Fin 2) :
    Continuous (fun a : Position => nuclearForm a i) := by
  have hR : Continuous (fun a : Position => (weightedMap (nuclear a i)).restrictScalars ℝ) :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp (weightedMap_continuous i)
  have h₁ : Continuous (fun a : Position =>
      (innerSL ℝ).comp ((weightedMap (nuclear a i)).restrictScalars ℝ)) :=
    continuous_const.clm_comp hR
  have h₂ : Continuous (fun a : Position =>
      ((innerSL ℝ).comp ((weightedMap (nuclear a i)).restrictScalars ℝ)).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Domain Physical ℝ).continuous.comp h₁
  exact (ContinuousLinearMap.flipₗᵢ ℝ Domain Domain ℝ).continuous.comp (h₂.clm_comp hR)

/-- The true two-electron Coulomb form is jointly continuous in kinetic
parameter, coupling, and every nuclear position in the H¹→H¹* norm. -/
theorem coulombForm_continuous_parameters {N : Type*} [Fintype N] (Z : N → ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (N → Position) => coulombForm p.1.1 p.1.2 Z p.2) := by
  unfold coulombForm
  apply Continuous.add
  · apply Continuous.sub
    · exact (continuous_fst.fst.div_const 2).smul continuous_const
    · apply continuous_finset_sum
      intro j _
      exact continuous_const.smul ((nuclearForm_continuous j.2).comp
        ((continuous_apply j.1).comp continuous_snd))
  · exact continuous_fst.snd.smul continuous_const

end Research.HFTwoElectronContinuity
