import Research.HFCoulombOperator
import Research.HFCoulombSeparation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Actual negative-energy trial states for every positive finite nuclear system

A genuine smooth compact bump is dilated about one positive nucleus.
The actual three-dimensional kinetic and Coulomb integrals have different
dilation powers; the remaining nonnegative nuclear charges lower the energy.
-/

noncomputable section

namespace Research.HFCoulombTrial

open MeasureTheory MeasureTheory.Measure Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open scoped ENNReal ContDiff

abbrev Position := EuclideanSpace ℝ (Fin 3)

def baseFunction (x : Position) : ℂ := (HFCutoff.unitBump (Fin 3) x : ℝ)

theorem baseFunction_smooth : ContDiff ℝ ∞ baseFunction :=
  Complex.ofRealCLM.contDiff.comp (HFCutoff.unitBump_contDiff (Fin 3))

theorem baseFunction_compact : HasCompactSupport baseFunction :=
  (HFCutoff.unitBump (Fin 3)).hasCompactSupport.comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)

def baseDomain : Domain := ofSmooth (Fin 3) baseFunction baseFunction_smooth baseFunction_compact

theorem baseDomain_ne_zero : baseDomain ≠ 0 := by
  intro hz
  have hae := ofSmooth_physical (Fin 3) baseFunction baseFunction_smooth baseFunction_compact
  change physical (Fin 3) baseDomain =ᵐ[volume] baseFunction at hae
  rw [hz, map_zero] at hae
  have hzero : baseFunction =ᵐ[volume] (fun _ => (0 : ℂ)) :=
    hae.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have heq := eq_of_ae_eq hzero baseFunction_smooth.continuous continuous_zero
  have h0 : baseFunction 0 = 1 := by
    unfold baseFunction
    rw [(HFCutoff.unitBump (Fin 3)).one_of_mem_closedBall (by simp [HFCutoff.unitBump])]
    norm_num
  have := congrFun heq 0
  rw [h0] at this
  norm_num at this

def scaleFunction (q : ℝ) (a : Position) (w : Position → ℂ) (x : Position) : ℂ :=
  w (q • (x - a))

theorem scaleFunction_smooth (q : ℝ) (a : Position) (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (scaleFunction q a w) :=
  hw.comp ((contDiff_const_smul q).comp (contDiff_id.sub contDiff_const))

theorem scaleFunction_compact {q : ℝ} (hq : q ≠ 0) (a : Position) (w : Position → ℂ)
    (hc : HasCompactSupport w) : HasCompactSupport (scaleFunction q a w) :=
  (hc.comp_smul hq).comp_homeomorph (Homeomorph.subRight a)

def scaleDomain (q : ℝ) (hq : 0 < q) (a : Position) (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : Domain :=
  ofSmooth (Fin 3) (scaleFunction q a w) (scaleFunction_smooth q a w hw)
    (scaleFunction_compact hq.ne' a w hc)

theorem scaleFunction_gradient (q : ℝ) (a : Position) (w : Position → ℂ)
    (i : Fin 3) (x : Position) :
    classicalGradient (Fin 3) (scaleFunction q a w) i x =
      q • classicalGradient (Fin 3) w i (q • (x - a)) := by
  have heq : scaleFunction q a w = fun y => (fun z => w (q • z)) (y + (-a)) := by
    ext y
    simp only [scaleFunction, sub_eq_add_neg]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : Position => w (q • z))
    (x := x) (-a)
  have hs := fderiv_comp_smul (𝕜 := ℝ) (f := w) (x := x + (-a)) q
  rw [classicalGradient, heq, hd, hs]
  simp only [ContinuousLinearMap.smul_apply, classicalGradient, sub_eq_add_neg]

theorem scaleDomain_gradientSquared (q : ℝ) (hq : 0 < q) (a : Position)
    (w : Position → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    gradientSquared (scaleDomain q hq a w hw hc) =
      q⁻¹ * gradientSquared (ofSmooth (Fin 3) w hw hc) := by
  rw [scaleDomain, ofSmooth_gradientSquared, ofSmooth_gradientSquared w hw hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [scaleFunction_gradient, norm_smul, Real.norm_of_nonneg hq.le, mul_pow]
  rw [integral_const_mul]
  have hshift : (∫ x : Position, ‖classicalGradient (Fin 3) w i (q • (x - a))‖ ^ 2) =
      ∫ x : Position, ‖classicalGradient (Fin 3) w i (q • x)‖ ^ 2 := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self
      (fun x : Position => ‖classicalGradient (Fin 3) w i (q • x)‖ ^ 2) (-a) (μ := volume)
  rw [hshift, integral_comp_smul_of_nonneg volume
    (fun x => ‖classicalGradient (Fin 3) w i x‖ ^ 2) q (hR := hq.le)]
  have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
  rw [hdim, smul_eq_mul]
  field_simp [hq.ne']

theorem ofSmooth_nuclearIntegral (a : Position) (w : Position → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫ x, nuclearDensity a (ofSmooth (Fin 3) w hw hc) x) =
      ∫ x, HFCoulombForm.coulomb (x - a) * ‖w x‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [ofSmooth_physical (Fin 3) w hw hc] with x hx
  simp only [nuclearDensity, hx]

theorem scaleDomain_nuclearIntegral (q : ℝ) (hq : 0 < q) (a : Position)
    (w : Position → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫ x, nuclearDensity a (scaleDomain q hq a w hw hc) x) =
      (q ^ 2)⁻¹ * ∫ x, nuclearDensity 0 (ofSmooth (Fin 3) w hw hc) x := by
  rw [scaleDomain, ofSmooth_nuclearIntegral, ofSmooth_nuclearIntegral 0 w hw hc]
  simp only [scaleFunction, sub_zero]
  have hshift : (∫ x : Position, HFCoulombForm.coulomb (x - a) * ‖w (q • (x - a))‖ ^ 2) =
      ∫ x : Position, HFCoulombForm.coulomb x * ‖w (q • x)‖ ^ 2 := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self
      (fun x : Position => HFCoulombForm.coulomb x * ‖w (q • x)‖ ^ 2) (-a) (μ := volume)
  rw [hshift]
  have hk (x : Position) : HFCoulombForm.coulomb x = q * HFCoulombForm.coulomb (q • x) := by
    simp only [HFCoulombForm.coulomb, norm_smul, Real.norm_of_nonneg hq.le, mul_inv_rev]
    calc
      ‖x‖⁻¹ = ‖x‖⁻¹ * (q * q⁻¹) := by rw [mul_inv_cancel₀ hq.ne', mul_one]
      _ = _ := by ring
  calc
    _ = q * ∫ x : Position, HFCoulombForm.coulomb (q • x) * ‖w (q • x)‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall (fun x => by dsimp only; rw [← mul_assoc, ← hk x])
    _ = _ := by
      rw [integral_comp_smul_of_nonneg volume
        (fun x : Position => HFCoulombForm.coulomb x * ‖w x‖ ^ 2) q (hR := hq.le)]
      have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
      rw [hdim, smul_eq_mul]
      field_simp [hq.ne']

variable {N : Type*} [Fintype N]

/-- Every finite collection of nonnegative nuclei with at least one positive
charge has a genuine smooth compact trial state of strictly negative energy. -/
theorem exists_negative_trial (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ u : Domain, coulombForm s Z A u u < 0 := by
  classical
  obtain ⟨j, hj⟩ := hpos
  let V := ∫ x, nuclearDensity 0 baseDomain x
  have hV : 0 < V := by
    simpa only [V, nuclearDensity, HFCoulombForm.coulomb,
      HFCoulombInteraction.orbital] using
      HFCoulombSeparation.nuclear_density_pos 0 baseDomain baseDomain_ne_zero
  let T := gradientSquared baseDomain
  have hT : 0 ≤ T := gradientSquared_nonneg _
  let q : ℝ := Z j * V / (s * T + 2)
  have hden : 0 < s * T + 2 := by positivity
  have hq : 0 < q := div_pos (mul_pos hj hV) hden
  let u := scaleDomain q hq (A j) baseFunction baseFunction_smooth baseFunction_compact
  refine ⟨u, ?_⟩
  have hnorm : q * (s * T + 2) = Z j * V := by
    dsimp only [q]
    field_simp [hden.ne']
  have hsmall : (s / 2) * q * T - Z j * V < 0 := by
    nlinarith only [hnorm, hq, mul_nonneg hs.le hT, mul_nonneg hq.le (mul_nonneg hs.le hT)]
  have hneg : (s / 2) * (q⁻¹ * T) - Z j * ((q ^ 2)⁻¹ * V) < 0 := by
    have heq : (s / 2) * (q⁻¹ * T) - Z j * ((q ^ 2)⁻¹ * V) =
        (q ^ 2)⁻¹ * ((s / 2) * q * T - Z j * V) := by
      field_simp [hq.ne']
    rw [heq]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_pos hq)) hsmall
  have hsum : Z j * (∫ x, nuclearDensity (A j) u x) ≤
      ∑ k, Z k * ∫ x, nuclearDensity (A k) u x := by
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hZ k)
      (integral_nonneg (nuclearDensity_nonneg (A k) u))) (Finset.mem_univ j)
  rw [coulombForm_diagonal]
  apply lt_of_le_of_lt (sub_le_sub_left hsum _) ?_
  simpa only [u, scaleDomain_gradientSquared, scaleDomain_nuclearIntegral, baseDomain, T, V] using hneg

theorem exists_negative_normalized_trial (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ u : Domain, massSquared u = 1 ∧ coulombForm s Z A u u < 0 := by
  obtain ⟨u, hu⟩ := exists_negative_trial s hs Z hZ A hpos
  have hz : coulombForm s Z A (0 : Domain) 0 = 0 := by
    rw [(coulombForm s Z A).map_zero]
    rfl
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, hz] at hu
    exact (lt_irrefl 0) hu
  have hp0 : physical (Fin 3) u ≠ 0 := by
    intro h
    apply hu0
    exact physical_injective (Fin 3) (by simpa only [map_zero] using h)
  have hn : 0 < ‖physical (Fin 3) u‖ := norm_pos_iff.mpr hp0
  let c : ℝ := ‖physical (Fin 3) u‖⁻¹
  have hc : 0 < c := inv_pos.mpr hn
  refine ⟨c • u, ?_, ?_⟩
  · have hp : physical (Fin 3) (c • u) = c • physical (Fin 3) u :=
      ((physical (Fin 3)).restrictScalars ℝ).map_smul c u
    rw [massSquared, hp, norm_smul, Real.norm_of_nonneg hc.le]
    dsimp only [c]
    rw [inv_mul_cancel₀ hn.ne', one_pow]
  · rw [(coulombForm s Z A).map_smul c u, ContinuousLinearMap.smul_apply,
      (coulombForm s Z A u).map_smul c u]
    simp only [smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hu)

end Research.HFCoulombTrial
