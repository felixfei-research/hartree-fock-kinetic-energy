import Research.HFClusterSeparation
import Research.HFGroundContinuity

/-!
# Actual full-H¹ one-electron dilation and ground-energy scaling

The unnormalized spatial dilation is used so that no fractional amplitude
power is needed. Its true L² Jacobian and weak gradient are proved, and the
actual normalized variational minima then yield energy homogeneity.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFOneBodyDilation

open MeasureTheory MeasureTheory.Measure Set Filter
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation
open scoped Topology ENNReal BigOperators ContDiff

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

private theorem memLp_comp_dilate {f : Position → ℂ} (hf : MemLp f 2 volume)
    {q : ℝ} (hq : q ≠ 0) : MemLp (fun x => f (q • x)) 2 volume := by
  apply MemLp.comp_of_map
  · rw [map_addHaar_smul volume hq]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  · exact (continuous_const_smul q).measurable.aemeasurable

private theorem testDerivative_comp_smul (φ : Position → ℝ) (q : ℝ)
    (i : Fin 3) (x : Position) :
    testDerivative (Fin 3) (fun y => φ (q • y)) i x =
      q * testDerivative (Fin 3) φ i (q • x) := by
  simp [testDerivative, fderiv_comp_smul, ContinuousLinearMap.smul_apply]

theorem hasWeakGradient_dilate {u : Position → ℂ} {Du : Fin 3 → Position → ℂ}
    (hw : HasWeakGradient (Fin 3) u Du) {q : ℝ} (hq : q ≠ 0) :
    HasWeakGradient (Fin 3) (fun x => u (q • x)) (fun i x => q • Du i (q • x)) := by
  intro φ hφ hc i
  let ψ : Position → ℝ := fun y => φ (q⁻¹ • y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const_smul q⁻¹)
  have hcψ : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hq)
  have h := hw ψ hψ hcψ i
  have hcomp : (∫ x, testDerivative (Fin 3) ψ i (q • x) • u (q • x)) =
      -∫ x, ψ (q • x) • Du i (q • x) := by
    rw [integral_comp_smul volume (fun y => testDerivative (Fin 3) ψ i y • u y),
      integral_comp_smul volume (fun y => ψ y • Du i y), h, smul_neg]
  have hsimple : q⁻¹ • (∫ x, testDerivative (Fin 3) φ i x • u (q • x)) =
      -∫ x, φ x • Du i (q • x) := by
    simp only [ψ, testDerivative_comp_smul, smul_smul, inv_mul_cancel₀ hq, one_smul] at hcomp
    simpa only [mul_smul, integral_smul] using hcomp
  have hscaled := congrArg (fun z : ℂ => q • z) hsimple
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul, smul_neg] at hscaled
  simpa only [smul_comm (φ _) q, integral_smul] using hscaled

/-- Actual coordinate dilation on every weak H¹ function. -/
def dilate (q : ℝ) (hq : 0 < q) (u : Domain) : Domain :=
  ofWeakGradient (Fin 3) (fun x => physical (Fin 3) u (q • x))
    (fun i x => q • gradient (Fin 3) i u (q • x))
    (memLp_comp_dilate (Lp.memLp (physical (Fin 3) u)) hq.ne')
    (fun i => (memLp_comp_dilate (Lp.memLp (gradient (Fin 3) i u)) hq.ne').const_smul q)
    (hasWeakGradient_dilate (formDomain_hasWeakGradient (Fin 3) u) hq.ne')

theorem dilate_physical (q : ℝ) (hq : 0 < q) (u : Domain) :
    physical (Fin 3) (dilate q hq u) =ᵐ[volume] fun x => physical (Fin 3) u (q • x) := by
  simp only [dilate, physical_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem dilate_gradient (q : ℝ) (hq : 0 < q) (u : Domain) (i : Fin 3) :
    gradient (Fin 3) i (dilate q hq u) =ᵐ[volume] fun x => q • gradient (Fin 3) i u (q • x) := by
  simp only [dilate, gradient_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem massSquared_dilate (q : ℝ) (hq : 0 < q) (u : Domain) :
    massSquared (dilate q hq u) = (q ^ 3)⁻¹ * massSquared u := by
  rw [massSquared, physical_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖physical (Fin 3) u (q • x)‖ ^ 2 :=
      integral_congr_ae ((dilate_physical q hq u).fun_comp (fun z => ‖z‖ ^ 2))
    _ = _ := by
      rw [integral_comp_smul_of_nonneg volume (fun x => ‖physical (Fin 3) u x‖ ^ 2) q (hR := hq.le)]
      have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
      rw [hdim, smul_eq_mul, ← physical_norm_sq_eq_integral]
      rfl

theorem gradientSquared_dilate (q : ℝ) (hq : 0 < q) (u : Domain) :
    gradientSquared (dilate q hq u) = q⁻¹ * gradientSquared u := by
  unfold gradientSquared
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physical_norm_sq_eq_integral, physical_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖q • gradient (Fin 3) i u (q • x)‖ ^ 2 :=
      integral_congr_ae ((dilate_gradient q hq u i).fun_comp (fun z => ‖z‖ ^ 2))
    _ = _ := by
      simp_rw [norm_smul, Real.norm_of_nonneg hq.le, mul_pow]
      rw [integral_const_mul, integral_comp_smul_of_nonneg volume
        (fun x => ‖gradient (Fin 3) i u x‖ ^ 2) q (hR := hq.le)]
      have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
      rw [hdim, smul_eq_mul]
      field_simp [hq.ne']

theorem nuclear_integral_dilate (q : ℝ) (hq : 0 < q) (a : Position) (u : Domain) :
    (∫ x, nuclearDensity a (dilate q hq u) x) =
      (q ^ 2)⁻¹ * ∫ x, nuclearDensity (q • a) u x := by
  have hk (x : Position) : HFCoulombForm.coulomb (x - a) =
      q * HFCoulombForm.coulomb (q • x - q • a) := by
    rw [← smul_sub]
    simp only [HFCoulombForm.coulomb, norm_smul, Real.norm_of_nonneg hq.le, mul_inv_rev]
    calc
      ‖x - a‖⁻¹ = ‖x - a‖⁻¹ * (q * q⁻¹) := by rw [mul_inv_cancel₀ hq.ne', mul_one]
      _ = _ := by ring
  calc
    _ = ∫ x, HFCoulombForm.coulomb (x - a) * ‖physical (Fin 3) u (q • x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [dilate_physical q hq u] with x hx
      simp only [nuclearDensity, hx]
    _ = q * ∫ x, nuclearDensity (q • a) u (q • x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall (fun x => by dsimp only [nuclearDensity]; rw [hk]; ring)
    _ = _ := by
      rw [integral_comp_smul_of_nonneg volume (fun x => nuclearDensity (q • a) u x) q (hR := hq.le)]
      have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
      rw [hdim, smul_eq_mul]
      field_simp [hq.ne']

variable {N : Type*} [Fintype N]

/-- Exact covariance of the full physical one-electron Coulomb form. -/
theorem coulombForm_dilate (q : ℝ) (hq : 0 < q) (s : ℝ)
    (Z : N → ℝ) (A : N → Position) (u : Domain) :
    coulombForm s Z A (dilate q hq u) (dilate q hq u) =
      (q ^ 2)⁻¹ * coulombForm (s * q) Z (fun j => q • A j) u u := by
  simp only [coulombForm_diagonal, gradientSquared_dilate, nuclear_integral_dilate]
  have hsum : (∑ j : N, Z j * ((q ^ 2)⁻¹ * ∫ x, nuclearDensity (q • A j) u x)) =
      (q ^ 2)⁻¹ * ∑ j : N, Z j * ∫ x, nuclearDensity (q • A j) u x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  field_simp [hq.ne']

private theorem groundEnergy_le_scaled (s : ℝ) (hs : 0 < s)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j)
    (q : ℝ) (hq : 0 < q) :
    groundEnergy s hs Z hZ A hpos ≤
      q * groundEnergy (s * q) (mul_pos hs hq) Z hZ (fun j => q • A j) hpos := by
  obtain ⟨u, hm, he⟩ := groundEnergy_minimizer (s * q) (mul_pos hs hq) Z hZ (fun j => q • A j) hpos
  have h := groundEnergy_lower_bound s hs Z hZ A hpos (dilate q hq u)
  rw [massSquared_dilate, hm, mul_one, coulombForm_dilate, he] at h
  have hq3 : 0 < q ^ 3 := pow_pos hq 3
  have hh := mul_le_mul_of_nonneg_right h hq3.le
  have hleft : (groundEnergy s hs Z hZ A hpos * (q ^ 3)⁻¹) * q ^ 3 =
      groundEnergy s hs Z hZ A hpos := by field_simp [hq.ne']
  have hright : ((q ^ 2)⁻¹ * groundEnergy (s * q) (mul_pos hs hq) Z hZ
      (fun j => q • A j) hpos) * q ^ 3 =
      q * groundEnergy (s * q) (mul_pos hs hq) Z hZ (fun j => q • A j) hpos := by
    field_simp [hq.ne']
  rw [hleft, hright] at hh
  exact hh

/-- Actual variational ground-energy dilation, with no explicit atomic
wave function or numerical hydrogen energy assumption. -/
theorem groundEnergy_dilate (s : ℝ) (hs : 0 < s)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j)
    (q : ℝ) (hq : 0 < q) :
    groundEnergy s hs Z hZ A hpos =
      q * groundEnergy (s * q) (mul_pos hs hq) Z hZ (fun j => q • A j) hpos := by
  apply le_antisymm (groundEnergy_le_scaled s hs Z hZ A hpos q hq)
  have h := groundEnergy_le_scaled (s * q) (mul_pos hs hq) Z hZ (fun j => q • A j) hpos
    q⁻¹ (inv_pos.mpr hq)
  simp only [mul_assoc, mul_inv_cancel₀ hq.ne', mul_one, smul_smul,
    inv_mul_cancel₀ hq.ne', one_smul] at h
  have hh := mul_le_mul_of_nonneg_left h hq.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] using hh


/-- The actual one-nucleus ground energy at the origin, with positive charge. -/
def atomicEnergy (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) : ℝ :=
  groundEnergy s hs (fun _ : Fin 1 => Z) (fun _ => hZ.le)
    (fun _ => 0) ⟨0, hZ⟩

theorem atomicEnergy_negative (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) :
    atomicEnergy s hs Z hZ < 0 :=
  HFGroundContinuity.groundEnergy_negative s hs (fun _ : Fin 1 => Z) (fun _ => hZ.le)
    (fun _ => 0) ⟨0, hZ⟩

theorem atomicEnergy_minimizer (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) :
    ∃ u : Domain, massSquared u = 1 ∧
      (s / 2) * gradientSquared u - Z * (∫ x, nuclearDensity 0 u x) = atomicEnergy s hs Z hZ := by
  simpa only [coulombForm_diagonal, Fin.sum_univ_one] using
    groundEnergy_minimizer s hs (fun _ : Fin 1 => Z) (fun _ => hZ.le) (fun _ => 0) ⟨0, hZ⟩

theorem atomicEnergy_lower_bound (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) (u : Domain) :
    atomicEnergy s hs Z hZ * massSquared u ≤
      (s / 2) * gradientSquared u - Z * (∫ x, nuclearDensity 0 u x) := by
  simpa only [coulombForm_diagonal, Fin.sum_univ_one] using
    groundEnergy_lower_bound s hs (fun _ : Fin 1 => Z) (fun _ => hZ.le) (fun _ => 0) ⟨0, hZ⟩ u

/-- Scaling both kinetic and nuclear coefficients scales the actual minimum. -/
theorem atomicEnergy_common_scale (t : ℝ) (ht : 0 < t)
    (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) :
    atomicEnergy (t * s) (mul_pos ht hs) (t * Z) (mul_pos ht hZ) = t * atomicEnergy s hs Z hZ := by
  apply le_antisymm
  · obtain ⟨u, hm, he⟩ := atomicEnergy_minimizer s hs Z hZ
    have h := atomicEnergy_lower_bound (t * s) (mul_pos ht hs) (t * Z) (mul_pos ht hZ) u
    rw [hm, mul_one] at h
    nlinarith
  · obtain ⟨u, hm, he⟩ := atomicEnergy_minimizer (t * s) (mul_pos ht hs) (t * Z) (mul_pos ht hZ)
    have h := atomicEnergy_lower_bound s hs Z hZ u
    rw [hm, mul_one] at h
    have hh := mul_le_mul_of_nonneg_left h ht.le
    nlinarith

/-- The true atomic ground energy scales as Z²/s. The base energy is the
constructed negative variational minimum; its explicit numerical value is
not required anywhere in this identity. -/
theorem atomicEnergy_charge_kinetic_scaling (s : ℝ) (hs : 0 < s) (Z : ℝ) (hZ : 0 < Z) :
    atomicEnergy s hs Z hZ =
      (Z ^ 2 / s) * atomicEnergy 1 (by norm_num) 1 (by norm_num) := by
  have hq : 0 < Z / s := div_pos hZ hs
  have hsq : s * (Z / s) = Z := by field_simp
  have hscale : atomicEnergy s hs Z hZ = (Z / s) * atomicEnergy Z hZ Z hZ := by
    have h := groundEnergy_dilate s hs (fun _ : Fin 1 => Z) (fun _ => hZ.le)
      (fun _ => (0 : Position)) ⟨0, hZ⟩ (Z / s) hq
    simpa only [atomicEnergy, smul_zero, hsq] using h
  have hcommon : atomicEnergy Z hZ Z hZ =
      Z * atomicEnergy 1 (by norm_num) 1 (by norm_num) := by
    simpa only [mul_one] using atomicEnergy_common_scale Z hZ 1 (by norm_num) 1 (by norm_num)
  rw [hscale, hcommon]
  ring

/-- The exact charge-3, charge-2, charge-1 ordering needed for trimer balancing. -/
theorem atomic_charge_3_2_1_order (s : ℝ) (hs : 0 < s) :
    atomicEnergy s hs 3 (by norm_num) < atomicEnergy s hs 2 (by norm_num) ∧
    atomicEnergy s hs 2 (by norm_num) < atomicEnergy s hs 1 (by norm_num) := by
  rw [atomicEnergy_charge_kinetic_scaling s hs 3, atomicEnergy_charge_kinetic_scaling s hs 2,
    atomicEnergy_charge_kinetic_scaling s hs 1]
  norm_num only [show (3 : ℝ) ^ 2 = 9 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num, one_pow]
  have hn := atomicEnergy_negative 1 (by norm_num) 1 (by norm_num)
  exact ⟨mul_lt_mul_of_neg_right ((div_lt_div_iff_of_pos_right hs).mpr (by norm_num : (4 : ℝ) < 9)) hn,
    mul_lt_mul_of_neg_right ((div_lt_div_iff_of_pos_right hs).mpr (by norm_num : (1 : ℝ) < 4)) hn⟩

end Research.HFOneBodyDilation
