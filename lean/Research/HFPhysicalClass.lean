import Research.HFDilation

/-!
# Dilation of genuine complex spin states and Slater determinants

All orbitals are functions on R^3 with two complex spin components; all
two-electron states are functions on R^6 with four complex spin components.
The finite indices enumerate spins and occupied orbitals, not a truncation
of the spatial Hilbert space.
-/

noncomputable section

namespace Research.HFPhysicalClass

open Research.HFDilation MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace

abbrev Spinor := EuclideanSpace ℂ (Fin 2)
abbrev PairSpin := EuclideanSpace ℂ (Fin 2 × Fin 2)

def exchange (x : Configuration) : Configuration :=
  WithLp.toLp 2 (fun ij => x (ij.1.rev, ij.2))

def spinExchange (v : PairSpin) : PairSpin :=
  WithLp.toLp 2 (fun ij => v (ij.2, ij.1))

def Antisymmetric (u : Configuration → PairSpin) : Prop :=
  (fun x => u (exchange x)) =ᵐ[volume] (fun x => -spinExchange (u x))

theorem exchange_smul (q : ℝ) (x : Configuration) : exchange (q • x) = q • exchange x := by
  ext ij
  simp [exchange]

theorem spinExchange_smul (q : ℝ) (v : PairSpin) :
    spinExchange (q • v) = q • spinExchange v := by
  ext ij
  simp [spinExchange]

theorem Antisymmetric.dilate {u : Configuration → PairSpin} (hu : Antisymmetric u)
    {q : ℝ} (hq : q ≠ 0) : Antisymmetric (dilate q u) := by
  have h := (quasiMeasurePreserving_smul volume hq).ae_eq_comp hu
  filter_upwards [h] with x hx
  have hh := congrArg (fun v : PairSpin => q ^ 3 • v) hx
  simpa only [Function.comp_apply, dilate, exchange_smul, spinExchange_smul, smul_neg]
    using hh

/-- Normalized one-electron dilation in R³. -/
def orbitalDilation (q : ℝ) (φ : Position → Spinor) : Position → Spinor :=
  fun x => Real.sqrt (q ^ 3) • φ (q • x)

def orbitalOverlap (φ χ : Position → Spinor) : ℂ := ∫ x, ⟪φ x, χ x⟫_ℂ

theorem orbitalDilation_memLp {φ : Position → Spinor} (hφ : MemLp φ 2 volume)
    {q : ℝ} (hq : q ≠ 0) : MemLp (orbitalDilation q φ) 2 volume := by
  have h : MemLp (fun x : Position => φ (q • x)) 2 volume := by
    apply MemLp.comp_of_map
    · rw [map_addHaar_smul volume hq]
      exact hφ.smul_measure ENNReal.ofReal_ne_top
    · exact (continuous_const_smul q).measurable.aemeasurable
  exact h.const_smul (Real.sqrt (q ^ 3))

theorem orbitalOverlap_dilation (φ χ : Position → Spinor) {q : ℝ} (hq : 0 < q) :
    orbitalOverlap (orbitalDilation q φ) (orbitalDilation q χ) = orbitalOverlap φ χ := by
  have hq0 : q ≠ 0 := hq.ne'
  unfold orbitalOverlap orbitalDilation
  simp_rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul]
  rw [← sq, Real.sq_sqrt (pow_nonneg hq.le 3), integral_smul,
    integral_comp_smul_of_nonneg volume (fun x => ⟪φ x, χ x⟫_ℂ) q (hR := hq.le)]
  have hd : Module.finrank ℝ Position = 3 := by simp [Position]
  rw [hd, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hq0), one_smul]

/-- The actual normalized wedge, with arbitrary complex, noncollinear spinors. -/
def slater (φ χ : Position → Spinor) (x : Configuration) : PairSpin :=
  WithLp.toLp 2 (fun ij => (Real.sqrt 2 : ℂ)⁻¹ *
    (φ (position x 0) ij.1 * χ (position x 1) ij.2 -
      χ (position x 0) ij.1 * φ (position x 1) ij.2))

theorem slater_dilation (φ χ : Position → Spinor) {q : ℝ} (hq : 0 < q) :
    slater (orbitalDilation q φ) (orbitalDilation q χ) = dilate q (slater φ χ) := by
  funext x
  ext ij
  have hs : (Real.sqrt (q ^ 3) : ℂ) ^ 2 = (q ^ 3 : ℝ) := by
    exact_mod_cast Real.sq_sqrt (pow_nonneg hq.le 3)
  simp only [slater, orbitalDilation, dilate, position_smul,
    PiLp.toLp_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_mul]
  change (Real.sqrt 2 : ℂ)⁻¹ *
    (((Real.sqrt (q ^ 3) : ℂ) * φ (q • position x 0) ij.1) *
        ((Real.sqrt (q ^ 3) : ℂ) * χ (q • position x 1) ij.2) -
      ((Real.sqrt (q ^ 3) : ℂ) * χ (q • position x 0) ij.1) *
        ((Real.sqrt (q ^ 3) : ℂ) * φ (q • position x 1) ij.2)) =
    (q ^ 3 : ℝ) • ((Real.sqrt 2 : ℂ)⁻¹ *
      (φ (q • position x 0) ij.1 * χ (q • position x 1) ij.2 -
        χ (q • position x 0) ij.1 * φ (q • position x 1) ij.2))
  rw [RCLike.real_smul_eq_coe_mul]
  calc
    _ = (Real.sqrt (q ^ 3) : ℂ) ^ 2 * ((Real.sqrt 2 : ℂ)⁻¹ *
      (φ (q • position x 0) ij.1 * χ (q • position x 1) ij.2 -
        χ (q • position x 0) ij.1 * φ (q • position x 1) ij.2)) := by ring
    _ = _ := by rw [hs]; rfl

/-- Slater representatives built from genuinely orthonormal L² spin orbitals. -/
def IsSlater (u : Configuration → PairSpin) : Prop :=
  ∃ φ χ : Position → Spinor, MemLp φ 2 volume ∧ MemLp χ 2 volume ∧
    orbitalOverlap φ φ = 1 ∧ orbitalOverlap χ χ = 1 ∧ orbitalOverlap φ χ = 0 ∧
    u =ᵐ[volume] slater φ χ

theorem IsSlater.dilate {u : Configuration → PairSpin} (hu : IsSlater u)
    {q : ℝ} (hq : 0 < q) : IsSlater (dilate q u) := by
  obtain ⟨φ, χ, hφ, hχ, hnφ, hnχ, ho, heq⟩ := hu
  refine ⟨orbitalDilation q φ, orbitalDilation q χ,
    orbitalDilation_memLp hφ hq.ne', orbitalDilation_memLp hχ hq.ne', ?_, ?_, ?_, ?_⟩
  · simpa only [orbitalOverlap_dilation _ _ hq] using hnφ
  · simpa only [orbitalOverlap_dilation _ _ hq] using hnχ
  · simpa only [orbitalOverlap_dilation _ _ hq] using ho
  · rw [slater_dilation _ _ hq]
    have he := (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp heq
    filter_upwards [he] with x hx
    exact congrArg (fun v : PairSpin => q ^ 3 • v) hx

/-- Dilation is onto the full Slater class, not only a restricted ansatz. -/
theorem isSlater_dilate_iff (u : Configuration → PairSpin) {q : ℝ} (hq : 0 < q) :
    IsSlater (dilate q u) ↔ IsSlater u := by
  refine ⟨fun h => ?_, fun h => h.dilate hq⟩
  have h' := h.dilate (inv_pos.mpr hq)
  simpa only [dilate_inverse u hq.ne'] using h'

end Research.HFPhysicalClass
