import Research.HFMollification
import Research.HFCoulombOperator

/-! # Actual translations on the complete distributional Coulomb form domain -/

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTranslation

open MeasureTheory Set Filter
open Research.HFSobolev
open scoped Topology ENNReal BigOperators ContDiff

variable (ι : Type*) [Fintype ι]

/-- Distributional weak gradients commute with actual Euclidean translation. -/
theorem hasWeakGradient_translate {u : Space ι → ℂ} {Du : ι → Space ι → ℂ}
    (hw : HasWeakGradient ι u Du) (a : Space ι) :
    HasWeakGradient ι (fun x => u (a + x)) (fun i x => Du i (a + x)) := by
  intro φ hφ hc i
  let ψ : Space ι → ℝ := fun y => φ (-a + y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft (-a))
  have hD (y : Space ι) : testDerivative ι ψ i y = testDerivative ι φ i (-a + y) := by
    unfold testDerivative ψ
    rw [fderiv_comp_add_left]
  have hl : (∫ x, testDerivative ι φ i x • u (a + x)) =
      ∫ y, testDerivative ι ψ i y • u y := by
    have h := integral_add_left_eq_self
      (fun y : Space ι => testDerivative ι ψ i y • u y) a (μ := volume)
    simpa only [hD, neg_add_cancel_left] using h
  have hr : (∫ x, φ x • Du i (a + x)) = ∫ y, ψ y • Du i y := by
    have h := integral_add_left_eq_self (fun y : Space ι => ψ y • Du i y) a (μ := volume)
    simpa only [ψ, neg_add_cancel_left] using h
  rw [hl, hr]
  exact hw ψ hψ hcψ i

/-- Translation acts on every actual H¹ function, without extra regularity. -/
def translate (a : Space ι) (u : FormDomain ι) : FormDomain ι :=
  ofWeakGradient ι (fun x => physical ι u (a + x))
    (fun i x => gradient ι i u (a + x))
    ((Lp.memLp (physical ι u)).comp_measurePreserving (measurePreserving_add_left volume a))
    (fun i => (Lp.memLp (gradient ι i u)).comp_measurePreserving (measurePreserving_add_left volume a))
    (hasWeakGradient_translate ι (formDomain_hasWeakGradient ι u) a)

theorem translate_physical_ae (a : Space ι) (u : FormDomain ι) :
    physical ι (translate ι a u) =ᵐ[volume] fun x => physical ι u (a + x) := by
  simp only [translate, physical_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem translate_gradient_ae (a : Space ι) (u : FormDomain ι) (i : ι) :
    gradient ι i (translate ι a u) =ᵐ[volume] fun x => gradient ι i u (a + x) := by
  simp only [translate, gradient_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem translate_physical (a : Space ι) (u : FormDomain ι) :
    physical ι (translate ι a u) = HFMollification.translate ι (physical ι u) a := by
  apply Lp.ext
  exact (translate_physical_ae ι a u).trans (HFMollification.translate_ae ι (physical ι u) a).symm

theorem translate_gradient (a : Space ι) (u : FormDomain ι) (i : ι) :
    gradient ι i (translate ι a u) = HFMollification.translate ι (gradient ι i u) a := by
  apply Lp.ext
  exact (translate_gradient_ae ι a u i).trans (HFMollification.translate_ae ι (gradient ι i u) a).symm

theorem translate_physical_norm (a : Space ι) (u : FormDomain ι) :
    ‖physical ι (translate ι a u)‖ = ‖physical ι u‖ := by
  rw [translate_physical]
  exact Lp.norm_compMeasurePreserving _ _

theorem translate_gradient_norm (a : Space ι) (u : FormDomain ι) (i : ι) :
    ‖gradient ι i (translate ι a u)‖ = ‖gradient ι i u‖ := by
  rw [translate_gradient]
  exact Lp.norm_compMeasurePreserving _ _

theorem translate_norm (a : Space ι) (u : FormDomain ι) : ‖translate ι a u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formDomain_norm_sq, formDomain_norm_sq]
  simp_rw [← physical_norm_sq_eq_integral, translate_physical_norm, translate_gradient_norm]

section Coulomb

open Research.HFFormExtension Research.HFCoulombOperator

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

/-- The exact Coulomb integral covariance for full weak H¹ functions. -/
theorem nuclear_integral_translate (a b : Position) (u : Domain) :
    (∫ x, nuclearDensity b (translate (Fin 3) a u) x) =
      ∫ x, nuclearDensity (a + b) u x := by
  calc
    _ = ∫ x, HFCoulombForm.coulomb (x - b) * ‖physical (Fin 3) u (a + x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [translate_physical_ae (Fin 3) a u] with x hx
      simp only [nuclearDensity, hx]
    _ = _ := by
      have h := integral_add_left_eq_self
        (fun x : Position => nuclearDensity (a + b) u x) a (μ := volume)
      simpa only [nuclearDensity, add_sub_add_left_eq_sub] using h

theorem massSquared_translate (a : Position) (u : Domain) :
    massSquared (translate (Fin 3) a u) = massSquared u := by
  simp only [massSquared, translate_physical_norm]

theorem gradientSquared_translate (a : Position) (u : Domain) :
    gradientSquared (translate (Fin 3) a u) = gradientSquared u := by
  simp only [gradientSquared, translate_gradient_norm]

/-- Translating the wave function is exactly the opposite translation of
all nuclei. Both sides are the genuine full-domain Coulomb energies. -/
theorem coulombForm_translate {N : Type*} [Fintype N]
    (a : Position) (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    coulombForm s Z A (translate (Fin 3) a u) (translate (Fin 3) a u) =
      coulombForm s Z (fun j => a + A j) u u := by
  simp only [coulombForm_diagonal, gradientSquared_translate, nuclear_integral_translate]

end Coulomb
end Research.HFTranslation
