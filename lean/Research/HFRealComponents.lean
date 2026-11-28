import Research.HFCoulombReal

/-!
# Real and imaginary components in the full Coulomb form domain

Continuous real-linear maps commute with distributional derivatives.  This
gives actual real and imaginary parts in H¹ and the exact energy splitting.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFRealComponents

open MeasureTheory
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
  Research.HFCoulombPositivity Research.HFCoulombReal
open scoped InnerProductSpace ContDiff BigOperators

variable (ι : Type*) [Fintype ι]

theorem linear_hasWeakGradient (A : ℂ →L[ℝ] ℂ) (u : FormDomain ι) :
    HasWeakGradient ι (fun x => A (physical ι u x))
      (fun i x => A (gradient ι i u x)) := by
  intro φ hφ hc i
  simp only [← A.map_smul]
  rw [A.integral_comp_comm (partial_test_pairing_integrable ι (physical ι u) ⟨φ, hφ, hc⟩ i),
    A.integral_comp_comm (test_pairing_integrable ι (gradient ι i u) φ hφ.continuous hc),
    distribution_equation ι u φ hφ hc i, map_neg]

def linearDomain (A : ℂ →L[ℝ] ℂ) (u : FormDomain ι) : FormDomain ι :=
  ofWeakGradient ι (fun x => A (physical ι u x)) (fun i x => A (gradient ι i u x))
    (A.comp_memLp (physical ι u)) (fun i => A.comp_memLp (gradient ι i u))
    (linear_hasWeakGradient ι A u)

theorem linearDomain_physical (A : ℂ →L[ℝ] ℂ) (u : FormDomain ι) :
    physical ι (linearDomain ι A u) =ᵐ[volume] fun x => A (physical ι u x) :=
  (A.comp_memLp (physical ι u)).coeFn_toLp

theorem linearDomain_gradient (A : ℂ →L[ℝ] ℂ) (u : FormDomain ι) (i : ι) :
    gradient ι i (linearDomain ι A u) =ᵐ[volume] fun x => A (gradient ι i u x) :=
  (A.comp_memLp (gradient ι i u)).coeFn_toLp

def realProjection : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
def imagProjection : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

def realDomain (u : FormDomain ι) : FormDomain ι := linearDomain ι realProjection u
def imagDomain (u : FormDomain ι) : FormDomain ι := linearDomain ι imagProjection u

theorem realDomain_physical (u : FormDomain ι) :
    physical ι (realDomain ι u) =ᵐ[volume] fun x => ((physical ι u x).re : ℂ) :=
  linearDomain_physical ι realProjection u

theorem imagDomain_physical (u : FormDomain ι) :
    physical ι (imagDomain ι u) =ᵐ[volume] fun x => ((physical ι u x).im : ℂ) :=
  linearDomain_physical ι imagProjection u

theorem realDomain_gradient (u : FormDomain ι) (i : ι) :
    gradient ι i (realDomain ι u) =ᵐ[volume] fun x => ((gradient ι i u x).re : ℂ) :=
  linearDomain_gradient ι realProjection u i

theorem imagDomain_gradient (u : FormDomain ι) (i : ι) :
    gradient ι i (imagDomain ι u) =ᵐ[volume] fun x => ((gradient ι i u x).im : ℂ) :=
  linearDomain_gradient ι imagProjection u i

theorem domain_decomposition (u : FormDomain ι) :
    realDomain ι u + Complex.I • imagDomain ι u = u := by
  apply physical_injective ι
  rw [map_add, map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (physical ι (realDomain ι u))
    (Complex.I • physical ι (imagDomain ι u)),
    Lp.coeFn_smul Complex.I (physical ι (imagDomain ι u)),
    realDomain_physical ι u, imagDomain_physical ι u] with x hadd hsm hr hi
  simp only [hadd, hsm, Pi.add_apply, Pi.smul_apply, hr, hi, smul_eq_mul]
  simpa only [mul_comm] using Complex.re_add_im (physical ι u x)

theorem complex_norm_sq_components (z : ℂ) :
    ‖z‖ ^ 2 = ‖(z.re : ℂ)‖ ^ 2 + ‖(z.im : ℂ)‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, add_zero]

theorem physical_norm_sq_split (u v w : HFSobolev.Physical ι)
    (hv : v =ᵐ[volume] fun x => ((u x).re : ℂ))
    (hw : w =ᵐ[volume] fun x => ((u x).im : ℂ)) :
    ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [physical_norm_sq_eq_integral, physical_norm_sq_eq_integral, physical_norm_sq_eq_integral,
    ← integral_add ((Lp.memLp v).integrable_norm_pow (by norm_num))
      ((Lp.memLp w).integrable_norm_pow (by norm_num))]
  apply integral_congr_ae
  filter_upwards [hv, hw] with x hx hy
  rw [hx, hy, complex_norm_sq_components]

theorem massSquared_split (u : Domain) :
    massSquared u = massSquared (realDomain (Fin 3) u) + massSquared (imagDomain (Fin 3) u) :=
  physical_norm_sq_split (Fin 3) _ _ _ (realDomain_physical (Fin 3) u)
    (imagDomain_physical (Fin 3) u)

theorem gradientSquared_split (u : Domain) :
    gradientSquared u = gradientSquared (realDomain (Fin 3) u) +
      gradientSquared (imagDomain (Fin 3) u) := by
  rw [gradientSquared, gradientSquared, gradientSquared, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact physical_norm_sq_split (Fin 3) _ _ _ (realDomain_gradient (Fin 3) u i)
    (imagDomain_gradient (Fin 3) u i)

theorem nuclearDensity_integral_split (a : HFFormExtension.Position) (u : Domain) :
    (∫ x, nuclearDensity a u x) = (∫ x, nuclearDensity a (realDomain (Fin 3) u) x) +
      ∫ x, nuclearDensity a (imagDomain (Fin 3) u) x := by
  rw [← integral_add (nuclearDensity_integrable a (realDomain (Fin 3) u))
    (nuclearDensity_integrable a (imagDomain (Fin 3) u))]
  apply integral_congr_ae
  filter_upwards [realDomain_physical (Fin 3) u, imagDomain_physical (Fin 3) u] with x hr hi
  simp only [nuclearDensity, hr, hi]
  rw [complex_norm_sq_components]
  ring

theorem coulombForm_split {N : Type*} [Fintype N]
    (s : ℝ) (Z : N → ℝ) (A : N → HFFormExtension.Position) (u : Domain) :
    coulombForm s Z A u u =
      coulombForm s Z A (realDomain (Fin 3) u) (realDomain (Fin 3) u) +
      coulombForm s Z A (imagDomain (Fin 3) u) (imagDomain (Fin 3) u) := by
  simp only [coulombForm_diagonal, gradientSquared_split u, nuclearDensity_integral_split _ u,
    mul_add, Finset.sum_add_distrib]
  ring

end Research.HFRealComponents
