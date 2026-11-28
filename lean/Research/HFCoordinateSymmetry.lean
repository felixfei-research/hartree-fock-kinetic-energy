import Research.HFGroundContinuity

/-! # Actual coordinate interchange on the complete Coulomb form domain -/

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoordinateSymmetry

open MeasureTheory Set Filter
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation
open scoped Topology BigOperators ContDiff

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

def coordinateSwap : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

def swap : Position ≃ₗᵢ[ℝ] Position :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ coordinateSwap

theorem swap_involutive (x : Position) : swap (swap x) = x := by
  ext i
  simp [swap, coordinateSwap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  exact congrArg x (Equiv.swap_apply_self 0 1 i)

theorem swap_coordinate (i : Fin 3) :
    swap (coordinate (Fin 3) i) = coordinate (Fin 3) (coordinateSwap i) := by
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [swap, coordinateSwap, coordinate, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', EuclideanSpace.single_apply, Equiv.swap_apply_def]

private theorem testDerivative_comp_swap (φ : Position → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (x : Position) :
    testDerivative (Fin 3) (fun y => φ (swap y)) i x =
      testDerivative (Fin 3) φ (coordinateSwap i) (swap x) := by
  have h := ((hφ.differentiable (by simp)) (swap x)).hasFDerivAt.comp x
    swap.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  dsimp only [Function.comp_def] at h
  unfold testDerivative
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, swap_coordinate]

theorem hasWeakGradient_swap {u : Position → ℂ} {Du : Fin 3 → Position → ℂ}
    (hw : HasWeakGradient (Fin 3) u Du) :
    HasWeakGradient (Fin 3) (fun x => u (swap x)) (fun i x => Du (coordinateSwap i) (swap x)) := by
  intro φ hφ hc i
  let ψ : Position → ℝ := fun y => φ (swap y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp swap.toContinuousLinearEquiv.contDiff
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph swap.toHomeomorph
  have h := hw ψ hψ hcψ (coordinateSwap i)
  have hc (f : Position → ℂ) : (∫ x, f (swap x)) = ∫ x, f x :=
    swap.measurePreserving.integral_comp swap.toHomeomorph.measurableEmbedding f
  have hcomp : (∫ x, testDerivative (Fin 3) ψ (coordinateSwap i) (swap x) • u (swap x)) =
      -∫ x, ψ (swap x) • Du (coordinateSwap i) (swap x) := by
    rw [hc (fun x => testDerivative (Fin 3) ψ (coordinateSwap i) x • u x),
      hc (fun x => ψ x • Du (coordinateSwap i) x), h]
  simpa only [ψ, testDerivative_comp_swap φ hφ, swap_involutive,
    coordinateSwap, Equiv.swap_apply_self] using hcomp

/-- Genuine weak-H¹ coordinate interchange; no classical regularity input. -/
def swapDomain (u : Domain) : Domain :=
  ofWeakGradient (Fin 3) (fun x => physical (Fin 3) u (swap x))
    (fun i x => gradient (Fin 3) (coordinateSwap i) u (swap x))
    ((Lp.memLp (physical (Fin 3) u)).comp_measurePreserving swap.measurePreserving)
    (fun i => (Lp.memLp (gradient (Fin 3) (coordinateSwap i) u)).comp_measurePreserving swap.measurePreserving)
    (hasWeakGradient_swap (formDomain_hasWeakGradient (Fin 3) u))

theorem swapDomain_physical (u : Domain) :
    physical (Fin 3) (swapDomain u) =ᵐ[volume] fun x => physical (Fin 3) u (swap x) := by
  simp only [swapDomain, physical_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem swapDomain_gradient (u : Domain) (i : Fin 3) :
    gradient (Fin 3) i (swapDomain u) =ᵐ[volume]
      fun x => gradient (Fin 3) (coordinateSwap i) u (swap x) := by
  simp only [swapDomain, gradient_ofWeakGradient]
  exact MemLp.coeFn_toLp _

theorem massSquared_swap (u : Domain) : massSquared (swapDomain u) = massSquared u := by
  simp only [massSquared, physical_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖physical (Fin 3) u (swap x)‖ ^ 2 :=
      integral_congr_ae ((swapDomain_physical u).fun_comp (fun z => ‖z‖ ^ 2))
    _ = _ := swap.measurePreserving.integral_comp swap.toHomeomorph.measurableEmbedding
      (fun x : Position => ‖physical (Fin 3) u x‖ ^ 2)

theorem gradientSquared_swap (u : Domain) : gradientSquared (swapDomain u) = gradientSquared u := by
  have hi (i : Fin 3) : ‖gradient (Fin 3) i (swapDomain u)‖ ^ 2 =
      ‖gradient (Fin 3) (coordinateSwap i) u‖ ^ 2 := by
    rw [physical_norm_sq_eq_integral, physical_norm_sq_eq_integral]
    calc
      _ = ∫ x, ‖gradient (Fin 3) (coordinateSwap i) u (swap x)‖ ^ 2 :=
        integral_congr_ae ((swapDomain_gradient u i).fun_comp (fun z => ‖z‖ ^ 2))
      _ = _ := swap.measurePreserving.integral_comp swap.toHomeomorph.measurableEmbedding
        (fun x : Position => ‖gradient (Fin 3) (coordinateSwap i) u x‖ ^ 2)
  simp only [gradientSquared, hi]
  exact Equiv.sum_comp coordinateSwap (fun i => ‖gradient (Fin 3) i u‖ ^ 2)

theorem nuclear_integral_swap (a : Position) (u : Domain) :
    (∫ x, nuclearDensity a (swapDomain u) x) = ∫ x, nuclearDensity (swap a) u x := by
  have hk (x : Position) : HFCoulombForm.coulomb (x - a) =
      HFCoulombForm.coulomb (swap x - swap a) := by
    rw [← map_sub]
    simp only [HFCoulombForm.coulomb, LinearIsometryEquiv.norm_map]
  calc
    _ = ∫ x, nuclearDensity (swap a) u (swap x) := by
      apply integral_congr_ae
      filter_upwards [swapDomain_physical u] with x hx
      simp only [nuclearDensity, hx, hk]
    _ = _ := swap.measurePreserving.integral_comp swap.toHomeomorph.measurableEmbedding _

theorem coulombForm_swap {N : Type*} [Fintype N]
    (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : Domain) :
    coulombForm s Z A (swapDomain u) (swapDomain u) =
      coulombForm s Z (fun j => swap (A j)) u u := by
  simp only [coulombForm_diagonal, gradientSquared_swap, nuclear_integral_swap]

/-- Interchanging the first two physical axes preserves the actual ground
energy. This identifies an isolated trimer aligned with either physical axis. -/
theorem groundEnergy_swap {N : Type*} [Fintype N]
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    groundEnergy s hs Z hZ (fun j => swap (A j)) hpos = groundEnergy s hs Z hZ A hpos := by
  apply le_antisymm
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ A hpos
    have h := groundEnergy_lower_bound s hs Z hZ (fun j => swap (A j)) hpos (swapDomain u)
    rw [massSquared_swap, hm, mul_one, coulombForm_swap] at h
    simpa only [swap_involutive, he] using h
  · obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ (fun j => swap (A j)) hpos
    have h := groundEnergy_lower_bound s hs Z hZ A hpos (swapDomain u)
    rw [massSquared_swap, hm, mul_one, coulombForm_swap, he] at h
    exact h

end Research.HFCoordinateSymmetry
