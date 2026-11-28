import Research.HFPhysicalMinimum

/-!
# Actual spin symmetries of the full complex HF problem

The two elementary spin transformations preserve the actual physical Gram
matrix and Coulomb energy.  They act on all spatial H¹ components.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFSpinSymmetry

open Research.HFSobolev Research.HFCoulombInteraction
  Research.HFNonlinear.CoulombModel Research.HFVirtualSpace
open Research.HFVirtualSpace.GroundReference
open scoped InnerProductSpace Matrix BigOperators

def spinSign (F : SpinFrame) : SpinFrame :=
  fun p => if p.2 = 0 then F p else -F p

def spinSwap (F : SpinFrame) : SpinFrame :=
  fun p => F (p.1, if p.2 = 0 then 1 else 0)

def signMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem occupiedGram_spinSign (F : SpinFrame) : occupiedGram (spinSign F) = occupiedGram F := by
  ext i j
  simp only [occupiedGram, Matrix.gram_apply, occupiedOrbitals, PiLp.inner_apply,
    Fin.sum_univ_two, spinSign, WithLp.toLp, Fin.isValue]
  simp [map_neg]

theorem occupiedGram_spinSwap (F : SpinFrame) : occupiedGram (spinSwap F) = occupiedGram F := by
  ext i j
  simp only [occupiedGram, Matrix.gram_apply, occupiedOrbitals, PiLp.inner_apply,
    Fin.sum_univ_two, spinSwap, WithLp.toLp, Fin.isValue]
  simp [add_comm]

theorem physicalQuartic_spinSign (F : SpinFrame) :
    physicalQuartic (spinSign F) (spinSign F) (spinSign F) (spinSign F) =
      physicalQuartic F F F F := by
  simp [physicalQuartic_apply, spinSign, Fin.sum_univ_two, map_neg,
    ContinuousLinearMap.neg_apply]

theorem physicalQuartic_spinSwap (F : SpinFrame) :
    physicalQuartic (spinSwap F) (spinSwap F) (spinSwap F) (spinSwap F) =
      physicalQuartic F F F F := by
  simp only [physicalQuartic_apply, Fin.sum_univ_two, spinSwap]
  norm_num
  ring

variable {N : Type*} [Fintype N]

theorem frameEnergy_spinSign (s lam : ℝ) (Z : N → ℝ) (A : N → HFVirtualSpace.Position) (F : SpinFrame) :
    frameEnergy (s := s) (Z := Z) (A := A) lam (spinSign F) =
      frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  rw [frameEnergy, frameEnergy, physicalQuartic_spinSign]
  simp [Fin.sum_univ_two, spinSign, map_neg, ContinuousLinearMap.neg_apply]

theorem frameEnergy_spinSwap (s lam : ℝ) (Z : N → ℝ) (A : N → HFVirtualSpace.Position) (F : SpinFrame) :
    frameEnergy (s := s) (Z := Z) (A := A) lam (spinSwap F) =
      frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  rw [frameEnergy, frameEnergy, physicalQuartic_spinSwap]
  simp only [Fin.sum_univ_two, spinSwap]
  norm_num
  ring

theorem spinSign_mixedFrame (F : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    spinSign (mixedFrame F S) = mixedFrame (spinSign F) S := by
  funext p
  rcases p with ⟨i, σ⟩
  fin_cases σ <;> simp [spinSign, mixedFrame, add_comm]

theorem spinSwap_mixedFrame (F : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    spinSwap (mixedFrame F S) = mixedFrame (spinSwap F) S := rfl

theorem mixedFrame_one (F : SpinFrame) : mixedFrame F 1 = F := by
  funext p
  rcases p with ⟨i, σ⟩
  fin_cases i <;> simp [mixedFrame, Matrix.one_apply]

theorem mixedFrame_mixed (F : SpinFrame) (S T : Matrix (Fin 2) (Fin 2) ℂ) :
    mixedFrame (mixedFrame F S) T = mixedFrame F (S * T) := by
  funext p
  simp only [mixedFrame, Matrix.mul_apply, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
  module

theorem mixedFrame_right_injective (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S) :
    Function.Injective (fun F : SpinFrame => mixedFrame F S) := by
  intro F H h
  have he := congrArg (fun J => mixedFrame J S⁻¹) h
  change mixedFrame (mixedFrame F S) S⁻¹ = mixedFrame (mixedFrame H S) S⁻¹ at he
  rw [mixedFrame_mixed, mixedFrame_mixed,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS),
    mixedFrame_one, mixedFrame_one] at he
  exact he

theorem frameCoefficients_spinSign {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
    (r : GroundReference s Z A) (F : SpinFrame) :
    r.frameCoefficients (spinSign F) = signMatrix * r.frameCoefficients F := by
  ext σ i
  fin_cases σ <;> simp [GroundReference.frameCoefficients, spinSign, signMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem frameCoefficients_spinSwap {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
    (r : GroundReference s Z A) (F : SpinFrame) :
    r.frameCoefficients (spinSwap F) = swapMatrix * r.frameCoefficients F := by
  ext σ i
  fin_cases σ <;> simp [GroundReference.frameCoefficients, spinSwap, swapMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

end Research.HFSpinSymmetry
