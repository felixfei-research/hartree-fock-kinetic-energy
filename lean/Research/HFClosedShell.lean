import Research.HFSpinSymmetry
import Research.HFActualGround

/-!
# Closed-shell structure of the actual unique HF occupied plane

Uniqueness is applied to two genuine spin symmetries of the original complex
HF problem.  No restriction to real, collinear, or closed-shell competitors
is imposed in the minimization.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFClosedShell

open Research.HFSobolev Research.HFCoulombInteraction
  Research.HFNonlinear.CoulombModel Research.HFVirtualSpace
  Research.HFVirtualSpace.GroundReference Research.HFSpinSymmetry
open scoped InnerProductSpace Matrix BigOperators

def closedFrame (w : HFFormExtension.Domain) : SpinFrame :=
  fun p => (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 p.1 • w

theorem frame_closed_of_spin_invariance (F : SpinFrame)
    (hz : spinSign F = mixedFrame F signMatrix)
    (hx : spinSwap F = mixedFrame F swapMatrix) :
    ∃ w : HFFormExtension.Domain, F = closedFrame w := by
  have h01 : F (0, 1) = 0 := by
    have h : -F (0, 1) = F (0, 1) := by
      simpa [spinSign, mixedFrame, signMatrix] using congrFun hz (0, 1)
    have h2 : (2 : ℂ) • F (0, 1) = 0 := by
      calc
        _ = F (0, 1) - (-F (0, 1)) := by module
        _ = 0 := by rw [h, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : F (1, 0) = 0 := by
    have h : F (1, 0) = -F (1, 0) := by
      simpa [spinSign, mixedFrame, signMatrix] using congrFun hz (1, 0)
    have h2 : (2 : ℂ) • F (1, 0) = 0 := by
      calc
        _ = F (1, 0) - (-F (1, 0)) := by module
        _ = 0 := by rw [← h, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hd : F (0, 0) = F (1, 1) := by
    simpa [spinSwap, mixedFrame, swapMatrix] using congrFun hx (0, 1)
  refine ⟨F (0, 0), ?_⟩
  funext p
  rcases p with ⟨i, σ⟩
  fin_cases i <;> fin_cases σ <;> simp [closedFrame, h01, h10, hd]

variable {N : Type*} [Fintype N]

theorem frame_invariant_of_unique_plane
    {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
    (r : GroundReference s Z A) (F₀ F : SpinFrame)
    (hC : r.frameCoefficients F₀ = 1)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S) (hF : F = mixedFrame F₀ S)
    (U : SpinFrame → SpinFrame) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hcoeff : ∀ H, r.frameCoefficients (U H) = M * r.frameCoefficients H)
    (hmix : ∀ H T, U (mixedFrame H T) = mixedFrame (U H) T)
    (hplane : ∃ T : Matrix (Fin 2) (Fin 2) ℂ, U F = mixedFrame F₀ T) :
    U F₀ = mixedFrame F₀ M := by
  obtain ⟨T, hT⟩ := hplane
  have hCF : r.frameCoefficients F = S := by
    rw [hF, r.frameCoefficients_mixed, hC, one_mul]
  have hMT : M * S = T := by
    calc
      M * S = r.frameCoefficients (U F) := by rw [hcoeff, hCF]
      _ = T := by rw [hT, r.frameCoefficients_mixed, hC, one_mul]
  apply mixedFrame_right_injective S hS
  change mixedFrame (U F₀) S = mixedFrame (mixedFrame F₀ M) S
  rw [← hmix, ← hF, hT, mixedFrame_mixed, hMT]

theorem rawFrame_closed_of_unique_minimum
    {s : ℝ} (hs : 0 < s) {Z : N → ℝ} (hZ : ∀ j, 0 ≤ Z j)
    {A : N → HFVirtualSpace.Position} (r : GroundReference s Z A) (G : r.OrthogonalGap)
    (lam : ℝ) (X : Fin 2 → r.SpinVirtual hs hZ G)
    (F : SpinFrame) (hF : occupiedGram F = 1)
    (hunique : ∀ H : SpinFrame, occupiedGram H = 1 →
      frameEnergy (s := s) (Z := Z) (A := A) lam H =
        frameEnergy (s := s) (Z := Z) (A := A) lam F →
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ H = mixedFrame (r.rawFrame hs hZ G X) S) :
    ∃ w : HFFormExtension.Domain, r.rawFrame hs hZ G X = closedFrame w ∧
      physical (Fin 3) w ≠ 0 := by
  obtain ⟨S, hS, hFS⟩ := hunique F hF rfl
  have hz : spinSign (r.rawFrame hs hZ G X) = mixedFrame (r.rawFrame hs hZ G X) signMatrix := by
    apply frame_invariant_of_unique_plane r _ F (r.rawFrame_coefficients hs hZ G X)
      S hS hFS spinSign signMatrix (frameCoefficients_spinSign r) spinSign_mixedFrame
    obtain ⟨T, _, hT⟩ := hunique (spinSign F) ((occupiedGram_spinSign F).trans hF)
      (frameEnergy_spinSign s lam Z A F)
    exact ⟨T, hT⟩
  have hx : spinSwap (r.rawFrame hs hZ G X) = mixedFrame (r.rawFrame hs hZ G X) swapMatrix := by
    apply frame_invariant_of_unique_plane r _ F (r.rawFrame_coefficients hs hZ G X)
      S hS hFS spinSwap swapMatrix (frameCoefficients_spinSwap r) spinSwap_mixedFrame
    obtain ⟨T, _, hT⟩ := hunique (spinSwap F) ((occupiedGram_spinSwap F).trans hF)
      (frameEnergy_spinSwap s lam Z A F)
    exact ⟨T, hT⟩
  obtain ⟨w, hw⟩ := frame_closed_of_spin_invariance _ hz hx
  have hcoef : massOverlap r.orbital w = 1 := by
    have h := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℂ => C 0 0)
      (r.rawFrame_coefficients hs hZ G X)
    rw [hw] at h
    simpa [GroundReference.frameCoefficients, closedFrame] using h
  refine ⟨w, hw, ?_⟩
  intro hzero
  simp only [massOverlap, ContinuousLinearMap.comp_apply, innerSL_apply, hzero,
    inner_zero_right, zero_ne_one] at hcoef

theorem mixedFrame_closed_scalar (w : HFFormExtension.Domain) (c : ℂ) :
    mixedFrame (closedFrame w) (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = closedFrame (c • w) := by
  funext p
  rcases p with ⟨i, σ⟩
  fin_cases i <;> fin_cases σ <;> simp [mixedFrame, closedFrame, Matrix.one_apply]

theorem normalized_closed_frame (w : HFFormExtension.Domain)
    (hw : physical (Fin 3) w ≠ 0) :
    ∃ ψ : HFFormExtension.Domain, HFFormExtension.massSquared ψ = 1 ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℂ, IsUnit D ∧
        closedFrame w = mixedFrame (closedFrame ψ) D := by
  let c : ℝ := ‖physical (Fin 3) w‖
  have hc : 0 < c := norm_pos_iff.mpr hw
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let ψ : HFFormExtension.Domain := (c : ℂ)⁻¹ • w
  have hm : HFFormExtension.massSquared ψ = 1 := by
    change ‖physical (Fin 3) ((c : ℂ)⁻¹ • w)‖ ^ 2 = 1
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    change (c⁻¹ * c) ^ 2 = 1
    rw [inv_mul_cancel₀ hc.ne', one_pow]
  have hD : IsUnit ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    simp [hcc]
  refine ⟨ψ, hm, (c : ℂ) • 1, hD, ?_⟩
  rw [mixedFrame_closed_scalar]
  congr 1
  change w = (c : ℂ) • ((c : ℂ)⁻¹ • w)
  rw [smul_smul, mul_inv_cancel₀ hcc, one_smul]

theorem occupiedGram_closedFrame (w : HFFormExtension.Domain)
    (hw : HFFormExtension.massSquared w = 1) : occupiedGram (closedFrame w) = 1 := by
  have hin : ⟪physical (Fin 3) w, physical (Fin 3) w⟫_ℂ = 1 := by
    apply Complex.ext
    · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (physical (Fin 3) w)).symm.trans hw
    · exact inner_self_im (𝕜 := ℂ) (physical (Fin 3) w)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [occupiedGram, occupiedOrbitals, Matrix.gram_apply, PiLp.inner_apply,
      closedFrame, Matrix.one_apply, Fin.sum_univ_two, hin]

/-- For every actual nonzero nonnegative finite nuclear configuration and
sufficiently small repulsion, the global minimum over all complex spinor
Slaters is attained and every minimizing frame is a unitary mixing of the
two spins of one normalized spatial H¹ orbital. -/
theorem exists_closedShell_global_HF_minimum
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
      ∃ (p : HFDilationVariational.HFState) (ψ : HFFormExtension.Domain),
        HFFormExtension.massSquared ψ = 1 ∧
        (∀ q : HFDilationVariational.HFState,
          HFDilationVariational.hfEnergy Z A s lam p ≤
            HFDilationVariational.hfEnergy Z A s lam q) ∧
        ∀ F : SpinFrame, occupiedGram F = 1 →
          frameEnergy (s := s) (Z := Z) (A := A) lam F =
            HFDilationVariational.hfEnergy Z A s lam p →
          ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S.conjTranspose * S = 1 ∧
            F = mixedFrame (closedFrame ψ) S := by
  let r := actualGround s hs Z hZ A hpos
  let G := HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨lam0, hl0, b, _, _, R, _, hmin⟩ :=
    HFPhysicalMinimum.exists_global_HF_minimum_and_expansion r hs hZ G
  refine ⟨lam0, hl0, ?_⟩
  intro lam hlam hl
  obtain ⟨p, hp, _, huniq⟩ := hmin lam hlam hl
  obtain ⟨F, hF, heF⟩ := HFState_energy_frame (s := s) (Z := Z) (A := A) lam p
  obtain ⟨w, hw, hw0⟩ := rawFrame_closed_of_unique_minimum hs hZ r G lam (b lam) F hF
    (fun H hH heH => huniq H hH (heH.trans heF.symm))
  obtain ⟨ψ, hmψ, D, _, hD⟩ := normalized_closed_frame w hw0
  refine ⟨p, ψ, hmψ, hp, ?_⟩
  intro H hH heH
  obtain ⟨S, _, hS⟩ := huniq H hH heH
  have hHS : H = mixedFrame (closedFrame ψ) (D * S) := by
    rw [hS, hw, hD, mixedFrame_mixed]
  refine ⟨D * S, ?_, hHS⟩
  rw [hHS, occupiedGram_mixedFrame, occupiedGram_closedFrame ψ hmψ, Matrix.mul_one] at hH
  exact hH

end Research.HFClosedShell
