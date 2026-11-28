import Research.HFOneBodyDilation
import Research.HFClosedShell

/-!
# Physical dilation of every complex occupied frame

The normalized one-electron map acts on the complete weak H¹ space. It is
an actual complex-linear bijection, preserves the physical Gram matrix, and
transports full Coulomb frame energies and the unrestricted occupied-plane
classification to standard physical coefficients.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFFrameDilation

open MeasureTheory MeasureTheory.Measure Filter Research.HFSobolev Research.HFWedgeDomain
open Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
open Research.HFNonlinear.CoulombModel Research.HFSlaterEnergy
open Research.HFDilationVariational Research.HFClosedShell
open scoped InnerProductSpace BigOperators

abbrev OneDomain := Research.HFFormExtension.Domain
abbrev Position := Research.HFVirtualSpace.Position
abbrev SpinFrame := Research.HFCoulombInteraction.SpinFrame

def oneDilate (q : ℝ) (hq : 0 < q) (u : OneDomain) : OneDomain :=
  (Real.sqrt (q ^ 3) : ℂ) • HFOneBodyDilation.dilate q hq u

theorem oneDilate_physical (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    physical (Fin 3) (oneDilate q hq u) =ᵐ[volume]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • physical (Fin 3) u (q • x) := by
  simp only [oneDilate, map_smul]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (q ^ 3) : ℂ)
      (physical (Fin 3) (HFOneBodyDilation.dilate q hq u)),
    HFOneBodyDilation.dilate_physical q hq u] with x hx hu
  simpa only [Pi.smul_apply, hu] using hx

def oneLinear (q : ℝ) (hq : 0 < q) : OneDomain →ₗ[ℂ] OneDomain where
  toFun := oneDilate q hq
  map_add' u v := by
    apply physical_injective (Fin 3)
    rw [map_add]
    apply Lp.ext
    filter_upwards [oneDilate_physical q hq (u + v), oneDilate_physical q hq u,
      oneDilate_physical q hq v,
      Lp.coeFn_add (physical (Fin 3) (oneDilate q hq u)) (physical (Fin 3) (oneDilate q hq v)),
      (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
        (Lp.coeFn_add (physical (Fin 3) u) (physical (Fin 3) v))] with x huv hu hv hout hin
    simp only [Function.comp_apply, Pi.add_apply] at hin
    simp only [huv, hout, Pi.add_apply, hu, hv, map_add]
    rw [hin]
    exact smul_add _ _ _
  map_smul' c u := by
    apply physical_injective (Fin 3)
    rw [map_smul]
    apply Lp.ext
    filter_upwards [oneDilate_physical q hq (c • u), oneDilate_physical q hq u,
      Lp.coeFn_smul c (physical (Fin 3) (oneDilate q hq u)),
      (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
        (Lp.coeFn_smul c (physical (Fin 3) u))] with x hcu hu hout hin
    simp only [Function.comp_apply, Pi.smul_apply] at hin
    simp only [hcu, hout, Pi.smul_apply, hu, map_smul, RingHom.id_apply]
    rw [hin]
    exact smul_comm _ _ _

theorem oneLinear_mass (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    HFFormExtension.massSquared (oneLinear q hq u) = HFFormExtension.massSquared u := by
  change ‖physical (Fin 3) ((Real.sqrt (q ^ 3) : ℂ) • HFOneBodyDilation.dilate q hq u)‖ ^ 2 = _
  rw [map_smul, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg hq.le 3)]
  change q ^ 3 * HFFormExtension.massSquared (HFOneBodyDilation.dilate q hq u) = _
  rw [HFOneBodyDilation.massSquared_dilate, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 hq.ne'), one_mul]

theorem oneLinear_inverse (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    oneLinear q⁻¹ (inv_pos.mpr hq) (oneLinear q hq u) = u := by
  apply physical_injective (Fin 3)
  apply Lp.ext
  have hamp : Real.sqrt (q ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hq 3)).ne'
  filter_upwards [oneDilate_physical q⁻¹ (inv_pos.mpr hq) (oneLinear q hq u),
    (quasiMeasurePreserving_smul volume (inv_ne_zero hq.ne')).ae_eq_comp
      (oneDilate_physical q hq u)] with x hout hin
  change physical (Fin 3) (oneDilate q⁻¹ (inv_pos.mpr hq) (oneLinear q hq u)) x = physical (Fin 3) u x
  simp only [Function.comp_apply] at hin
  change physical (Fin 3) (oneLinear q hq u) (q⁻¹ • x) = _ at hin
  rw [hout, hin]
  simp only [smul_smul, mul_inv_cancel₀ hq.ne', one_smul, inv_pow, Real.sqrt_inv,
    Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hamp)]

def oneDilation (q : ℝ) (hq : 0 < q) : OneDomain ≃ₗ[ℂ] OneDomain where
  toLinearMap := oneLinear q hq
  invFun := oneLinear q⁻¹ (inv_pos.mpr hq)
  left_inv := oneLinear_inverse q hq
  right_inv u := by
    simpa only [inv_inv] using oneLinear_inverse q⁻¹ (inv_pos.mpr hq) u

theorem oneDilation_physical (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    physical (Fin 3) (oneDilation q hq u) =ᵐ[volume]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • physical (Fin 3) u (q • x) :=
  oneDilate_physical q hq u

theorem oneDilation_mass (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    HFFormExtension.massSquared (oneDilation q hq u) = HFFormExtension.massSquared u :=
  oneLinear_mass q hq u

theorem oneDilation_norm (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    ‖physical (Fin 3) (oneDilation q hq u)‖ = ‖physical (Fin 3) u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (oneDilation_mass q hq u)

theorem oneDilation_inner (q : ℝ) (hq : 0 < q) (u v : OneDomain) :
    ⟪physical (Fin 3) (oneDilation q hq u), physical (Fin 3) (oneDilation q hq v)⟫_ℂ =
      ⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub, oneDilation_norm]

def frameDilation (q : ℝ) (hq : 0 < q) (F : SpinFrame) : SpinFrame :=
  fun i => oneDilation q hq (F i)

theorem frameDilation_inverse (q : ℝ) (hq : 0 < q) (F : SpinFrame) :
    frameDilation q⁻¹ (inv_pos.mpr hq) (frameDilation q hq F) = F := by
  funext i
  exact oneLinear_inverse q hq (F i)

theorem frameDilation_mixed (q : ℝ) (hq : 0 < q) (F : SpinFrame)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    frameDilation q hq (mixedFrame F S) = mixedFrame (frameDilation q hq F) S := by
  funext i
  simp only [frameDilation, mixedFrame, map_add, map_smul]

theorem frameDilation_closed (q : ℝ) (hq : 0 < q) (u : OneDomain) :
    frameDilation q hq (closedFrame u) = closedFrame (oneDilation q hq u) := by
  funext i
  simp only [frameDilation, closedFrame, map_smul]

theorem frameDilation_gram (q : ℝ) (hq : 0 < q) (F : SpinFrame) :
    occupiedGram (frameDilation q hq F) = occupiedGram F := by
  ext i k
  simp only [occupiedGram, Matrix.gram_apply, occupiedOrbitals, PiLp.inner_apply,
    frameDilation, PiLp.toLp_apply, oneDilation_inner]

theorem orbitalRepresentative_dilation (q : ℝ) (hq : 0 < q) (f : Fin 2 → OneDomain) :
    orbitalRepresentative (fun i => oneDilation q hq (f i)) =ᵐ[volume]
      HFPhysicalClass.orbitalDilation q (orbitalRepresentative f) := by
  filter_upwards [ae_all_iff.mpr (fun i => oneDilation_physical q hq (f i))] with x hx
  apply PiLp.ext
  intro i
  change physical (Fin 3) (oneDilation q hq (f i)) x =
    (Real.sqrt (q ^ 3) • orbitalRepresentative f (q • x)) i
  rw [hx i]
  simp only [orbitalRepresentative, PiLp.toLp_apply, PiLp.smul_apply, Complex.coe_smul]

def frameState (F : SpinFrame) (hF : occupiedGram F = 1) : HFState :=
  stateOfOrthonormalPair (fun σ => F (0, σ)) (fun σ => F (1, σ))
    ((occupiedGram_eq_one_iff F).mp hF)

variable {N : Type*} [Fintype N]

theorem frameState_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (F : SpinFrame) (hF : occupiedGram F = 1) :
    hfEnergy Z A s lam (frameState F hF) = frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  exact (stateOfOrthonormalPair_energy s lam Z A _ _ _).trans
    (frameEnergy_eq_orbitalEnergy lam F).symm

/-- Original weak gradients are respected when two admissible HF states
represent the same actual wavefunction. -/
theorem hfEnergy_congr_ae (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (u v : HFState) (h : u.val.1 =ᵐ[volume] v.val.1) :
    hfEnergy Z A s lam u = hfEnergy Z A s lam v := by
  have hu : Research.HFDilation.WeakH1 u.val.1 v.val.2 := weakH1_congr v.property.1.1 h.symm
  have hk := u.property.1.1.kinetic_unique hu
  change Research.HFDilation.coulombEnergy Z A s lam u.val.1 u.val.2 =
    Research.HFDilation.coulombEnergy Z A s lam v.val.1 v.val.2
  calc
    _ = Research.HFDilation.coulombEnergy Z A s lam u.val.1 v.val.2 := by
      simp only [Research.HFDilation.coulombEnergy, hk]
    _ = _ := coulombEnergy_ae_congr s lam Z A v.val.2 h

theorem frameState_dilation_ae (q : ℝ) (hq : 0 < q) (F : SpinFrame) (hF : occupiedGram F = 1) :
    (frameState (frameDilation q hq F) ((frameDilation_gram q hq F).trans hF)).val.1 =ᵐ[volume]
      (hfDilation q hq (frameState F hF)).val.1 := by
  change HFPhysicalClass.slater (orbitalRepresentative (fun σ => oneDilation q hq (F (0, σ))))
      (orbitalRepresentative (fun σ => oneDilation q hq (F (1, σ)))) =ᵐ[volume]
    Research.HFDilation.dilate q (HFPhysicalClass.slater
      (orbitalRepresentative (fun σ => F (0, σ))) (orbitalRepresentative (fun σ => F (1, σ))))
  rw [← HFPhysicalClass.slater_dilation _ _ hq]
  exact HFWedgeDomain.slater_congr_ae
    (orbitalRepresentative_dilation q hq _) (orbitalRepresentative_dilation q hq _)

/-- The complete actual HF frame energy has exactly the physical dilation
factor, for every normalized arbitrary complex occupied frame. -/
theorem frameEnergy_physical_scaling {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (Z : N → ℝ) (A : N → Position) (F : SpinFrame) (hF : occupiedGram F = 1) :
    frameEnergy (s := 1) (Z := fun j => Z j / lam) (A := fun j => (lam / s) • A j) 1
        (frameDilation (s / lam) (div_pos hs hlam) F) =
      (s / lam ^ 2) * frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  let q := s / lam
  have hq : 0 < q := div_pos hs hlam
  let u := frameState F hF
  let v := frameState (frameDilation q hq F) ((frameDilation_gram q hq F).trans hF)
  calc
    _ = hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1 v :=
      (frameState_energy 1 1 _ _ _ _).symm
    _ = hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1 (hfDilation q hq u) :=
      hfEnergy_congr_ae 1 1 _ _ v (hfDilation q hq u) (frameState_dilation_ae q hq F hF)
    _ = (s / lam ^ 2) * hfEnergy Z A s lam u :=
      Research.HFDilation.physical_energy_scaling Z A u.val.1 u.val.2 hs hlam
    _ = _ := congrArg (fun z : ℝ => (s / lam ^ 2) * z) (frameState_energy s lam Z A F hF)

/-- Every normalized physical minimizing frame pulls back to an actual
auxiliary minimizing frame. Its unique closed-shell occupied plane is
therefore transported with the very same HF state and the same U(2) freedom. -/
theorem closedShell_classification_scaling {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (Z : N → ℝ) (A : N → Position) (p : HFState) (ψ : OneDomain)
    (hunique : ∀ F : SpinFrame, occupiedGram F = 1 →
      frameEnergy (s := s) (Z := Z) (A := A) lam F = hfEnergy Z A s lam p →
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S.conjTranspose * S = 1 ∧
        F = mixedFrame (closedFrame ψ) S) :
    ∀ F : SpinFrame, occupiedGram F = 1 →
      frameEnergy (s := 1) (Z := fun j => Z j / lam) (A := fun j => (lam / s) • A j) 1 F =
        hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1
          (hfDilation (s / lam) (div_pos hs hlam) p) →
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S.conjTranspose * S = 1 ∧
        F = mixedFrame (closedFrame (oneDilation (s / lam) (div_pos hs hlam) ψ)) S := by
  intro F hF heF
  let q : ℝ := s / lam
  have hq : 0 < q := div_pos hs hlam
  let F₀ := frameDilation q⁻¹ (inv_pos.mpr hq) F
  have hF₀ : occupiedGram F₀ = 1 := (frameDilation_gram q⁻¹ (inv_pos.mpr hq) F).trans hF
  have hinv : frameDilation q hq F₀ = F := by
    funext i
    exact (oneDilation q hq).apply_symm_apply (F i)
  have hscaled := frameEnergy_physical_scaling hs hlam Z A F₀ hF₀
  change frameEnergy (s := 1) (Z := fun j => Z j / lam) (A := fun j => (lam / s) • A j) 1
    (frameDilation q hq F₀) = _ at hscaled
  rw [hinv, heF] at hscaled
  have hp : hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1
      (hfDilation (s / lam) (div_pos hs hlam) p) = (s / lam ^ 2) * hfEnergy Z A s lam p :=
    Research.HFDilation.physical_energy_scaling Z A p.val.1 p.val.2 hs hlam
  have haux : frameEnergy (s := s) (Z := Z) (A := A) lam F₀ = hfEnergy Z A s lam p :=
    (mul_left_cancel₀ (div_pos hs (pow_pos hlam 2)).ne') (hscaled.symm.trans hp)
  obtain ⟨S, hS, hframe⟩ := hunique F₀ hF₀ haux
  refine ⟨S, hS, ?_⟩
  calc
    F = frameDilation q hq F₀ := hinv.symm
    _ = frameDilation q hq (mixedFrame (closedFrame ψ) S) := congrArg (frameDilation q hq) hframe
    _ = _ := by rw [frameDilation_mixed, frameDilation_closed]

end Research.HFFrameDilation
