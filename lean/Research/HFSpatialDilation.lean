import Research.HFSpatialSymmetry
import Research.HFFrameDilation
import Research.HFDomainDilation

/-!
# Spatial symmetry under physical Coulomb dilation

Every physical affine Euclidean symmetry is conjugated by the actual
coordinate dilation.  Its potential identity is required only almost
everywhere, and the induced actions intertwine on the complete Sobolev
domains.  Consequently the same exact and HF minimizers retain every
spatial symmetry after the integer-charge physical scaling.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFSpatialDilation

open MeasureTheory MeasureTheory.Measure Filter
open Research.HFSobolev Research.HFSpatialIsometry Research.HFSpatialCoulomb
open Research.HFDomainDilation Research.HFFrameDilation Research.HFExactPhysicalSpace
open Research.HFDilationVariational Research.HFNonlinear.CoulombModel
open Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
open scoped BigOperators

abbrev Position := Research.HFDilation.Position
abbrev Configuration := Research.HFDilation.Configuration
abbrev OneDomain := Research.HFFormExtension.Domain
abbrev TwoDomain := Research.HFTensorSpectral.TwoDomain
abbrev SpinFrame := Research.HFCoulombInteraction.SpinFrame
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain

/-- Conjugation by a spatial dilation does not change the orthogonal
linear part of an affine isometry. -/
def rescaleIsometry (q : ℝ) (T : Position ≃ᵃⁱ[ℝ] Position) :
    Position ≃ᵃⁱ[ℝ] Position :=
  AffineIsometryEquiv.mk' (fun x => q • T 0 + T.linearIsometryEquiv x)
    T.linearIsometryEquiv 0 (by
      intro x
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, map_zero, add_zero]
      exact add_comm _ _)

theorem rescaleIsometry_apply (q : ℝ) (T : Position ≃ᵃⁱ[ℝ] Position) (x : Position) :
    rescaleIsometry q T x = q • T 0 + T.linearIsometryEquiv x := rfl

theorem rescaleIsometry_smul (q : ℝ) (T : Position ≃ᵃⁱ[ℝ] Position) (x : Position) :
    rescaleIsometry q T (q • x) = q • T x := by
  rw [rescaleIsometry_apply, affine_apply (Fin 3) T x, smul_add, map_smul]

theorem rescaleIsometry_conjugate (q : ℝ) (hq : q ≠ 0)
    (T : Position ≃ᵃⁱ[ℝ] Position) (x : Position) :
    rescaleIsometry q T x = q • T (q⁻¹ • x) := by
  simpa only [smul_smul, mul_inv_cancel₀ hq, one_smul] using
    rescaleIsometry_smul q T (q⁻¹ • x)

theorem pairMap_rescale_smul (q : ℝ) (T : Position ≃ᵃⁱ[ℝ] Position)
    (x : Configuration) :
    pairMap (rescaleIsometry q T) (q • x) = q • pairMap T x := by
  apply configuration_ext
  intro i
  simp only [position_pairMap, Research.HFDilation.position_smul, rescaleIsometry_smul]

variable {N : Type*} [Fintype N]

theorem nuclearPotential_scaling (q k : ℝ) (hq : 0 < q)
    (Z : N → ℝ) (A : N → Position) (x : Position) :
    nuclearPotential (fun j => k * Z j) (fun j => q⁻¹ • A j) x =
      (k * q) * nuclearPotential Z A (q • x) := by
  have hk (a : Position) : ‖x - q⁻¹ • a‖⁻¹ = q * ‖q • x - a‖⁻¹ := by
    have hsub : q • x - a = q • (x - q⁻¹ • a) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg hq.le, mul_inv_rev]
    field_simp
  simp only [nuclearPotential, hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Potential symmetries of the scaled physical geometry correspond to
potential symmetries of the auxiliary geometry, including at the level
of almost-everywhere representatives. -/
theorem preservesPotentialAE_rescale (q k : ℝ) (hq : 0 < q) (hk : k ≠ 0)
    (Z : N → ℝ) (A : N → Position) (T : Position ≃ᵃⁱ[ℝ] Position)
    (hT : PreservesPotentialAE T (fun j => k * Z j) (fun j => q⁻¹ • A j)) :
    PreservesPotentialAE (rescaleIsometry q T) Z A := by
  have hcomp := (quasiMeasurePreserving_smul volume (inv_ne_zero hq.ne')).ae_eq_comp hT
  filter_upwards [hcomp] with x hx
  simp only [Function.comp_apply, nuclearPotential_scaling q k hq Z A,
    smul_smul, mul_inv_cancel₀ hq.ne', one_smul] at hx
  rw [← rescaleIsometry_conjugate q hq.ne' T x] at hx
  exact mul_left_cancel₀ (mul_ne_zero hk hq.ne') hx

theorem oneDilation_intertwine (q : ℝ) (hq : 0 < q)
    (T : Position ≃ᵃⁱ[ℝ] Position) (u : OneDomain) :
    affineDomainEquiv (Fin 3) T (oneDilation q hq u) =
      oneDilation q hq (affineDomainEquiv (Fin 3) (rescaleIsometry q T) u) := by
  apply physical_injective (Fin 3)
  apply Lp.ext
  filter_upwards [affinePullback_physical_ae (Fin 3) T (oneDilation q hq u),
    (affine_measurePreserving (Fin 3) T).quasiMeasurePreserving.ae_eq_comp
      (oneDilation_physical q hq u),
    oneDilation_physical q hq (affineDomainEquiv (Fin 3) (rescaleIsometry q T) u),
    (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
      (affinePullback_physical_ae (Fin 3) (rescaleIsometry q T) u)] with x hout hin hright hbase
  simp only [Function.comp_apply] at hin hbase
  change physical (Fin 3) (affinePullback (Fin 3) T (oneDilation q hq u)) x = _
  rw [hout, hin, hright]
  change (Real.sqrt (q ^ 3) : ℂ) • physical (Fin 3) u (q • T x) =
    (Real.sqrt (q ^ 3) : ℂ) • physical (Fin 3)
      (affinePullback (Fin 3) (rescaleIsometry q T) u) (q • x)
  rw [hbase, rescaleIsometry_smul]

theorem frameDilation_intertwine (q : ℝ) (hq : 0 < q)
    (T : Position ≃ᵃⁱ[ℝ] Position) (F : SpinFrame) :
    frameAction T (frameDilation q hq F) =
      frameDilation q hq (frameAction (rescaleIsometry q T) F) := by
  funext st
  exact oneDilation_intertwine q hq T (F st)

theorem scalarDilation_intertwine (q : ℝ) (hq : 0 < q)
    (T : Position ≃ᵃⁱ[ℝ] Position) (u : TwoDomain) :
    pairDomain T (scalarDilation q hq u) =
      scalarDilation q hq (pairDomain (rescaleIsometry q T) u) := by
  apply physical_injective Coord
  apply Lp.ext
  filter_upwards [pairDomain_physical_ae T (scalarDilation q hq u),
    (affine_measurePreserving Coord (pairMap T)).quasiMeasurePreserving.ae_eq_comp
      (scalarDilate_physical q hq u),
    scalarDilate_physical q hq (pairDomain (rescaleIsometry q T) u),
    (quasiMeasurePreserving_smul volume hq.ne').ae_eq_comp
      (pairDomain_physical_ae (rescaleIsometry q T) u)] with x hout hin hright hbase
  simp only [Function.comp_apply] at hin hbase
  rw [hout]
  change physical Coord (scalarDilate q hq u) (pairMap T x) =
    physical Coord (scalarDilate q hq (pairDomain (rescaleIsometry q T) u)) x
  rw [hin, hright]
  simp only [Research.HFDilation.dilate, hbase, pairMap_rescale_smul]

theorem spinDilation_intertwine (q : ℝ) (hq : 0 < q)
    (T : Position ≃ᵃⁱ[ℝ] Position) (U : SpinDomain) :
    spinAction T (spinDilation q hq U) =
      spinDilation q hq (spinAction (rescaleIsometry q T) U) := by
  funext st
  exact scalarDilation_intertwine q hq T (U st)

theorem preservesPotentialAE_physical {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (Z : N → ℝ) (A : N → Position) (T : Position ≃ᵃⁱ[ℝ] Position)
    (hT : PreservesPotentialAE T (fun j => Z j / lam) (fun j => (lam / s) • A j)) :
    PreservesPotentialAE (rescaleIsometry (s / lam) T) Z A := by
  apply preservesPotentialAE_rescale (s / lam) lam⁻¹ (div_pos hs hlam)
    (inv_ne_zero hlam.ne') Z A T
  simpa only [inv_div, div_eq_mul_inv, inv_mul_cancel₀, inv_inv, mul_inv_rev, mul_comm] using hT

/-- The very same original correlated state, after its normalized
physical dilation, is fixed by every symmetry of the physical potential. -/
theorem exact_symmetry_scaling {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (Z : N → ℝ) (A : N → Position) (p : CorrelatedState)
    (hfix : ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A →
      spinAction T (stateDomain p).val = (stateDomain p).val) :
    ∀ T : Position ≃ᵃⁱ[ℝ] Position,
      PreservesPotentialAE T (fun j => Z j / lam) (fun j => (lam / s) • A j) →
      spinAction T (stateDomain (correlatedDilation (s / lam) (div_pos hs hlam) p)).val =
        (stateDomain (correlatedDilation (s / lam) (div_pos hs hlam) p)).val := by
  intro T hT
  rw [stateDomain_dilation]
  change spinAction T (spinDilation (s / lam) (div_pos hs hlam) (stateDomain p).val) =
    spinDilation (s / lam) (div_pos hs hlam) (stateDomain p).val
  rw [spinDilation_intertwine,
    hfix (rescaleIsometry (s / lam) T) (preservesPotentialAE_physical hs hlam Z A T hT)]

/-- All physical normalized frames at the energy of the dilated HF
minimum inherit every spatial symmetry. No frame, orbital phase, or
occupied-coordinate choice is restricted. -/
theorem HF_symmetry_scaling {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (Z : N → ℝ) (A : N → Position) (p : HFState)
    (hfix : ∀ F : SpinFrame, occupiedGram F = 1 →
      frameEnergy (s := s) (Z := Z) (A := A) lam F = hfEnergy Z A s lam p →
      ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A → frameAction T F = F) :
    ∀ F : SpinFrame, occupiedGram F = 1 →
      frameEnergy (s := 1) (Z := fun j => Z j / lam) (A := fun j => (lam / s) • A j) 1 F =
        hfEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1
          (hfDilation (s / lam) (div_pos hs hlam) p) →
      ∀ T : Position ≃ᵃⁱ[ℝ] Position,
        PreservesPotentialAE T (fun j => Z j / lam) (fun j => (lam / s) • A j) →
          frameAction T F = F := by
  intro F hF heF T hT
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
  have hfixed := hfix F₀ hF₀ haux (rescaleIsometry q T)
    (preservesPotentialAE_physical hs hlam Z A T hT)
  calc
    frameAction T F = frameAction T (frameDilation q hq F₀) := congrArg (frameAction T) hinv.symm
    _ = frameDilation q hq (frameAction (rescaleIsometry q T) F₀) :=
      frameDilation_intertwine q hq T F₀
    _ = frameDilation q hq F₀ := congrArg (frameDilation q hq) hfixed
    _ = F := hinv

end Research.HFSpatialDilation
