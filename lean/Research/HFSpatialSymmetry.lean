import Research.HFSpatialCoulomb
import Research.HFBalancedProfiles
import Research.HFClosedShell

/-!
# Preservation of every actual spatial Coulomb symmetry

The underlying maps are the proved full-domain Euclidean pullbacks.
Positivity fixes the one-body reference vector, and its nonzero overlap
fixes the phase of every exact ground vector. HF occupied planes are
invariant under the same unrestricted class of spatial isometries.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFSpatialSymmetry

open MeasureTheory
open Research.HFSobolev Research.HFSpatialIsometry Research.HFSpatialCoulomb
open Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
open Research.HFExactPhysicalSpace Research.HFExactMinimum Research.HFExactProtection
open scoped Topology InnerProductSpace BigOperators

abbrev Position := Research.HFSpatialCoulomb.Position
abbrev Domain := Research.HFFormExtension.Domain
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}

theorem nonnegative_affine (T : Position ≃ᵃⁱ[ℝ] Position) (u : Domain)
    (hu : Research.HFCoulombReal.Nonnegative u) :
    Research.HFCoulombReal.Nonnegative (affineDomainEquiv (Fin 3) T u) := by
  filter_upwards [affinePullback_physical_ae (Fin 3) T u,
    (affine_measurePreserving (Fin 3) T).quasiMeasurePreserving.ae hu] with x hx hp
  change (physical (Fin 3) (affinePullback (Fin 3) T u) x).im = 0 ∧
    0 ≤ (physical (Fin 3) (affinePullback (Fin 3) T u) x).re
  rwa [hx]

/-- Every normalized reference on the actual simple Coulomb ground line,
with any initial complex phase, is fixed as a vector by every spatial
isometry preserving the physical potential. -/
theorem groundReference_fixed (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (r : GroundReference s Z A) (T : Position ≃ᵃⁱ[ℝ] Position) (hT : PreservesPotentialAE T Z A) :
    affineDomainEquiv (Fin 3) T r.orbital = r.orbital := by
  let ψ := Research.HFDiamagnetic.modulusDomain (Fin 3) r.orbital
  have hψn : Research.HFCoulombReal.Nonnegative ψ :=
    Research.HFDiamagnetic.modulusDomain_nonnegative (Fin 3) r.orbital
  let rp : GroundReference s Z A := {
    orbital := ψ
    energy := r.energy
    energy_neg := r.energy_neg
    normalized := (Research.HFCoulombPositivity.modulus_massSquared r.orbital).trans r.normalized
    equation := Research.HFCoulombSimplicity.modulus_weak_eigenstate s r.energy hs.le Z A
      r.lower r.orbital r.equation
    lower := r.lower }
  have hmin : Research.HFCoulombOperator.coulombForm s Z A
      (affineDomainEquiv (Fin 3) T rp.orbital) (affineDomainEquiv (Fin 3) T rp.orbital) =
      rp.energy * Research.HFFormExtension.massSquared (affineDomainEquiv (Fin 3) T rp.orbital) := by
    rw [oneCoulombForm_invariant_ae T s Z A hT, massSquared_affine]
    have h := rp.equation rp.orbital
    rwa [Research.HFCoulombOperator.massForm_diagonal] at h
  have hw := Research.HFCoulombSimplicity.weak_eigenstate_of_minimal s rp.energy Z A rp.lower _ hmin
  obtain ⟨c, hc⟩ := Research.HFActualGround.groundReference_isSimple hs hZ rp _ hw
  have hn : ‖physical (Fin 3) rp.orbital‖ ^ 2 = 1 := rp.normalized
  have hcn := massSquared_affine T rp.orbital
  rw [hc] at hcn
  change ‖physical (Fin 3) (c • rp.orbital)‖ ^ 2 = ‖physical (Fin 3) rp.orbital‖ ^ 2 at hcn
  rw [map_smul, norm_smul, mul_pow, hn, mul_one] at hcn
  have hp := Research.HFBalancedProfiles.nonnegative_overlap rp.orbital
    (affineDomainEquiv (Fin 3) T rp.orbital) hψn (nonnegative_affine T rp.orbital hψn)
  have hov : massOverlap rp.orbital (affineDomainEquiv (Fin 3) T rp.orbital) = c := by
    change ⟪physical (Fin 3) rp.orbital, physical (Fin 3) (affineDomainEquiv (Fin 3) T rp.orbital)⟫_ℂ = c
    rw [hc, map_smul, inner_smul_right, rp.physical_inner_self, mul_one]
  rw [hov] at hp
  have hcc : c.re * c.re + c.im * c.im = 1 := by
    simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using hcn
  have hc1 : c = 1 := by
    apply Complex.ext
    · change c.re = 1
      nlinarith [hp.1, hp.2]
    · exact hp.1
  have hfix : affineDomainEquiv (Fin 3) T rp.orbital = rp.orbital := by
    rw [hc, hc1, one_smul]
  obtain ⟨d, hd⟩ := Research.HFActualGround.groundReference_isSimple hs hZ rp r.orbital r.equation
  rw [hd, map_smul, hfix]

/-- Spatial symmetry fixes the actual exact ground vector, not only its
complex line; the actual reference overlap removes the possible phase. -/
theorem exact_minimum_fixed (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (r : GroundReference s Z A) (G : r.OrthogonalGap) {lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam * HFExactMinimum.referenceInteraction r < G.value)
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (B : SpinDomain)
    (hline : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam q =
        Research.HFDilationVariational.correlatedEnergy Z A s lam p →
      ∃ a : ℂ, a ≠ 0 ∧ (stateDomain q).val = a • B)
    (T : Position ≃ᵃⁱ[ℝ] Position) (hT : PreservesPotentialAE T Z A) :
    spinAction T (stateDomain p).val = (stateDomain p).val := by
  obtain ⟨c, hc⟩ := symmetry_preserves_minimum_line lam (spinAction T)
    (spinAction_fermionic T) (spinAction_mass T) (spinAction_energy_ae T s lam Z A hT) p B hline
  have hΩ := spinAction_ground T r (groundReference_fixed hs hZ r T hT)
  have hov := minimum_ground_overlap_ne_zero r G hlam hsmall p hmin
  have hi := spinAction_inner T (groundSpin r) (stateDomain p).val
  rw [hΩ, hc, map_smul, inner_smul_right] at hi
  have hc1 : c = 1 := mul_right_cancel₀ hov (hi.trans (one_mul _).symm)
  rw [hc, hc1, one_smul]

theorem protected_minimum_fixed (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (r : GroundReference s Z A) (G : r.OrthogonalGap) {lam E gap : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam * HFExactMinimum.referenceInteraction r < G.value)
    (p : ProtectedMinimum s lam E gap Z A) (T : Position ≃ᵃⁱ[ℝ] Position)
    (hT : PreservesPotentialAE T Z A) :
    spinAction T (stateDomain p.state).val = (stateDomain p.state).val := by
  apply exact_minimum_fixed hs hZ r G hlam hsmall p.state
    (fun q => p.value.trans_le (p.lower q)) (stateDomain p.state).val _ T hT
  intro q hq
  obtain ⟨c, hc, he⟩ := p.unique q (hq.trans p.value)
  refine ⟨c, ?_, he⟩
  intro hz
  simp only [hz, norm_zero, zero_ne_one] at hc

/-- A single coupling cap works for every actual global exact minimum and
for every spatial isometry preserving the original Coulomb potential. -/
theorem exists_exact_symmetry_cap (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
      ∀ p : Research.HFDilationVariational.CorrelatedState,
        (∀ q : Research.HFDilationVariational.CorrelatedState,
          Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
            Research.HFDilationVariational.correlatedEnergy Z A s lam q) →
        ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A →
          spinAction T (stateDomain p).val = (stateDomain p).val := by
  let r := actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨lam1, hlam1, b, _, _, _, _, _, hglobal⟩ :=
    HFExactMinimum.exists_global_exact_minimum_and_expansion r hs hZ G
  have hcap : 0 < G.value / (4 * (HFExactMinimum.referenceInteraction r + 1)) := by
    have hJ := HFExactProtection.referenceInteraction_nonnegative r
    exact div_pos G.positive (by positivity)
  refine ⟨min lam1 (G.value / (4 * (HFExactMinimum.referenceInteraction r + 1))), lt_min hlam1 hcap, ?_⟩
  intro lam hlam hl p hp T hT
  have hl1 := hl.trans (min_le_left _ _)
  have hl2 := hl.trans (min_le_right _ _)
  have hstrict : lam * HFExactMinimum.referenceInteraction r < G.value := by
    have h := small_reference_gap r G hlam hl2
    have hg := G.positive
    have hJ := mul_nonneg hlam (HFExactProtection.referenceInteraction_nonnegative r)
    linarith
  obtain ⟨p₀, hp₀, _, huniq⟩ := hglobal lam hlam hl1
  have heq : Research.HFDilationVariational.correlatedEnergy Z A s lam p =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p₀ := le_antisymm (hp p₀) (hp₀ p)
  apply exact_minimum_fixed hs hZ r G hlam hstrict p hp
    (groundSpin r + virtualToSpin r hs hZ G (b lam)) _ T hT
  intro q hq
  exact huniq q (hq.trans heq)

abbrev SpinFrame := Research.HFCoulombInteraction.SpinFrame

open Research.HFNonlinear.CoulombModel Research.HFSpinSymmetry

theorem frameCoefficients_action (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (r : GroundReference s Z A) (T : Position ≃ᵃⁱ[ℝ] Position) (hT : PreservesPotentialAE T Z A)
    (F : SpinFrame) : r.frameCoefficients (frameAction T F) = r.frameCoefficients F := by
  have hφ := groundReference_fixed hs hZ r T hT
  have hpφ : affinePhysicalPullback (Fin 3) T (physical (Fin 3) r.orbital) = physical (Fin 3) r.orbital :=
    (affinePullback_physical (Fin 3) T r.orbital).symm.trans (congrArg (physical (Fin 3)) hφ)
  ext σ i
  change ⟪physical (Fin 3) r.orbital, physical (Fin 3) (affineDomainEquiv (Fin 3) T (F (i, σ)))⟫_ℂ =
    ⟪physical (Fin 3) r.orbital, physical (Fin 3) (F (i, σ))⟫_ℂ
  rw [affineDomainEquiv_apply, affinePullback_physical]
  have h := (affinePhysicalPullback (Fin 3) T).inner_map_map
    (physical (Fin 3) r.orbital) (physical (Fin 3) (F (i, σ)))
  rwa [hpφ] at h

theorem minimum_frame_fixed (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (r : GroundReference s Z A) (lam : ℝ) (F₀ F : SpinFrame)
    (hC : r.frameCoefficients F₀ = 1) (hF : occupiedGram F = 1)
    (huniq : ∀ H : SpinFrame, occupiedGram H = 1 →
      frameEnergy (s := s) (Z := Z) (A := A) lam H =
        frameEnergy (s := s) (Z := Z) (A := A) lam F →
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ H = mixedFrame F₀ S)
    (T : Position ≃ᵃⁱ[ℝ] Position) (hT : PreservesPotentialAE T Z A) : frameAction T F = F := by
  obtain ⟨S, hS, hFS⟩ := huniq F hF rfl
  obtain ⟨D, _, hD⟩ := huniq (frameAction T F) ((frameAction_gram T F).trans hF)
    (frameAction_energy_ae T s lam Z A hT F)
  have h₀ := Research.HFClosedShell.frame_invariant_of_unique_plane r F₀ F hC S hS hFS
    (frameAction T) 1
    (fun H => (frameCoefficients_action hs hZ r T hT H).trans (Matrix.one_mul _).symm)
    (frameAction_mixed T) ⟨D, hD⟩
  rw [mixedFrame_one] at h₀
  rw [hFS, frameAction_mixed, h₀]

/-- Every orthonormal occupied frame of every global HF minimum is fixed
by every spatial Coulomb symmetry below one common positive coupling cap.
In particular its actual occupied projector is invariant. -/
theorem exists_HF_symmetry_cap (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
      ∀ p : Research.HFDilationVariational.HFState,
        (∀ q : Research.HFDilationVariational.HFState,
          Research.HFDilationVariational.hfEnergy Z A s lam p ≤
            Research.HFDilationVariational.hfEnergy Z A s lam q) →
        ∀ F : SpinFrame, occupiedGram F = 1 →
          frameEnergy (s := s) (Z := Z) (A := A) lam F =
            Research.HFDilationVariational.hfEnergy Z A s lam p →
          ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A → frameAction T F = F := by
  let r := actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨lam0, hlam0, b, _, _, _, _, hglobal⟩ :=
    Research.HFPhysicalMinimum.exists_global_HF_minimum_and_expansion r hs hZ G
  refine ⟨lam0, hlam0, ?_⟩
  intro lam hlam hl p hp F hF heF T hT
  obtain ⟨p₀, hp₀, _, huniq⟩ := hglobal lam hlam hl
  have heq : Research.HFDilationVariational.hfEnergy Z A s lam p =
      Research.HFDilationVariational.hfEnergy Z A s lam p₀ := le_antisymm (hp p₀) (hp₀ p)
  apply minimum_frame_fixed hs hZ r lam (r.rawFrame hs hZ G (b lam)) F
    (r.rawFrame_coefficients hs hZ G (b lam)) hF _ T hT
  intro H hH heH
  exact huniq H hH (heH.trans (heF.trans heq))

end Research.HFSpatialSymmetry
