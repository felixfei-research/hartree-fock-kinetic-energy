import Research.HFExactPhysicalSpace

/-!
# Actual global exact Coulomb minima and their response

This module instantiates the infinite-dimensional Rayleigh response with the
proved complete fermionic R⁶ form space. The global admissible class is the
original normalized antisymmetric four-spin weak-H¹ class.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactMinimum

open Research.HFExactPhysicalSpace Research.HFVirtualSpace
open scoped InnerProductSpace BigOperators Topology

section OrthogonalOverlap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem overlap_bound_of_orthogonal (Ω p v : H) (hΩ : ‖Ω‖ ^ 2 = 1)
    (hp : ‖p‖ ^ 2 = 1) (hpv : ⟪p, v⟫_ℂ = 0) :
    ‖⟪Ω, v⟫_ℂ‖ ^ 2 ≤ (1 - ‖⟪Ω, p⟫_ℂ‖ ^ 2) * ‖v‖ ^ 2 := by
  have hpn : ‖p‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [one_pow] using hp
  let w := Ω - ⟪p, Ω⟫_ℂ • p
  have hw : ‖w‖ ^ 2 = 1 - ‖⟪Ω, p⟫_ℂ‖ ^ 2 := by
    rw [Research.HFTensorSpectral.rank_one_remainder_norm p Ω hpn, hΩ]
    rw [← inner_conj_symm Ω p, RCLike.norm_conj]
  have hv : ⟪w, v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
    simp only [w, inner_sub_left, inner_smul_left, hpv, mul_zero, sub_zero]
  have hc := norm_inner_le_norm (𝕜 := ℂ) w v
  have hh := mul_self_le_mul_self (norm_nonneg _) hc
  rw [← pow_two, ← pow_two, mul_pow, hw, hv] at hh
  exact hh
end OrthogonalOverlap

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Research.HFTensorSpectral.Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

abbrev V := Research.HFExactPhysicalSpace.Virtual r hs hZ G
local instance : NormedAddCommGroup (V r hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (V r hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (V r hs hZ G) := InnerProductSpace.rclikeToReal ℂ (V r hs hZ G)
local instance : NormedSpace ℝ (V r hs hZ G) := inferInstance
local instance : CompleteSpace (V r hs hZ G) := inferInstance
local instance : NormedAddCommGroup (V r hs hZ G →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (V r hs hZ G →L[ℝ] ℝ) := inferInstance

def referenceInteraction : ℝ := Research.HFExactResponse.CoulombModel.spinRepulsionForm (groundSpin r) (groundSpin r)

def forcing : V r hs hZ G →L[ℝ] ℝ :=
  Research.HFExactResponse.CoulombModel.spinForcing (groundSpin r)
    ((virtualToSpin r hs hZ G).restrictScalars ℝ)

def graphEnergy (lam : ℝ) (x : V r hs hZ G) : ℝ :=
  Research.HFExactResponse.CoulombModel.spinGraphEnergy (virtualToL2 r hs hZ G)
    (groundSpin r) (virtualToSpin r hs hZ G) lam x

def sphereEnergy (lam : ℝ) (a : ℂ) (x : V r hs hZ G) : ℝ :=
  Research.HFExactResponse.CoulombModel.spinSphereEnergy (groundSpin r) (virtualToSpin r hs hZ G) lam a x

theorem coordinate_mass (U : fermionicSpace) (hU : ‖spinPhysical U.val‖ ^ 2 = 1) :
    ‖overlap r U‖ ^ 2 + ‖virtualToL2 r hs hZ G (virtualCoordinate r hs hZ G U)‖ ^ 2 = 1 := by
  have h := affineState_mass r hs hZ G (overlap r U) (virtualCoordinate r hs hZ G U)
  change ‖spinPhysical (overlap r U • groundSpin r +
    virtualToSpin r hs hZ G (virtualCoordinate r hs hZ G U))‖ ^ 2 = _ at h
  rw [every_state_decomposes r hs hZ G U] at h
  exact h.symm.trans hU

theorem affine_full_energy (lam : ℝ) (a : ℂ) (x : V r hs hZ G)
    (hn : ‖a‖ ^ 2 + ‖virtualToL2 r hs hZ G x‖ ^ 2 = 1) :
    spinFreeForm s Z A (affineState r hs hZ G a x) (affineState r hs hZ G a x) +
      lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm
        (affineState r hs hZ G a x) (affineState r hs hZ G a x) =
      2 * r.energy + sphereEnergy r hs hZ G lam a x := by
  rw [affineState_free_energy r hs hZ G, hn, mul_one]
  simp only [sphereEnergy, Research.HFExactResponse.CoulombModel.spinSphereEnergy,
    Research.HFExactResponse.homogeneousEnergy, affineState]
  ring

theorem stateEnergy_in_coordinates (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState) :
    Research.HFDilationVariational.correlatedEnergy Z A s lam p =
      2 * r.energy + sphereEnergy r hs hZ G lam (overlap r (stateDomain p))
        (virtualCoordinate r hs hZ G (stateDomain p)) := by
  rw [stateDomain_energy]
  have he := every_state_decomposes r hs hZ G (stateDomain p)
  change affineState r hs hZ G (overlap r (stateDomain p))
    (virtualCoordinate r hs hZ G (stateDomain p)) = (stateDomain p).val at he
  rw [← he]
  exact affine_full_energy r hs hZ G lam _ _ (coordinate_mass r hs hZ G _ (stateDomain_mass p))

/-- The complete original exact variational problem has a true global
minimum. Its response and analytic cubic remainder are derived by the
infinite-dimensional implicit theorem; every minimizing physical state lies
on the same complex line. No spectral/form/coverage or expansion premise is
supplied beyond the actual one-body data already constructed upstream. -/
theorem exists_global_exact_minimum_and_expansion :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ b : ℝ → V r hs hZ G, ∃ R : ℝ → ℝ,
      ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
      deriv b 0 = -(InnerProductSpace.toDual ℝ (V r hs hZ G)).symm (forcing r hs hZ G) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        ∃ p : Research.HFDilationVariational.CorrelatedState,
          (∀ q : Research.HFDilationVariational.CorrelatedState,
            Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
              Research.HFDilationVariational.correlatedEnergy Z A s lam q) ∧
          Research.HFDilationVariational.correlatedEnergy Z A s lam p =
            2 * r.energy + lam * referenceInteraction r -
              lam ^ 2 * ‖forcing r hs hZ G‖ ^ 2 + lam ^ 3 * R lam ∧
          ∀ q : Research.HFDilationVariational.CorrelatedState,
            Research.HFDilationVariational.correlatedEnergy Z A s lam q =
              Research.HFDilationVariational.correlatedEnergy Z A s lam p →
            ∃ a : ℂ, a ≠ 0 ∧ (stateDomain q).val =
              a • (groundSpin r + virtualToSpin r hs hZ G (b lam)) := by
  obtain ⟨lam0, hlam0, b, R, hb, hR, hb0, hresponse, _, _, hfactor, hmin⟩ :=
    Research.HFExactResponse.CoulombModel.exists_unique_normalized_spin_coulomb_minimizer
      (virtualToL2 r hs hZ G) (groundSpin r) (virtualToSpin r hs hZ G)
      G.positive (virtual_gap r hs hZ G)
  refine ⟨lam0, hlam0, b, R, hb, hR, hb0, hresponse, ?_⟩
  intro lam hlam hsmall
  obtain ⟨⟨a, x, hn, he⟩, hm⟩ := hmin lam hlam hsmall
  let U : fermionicSpace := ⟨affineState r hs hZ G a x, affineState_fermionic r hs hZ G a x⟩
  have hU : ‖spinPhysical U.val‖ ^ 2 = 1 := (affineState_mass r hs hZ G a x).trans hn
  let p := normalizedState U hU
  have hp : Research.HFDilationVariational.correlatedEnergy Z A s lam p =
      2 * r.energy + graphEnergy r hs hZ G lam (b lam) := by
    rw [normalizedState_energy]
    exact (affine_full_energy r hs hZ G lam a x hn).trans (congrArg (fun t => 2 * r.energy + t) he)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro q
    rw [hp, stateEnergy_in_coordinates r hs hZ G]
    exact add_le_add_left (hm (overlap r (stateDomain q)) (virtualCoordinate r hs hZ G (stateDomain q))
      (coordinate_mass r hs hZ G _ (stateDomain_mass q))).1 _
  · rw [hp]
    change 2 * r.energy + Research.HFExactResponse.CoulombModel.spinGraphEnergy
      (virtualToL2 r hs hZ G) (groundSpin r) (virtualToSpin r hs hZ G) lam (b lam) = _
    rw [hfactor]
    dsimp only [referenceInteraction, forcing]
    ring
  · intro q hq
    let aq := overlap r (stateDomain q)
    let xq := virtualCoordinate r hs hZ G (stateDomain q)
    have hqE : sphereEnergy r hs hZ G lam aq xq = graphEnergy r hs hZ G lam (b lam) := by
      rw [stateEnergy_in_coordinates r hs hZ G, hp] at hq
      exact add_left_cancel hq
    obtain ⟨haq, hxq⟩ := (hm aq xq (coordinate_mass r hs hZ G _ (stateDomain_mass q))).2 hqE
    refine ⟨aq, haq, ?_⟩
    have hd := every_state_decomposes r hs hZ G (stateDomain q)
    change aq • groundSpin r + virtualToSpin r hs hZ G xq = (stateDomain q).val at hd
    rw [hxq, map_smul, ← smul_add] at hd
    exact hd.symm

/-- An actual analytic extension of the full physical exact minimum value,
with no externally supplied spectrum, gap, branch, or energy expansion. -/
theorem exists_analytic_global_exact_minimum (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFTensorSpectral.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ E : ℝ → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        ∃ p : Research.HFDilationVariational.CorrelatedState,
          Research.HFDilationVariational.correlatedEnergy Z A s lam p = E lam ∧
          ∀ q : Research.HFDilationVariational.CorrelatedState,
            E lam ≤ Research.HFDilationVariational.correlatedEnergy Z A s lam q := by
  let r := actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨lam0, hlam0, _, R, _, hR, _, _, hmin⟩ := exists_global_exact_minimum_and_expansion r hs hZ G
  let E : ℝ → ℝ := fun lam => 2 * r.energy + lam * referenceInteraction r -
    lam ^ 2 * ‖forcing r hs hZ G‖ ^ 2 + lam ^ 3 * R lam
  have hE : ContDiffAt ℝ ⊤ E 0 := by
    exact ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).sub
      ((contDiffAt_id.pow 2).mul contDiffAt_const)).add ((contDiffAt_id.pow 3).mul hR)
  refine ⟨r.energy, r.energy_neg, lam0, hlam0, E, hE, by simp [E], ?_⟩
  intro lam hlam hl
  obtain ⟨p, hp, he, _⟩ := hmin lam hlam hl
  refine ⟨p, he, ?_⟩
  intro q
  exact he.symm.trans_le (hp q)

end Research.HFExactMinimum
