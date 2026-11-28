import Research.HFClosedShellResponse

/-!
# The analytic closed-shell orbital of the unrestricted HF minimum

The spatial branch is extracted from the unique full complex occupied graph.
Its normalized physical Coulomb quotient is proved to be the actual global
HF value for every sufficiently small nonnegative interaction.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFAnalyticOrbital

open Research.HFSobolev Research.HFCoulombInteraction Research.HFVirtualSpace
open Research.HFVirtualSpace.GroundReference Research.HFNonlinear.CoulombModel
open Research.HFPhysicalMinimum Research.HFClosedShell Research.HFClosedShellResponse
open scoped InnerProductSpace BigOperators Matrix Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev Position := Research.HFVirtualSpace.Position

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : NormedSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)
local instance : NormedSpace ℝ (r.SpinVirtual hs hZ G) := inferInstance
local instance : CompleteSpace (r.SpinVirtual hs hZ G) := inferInstance

theorem minimum_has_closedEnergy
    (lam : ℝ) (X : Fin 2 → r.SpinVirtual hs hZ G)
    (p : HFDilationVariational.HFState)
    (hunique : ∀ F : SpinFrame, occupiedGram F = 1 →
      frameEnergy (s := s) (Z := Z) (A := A) lam F = HFDilationVariational.hfEnergy Z A s lam p →
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ F = mixedFrame (r.rawFrame hs hZ G X) S) :
    physical (Fin 3) (r.rawFrame hs hZ G X (0, 0)) ≠ 0 ∧
      HFDilationVariational.hfEnergy Z A s lam p =
        closedEnergy s Z A lam (r.rawFrame hs hZ G X (0, 0)) := by
  obtain ⟨F, hF, heF⟩ := HFState_energy_frame (s := s) (Z := Z) (A := A) lam p
  obtain ⟨w, hw, hw0⟩ := rawFrame_closed_of_unique_minimum hs hZ r G lam X F hF
    (fun H hH heH => hunique H hH (heH.trans heF.symm))
  have hwvalue : r.rawFrame hs hZ G X (0, 0) = w := by
    have h := congrFun hw (0, 0)
    simpa [closedFrame] using h
  rw [hwvalue]
  refine ⟨hw0, ?_⟩
  obtain ⟨S, hS, hFS⟩ := hunique F hF heF.symm
  have hnormS : S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1 := by
    rw [← occupiedGram_mixedFrame, ← hFS]
    exact hF
  have henergyS := r.normalized_graph_energy hs hZ G lam X S hS hnormS
  rw [← hFS] at henergyS
  obtain ⟨D, hD, hFD⟩ := normalized_frame_has_scalar_matrix w hw0
  have hn : occupiedGram (closedFrame (normalizedOrbital w)) = 1 :=
    occupiedGram_closedFrame _ (normalizedOrbital_mass w hw0)
  have hnormD : D.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * D = 1 := by
    rw [← occupiedGram_mixedFrame, hw, hFD]
    exact hn
  have henergyD := r.normalized_graph_energy hs hZ G lam X D hD hnormD
  rw [hw, hFD, normalized_frame_energy s lam Z A w hw0] at henergyD
  exact heF.trans (henergyS.trans henergyD.symm)

include hs hZ G in
/-- The actual unrestricted HF global minimum has an analytic spatial
orbital branch and an explicit closed-shell physical quotient. -/
theorem exists_analytic_spatial_minimum :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ cHF : ℝ, cHF ≤ 0 ∧
      ∃ E R : ℝ → ℝ, ∃ w : ℝ → OneDomain,
        ContDiffAt ℝ ⊤ E 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ ContDiffAt ℝ ⊤ w 0 ∧
        w 0 = r.orbital ∧
        (∀ lam, E lam = 2 * r.energy + lam * referenceInteraction r +
          lam ^ 2 * cHF + lam ^ 3 * R lam) ∧
        ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
          physical (Fin 3) (w lam) ≠ 0 ∧ E lam = closedEnergy s Z A lam (w lam) ∧
          ∃ p : HFDilationVariational.HFState,
            HFDilationVariational.hfEnergy Z A s lam p = E lam ∧
            ∀ q : HFDilationVariational.HFState, E lam ≤ HFDilationVariational.hfEnergy Z A s lam q := by
  obtain ⟨lam0, hl0, b, hb, hb0, R, hR, hmin⟩ :=
    exists_global_HF_minimum_and_expansion r hs hZ G
  let cHF : ℝ := -(∑ i, ‖deriv b 0 i‖ ^ 2)
  let E : ℝ → ℝ := fun lam => 2 * r.energy + lam * referenceInteraction r +
    lam ^ 2 * cHF + lam ^ 3 * R lam
  have hE : ContDiffAt ℝ ⊤ E 0 :=
    ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).add
      ((contDiffAt_id.pow 2).mul contDiffAt_const)).add ((contDiffAt_id.pow 3).mul hR)
  refine ⟨lam0, hl0, cHF, neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    E, R, branchOrbital r hs hZ G b, hE, hR, branchOrbital_analytic r hs hZ G b hb,
    branchOrbital_zero r hs hZ G b hb0, (fun _ => rfl), ?_⟩
  intro lam hlam hl
  obtain ⟨p, hp, he, huniq⟩ := hmin lam hlam hl
  have heE : HFDilationVariational.hfEnergy Z A s lam p = E lam := by
    rw [he]
    dsimp only [E, cHF]
    ring
  obtain ⟨hw, hclosed⟩ := minimum_has_closedEnergy r hs hZ G lam (b lam) p huniq
  exact ⟨hw, heE.symm.trans hclosed, p, heE, fun q => heE.symm.trans_le (hp q)⟩

end Research.HFAnalyticOrbital
