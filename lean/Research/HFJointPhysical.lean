import Research.HFKineticGraph
import Research.HFActualGround

/-!
# Joint regularity of the original physical Hartree--Fock problem

The reference Sobolev energy space is fixed at one positive kinetic
coefficient.  Its genuine kinetic perturbation is controlled on every
normalized complex spin frame by the proved Coulomb form bound.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFJointPhysical

open Research.HFGlobalCore Research.HFNonlinear Research.HFNonlinear.CoulombModel
  Research.HFSobolev Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
  Research.HFCoulombInteraction Research.HFJointRegularity Research.HFKineticGraph
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Topology

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)

theorem frame_mass_normalized (F : SpinFrame) (hF : occupiedGram F = 1) :
    (∑ i : Fin 2, ∑ σ : Fin 2, Research.HFFormExtension.massSquared (F (i, σ))) = 2 := by
  have hnorm (i : Fin 2) : ‖occupiedOrbitals F i‖ ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i i).re) hF
    simp only [occupiedGram, Matrix.gram_apply, Matrix.one_apply, ite_true,
      Complex.one_re] at hh
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (occupiedOrbitals F i)).trans hh
  have hmass (i : Fin 2) :
      (∑ σ : Fin 2, Research.HFFormExtension.massSquared (F (i, σ))) = 1 := by
    simpa only [occupiedOrbitals, PiLp.norm_sq_eq_of_L2, Research.HFFormExtension.massSquared]
      using hnorm i
  simp only [hmass, Fin.sum_univ_two]
  norm_num

/-- A true uniform kinetic estimate for every normalized physical frame.
The spatial and virtual orbital spaces are the full continuous H¹ spaces. -/
theorem exists_frame_kinetic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ F : SpinFrame, occupiedGram F = 1 →
      frameKinetic F ≤ C * ((∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2) + 1) := by
  obtain ⟨D, hD, hb⟩ := Research.HFCoulombOperator.finite_nuclei_infinitesimal_bound
    Z hZ (s / 4) (by positivity)
  let C := 4 * (D + 1) / s
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro F hF
  have hsingle (u : HFVirtualSpace.Domain) :
      s / 4 * Research.HFFormExtension.gradientSquared u ≤
        Research.HFCoulombOperator.coulombForm s Z A u u +
          D * Research.HFFormExtension.massSquared u := by
    rw [Research.HFCoulombOperator.coulombForm_diagonal]
    linarith [hb A u]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hsingle (F (i, σ))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [frame_mass_normalized F hF, r.normalized_frame_oneBody hs hZ G F hF] at hsum
  have hk : s / 2 * frameKinetic F ≤
      (∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2) + 2 * D := by
    unfold frameKinetic
    linarith [r.energy_neg]
  have hq : 0 ≤ ∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hCs : (s / 2) * C = 2 * (D + 1) := by
    dsimp [C]
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ (show 0 < s / 2 by positivity)).mp
  rw [← mul_assoc, hCs]
  nlinarith

theorem normalized_graph_virtual_energy (X : Fin 2 → r.SpinVirtual hs hZ G)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S)
    (hn : S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1) :
    (∑ i : Fin 2, ‖r.frameVirtual hs hZ G
      (mixedFrame (r.rawFrame hs hZ G X) S) i‖ ^ 2) = freeGraph (r.spinToL2 hs hZ G) X := by
  let F := mixedFrame (r.rawFrame hs hZ G X) S
  have hF : occupiedGram F = 1 := (occupiedGram_mixedFrame _ _).trans hn
  have h1 := r.normalized_graph_energy hs hZ G 0 X S hS hn
  have h2 := r.normalized_frame_oneBody hs hZ G F hF
  simp only [frameEnergy, quarticGraphEnergy, zero_mul, add_zero] at h1
  change _ = 2 * r.energy + freeGraph (r.spinToL2 hs hZ G) X at h1
  linarith

theorem exists_graph_kinetic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Fin 2 → r.SpinVirtual hs hZ G,
      graphKinetic r hs hZ G X ≤ C * (freeGraph (r.spinToL2 hs hZ G) X + 1) := by
  obtain ⟨C, hC, hb⟩ := exists_frame_kinetic_bound r hs hZ G
  refine ⟨C, hC, ?_⟩
  intro X
  obtain ⟨S, hS, hn⟩ := r.exists_graph_normalizer hs hZ G X
  have hF : occupiedGram (mixedFrame (r.rawFrame hs hZ G X) S) = 1 :=
    (occupiedGram_mixedFrame _ _).trans hn
  have h := hb _ hF
  rw [graphKinetic_normalized r hs hZ G X S hS hn,
    normalized_graph_virtual_energy r hs hZ G X S hS hn] at h
  exact h

theorem frameEnergy_kinetic_shift (τ lam : ℝ) (F : SpinFrame) :
    frameEnergy (s := s + τ) (Z := Z) (A := A) lam F =
      frameEnergy (s := s) (Z := Z) (A := A) lam F + τ * frameKinetic F := by
  have hform (u : HFVirtualSpace.Domain) :
      Research.HFCoulombOperator.coulombForm (s + τ) Z A u u =
        Research.HFCoulombOperator.coulombForm s Z A u u +
          (τ / 2) * Research.HFFormExtension.gradientSquared u := by
    simp only [Research.HFCoulombOperator.coulombForm_diagonal]
    ring
  simp only [frameEnergy, hform, Finset.sum_add_distrib, ← Finset.mul_sum, frameKinetic]
  ring

def graphInteraction (X : Fin 2 → r.SpinVirtual hs hZ G) : ℝ :=
  quarticGraphInteraction (r.spinToL2 hs hZ G) physicalQuartic
    r.referenceFrame (r.graphLiftReal hs hZ G) X

def jointGraphEnergy (p : Parameter) (X : Fin 2 → r.SpinVirtual hs hZ G) : ℝ :=
  HFJointRegularity.energy (freeGraph (r.spinToL2 hs hZ G)) (graphKinetic r hs hZ G)
    (graphInteraction r hs hZ G) p X

theorem graphInteraction_nonneg (X : Fin 2 → r.SpinVirtual hs hZ G) :
    0 ≤ graphInteraction r hs hZ G X :=
  div_nonneg (physicalQuartic_nonneg _) (graphDenominator_re_pos _ _).le

theorem normalized_joint_graph_energy (p : Parameter) (X : Fin 2 → r.SpinVirtual hs hZ G)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S)
    (hn : S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1) :
    frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2
      (mixedFrame (r.rawFrame hs hZ G X) S) =
        2 * r.energy + jointGraphEnergy r hs hZ G p X := by
  rw [frameEnergy_kinetic_shift, r.normalized_graph_energy hs hZ G p.2 X S hS hn,
    graphKinetic_normalized r hs hZ G X S hS hn]
  unfold quarticGraphEnergy jointGraphEnergy HFJointRegularity.energy freeGraph graphInteraction
  ring

theorem mixedFrame_one (F : SpinFrame) : mixedFrame F 1 = F := by
  funext p
  rcases p with ⟨i, σ⟩
  fin_cases i <;> simp [mixedFrame, Matrix.one_apply]

theorem graphKinetic_zero : graphKinetic r hs hZ G 0 = frameKinetic r.referenceFrame := by
  have hn : (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      occupiedGram (r.rawFrame hs hZ G 0) * 1 = 1 := by
    rw [Research.HFPhysicalMinimum.rawFrame_zero,
      Research.HFPhysicalMinimum.reference_frame_normalized r]
    simp
  have h := graphKinetic_normalized r hs hZ G 0 1 isUnit_one hn
  rw [mixedFrame_one, Research.HFPhysicalMinimum.rawFrame_zero] at h
  exact h.symm

theorem jointGraphEnergy_zero (p : Parameter) :
    jointGraphEnergy r hs hZ G p 0 = p.1 * frameKinetic r.referenceFrame +
      p.2 * Research.HFPhysicalMinimum.referenceInteraction r := by
  unfold jointGraphEnergy HFJointRegularity.energy
  rw [freeGraph_zero, graphKinetic_zero]
  have hw : graphInteraction r hs hZ G 0 = Research.HFPhysicalMinimum.referenceInteraction r :=
    Research.HFPhysicalMinimum.graphInteraction_zero r hs hZ G
  rw [hw, zero_add]

theorem reference_joint_energy (p : Parameter) :
    frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 r.referenceFrame =
      2 * r.energy + p.1 * frameKinetic r.referenceFrame +
        p.2 * Research.HFPhysicalMinimum.referenceInteraction r := by
  rw [frameEnergy_kinetic_shift, Research.HFPhysicalMinimum.reference_frame_energy r]
  ring

/-- Actual competitive physical frames enter the fixed reference graph for
both signs of the kinetic coefficient displacement. -/
theorem competitive_joint_frame_has_graph
    (C δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ F : SpinFrame, occupiedGram F = 1 →
      frameKinetic F ≤ C * ((∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2) + 1))
    (hδC : δ * C ≤ 1 / 2)
    (hsmall : 2 * δ * (C + frameKinetic r.referenceFrame +
      Research.HFPhysicalMinimum.referenceInteraction r) < G.value)
    (p : Parameter) (hp : ‖p‖ ≤ δ) (hlam : 0 ≤ p.2)
    (F : SpinFrame) (hF : occupiedGram F = 1)
    (hcomp : frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F ≤
      2 * r.energy + jointGraphEnergy r hs hZ G p 0) :
    ∃ X : Fin 2 → r.SpinVirtual hs hZ G,
      IsUnit (r.frameCoefficients F) ∧
      F = mixedFrame (r.rawFrame hs hZ G X) (r.frameCoefficients F) ∧
      frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F =
        2 * r.energy + jointGraphEnergy r hs hZ G p X := by
  have hτ : |p.1| ≤ δ :=
    (show |p.1| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_fst_le p).trans hp
  have hl : p.2 ≤ δ := (le_abs_self _).trans
    ((show |p.2| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_snd_le p).trans hp)
  have hc : (∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2) +
      p.1 * frameKinetic F + p.2 * physicalQuartic F F F F ≤
      p.1 * frameKinetic r.referenceFrame +
        p.2 * Research.HFPhysicalMinimum.referenceInteraction r := by
    rw [frameEnergy_kinetic_shift, jointGraphEnergy_zero] at hcomp
    unfold frameEnergy at hcomp
    rw [r.normalized_frame_oneBody hs hZ G F hF] at hcomp
    linarith
  have hbudget := competitive_parameter_budget
    (Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => sq_nonneg
      ‖r.frameVirtual hs hZ G F i‖))
    (frameKinetic_nonneg F) (physicalQuartic_nonneg F)
    (frameKinetic_nonneg r.referenceFrame)
    (Research.HFPhysicalMinimum.referenceInteraction_nonneg r)
    hδ (hbound F hF) hτ hlam hl hδC hc
  obtain ⟨hS, X, hX, _⟩ := r.competitive_actual_frame_has_graph hs hZ G F hF hsmall
    (by rw [r.normalized_frame_oneBody hs hZ G F hF]; linarith)
  have hrec := r.graph_reconstructs_frame hs hZ G F X hX
  have hn : (r.frameCoefficients F).conjTranspose *
      occupiedGram (r.rawFrame hs hZ G X) * r.frameCoefficients F = 1 :=
    (occupiedGram_mixedFrame _ _).symm.trans ((congrArg occupiedGram hrec).trans hF)
  refine ⟨X, hS, hrec.symm, ?_⟩
  have he := normalized_joint_graph_energy r hs hZ G p X (r.frameCoefficients F) hS hn
  rw [hrec] at he
  exact he

theorem joint_global_frame_minimum
    (C δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ F : SpinFrame, occupiedGram F = 1 →
      frameKinetic F ≤ C * ((∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2) + 1))
    (hδC : δ * C ≤ 1 / 2)
    (hsmall : 2 * δ * (C + frameKinetic r.referenceFrame +
      Research.HFPhysicalMinimum.referenceInteraction r) < G.value)
    (p : Parameter) (hp : ‖p‖ ≤ δ) (hlam : 0 ≤ p.2)
    (b : Fin 2 → r.SpinVirtual hs hZ G)
    (hmin : ∀ X, jointGraphEnergy r hs hZ G p b ≤ jointGraphEnergy r hs hZ G p X)
    (huniq : ∀ X, (∀ Y, jointGraphEnergy r hs hZ G p X ≤
      jointGraphEnergy r hs hZ G p Y) → X = b) :
    ∃ F : SpinFrame, occupiedGram F = 1 ∧
      frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F =
        2 * r.energy + jointGraphEnergy r hs hZ G p b ∧
      (∀ H : SpinFrame, occupiedGram H = 1 →
        frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F ≤
          frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 H) ∧
      ∀ H : SpinFrame, occupiedGram H = 1 →
        frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 H =
          frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F →
        ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ H = mixedFrame (r.rawFrame hs hZ G b) S := by
  obtain ⟨S, hS, hn⟩ := r.exists_graph_normalizer hs hZ G b
  let F := mixedFrame (r.rawFrame hs hZ G b) S
  have hF : occupiedGram F = 1 := (occupiedGram_mixedFrame _ _).trans hn
  have heF : frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F =
      2 * r.energy + jointGraphEnergy r hs hZ G p b :=
    normalized_joint_graph_energy r hs hZ G p b S hS hn
  have hRef : frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F ≤
      2 * r.energy + jointGraphEnergy r hs hZ G p 0 := by
    rw [heF]
    exact add_le_add_left (hmin 0) _
  refine ⟨F, hF, heF, ?_, ?_⟩
  · intro H hH
    by_cases hc : frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 H ≤
        2 * r.energy + jointGraphEnergy r hs hZ G p 0
    · obtain ⟨X, _, _, heX⟩ := competitive_joint_frame_has_graph r hs hZ G
        C δ hδ hbound hδC hsmall p hp hlam H hH hc
      rw [heF, heX]
      exact add_le_add_left (hmin X) _
    · exact hRef.trans (le_of_lt (lt_of_not_ge hc))
  · intro H hH heq
    obtain ⟨X, hXunit, hrec, heX⟩ := competitive_joint_frame_has_graph r hs hZ G
      C δ hδ hbound hδC hsmall p hp hlam H hH (heq ▸ hRef)
    have hX : X = b := huniq X (by
      intro Y
      have hb := hmin Y
      rw [heF, heX] at heq
      linarith)
    exact ⟨r.frameCoefficients H, hXunit, hX ▸ hrec⟩

/-- The complete physical HF competition has one jointly analytic minimum
value near any fixed positive kinetic coefficient and zero interaction.
Every minimizing complex spin frame has the same occupied plane. -/
theorem exists_joint_analytic_HF_minimum :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : Parameter → (Fin 2 → r.SpinVirtual hs hZ G),
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧ ∃ E : Parameter → ℝ,
        ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * r.energy ∧
        (∀ p, E p = 2 * r.energy + jointGraphEnergy r hs hZ G p (b p)) ∧
        ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
          ∃ u : Research.HFDilationVariational.HFState,
            Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 u = E p ∧
            (∀ v : Research.HFDilationVariational.HFState,
              E p ≤ Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 v) ∧
            ∀ F : SpinFrame, occupiedGram F = 1 →
              frameEnergy (s := s + p.1) (Z := Z) (A := A) p.2 F = E p →
              ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧
                F = mixedFrame (r.rawFrame hs hZ G (b p)) S := by
  obtain ⟨D, hD, hDbound⟩ := exists_graph_kinetic_bound r hs hZ G
  have hWa : ContDiff ℝ ⊤ (graphInteraction r hs hZ G) :=
    contDiff_quarticGraphInteraction (r.spinToL2 hs hZ G) physicalQuartic
      r.referenceFrame (r.graphLiftReal hs hZ G) ⊤
  obtain ⟨d, hd, b, hba, hb0, he, hglobal⟩ :=
    exists_joint_global_graph_minimum (r.spinToL2 hs hZ G)
      (graphKinetic r hs hZ G) (graphInteraction r hs hZ G)
      (graphKinetic_analytic r hs hZ G) hWa (graphKinetic_nonneg r hs hZ G)
      (graphInteraction_nonneg r hs hZ G) D hD hDbound G.positive (r.spin_gap hs hZ G)
  obtain ⟨C, hC, hCbound⟩ := exists_frame_kinetic_bound r hs hZ G
  let a := C + frameKinetic r.referenceFrame +
    Research.HFPhysicalMinimum.referenceInteraction r + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith [frameKinetic_nonneg r.referenceFrame,
      Research.HFPhysicalMinimum.referenceInteraction_nonneg r]
  let δ := min d (min (s / 2) (min (1 / (2 * C)) (G.value / (8 * a))))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity)
    (lt_min (by positivity) (div_pos G.positive (by positivity))))
  have hδd : δ ≤ d := min_le_left _ _
  have hδC : δ * C ≤ 1 / 2 := by
    have hh : δ ≤ 1 / (2 * C) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
    nlinarith
  have hδg : 2 * δ * a ≤ G.value / 4 := by
    have hh : δ ≤ G.value / (8 * a) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 8 * a)).mp hh
    nlinarith
  have hsmall : 2 * δ * (C + frameKinetic r.referenceFrame +
      Research.HFPhysicalMinimum.referenceInteraction r) < G.value := by
    have hh : C + frameKinetic r.referenceFrame +
        Research.HFPhysicalMinimum.referenceInteraction r ≤ a := by dsimp [a]; linarith
    have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * δ by positivity)
    linarith [G.positive]
  let E : Parameter → ℝ := fun p => 2 * r.energy + jointGraphEnergy r hs hZ G p (b p)
  have hE : ContDiffAt ℝ ⊤ E 0 := contDiffAt_const.add he
  have hE0 : E 0 = 2 * r.energy := by
    simp only [E, hb0, jointGraphEnergy_zero, Prod.fst_zero, Prod.snd_zero,
      zero_mul, add_zero]
  refine ⟨δ, hδ, b, hba, hb0, E, hE, hE0, (fun _ => rfl), ?_⟩
  intro p hp hlam
  obtain ⟨hmin, huniq⟩ := hglobal p (lt_of_lt_of_le hp hδd) hlam
  obtain ⟨F, hF, heF, hFall, hFunique⟩ := joint_global_frame_minimum r hs hZ G
    C δ hδ.le hCbound hδC hsmall p hp.le hlam (b p) hmin huniq
  obtain ⟨u, hu⟩ := frame_energy_attained_by_HFState
    (s := s + p.1) (Z := Z) (A := A) p.2 F hF
  refine ⟨u, hu.trans heF, ?_, ?_⟩
  · intro v
    obtain ⟨H, hH, heH⟩ := HFState_energy_frame
      (s := s + p.1) (Z := Z) (A := A) p.2 v
    rw [heH]
    change 2 * r.energy + jointGraphEnergy r hs hZ G p (b p) ≤ _
    rw [← heF]
    exact hFall H hH
  · intro H hH heH
    exact hFunique H hH (heH.trans heF.symm)

include hs hZ in
omit r G in
/-- Joint regularity for the original Coulomb model with no supplied ground
state, gap, graph cover, kinetic relative bound, or minimizer. -/
theorem exists_actual_joint_analytic_HF_minimum (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ E : Parameter → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
        ∃ u : Research.HFDilationVariational.HFState,
          Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 u = E p ∧
          ∀ v : Research.HFDilationVariational.HFState,
            E p ≤ Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 v := by
  let r := actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨δ, hδ, _, _, _, E, hE, hE0, _, hmin⟩ :=
    exists_joint_analytic_HF_minimum r hs hZ G
  refine ⟨r.energy, r.energy_neg, δ, hδ, E, hE, hE0, ?_⟩
  intro p hp hlam
  obtain ⟨u, hu, hv, _⟩ := hmin p hp hlam
  exact ⟨u, hu, hv⟩

end Research.HFJointPhysical
