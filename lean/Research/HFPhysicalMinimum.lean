import Research.HFVirtualSpace

/-!
# The actual global complex Hartree–Fock minimum

The continuum Slater competition class is connected to the actual Coulomb
energy Hilbert graph. The only remaining spectral premise is simplicity of
the actual scalar Coulomb ground eigenspace; ground existence, eigenspace
isolation, all form bounds, full Slater coverage, and nonlinear graph analysis
are proved in imported modules.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFPhysicalMinimum

open Research.HFSobolev Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
open Research.HFCoulombInteraction Research.HFNonlinear Research.HFNonlinear.CoulombModel
open scoped InnerProductSpace BigOperators ComplexOrder MatrixOrder Topology

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (complement r.orbital) := inferInstance
local instance : NormedSpace ℂ (complement r.orbital) := inferInstance
local instance : NormedAddCommGroup (r.Virtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (r.Virtual hs hZ G) := inferInstance
local instance : NormedSpace ℂ (r.Virtual hs hZ G) := inferInstance
local instance : CompleteSpace (r.Virtual hs hZ G) := inferInstance
local instance : NormedAddCommGroup (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : NormedSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : CompleteSpace (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)
local instance : NormedSpace ℝ (r.SpinVirtual hs hZ G) := inferInstance

def graphEnergy (lam : ℝ) (X : Fin 2 → r.SpinVirtual hs hZ G) : ℝ :=
  quarticGraphEnergy (r.spinToL2 hs hZ G) physicalQuartic
    r.referenceFrame (r.graphLiftReal hs hZ G) lam X

def referenceInteraction : ℝ :=
  physicalQuartic r.referenceFrame r.referenceFrame r.referenceFrame r.referenceFrame

theorem referenceInteraction_nonneg : 0 ≤ referenceInteraction r :=
  physicalQuartic_nonneg r.referenceFrame

theorem rawFrame_zero : r.rawFrame hs hZ G 0 = r.referenceFrame := by
  change r.referenceFrame + r.graphLiftReal hs hZ G 0 = r.referenceFrame
  rw [map_zero, add_zero]

theorem reference_frame_normalized : occupiedGram r.referenceFrame = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [occupiedGram, occupiedOrbitals, referenceFrame, Matrix.gram_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Matrix.one_apply, r.physical_inner_self]

theorem reference_frame_energy (lam : ℝ) :
    frameEnergy (s := s) (Z := Z) (A := A) lam r.referenceFrame =
      2 * r.energy + lam * referenceInteraction r := by
  have hφ := r.equation r.orbital
  rw [Research.HFCoulombOperator.massForm_diagonal, r.normalized, mul_one] at hφ
  change _ + lam * referenceInteraction r = _
  congr 1
  simp [referenceFrame, Fin.sum_univ_two, Matrix.one_apply, hφ]
  ring

theorem graphInteraction_zero : quarticGraphInteraction (r.spinToL2 hs hZ G) physicalQuartic
    r.referenceFrame (r.graphLiftReal hs hZ G) 0 = referenceInteraction r := by
  simp [quarticGraphInteraction, graphDenominator, overlap, referenceInteraction]

theorem graphEnergy_zero (lam : ℝ) :
    graphEnergy r hs hZ G lam 0 = lam * referenceInteraction r := by
  have hQ := graphInteraction_zero r hs hZ G
  change Research.HFGlobalCore.graphFormEnergy
    (Matrix.gram ℂ (fun i : Fin 2 => r.spinToL2 hs hZ G ((0 : Fin 2 → r.SpinVirtual hs hZ G) i)))
    (Matrix.gram ℂ (0 : Fin 2 → r.SpinVirtual hs hZ G)) + _ = _
  rw [Matrix.gram_zero, hQ]
  simp [Research.HFGlobalCore.graphFormEnergy, Research.HFGlobalCore.realTrace]

/-- A physical frame whose full Coulomb energy competes with the reference
has a genuine graph coordinate and the exact graph energy. -/
theorem competitive_frame_energy_in_graph {lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam * referenceInteraction r < G.value)
    (F : SpinFrame) (hF : occupiedGram F = 1)
    (hcomp : frameEnergy (s := s) (Z := Z) (A := A) lam F ≤
      2 * r.energy + lam * referenceInteraction r) :
    ∃ X : Fin 2 → r.SpinVirtual hs hZ G,
      IsUnit (r.frameCoefficients F) ∧
      F = mixedFrame (r.rawFrame hs hZ G X) (r.frameCoefficients F) ∧
      frameEnergy (s := s) (Z := Z) (A := A) lam F =
        2 * r.energy + graphEnergy r hs hZ G lam X := by
  obtain ⟨hS, X, hX, _⟩ := r.competitive_actual_frame_has_graph hs hZ G F hF hsmall
    ((frameEnergy_oneBody_le (s := s) (Z := Z) (A := A) hlam F).trans hcomp)
  have hrec := r.graph_reconstructs_frame hs hZ G F X hX
  have hnorm : (r.frameCoefficients F).conjTranspose *
      occupiedGram (r.rawFrame hs hZ G X) * r.frameCoefficients F = 1 :=
    (occupiedGram_mixedFrame _ _).symm.trans ((congrArg occupiedGram hrec).trans hF)
  refine ⟨X, hS, hrec.symm, ?_⟩
  have he := r.normalized_graph_energy hs hZ G lam X (r.frameCoefficients F) hS hnorm
  rw [hrec] at he
  exact he

/-- Complete physical globality: the unique graph minimum yields a minimum
among every original normalized complex H¹ frame. Every physical minimizer
spans the same occupied space, expressed by an invertible occupied change. -/
theorem global_frame_minimum_of_graph_minimum {lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam * referenceInteraction r < G.value)
    (b : Fin 2 → r.SpinVirtual hs hZ G)
    (hmin : ∀ X, graphEnergy r hs hZ G lam b ≤ graphEnergy r hs hZ G lam X)
    (huniq : ∀ X, (∀ Y, graphEnergy r hs hZ G lam X ≤ graphEnergy r hs hZ G lam Y) → X = b) :
    ∃ F : SpinFrame, occupiedGram F = 1 ∧
      frameEnergy (s := s) (Z := Z) (A := A) lam F =
        2 * r.energy + graphEnergy r hs hZ G lam b ∧
      (∀ H : SpinFrame, occupiedGram H = 1 →
        frameEnergy (s := s) (Z := Z) (A := A) lam F ≤
          frameEnergy (s := s) (Z := Z) (A := A) lam H) ∧
      ∀ H : SpinFrame, occupiedGram H = 1 →
        frameEnergy (s := s) (Z := Z) (A := A) lam H =
          frameEnergy (s := s) (Z := Z) (A := A) lam F →
        ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ H = mixedFrame (r.rawFrame hs hZ G b) S := by
  obtain ⟨S, hS, hnS⟩ := r.exists_graph_normalizer hs hZ G b
  let F := mixedFrame (r.rawFrame hs hZ G b) S
  have hF : occupiedGram F = 1 := (occupiedGram_mixedFrame _ S).trans hnS
  have heF : frameEnergy (s := s) (Z := Z) (A := A) lam F =
      2 * r.energy + graphEnergy r hs hZ G lam b :=
    r.normalized_graph_energy hs hZ G lam b S hS hnS
  have hRef : frameEnergy (s := s) (Z := Z) (A := A) lam F ≤
      2 * r.energy + lam * referenceInteraction r := by
    rw [heF]
    have h := hmin 0
    rw [graphEnergy_zero] at h
    linarith
  refine ⟨F, hF, heF, ?_, ?_⟩
  · intro H hH
    by_cases hc : frameEnergy (s := s) (Z := Z) (A := A) lam H ≤
        2 * r.energy + lam * referenceInteraction r
    · obtain ⟨X, _, _, he⟩ := competitive_frame_energy_in_graph r hs hZ G hlam hsmall H hH hc
      rw [heF, he]
      exact add_le_add_left (hmin X) _
    · exact hRef.trans (le_of_lt (lt_of_not_ge hc))
  · intro H hH heq
    obtain ⟨X, hXunit, hrec, heX⟩ := competitive_frame_energy_in_graph r hs hZ G hlam hsmall H hH
      (heq ▸ hRef)
    have hX : X = b := huniq X (by
      intro Y
      have hb := hmin Y
      rw [heF, heX] at heq
      linarith)
    exact ⟨r.frameCoefficients H, hXunit, hX ▸ hrec⟩


/-- The actual continuum HF problem has an attained global minimum and a
unique occupied subspace for small nonnegative coupling. Its value has the
proved analytic cubic remainder and genuine response norm coefficient.
The only input here beyond the actual negative ground state is its physical
orthogonal gap; `gapOfSimple` derives that gap from the proved actual
whole-eigenspace isolation as soon as ground simplicity is supplied. -/
theorem exists_global_HF_minimum_and_expansion :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∃ b : ℝ → (Fin 2 → r.SpinVirtual hs hZ G),
        ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧
          ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
            ∃ p : Research.HFDilationVariational.HFState,
              (∀ q : Research.HFDilationVariational.HFState,
                Research.HFDilationVariational.hfEnergy Z A s lam p ≤
                  Research.HFDilationVariational.hfEnergy Z A s lam q) ∧
              Research.HFDilationVariational.hfEnergy Z A s lam p =
                2 * r.energy + lam * referenceInteraction r -
                  lam ^ 2 * (∑ i, ‖deriv b 0 i‖ ^ 2) + lam ^ 3 * R lam ∧
              ∀ F : SpinFrame, occupiedGram F = 1 →
                frameEnergy (s := s) (Z := Z) (A := A) lam F =
                  Research.HFDilationVariational.hfEnergy Z A s lam p →
                ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧
                  F = mixedFrame (r.rawFrame hs hZ G (b lam)) S := by
  obtain ⟨l0, hl0, b, hb, hb0, _, _, _, R, hR, hTaylor, hglobal⟩ :=
    exists_unique_coulomb_graph_minimizer (r.spinToL2 hs hZ G)
      r.referenceFrame (r.graphLiftReal hs hZ G) G.positive (r.spin_gap hs hZ G)
  let l1 := G.value / (2 * (referenceInteraction r + 1))
  have hq := referenceInteraction_nonneg r
  have hl1 : 0 < l1 := div_pos G.positive (by positivity)
  refine ⟨min l0 l1, lt_min hl0 hl1, b, hb, hb0, R, hR, ?_⟩
  intro lam hlam hsmall
  have hl : lam ≤ l0 := hsmall.trans (min_le_left _ _)
  have hbudget : lam * referenceInteraction r < G.value := by
    have hh : lam ≤ G.value / (2 * (referenceInteraction r + 1)) :=
      hsmall.trans (min_le_right _ _)
    have hp := (le_div_iff₀ (by positivity : 0 < 2 * (referenceInteraction r + 1))).mp hh
    nlinarith [G.positive]
  obtain ⟨hmin, huniq⟩ := hglobal lam hlam hl
  obtain ⟨F, hF, heF, hFall, hFunique⟩ :=
    global_frame_minimum_of_graph_minimum r hs hZ G hlam hbudget (b lam) hmin huniq
  obtain ⟨p, hp⟩ := frame_energy_attained_by_HFState (s := s) (Z := Z) (A := A) lam F hF
  refine ⟨p, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨H, hH, heH⟩ := HFState_energy_frame (s := s) (Z := Z) (A := A) lam q
    rw [hp, heH]
    exact hFall H hH
  · have ht := hTaylor lam
    rw [graphInteraction_zero r hs hZ G] at ht
    change graphEnergy r hs hZ G lam (b lam) = _ at ht
    linarith
  · intro H hH heH
    exact hFunique H hH (heH.trans hp)


include hs hZ in
/-- A genuine analytic extension of the physical global HF minimum value.
The actual whole-eigenspace gap is imported, so only actual ground simplicity
is needed beyond the original nonnegative nonzero Coulomb nuclei. -/
theorem exists_analytic_HF_minimum_of_simple (hpos : ∃ j, 0 < Z j) (hsimple : r.IsSimple) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ E : ℝ → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * r.energy ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        ∃ p : Research.HFDilationVariational.HFState,
          Research.HFDilationVariational.hfEnergy Z A s lam p = E lam ∧
          ∀ q : Research.HFDilationVariational.HFState,
            E lam ≤ Research.HFDilationVariational.hfEnergy Z A s lam q := by
  let G := r.gapOfSimple hs hZ hpos hsimple
  obtain ⟨l0, hl0, b, _, _, R, hR, hmin⟩ := exists_global_HF_minimum_and_expansion r hs hZ G
  let E : ℝ → ℝ := fun lam => 2 * r.energy + lam * referenceInteraction r -
    lam ^ 2 * (∑ i, ‖deriv b 0 i‖ ^ 2) + lam ^ 3 * R lam
  have hE : ContDiffAt ℝ ⊤ E 0 := by
    dsimp only [E]
    exact ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).sub
      ((contDiffAt_id.pow 2).mul contDiffAt_const)).add ((contDiffAt_id.pow 3).mul hR)
  refine ⟨l0, hl0, E, hE, by simp [E], ?_⟩
  intro lam hlam hl
  obtain ⟨p, hp, he, _⟩ := hmin lam hlam hl
  refine ⟨p, he, ?_⟩
  intro q
  exact he.symm.trans_le (hp q)

end Research.HFPhysicalMinimum
