import Research.HFJointRegularity
import Research.HFEnergyDerivatives

/-!
# Joint analytic minimization on the full exact Rayleigh complement

The state variable is a complete complex Hilbert form space. The normalized
chart removes only the actual reference line and retains the entire
orthogonal complement.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFExactJoint

open Research.HFExactResponse Research.HFJointRegularity Research.HFGlobalCore Filter
open scoped Topology BigOperators InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

theorem freeRayleigh_nonneg (j : V →L[ℂ] H) (x : V) : 0 ≤ freeRayleigh j x := by
  rw [freeRayleigh_eq]
  positivity

theorem freeRayleigh_zero (j : V →L[ℂ] H) : freeRayleigh j 0 = 0 := by
  simp [freeRayleigh_eq]

section Global
variable [CompleteSpace V]

/-- The exact full Rayleigh chart has a jointly analytic unique global
minimum for a signed relatively form-bounded kinetic perturbation and
nonnegative repulsion. -/
theorem exists_joint_global_rayleigh_minimum
    (j : V →L[ℂ] H) (T W : V → ℝ)
    (hTa : ContDiff ℝ ⊤ T) (hWa : ContDiff ℝ ⊤ W)
    (hT : ∀ x, 0 ≤ T x) (hW : ∀ x, 0 ≤ W x)
    (C : ℝ) (hC : 0 < C) (hbound : ∀ x, T x ≤ C * (freeRayleigh j x + 1))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : Parameter → V,
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ⊤ (fun p => energy (freeRayleigh j) T W p (b p)) 0 ∧
      ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
        (∀ y, energy (freeRayleigh j) T W p (b p) ≤ energy (freeRayleigh j) T W p y) ∧
        ∀ x, (∀ y, energy (freeRayleigh j) T W p x ≤ energy (freeRayleigh j) T W p y) → x = b p := by
  obtain ⟨r, d, hr, hd, b, hba, hb0, he, hlocal⟩ :=
    exists_joint_strict_minimum_on_ball (freeRayleigh j) T W
      (contDiff_freeRayleigh j ⊤) hTa hWa (fderiv_freeRayleigh_zero j)
      (Research.HFExactResponse.reference_hessian_bijective j)
      (fun y => (hessian_freeRayleigh_zero j y).ge)
  let a := C + T 0 + W 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [hT 0, hW 0]
  let δ := min d (min (1 / (2 * C)) (min (g / (8 * a)) (r ^ 2 / (8 * a))))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hδd : δ ≤ d := min_le_left _ _
  have hδC : δ * C ≤ 1 / 2 := by
    have hh : δ ≤ 1 / (2 * C) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
    nlinarith
  have hδg : 2 * δ * a ≤ g / 4 := by
    have hh : δ ≤ g / (8 * a) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 8 * a)).mp hh
    nlinarith
  have hδr : 2 * δ * a ≤ r ^ 2 / 4 := by
    have hh : δ ≤ r ^ 2 / (8 * a) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 8 * a)).mp hh
    nlinarith
  refine ⟨δ, hδ, b, hba, hb0, he, ?_⟩
  intro p hp hlam
  have hp₁ : |p.1| ≤ δ :=
    (show |p.1| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_fst_le p).trans hp.le
  have hp₂ : p.2 ≤ δ := (le_abs_self _).trans
    ((show |p.2| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_snd_le p).trans hp.le)
  let ε := 2 * δ * a
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hεg : ε < g := by dsimp [ε]; linarith
  have hεratio : ε / g ≤ 1 / 2 := (div_le_iff₀ hg).mpr (by dsimp [ε]; linarith)
  have hweight : 0 < 1 - ε / g := by linarith
  have hεnorm : ε / (1 - ε / g) ≤ 2 * ε := by
    apply (div_le_iff₀ hweight).mpr
    have hh := mul_le_mul_of_nonneg_left hεratio hε
    nlinarith
  have hcompetitive (y : V)
      (hy : energy (freeRayleigh j) T W p y ≤ energy (freeRayleigh j) T W p 0) : ‖y‖ < r := by
    have hc : freeRayleigh j y + p.1 * T y + p.2 * W y ≤ p.1 * T 0 + p.2 * W 0 := by
      simpa only [energy, freeRayleigh_zero, zero_add] using hy
    have hbudget := competitive_parameter_budget (freeRayleigh_nonneg j y) (hT y) (hW y)
      (hT 0) (hW 0) hδ.le (hbound y) hp₁ hlam hp₂ hδC hc
    have hbudget' : freeRayleigh j y ≤ ε := by
      have hh : C + T 0 + W 0 ≤ a := by dsimp [a]; linarith
      exact hbudget.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have hb := (competitive_hilbert_graph_form_control j (singleFrame y)
      hg hεg hgap hbudget').2.2
    have hn : ‖y‖ ^ 2 ≤ ε / (1 - ε / g) := by
      simpa [singleFrame, Fin.sum_univ_two] using hb
    nlinarith [norm_nonneg y]
  obtain ⟨_, _, hstrict⟩ := hlocal p (lt_of_lt_of_le hp hδd)
  have hbref : energy (freeRayleigh j) T W p (b p) ≤ energy (freeRayleigh j) T W p 0 := by
    by_cases hz : b p = 0
    · rw [hz]
    · exact (hstrict 0 (by simpa using hr) hz).le
  have hstrictall (y : V) (hne : b p ≠ y) :
      energy (freeRayleigh j) T W p (b p) < energy (freeRayleigh j) T W p y := by
    by_cases hy : energy (freeRayleigh j) T W p y ≤ energy (freeRayleigh j) T W p 0
    · exact hstrict y (hcompetitive y hy) hne
    · exact lt_of_le_of_lt hbref (lt_of_not_ge hy)
  refine ⟨?_, ?_⟩
  · intro y
    by_cases hy : b p = y
    · rw [hy]
    · exact (hstrictall y hy).le
  · intro x hx
    by_contra hne
    exact not_lt_of_ge (hx (b p)) (hstrictall x (Ne.symm hne))

end Global

section Homogeneous
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedSpace ℝ K]
  [IsScalarTower ℝ ℂ K]

def homogeneousJointEnergy (T W : K →L[ℝ] K →L[ℝ] ℝ) (U : K)
    (L : V →L[ℂ] K) (p : Parameter) (a : ℂ) (x : V) : ℝ :=
  ‖x‖ ^ 2 + p.1 * T (a • U + L x) (a • U + L x) +
    p.2 * W (a • U + L x) (a • U + L x)

def jointRayleighEnergy (j : V →L[ℂ] H) (T W : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℂ] K) (p : Parameter) (x : V) : ℝ :=
  energy (freeRayleigh j) (rayleighInteraction j T U (L.restrictScalars ℝ))
    (rayleighInteraction j W U (L.restrictScalars ℝ)) p x

theorem normalized_quadratic_chart_identity (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hscale : ∀ (c : ℂ) (u : K), B (c • u) (c • u) = ‖c‖ ^ 2 * B u u)
    (a : ℂ) (x : V) (ha : a ≠ 0) (hn : ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1) :
    ‖x‖ ^ 2 = freeRayleigh j (a⁻¹ • x) ∧
      B (a • U + L x) (a • U + L x) =
        rayleighInteraction j B U (L.restrictScalars ℝ) (a⁻¹ • x) := by
  have h0 := normalized_chart_energy_identity j B U L hscale 0 a x ha hn
  have h1 := normalized_chart_energy_identity j B U L hscale 1 a x ha hn
  simp only [homogeneousEnergy, rayleighEnergy, zero_mul, add_zero] at h0
  simp only [homogeneousEnergy, rayleighEnergy, one_mul] at h1
  exact ⟨h0, by linarith⟩

theorem normalized_joint_chart_identity (j : V →L[ℂ] H)
    (T W : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hTscale : ∀ (c : ℂ) (u : K), T (c • u) (c • u) = ‖c‖ ^ 2 * T u u)
    (hWscale : ∀ (c : ℂ) (u : K), W (c • u) (c • u) = ‖c‖ ^ 2 * W u u)
    (p : Parameter) (a : ℂ) (x : V) (ha : a ≠ 0)
    (hn : ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1) :
    homogeneousJointEnergy T W U L p a x = jointRayleighEnergy j T W U L p (a⁻¹ • x) := by
  obtain ⟨hf, ht⟩ := normalized_quadratic_chart_identity j T U L hTscale a x ha hn
  have hw := (normalized_quadratic_chart_identity j W U L hWscale a x ha hn).2
  unfold homogeneousJointEnergy jointRayleighEnergy energy
  rw [hf, ht, hw]

theorem normalized_joint_chart_attains (j : V →L[ℂ] H)
    (T W : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hTscale : ∀ (c : ℂ) (u : K), T (c • u) (c • u) = ‖c‖ ^ 2 * T u u)
    (hWscale : ∀ (c : ℂ) (u : K), W (c • u) (c • u) = ‖c‖ ^ 2 * W u u)
    (p : Parameter) (y : V) :
    ∃ a : ℂ, ∃ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 ∧
      homogeneousJointEnergy T W U L p a x = jointRayleighEnergy j T W U L p y ∧
      a ≠ 0 ∧ x = a • y := by
  obtain ⟨a, x, hn, _, ha, hx⟩ := normalized_chart_attains j W U L hWscale 0 y
  refine ⟨a, x, hn, ?_, ha, hx⟩
  rw [normalized_joint_chart_identity j T W U L hTscale hWscale p a x ha hn, hx,
    inv_smul_smul₀ ha]

/-- Every competitive normalized state has nonzero reference overlap,
derived from the actual relative kinetic bound and the full virtual gap. -/
theorem normalized_joint_minimum_of_graph_minimum (j : V →L[ℂ] H)
    (T W : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hTscale : ∀ (c : ℂ) (u : K), T (c • u) (c • u) = ‖c‖ ^ 2 * T u u)
    (hWscale : ∀ (c : ℂ) (u : K), W (c • u) (c • u) = ‖c‖ ^ 2 * W u u)
    (hT : ∀ u, 0 ≤ T u u) (hW : ∀ u, 0 ≤ W u u)
    (C δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
      T (a • U + L x) (a • U + L x) ≤ C * (‖x‖ ^ 2 + 1))
    (hδC : δ * C ≤ 1 / 2) {g : ℝ}
    (hsmall : 2 * δ * (C + T U U + W U U) < g)
    (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (p : Parameter) (hp : ‖p‖ ≤ δ) (hlam : 0 ≤ p.2)
    (b : V) (hmin : ∀ y, jointRayleighEnergy j T W U L p b ≤ jointRayleighEnergy j T W U L p y)
    (hunique : ∀ x, (∀ y, jointRayleighEnergy j T W U L p x ≤
      jointRayleighEnergy j T W U L p y) → x = b) :
    ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
      jointRayleighEnergy j T W U L p b ≤ homogeneousJointEnergy T W U L p a x ∧
      (homogeneousJointEnergy T W U L p a x = jointRayleighEnergy j T W U L p b →
        a ≠ 0 ∧ x = a • b) := by
  have href : jointRayleighEnergy j T W U L p b ≤ p.1 * T U U + p.2 * W U U := by
    simpa [jointRayleighEnergy, energy, freeRayleigh_eq, rayleighInteraction] using hmin 0
  have hτ : |p.1| ≤ δ :=
    (show |p.1| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_fst_le p).trans hp
  have hl : p.2 ≤ δ := (le_abs_self _).trans
    ((show |p.2| ≤ ‖p‖ from by simpa only [Real.norm_eq_abs] using norm_snd_le p).trans hp)
  intro a x hn
  have ha_of_comp (hc : homogeneousJointEnergy T W U L p a x ≤ p.1 * T U U + p.2 * W U U) : a ≠ 0 := by
    have hb := competitive_parameter_budget (sq_nonneg ‖x‖)
      (hT (a • U + L x)) (hW (a • U + L x)) (hT U) (hW U)
      hδ (hbound a x hn) hτ hlam hl hδC hc
    intro ha
    have hj : ‖j x‖ ^ 2 = 1 := by simpa [ha] using hn
    have hgx := hgap x
    rw [hj, mul_one] at hgx
    linarith
  constructor
  · by_cases hc : homogeneousJointEnergy T W U L p a x ≤ p.1 * T U U + p.2 * W U U
    · rw [normalized_joint_chart_identity j T W U L hTscale hWscale p a x (ha_of_comp hc) hn]
      exact hmin _
    · exact href.trans (le_of_lt (lt_of_not_ge hc))
  · intro heq
    have ha := ha_of_comp (heq.trans_le href)
    have he := normalized_joint_chart_identity j T W U L hTscale hWscale p a x ha hn
    have hy : a⁻¹ • x = b := hunique _
      (fun y => (he.symm.trans heq).trans_le (hmin y))
    refine ⟨ha, ?_⟩
    calc
      x = a • (a⁻¹ • x) := (smul_inv_smul₀ ha x).symm
      _ = a • b := congrArg (fun z : V => a • z) hy

variable [CompleteSpace V]

/-- Joint analytic minimum on the entire normalized complex reference-line
plus virtual sphere, with unique minimizing complex line. -/
theorem exists_joint_normalized_minimum (j : V →L[ℂ] H)
    (T W : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hTscale : ∀ (c : ℂ) (u : K), T (c • u) (c • u) = ‖c‖ ^ 2 * T u u)
    (hWscale : ∀ (c : ℂ) (u : K), W (c • u) (c • u) = ‖c‖ ^ 2 * W u u)
    (hT : ∀ u, 0 ≤ T u u) (hW : ∀ u, 0 ≤ W u u)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
      T (a • U + L x) (a • U + L x) ≤ C * (‖x‖ ^ 2 + 1))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : Parameter → V,
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ⊤ (fun p => jointRayleighEnergy j T W U L p (b p)) 0 ∧
      ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
        (∃ a : ℂ, ∃ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 ∧
          homogeneousJointEnergy T W U L p a x = jointRayleighEnergy j T W U L p (b p)) ∧
        ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
          jointRayleighEnergy j T W U L p (b p) ≤ homogeneousJointEnergy T W U L p a x ∧
          (homogeneousJointEnergy T W U L p a x = jointRayleighEnergy j T W U L p (b p) →
            a ≠ 0 ∧ x = a • b p) := by
  let Tg := rayleighInteraction j T U (L.restrictScalars ℝ)
  let Wg := rayleighInteraction j W U (L.restrictScalars ℝ)
  have hTg : ∀ x, 0 ≤ Tg x := fun x => div_nonneg (hT _) (by positivity)
  have hWg : ∀ x, 0 ≤ Wg x := fun x => div_nonneg (hW _) (by positivity)
  have hTbound (y : V) : Tg y ≤ C * (freeRayleigh j y + 1) := by
    obtain ⟨a, x, hn, _, ha, hx⟩ := normalized_chart_attains j T U L hTscale 0 y
    obtain ⟨hf, ht⟩ := normalized_quadratic_chart_identity j T U L hTscale a x ha hn
    have hxy : a⁻¹ • x = y := by rw [hx, inv_smul_smul₀ ha]
    rw [hxy] at hf ht
    have hh := hbound a x hn
    rwa [hf, ht] at hh
  obtain ⟨d, hd, b, hba, hb0, he, hglobal⟩ := exists_joint_global_rayleigh_minimum j Tg Wg
    (contDiff_rayleighInteraction j T U (L.restrictScalars ℝ) ⊤)
    (contDiff_rayleighInteraction j W U (L.restrictScalars ℝ) ⊤)
    hTg hWg C hC hTbound hg hgap
  let a := C + T U U + W U U + 1
  have ha : 0 < a := by dsimp [a]; linarith [hT U, hW U]
  let δ := min d (min (1 / (2 * C)) (g / (8 * a)))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity) (by positivity))
  have hδd : δ ≤ d := min_le_left _ _
  have hδC : δ * C ≤ 1 / 2 := by
    have hh : δ ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
    nlinarith
  have hsmall : 2 * δ * (C + T U U + W U U) < g := by
    have hh : δ ≤ g / (8 * a) := (min_le_right _ _).trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 8 * a)).mp hh
    have hsum : C + T U U + W U U ≤ a := by dsimp [a]; linarith
    have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * δ by positivity)
    nlinarith
  refine ⟨δ, hδ, b, hba, hb0, he, ?_⟩
  intro p hp hlam
  obtain ⟨hm, hu⟩ := hglobal p (lt_of_lt_of_le hp hδd) hlam
  constructor
  · obtain ⟨a, x, hn, he, _, _⟩ := normalized_joint_chart_attains j T W U L hTscale hWscale p (b p)
    exact ⟨a, x, hn, he⟩
  · exact normalized_joint_minimum_of_graph_minimum j T W U L hTscale hWscale hT hW
      C δ hδ.le hbound hδC hsmall hgap p hp.le hlam (b p) hm hu

end Homogeneous

end Research.HFExactJoint
