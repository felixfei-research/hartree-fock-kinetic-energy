import Research.HFRationalKinetic

/-! # Integer families retaining their auxiliary physical minimizers -/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFIntegerScaling

open Research.HFDilationVariational

variable {N : Type*} [Fintype N]

/-- Both original auxiliary minimizers and their actual physical dilates.
The small-coupling states remain available for any additional proved
ground-state protection or occupied-plane theorem. -/
structure ScaledMinima (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position)
    (s d : ℝ) (M : ℕ) where
  kinetic_pos : 0 < s
  multiplier_pos : 0 < (M : ℝ)
  auxiliaryExact : CorrelatedState
  auxiliaryHF : HFState
  exactMinimum : IsGlobalMinimum (correlatedEnergy Z A s (1 / (M : ℝ))) auxiliaryExact
  hfMinimum : IsGlobalMinimum (hfEnergy Z A s (1 / (M : ℝ))) auxiliaryHF
  auxiliaryBound : Research.HFDilation.kinetic auxiliaryExact.1.2 -
    Research.HFDilation.kinetic auxiliaryHF.1.2 ≤ -d * (1 / (M : ℝ)) ^ 2
  exactPhysicalMinimum : IsGlobalMinimum
    (correlatedEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1)
    (correlatedDilation (s * (M : ℝ)) (mul_pos kinetic_pos multiplier_pos) auxiliaryExact)
  hfPhysicalMinimum : IsGlobalMinimum
    (hfEnergy (fun j => (M : ℝ) * Z j) (fun j => ((M : ℝ) * s)⁻¹ • A j) 1 1)
    (hfDilation (s * (M : ℝ)) (mul_pos kinetic_pos multiplier_pos) auxiliaryHF)
  physicalBound :
    Research.HFDilation.kinetic
      (correlatedDilation (s * (M : ℝ)) (mul_pos kinetic_pos multiplier_pos) auxiliaryExact).1.2 -
    Research.HFDilation.kinetic
      (hfDilation (s * (M : ℝ)) (mul_pos kinetic_pos multiplier_pos) auxiliaryHF).1.2 ≤ -(s ^ 2 * d)

namespace ScaledMinima

variable {Z : N → ℝ} {A : N → Research.HFVirtualSpace.Position} {s d : ℝ} {M : ℕ}

def physicalExact (P : ScaledMinima Z A s d M) : CorrelatedState :=
  correlatedDilation (s * (M : ℝ)) (mul_pos P.kinetic_pos P.multiplier_pos) P.auxiliaryExact

def physicalHF (P : ScaledMinima Z A s d M) : HFState :=
  hfDilation (s * (M : ℝ)) (mul_pos P.kinetic_pos P.multiplier_pos) P.auxiliaryHF

theorem physicalExact_eq (P : ScaledMinima Z A s d M) :
    P.physicalExact = correlatedDilation (s * (M : ℝ))
      (mul_pos P.kinetic_pos P.multiplier_pos) P.auxiliaryExact := rfl

theorem physicalHF_eq (P : ScaledMinima Z A s d M) :
    P.physicalHF = hfDilation (s * (M : ℝ))
      (mul_pos P.kinetic_pos P.multiplier_pos) P.auxiliaryHF := rfl

end ScaledMinima

/-- The integer threshold can absorb any additional positive coupling cap
after the kinetic coefficient and the uniform kinetic margin are fixed. -/
theorem exists_scaled_minima_with_cap
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position)
    (d lam0 : ℝ) (hlam0 : 0 < lam0)
    (hmin : ∀ lam : ℝ, 0 < lam → lam ≤ lam0 → ∃ u : CorrelatedState, ∃ v : HFState,
      (∀ w : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam w) ∧
      (∀ w : HFState, hfEnergy Z A s lam v ≤ hfEnergy Z A s lam w) ∧
      Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -d * lam ^ 2)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      0 < 1 / (M : ℝ) ∧ 1 / (M : ℝ) ≤ lam0 ∧ 1 / (M : ℝ) ≤ cap ∧
        Nonempty (ScaledMinima Z A s d M) := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max (1 / lam0) (1 / cap))
  have hM0lam : 1 / lam0 < (M0 : ℝ) := (le_max_left _ _).trans_lt hM0
  have hM0pos : (0 : ℝ) < M0 := (one_div_pos.mpr hlam0).trans hM0lam
  refine ⟨M0, by exact_mod_cast hM0pos, ?_⟩
  intro M hM
  have hMM : (M0 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := hM0pos.trans_le hMM
  let lam : ℝ := 1 / (M : ℝ)
  have hlam : 0 < lam := one_div_pos.mpr hMpos
  have hrec (δ : ℝ) (hδ : 0 < δ) (hh : 1 / δ < (M : ℝ)) : lam ≤ δ := by
    apply (div_le_iff₀ hMpos).mpr
    have hh' := (div_lt_iff₀ hδ).mp hh
    nlinarith
  have hl : lam ≤ lam0 := hrec lam0 hlam0 (hM0lam.trans_le hMM)
  have hc : lam ≤ cap := hrec cap hcap (((le_max_right _ _).trans_lt hM0).trans_le hMM)
  obtain ⟨u, v, hu, hv, hk⟩ := hmin lam hlam hl
  have hfactor : s / lam = s * (M : ℝ) := by dsimp [lam]; field_simp
  have hcharges : (fun j => Z j / lam) = (fun j => (M : ℝ) * Z j) := by
    funext j
    dsimp [lam]
    field_simp
  have hpositions : (fun j => (lam / s) • A j) = (fun j => ((M : ℝ) * s)⁻¹ • A j) := by
    funext j
    congr 1
    dsimp [lam]
    field_simp
  have hu' := (correlated_minimum_scaling Z A hs hlam u).mp hu
  have hv' := (hf_minimum_scaling Z A hs hlam v).mp hv
  simp only [hfactor, hcharges, hpositions] at hu' hv'
  refine ⟨hlam, hl, hc, ⟨{
    kinetic_pos := hs
    multiplier_pos := hMpos
    auxiliaryExact := u
    auxiliaryHF := v
    exactMinimum := hu
    hfMinimum := hv
    auxiliaryBound := hk
    exactPhysicalMinimum := hu'
    hfPhysicalMinimum := hv'
    physicalBound := ?_
  }⟩⟩
  have hkin := kinetic_difference_scaling u v hs hlam
  simp only [hfactor] at hkin
  rw [hkin]
  calc
    _ ≤ (s * (M : ℝ)) ^ 2 * (-d * lam ^ 2) := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ = -(s ^ 2 * d) := by dsimp [lam]; field_simp

end Research.HFIntegerScaling
