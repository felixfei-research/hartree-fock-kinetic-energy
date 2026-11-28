import Research.HFExactOperator
import Research.HFFormResolvent

/-!
# Actual spectral isolation of the fermionic Coulomb ground state

The full physical H¹ orthogonal gap yields coercivity after the genuine
rank-one correction. This constructs bounded inverses on the complete
unbounded operator domain, without a spatial discretization.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactIsolation

open Function Research.HFExactPhysicalSpace Research.HFExactOperator
open scoped InnerProductSpace ComplexConjugate

local instance : NormedAddCommGroup fermionicSpace := inferInstance
local instance : NormedSpace ℂ fermionicSpace := inferInstance

variable {N : Type*} [Fintype N] {s lam E gap : ℝ}
variable {Z : N → ℝ} {A : N → Research.HFTensorSpectral.Position}

abbrev Minimum (s lam E gap : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) :=
  Research.HFExactProtection.ProtectedMinimum s lam E gap Z A

def groundCoefficient (P : fermionicSpace) : fermionicSpace →L[ℂ] ℂ :=
  (innerSL ℂ (inclusion P)).comp inclusion

theorem groundCoefficient_apply (P U : fermionicSpace) :
    groundCoefficient P U = ⟪inclusion P, inclusion U⟫_ℂ := rfl

def massForm : fermionicSpace →L⋆[ℂ] fermionicSpace →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp inclusion inclusion

theorem massForm_apply (U V : fermionicSpace) :
    massForm U V = ⟪inclusion U, inclusion V⟫_ℂ := rfl

theorem inclusion_inner_self_re (U : fermionicSpace) :
    (⟪inclusion U, inclusion U⟫_ℂ).re = ‖inclusion U‖ ^ 2 :=
  spin_inner_self_re U.val

def rankOneForm (P : fermionicSpace) : fermionicSpace →L⋆[ℂ] fermionicSpace →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp (groundCoefficient P) (groundCoefficient P)

theorem rankOneForm_apply (P U V : fermionicSpace) :
    rankOneForm P U V = starRingEnd ℂ ⟪inclusion P, inclusion U⟫_ℂ *
      ⟪inclusion P, inclusion V⟫_ℂ := by
  change ⟪(⟪inclusion P, inclusion U⟫_ℂ : ℂ), ⟪inclusion P, inclusion V⟫_ℂ⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm]

theorem rankOneForm_diagonal (P U : fermionicSpace) :
    (rankOneForm P U U).re = ‖⟪inclusion P, inclusion U⟫_ℂ‖ ^ 2 := by
  change (⟪groundCoefficient P U, groundCoefficient P U⟫_ℂ).re = ‖groundCoefficient P U‖ ^ 2
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (groundCoefficient P U)).symm

def remainder (P U : fermionicSpace) : fermionicSpace :=
  U - groundCoefficient P U • P

theorem protected_norm (p : Minimum s lam E gap Z A) :
    ‖inclusion (stateDomain p.state)‖ = 1 := by
  have h := protectedMinimum_mass p
  nlinarith [norm_nonneg (inclusion (stateDomain p.state))]

theorem remainder_orthogonal (p : Minimum s lam E gap Z A) (U : fermionicSpace) :
    ⟪inclusion (stateDomain p.state), inclusion (remainder (stateDomain p.state) U)⟫_ℂ = 0 := by
  simp only [remainder, map_sub, map_smul, inner_sub_right, inner_smul_right,
    groundCoefficient_apply, inner_self_eq_norm_sq_to_K, protected_norm]
  norm_num

theorem remainder_mass (p : Minimum s lam E gap Z A) (U : fermionicSpace) :
    ‖inclusion (remainder (stateDomain p.state) U)‖ ^ 2 = ‖inclusion U‖ ^ 2 -
      ‖⟪inclusion (stateDomain p.state), inclusion U⟫_ℂ‖ ^ 2 := by
  simpa only [remainder, map_sub, map_smul, groundCoefficient_apply] using
    Research.HFTensorSpectral.rank_one_remainder_norm (inclusion (stateDomain p.state))
      (inclusion U) (protected_norm p)

theorem remainder_energy (p : Minimum s lam E gap Z A) (U : fermionicSpace) :
    Research.HFExactProtection.physicalEnergy s lam Z A
        (remainder (stateDomain p.state) U).val -
      E * ‖inclusion (remainder (stateDomain p.state) U)‖ ^ 2 =
    Research.HFExactProtection.physicalEnergy s lam Z A U.val - E * ‖inclusion U‖ ^ 2 := by
  have hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p.state ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q := by
    intro q
    rw [p.value]
    exact p.lower q
  have h := Research.HFExactProtection.shiftedForm_remove_ground lam p.state hmin
    (groundCoefficient (stateDomain p.state) U) U
  simp only [Research.HFExactProtection.shiftedForm_diagonal, p.value] at h
  exact h

def penalizedForm (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 ≤ lam)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFTensorSpectral.Position)
    (E a : ℝ) (P : fermionicSpace) :
    fermionicSpace →L⋆[ℂ] fermionicSpace →L[ℂ] ℂ :=
  (coulombEnergyForm s hs lam hlam Z hZ A).form -
    ((formShift s hs Z hZ + a : ℝ) : ℂ) • massForm +
    ((2 * (a - E) : ℝ) : ℂ) • rankOneForm P

theorem penalizedForm_apply (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (a : ℝ) (P U V : fermionicSpace) :
    penalizedForm s hs lam hlam Z hZ A E a P U V =
      (coulombEnergyForm s hs lam hlam Z hZ A).form U V -
      ((formShift s hs Z hZ + a : ℝ) : ℂ) * ⟪inclusion U, inclusion V⟫_ℂ +
      ((2 * (a - E) : ℝ) : ℂ) * starRingEnd ℂ ⟪inclusion P, inclusion U⟫_ℂ *
        ⟪inclusion P, inclusion V⟫_ℂ := by
  simp only [penalizedForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, massForm_apply, rankOneForm_apply, mul_assoc]

theorem penalizedForm_diagonal (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (a : ℝ) (P U : fermionicSpace) :
    (penalizedForm s hs lam hlam Z hZ A E a P U U).re =
      Research.HFExactProtection.physicalEnergy s lam Z A U.val - a * ‖inclusion U‖ ^ 2 +
        2 * (a - E) * ‖⟪inclusion P, inclusion U⟫_ℂ‖ ^ 2 := by
  simp only [penalizedForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    coulombEnergyForm_re, massForm_apply, rankOneForm_diagonal,
    inclusion_inner_self_re, Research.HFExactProtection.physicalForm_diagonal]
  ring

theorem penalizedForm_hermitian (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (a : ℝ) (P U V : fermionicSpace) :
    starRingEnd ℂ (penalizedForm s hs lam hlam Z hZ A E a P V U) =
      penalizedForm s hs lam hlam Z hZ A E a P U V := by
  have hr : starRingEnd ℂ (rankOneForm P V U) = rankOneForm P U V :=
    inner_conj_symm (𝕜 := ℂ) (groundCoefficient P U) (groundCoefficient P V)
  simp only [penalizedForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, map_add, map_sub, map_mul,
    Complex.conj_ofReal, massForm_apply, inner_conj_symm,
    (coulombEnergyForm s hs lam hlam Z hZ A).hermitian, hr]

/-- The genuine physical gap gives a positive mass lower bound on the
rank-one corrected full form for every energy strictly inside the gap. -/
theorem penalizedForm_mass_lower (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (U : fermionicSpace) :
    min (a - E) (gap - (a - E)) * ‖inclusion U‖ ^ 2 ≤
      (penalizedForm s hs lam hlam Z hZ A E a (stateDomain p.state) U U).re := by
  let V := remainder (stateDomain p.state) U
  have hg := p.separated V (remainder_orthogonal p U)
  have he := remainder_energy p U
  have hm := remainder_mass p U
  change gap * ‖inclusion V‖ ^ 2 ≤
    Research.HFExactProtection.physicalEnergy s lam Z A V.val - E * ‖inclusion V‖ ^ 2 at hg
  change Research.HFExactProtection.physicalEnergy s lam Z A V.val - E * ‖inclusion V‖ ^ 2 = _ at he
  change ‖inclusion V‖ ^ 2 = _ at hm
  rw [he] at hg
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (a - E) (gap - (a - E)))
    (sq_nonneg ‖⟪inclusion (stateDomain p.state), inclusion U⟫_ℂ‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (a - E) (gap - (a - E)))
    (sq_nonneg ‖inclusion V‖)
  rw [penalizedForm_diagonal]
  rw [hm] at hg h2
  nlinarith only [hg, h1, h2]

private theorem penalizedForm_lower (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : E < a) (hag : a < E + gap) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : fermionicSpace,
      c * ‖U‖ ^ 2 ≤ (penalizedForm s hs lam hlam Z hZ A E a (stateDomain p.state) U U).re := by
  let d := min (a - E) (gap - (a - E))
  have hd : 0 < d := lt_min (sub_pos.mpr ha) (by linarith)
  let D := max (formShift s hs Z hZ + a) 0
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨c, hc, hb⟩ := (coulombEnergyForm s hs lam hlam Z hZ A).lower
  refine ⟨c * d / (d + D), by positivity, ?_⟩
  intro U
  let b := (penalizedForm s hs lam hlam Z hZ A E a (stateDomain p.state) U U).re
  have hmass : d * ‖inclusion U‖ ^ 2 ≤ b := penalizedForm_mass_lower hs hlam hZ p a U
  have hbasic : c * ‖U‖ ^ 2 ≤ b + D * ‖inclusion U‖ ^ 2 := by
    have h := hb U
    rw [coulombEnergyForm_re, Research.HFExactProtection.physicalForm_diagonal,
      inclusion_inner_self_re] at h
    have hD' := mul_le_mul_of_nonneg_right (le_max_left (formShift s hs Z hZ + a) 0)
      (sq_nonneg ‖inclusion U‖)
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr ha).le)
      (sq_nonneg ‖⟪inclusion (stateDomain p.state), inclusion U⟫_ℂ‖)
    dsimp only [b]
    rw [penalizedForm_diagonal]
    dsimp only [D]
    nlinarith only [h, hD', hp]
  calc
    c * d / (d + D) * ‖U‖ ^ 2 = (c * ‖U‖ ^ 2 * d) / (d + D) := by ring
    _ ≤ b := (div_le_iff₀ (by positivity : 0 < d + D)).mpr (by
      have h1 := mul_le_mul_of_nonneg_right hbasic hd.le
      have h2 := mul_le_mul_of_nonneg_right hmass hD
      nlinarith only [h1, h2])

/-- No new form-domain assumption is used: the gap-interval correction is
coercive in the original complete physical H¹ norm. -/
def gapEnergyForm (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : E < a) (hag : a < E + gap) :
    Research.HFVirtualSpace.CoerciveHermitianForm fermionicSpace where
  form := penalizedForm s hs lam hlam Z hZ A E a (stateDomain p.state)
  hermitian := penalizedForm_hermitian hs hlam hZ a (stateDomain p.state)
  lower := penalizedForm_lower hs hlam hZ p a ha hag

theorem protected_complex_equation (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (V : fermionicSpace) :
    (coulombEnergyForm s hs lam hlam Z hZ A).form (stateDomain p.state) V -
      (formShift s hs Z hZ : ℂ) * ⟪inclusion (stateDomain p.state), inclusion V⟫_ℂ =
        (E : ℂ) * ⟪inclusion (stateDomain p.state), inclusion V⟫_ℂ := by
  have h := Research.HFFormRepresentation.complex_representation_of_real
    (coulombEnergyForm s hs lam hlam Z hZ A) inclusion (formShift s hs Z hZ)
    (stateDomain p.state) ((E : ℂ) • inclusion (stateDomain p.state)) (by
      intro U
      rw [coulombEnergyForm_re, add_sub_cancel_right]
      simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact p.equation U) V
  simpa only [inner_smul_left, Complex.conj_ofReal] using h

def actualCorrection (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : E < a) (hag : a < E + gap) :
    Research.HFFormResolvent.CorrectionData
      (coulombEnergyForm s hs lam hlam Z hZ A) (gapEnergyForm hs hlam hZ p a ha hag)
      inclusion (formShift s hs Z hZ) E a (stateDomain p.state) where
  normalized := protectedMinimum_mass p
  parameter_gt := ha
  eigen := protected_complex_equation hs hlam hZ p
  corrected := penalizedForm_apply hs hlam hZ a (stateDomain p.state)

/-- A bounded two-sided inverse is required on the whole original operator
domain. This is the standard resolvent certificate for an unbounded operator. -/
def HasRealResolvent (T : Physical →ₗ.[ℂ] Physical) (a : ℝ) : Prop :=
  ∃ R : Physical →L[ℂ] Physical,
    (∀ f : Physical, ∃ hx : R f ∈ T.domain,
      T ⟨R f, hx⟩ - (a : ℂ) • R f = f) ∧
    (∀ x : T.domain, R (T x - (a : ℂ) • (x : Physical)) = (x : Physical))

/-- Every real point between the actual ground energy and its full physical
gap has a bounded inverse on the entire operator domain. -/
theorem resolvent_above_ground (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : E < a) (hag : a < E + gap) :
    HasRealResolvent (coulombOperator s hs lam hlam Z hZ A) a :=
  (actualCorrection hs hlam hZ p a ha hag).exists_bounded_two_sided_inverse
    inclusion_injective inclusion_denseRange

def belowForm (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j) (a : ℝ) :
    fermionicSpace →L⋆[ℂ] fermionicSpace →L[ℂ] ℂ :=
  Research.HFFormResolvent.shiftedForm (coulombEnergyForm s hs lam hlam Z hZ A)
    inclusion (formShift s hs Z hZ) a

theorem belowForm_diagonal (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (a : ℝ) (U : fermionicSpace) :
    (belowForm (A := A) hs hlam hZ a U U).re =
      Research.HFExactProtection.physicalEnergy s lam Z A U.val - a * ‖inclusion U‖ ^ 2 := by
  simp only [belowForm, Research.HFFormResolvent.shiftedForm_apply, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    coulombEnergyForm_re, inclusion_inner_self_re,
    Research.HFExactProtection.physicalForm_diagonal]
  ring

private theorem belowForm_lower (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : a < E) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : fermionicSpace, c * ‖U‖ ^ 2 ≤ (belowForm (A := A) hs hlam hZ a U U).re := by
  let d := E - a
  have hd : 0 < d := sub_pos.mpr ha
  let D := max (formShift s hs Z hZ + a) 0
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨c, hc, hb⟩ := (coulombEnergyForm s hs lam hlam Z hZ A).lower
  refine ⟨c * d / (d + D), by positivity, ?_⟩
  intro U
  let b := (belowForm (A := A) hs hlam hZ a U U).re
  have hmass : d * ‖inclusion U‖ ^ 2 ≤ b := by
    have h := protectedMinimum_form_lower p U
    dsimp only [b, d]
    rw [belowForm_diagonal]
    linarith only [h]
  have hbasic : c * ‖U‖ ^ 2 ≤ b + D * ‖inclusion U‖ ^ 2 := by
    have h := hb U
    rw [coulombEnergyForm_re, Research.HFExactProtection.physicalForm_diagonal,
      inclusion_inner_self_re] at h
    have hD' := mul_le_mul_of_nonneg_right (le_max_left (formShift s hs Z hZ + a) 0)
      (sq_nonneg ‖inclusion U‖)
    dsimp only [b, D]
    rw [belowForm_diagonal]
    linarith only [h, hD']
  calc
    c * d / (d + D) * ‖U‖ ^ 2 = (c * ‖U‖ ^ 2 * d) / (d + D) := by ring
    _ ≤ b := (div_le_iff₀ (by positivity : 0 < d + D)).mpr (by
      have h1 := mul_le_mul_of_nonneg_right hbasic hd.le
      have h2 := mul_le_mul_of_nonneg_right hmass hD
      nlinarith only [h1, h2])

def belowEnergyForm (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : a < E) :
    Research.HFVirtualSpace.CoerciveHermitianForm fermionicSpace where
  form := belowForm (A := A) hs hlam hZ a
  hermitian := Research.HFFormResolvent.shiftedForm_hermitian _ _ _ _
  lower := belowForm_lower hs hlam hZ p a ha

/-- No real spectral point lies below the actual variational ground energy. -/
theorem resolvent_below_ground (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (a : ℝ) (ha : a < E) :
    HasRealResolvent (coulombOperator s hs lam hlam Z hZ A) a :=
  Research.HFFormResolvent.exists_bounded_inverse_of_coercive_shift
    (coulombEnergyForm s hs lam hlam Z hZ A) (belowEnergyForm hs hlam hZ p a ha)
    inclusion inclusion_injective inclusion_denseRange (formShift s hs Z hZ) a
    (Research.HFFormResolvent.shiftedForm_apply _ _ _ _)

/-- The ground eigenspace of the actual unbounded operator is exactly one
complex line. This does not identify ordered vectors differing by phase. -/
theorem ground_eigenspace_line (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (hgap : 0 < gap)
    (x : (coulombOperator s hs lam hlam Z hZ A).domain)
    (hx : coulombOperator s hs lam hlam Z hZ A x = (E : ℂ) • (x : Physical)) :
    ∃ c : ℂ, (x : Physical) = c • inclusion (stateDomain p.state) := by
  obtain ⟨U, hU, he⟩ := coulombOperator_form s hs lam hlam Z hZ A x
  have henergy : Research.HFExactProtection.physicalEnergy s lam Z A U.val = E * ‖inclusion U‖ ^ 2 := by
    have h := he U
    rw [hx, ← hU] at h
    simpa only [Research.HFExactProtection.physicalForm_diagonal, inner_smul_left,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inclusion_inner_self_re] using h
  let V := remainder (stateDomain p.state) U
  have hg := p.separated V (remainder_orthogonal p U)
  have hev := remainder_energy p U
  change Research.HFExactProtection.physicalEnergy s lam Z A V.val - E * ‖inclusion V‖ ^ 2 = _ at hev
  change gap * ‖inclusion V‖ ^ 2 ≤
    Research.HFExactProtection.physicalEnergy s lam Z A V.val - E * ‖inclusion V‖ ^ 2 at hg
  rw [hev, henergy, sub_self] at hg
  have hn2 : ‖inclusion V‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hg hgap) (sq_nonneg _)
  have hn : ‖inclusion V‖ = 0 := sq_eq_zero_iff.mp hn2
  have hV : V = 0 := inclusion_injective ((norm_eq_zero.mp hn).trans (map_zero inclusion).symm)
  have hUV : U = groundCoefficient (stateDomain p.state) U • stateDomain p.state := sub_eq_zero.mp hV
  refine ⟨groundCoefficient (stateDomain p.state) U, ?_⟩
  exact hU.symm.trans ((congrArg inclusion hUV).trans (map_smul inclusion _ _))

/-- An explicit isolated simple ground certificate for the full physical
unbounded operator: self-adjointness, a normalized eigenvector, the exact
one-dimensional eigenspace, and bounded full-domain resolvents below and
immediately above the ground energy. -/
structure IsolatedSimpleGround (T : Physical →ₗ.[ℂ] Physical) (E gap : ℝ)
    (ψ : Physical) : Prop where
  positiveGap : 0 < gap
  selfAdjoint : IsSelfAdjoint T
  normalized : ‖ψ‖ ^ 2 = 1
  eigen : ∃ hx : ψ ∈ T.domain, T ⟨ψ, hx⟩ = (E : ℂ) • ψ
  simple : ∀ x : T.domain, T x = (E : ℂ) • (x : Physical) →
    ∃ c : ℂ, (x : Physical) = c • ψ
  below : ∀ a : ℝ, a < E → HasRealResolvent T a
  above : ∀ a : ℝ, E < a → a < E + gap → HasRealResolvent T a

/-- All parts of the operator certificate bind the very same actual
ProtectedMinimum state. No independent eigenvector is silently substituted. -/
theorem isolated_simple_ground (hs : 0 < s) (hlam : 0 ≤ lam) (hZ : ∀ j, 0 ≤ Z j)
    (p : Minimum s lam E gap Z A) (hgap : 0 < gap) :
    IsolatedSimpleGround (coulombOperator s hs lam hlam Z hZ A) E gap
      (inclusion (stateDomain p.state)) :=
  ⟨hgap, coulombOperator_selfAdjoint s hs lam hlam Z hZ A, protectedMinimum_mass p,
    protectedMinimum_eigen hs hlam hZ p, ground_eigenspace_line hs hlam hZ p hgap,
    resolvent_below_ground hs hlam hZ p, resolvent_above_ground hs hlam hZ p⟩

end Research.HFExactIsolation
