import Research.HFCoulombOperator
import Research.HFCoulombGroundState
import Research.HFCoulombGap
import Research.HFNonlinear
import Research.HFSlaterEnergy
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The actual virtual Coulomb energy Hilbert space

The virtual domain is a closed subspace of the complete distributional H¹
domain. Its norm is constructed from the shifted Coulomb form. Completeness
and both actual embeddings are proved from the form bounds and spectral gap.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 200000

namespace Research.HFVirtualSpace

open scoped InnerProductSpace ComplexConjugate BigOperators ComplexOrder MatrixOrder

section EnergyNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuous coercive Hermitian form data, used only as a general norm
construction below. The actual Coulomb instance is derived later. -/
structure CoerciveHermitianForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  form : E →L⋆[ℂ] E →L[ℂ] ℂ
  hermitian : ∀ x y, starRingEnd ℂ (form y x) = form x y
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ (form x x).re

/-- A type copy prevents the form norm from being confused with the original
H¹ norm. The underlying vector space is unchanged. -/
structure EnergySpace (Q : CoerciveHermitianForm E) where
  val : E

namespace EnergySpace

variable (Q : CoerciveHermitianForm E)

def valueEquiv : EnergySpace Q ≃ E where
  toFun := EnergySpace.val
  invFun := EnergySpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (EnergySpace Q) := (valueEquiv Q).addCommGroup
instance : Module ℂ (EnergySpace Q) := (valueEquiv Q).module ℂ

def valueLinearEquiv : EnergySpace Q ≃ₗ[ℂ] E := (valueEquiv Q).linearEquiv ℂ

def core : InnerProductSpace.Core ℂ (EnergySpace Q) where
  inner x y := Q.form x.val y.val
  conj_inner_symm x y := Q.hermitian x.val y.val
  re_inner_nonneg x := by
    obtain ⟨c, hc, hb⟩ := Q.lower
    exact (mul_nonneg hc.le (sq_nonneg ‖x.val‖)).trans (hb x.val)
  add_left x y z := by
    change Q.form (x.val + y.val) z.val = Q.form x.val z.val + Q.form y.val z.val
    simp only [map_add, ContinuousLinearMap.add_apply]
  smul_left x y r := by
    change Q.form (r • x.val) y.val = starRingEnd ℂ r * Q.form x.val y.val
    simp only [map_smulₛₗ, ContinuousLinearMap.smul_apply, smul_eq_mul]
  definite x hx := by
    obtain ⟨c, hc, hb⟩ := Q.lower
    have hz : (Q.form x.val x.val).re = 0 := congrArg Complex.re hx
    have hn : ‖x.val‖ ^ 2 = 0 := by
      have hh := hb x.val
      rw [hz] at hh
      nlinarith [sq_nonneg ‖x.val‖]
    apply (valueEquiv Q).injective
    change x.val = 0
    exact norm_eq_zero.mp (pow_eq_zero hn)

instance : NormedAddCommGroup (EnergySpace Q) := by
  letI : InnerProductSpace.Core ℂ (EnergySpace Q) := core Q
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := EnergySpace Q)

instance : InnerProductSpace ℂ (EnergySpace Q) := InnerProductSpace.ofCore (core Q)

/-- This is the actual energy norm identity, rather than an assumption on a
pre-existing H¹ norm. -/
theorem norm_sq (x : EnergySpace Q) : ‖x‖ ^ 2 = (Q.form x.val x.val).re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) x

def lowerConstant : ℝ := Q.lower.choose

theorem lowerConstant_pos : 0 < lowerConstant Q := Q.lower.choose_spec.1

theorem lowerConstant_bound (x : E) : lowerConstant Q * ‖x‖ ^ 2 ≤ (Q.form x x).re :=
  Q.lower.choose_spec.2 x

theorem norm_val_le (x : EnergySpace Q) :
    ‖x.val‖ ≤ (Real.sqrt (lowerConstant Q))⁻¹ * ‖x‖ := by
  have hc := lowerConstant_pos Q
  have hs : ‖x.val‖ ^ 2 ≤ ‖x‖ ^ 2 / lowerConstant Q := by
    apply (le_div_iff₀ hc).mpr
    simpa only [norm_sq, mul_comm] using lowerConstant_bound Q x.val
  apply (sq_le_sq₀ (norm_nonneg x.val) (by positivity : 0 ≤ (Real.sqrt (lowerConstant Q))⁻¹ * ‖x‖)).mp
  simpa only [mul_pow, inv_pow, Real.sq_sqrt hc.le, div_eq_mul_inv, mul_comm] using hs

theorem form_re_bound (x : E) : (Q.form x x).re ≤ ‖Q.form‖ * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖Q.form x x‖ := Complex.re_le_norm _
    _ ≤ ‖Q.form x‖ * ‖x‖ := (Q.form x).le_opNorm x
    _ ≤ (‖Q.form‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (Q.form.le_opNorm x) (norm_nonneg x)
    _ = _ := by ring

theorem norm_inverse_le (x : E) :
    ‖(valueEquiv Q).symm x‖ ≤ Real.sqrt ‖Q.form‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp
  rw [norm_sq, mul_pow, Real.sq_sqrt (norm_nonneg Q.form)]
  exact form_re_bound Q x

/-- The genuine inclusion into the original complete H¹ subspace is bounded. -/
def toOriginal : EnergySpace Q →L[ℂ] E :=
  (valueLinearEquiv Q).toLinearMap.mkContinuous (Real.sqrt (lowerConstant Q))⁻¹ (norm_val_le Q)

/-- The inverse inclusion is bounded by continuity of the Coulomb form. -/
def fromOriginal : E →L[ℂ] EnergySpace Q :=
  (valueLinearEquiv Q).symm.toLinearMap.mkContinuous (Real.sqrt ‖Q.form‖) (norm_inverse_le Q)

def continuousLinearEquiv : EnergySpace Q ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse (toOriginal Q) (fromOriginal Q)
    (fun _ => rfl) (fun _ => rfl)

instance [CompleteSpace E] : CompleteSpace (EnergySpace Q) :=
  ((continuousLinearEquiv Q).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (continuousLinearEquiv Q).surjective).mpr inferInstance

theorem toOriginal_apply (x : EnergySpace Q) : toOriginal Q x = x.val := rfl

theorem fromOriginal_apply (x : E) : (fromOriginal Q x).val = x := rfl

end EnergySpace
end EnergyNorm


section CoulombForms

open Research.HFSobolev Research.HFFormExtension

abbrev Domain := FormDomain (Fin 3)
abbrev Physical := Research.HFSobolev.Physical (Fin 3)
abbrev Position := Space (Fin 3)

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (Domain →L[ℂ] ℂ) := inferInstance
local instance : NormedAddCommGroup (Domain →L⋆[ℂ] Domain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (Domain →L⋆[ℂ] Domain →L[ℂ] ℂ) := inferInstance

/-- The actual complex sesquilinear pullback, before realification. -/
def complexPullback (L : Domain →L[ℂ] Physical) : Domain →L⋆[ℂ] Domain →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp L L

theorem complexPullback_apply (L : Domain →L[ℂ] Physical) (u v : Domain) :
    complexPullback L u v = ⟪L u, L v⟫_ℂ := rfl

theorem complexPullback_re (L : Domain →L[ℂ] Physical) (u v : Domain) :
    (complexPullback L u v).re = Research.HFCoulombOperator.pullbackInner L u v := by
  rw [complexPullback_apply, Research.HFCoulombOperator.pullbackInner_apply,
    Research.HFCoulombOperator.physical_real_inner_eq]

variable {N : Type*} [Fintype N]

/-- Complex sesquilinear Coulomb form on the entire distributional H¹ domain. -/
def complexCoulomb (s : ℝ) (Z : N → ℝ) (A : N → Position) :
    Domain →L⋆[ℂ] Domain →L[ℂ] ℂ :=
  ((s / 2 : ℝ) : ℂ) • (∑ i : Fin 3, complexPullback (gradient (Fin 3) i)) -
    ∑ j, (Z j : ℂ) • complexPullback (Research.HFCoulombOperator.weightedMap (A j))

def complexMass : Domain →L⋆[ℂ] Domain →L[ℂ] ℂ := complexPullback (physical (Fin 3))

def shiftedComplex (s ε : ℝ) (Z : N → ℝ) (A : N → Position) :
    Domain →L⋆[ℂ] Domain →L[ℂ] ℂ :=
  complexCoulomb s Z A - (ε : ℂ) • complexMass

theorem complexCoulomb_re (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : Domain) :
    (complexCoulomb s Z A u v).re = Research.HFCoulombOperator.coulombForm s Z A u v := by
  simp only [complexCoulomb, Research.HFCoulombOperator.coulombForm,
    Research.HFCoulombOperator.gradientForm, Research.HFCoulombOperator.nuclearForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, complexPullback_re]

theorem shiftedComplex_re (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (u v : Domain) :
    (shiftedComplex s ε Z A u v).re = Research.HFCoulombOperator.coulombForm s Z A u v -
      ε * Research.HFCoulombOperator.massForm u v := by
  simp only [shiftedComplex, complexMass, Research.HFCoulombOperator.massForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, complexCoulomb_re, complexPullback_re]

theorem shiftedComplex_hermitian (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (u v : Domain) :
    starRingEnd ℂ (shiftedComplex s ε Z A v u) = shiftedComplex s ε Z A u v := by
  simp only [shiftedComplex, complexCoulomb, complexMass, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    map_sub, map_sum, map_mul, Complex.conj_ofReal, complexPullback_apply, inner_conj_symm]

/-- The real weak equation already implies the full complex weak equation,
by testing every complex virtual direction, including multiplication by i. -/
theorem shiftedComplex_ground_zero (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (φ : Domain)
    (heigen : ∀ v : Domain, Research.HFCoulombOperator.coulombForm s Z A φ v =
      ε * Research.HFCoulombOperator.massForm φ v) (v : Domain) :
    shiftedComplex s ε Z A φ v = 0 := by
  have hre (w : Domain) : (shiftedComplex s ε Z A φ w).re = 0 := by
    rw [shiftedComplex_re, heigen, sub_self]
  apply Complex.ext
  · exact hre v
  · have hi := hre (Complex.I • v)
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at hi
    simp only [zero_mul, one_mul, zero_sub] at hi
    change (shiftedComplex s ε Z A φ v).im = 0
    linarith

/-- The physical L² overlap is a bounded functional on the full H¹ domain. -/
def massOverlap (φ : Domain) : Domain →L[ℂ] ℂ :=
  (innerSL ℂ (physical (Fin 3) φ)).comp (physical (Fin 3))

def complement (φ : Domain) : Submodule ℂ Domain := LinearMap.ker (massOverlap φ).toLinearMap

theorem mem_complement (φ u : Domain) :
    u ∈ complement φ ↔ ⟪physical (Fin 3) φ, physical (Fin 3) u⟫_ℂ = 0 := Iff.rfl

instance complement_completeSpace (φ : Domain) : CompleteSpace (complement φ) := by
  exact (ContinuousLinearMap.isClosed_ker (massOverlap φ)).completeSpace_coe

def restrictedShifted (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (φ : Domain) :
    complement φ →L⋆[ℂ] complement φ →L[ℂ] ℂ :=
  (shiftedComplex s ε Z A).bilinearComp (complement φ).subtypeL (complement φ).subtypeL

theorem restrictedShifted_re (s ε : ℝ) (Z : N → ℝ) (A : N → Position) (φ : Domain)
    (u v : complement φ) :
    (restrictedShifted s ε Z A φ u v).re =
      Research.HFCoulombOperator.coulombForm s Z A u v -
        ε * Research.HFCoulombOperator.massForm u v :=
  shiftedComplex_re s ε Z A u v

/-- The actual Coulomb coercive shift and a physical orthogonal gap imply
coercivity in the original H¹ topology. No inverse or equivalence of norms
is supplied as an input. -/
theorem restrictedShifted_lower (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : ε ≤ 0)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (φ : Domain)
    (g : ℝ) (hg : 0 < g)
    (hgap : ∀ u : Domain, ⟪physical (Fin 3) φ, physical (Fin 3) u⟫_ℂ = 0 →
      g * ‖physical (Fin 3) u‖ ^ 2 ≤
        Research.HFCoulombOperator.coulombForm s Z A u u - ε * ‖physical (Fin 3) u‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : complement φ,
      c * ‖v‖ ^ 2 ≤ (restrictedShifted s ε Z A φ v v).re := by
  let C := Research.HFCoulombOperator.coerciveShift s hs Z hZ
  have hC : 0 < C := Research.HFCoulombOperator.coerciveShift_pos s hs Z hZ
  obtain ⟨c, hc, hb⟩ := Research.HFCoulombOperator.shiftedForm_coercive s hs Z hZ A
  have hden : 0 < g + C := by positivity
  refine ⟨c * g / (g + C), by positivity, ?_⟩
  intro v
  let q := Research.HFCoulombOperator.coulombForm s Z A v v -
    ε * ‖physical (Fin 3) (v : Domain)‖ ^ 2
  have hbasic : c * ‖v‖ ^ 2 ≤ q + C * ‖physical (Fin 3) (v : Domain)‖ ^ 2 := by
    have h := hb (v : Domain)
    simp only [Research.HFCoulombOperator.shiftedForm,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Research.HFCoulombOperator.massForm_diagonal, massSquared] at h
    have hneg := mul_nonpos_of_nonpos_of_nonneg hε (sq_nonneg ‖physical (Fin 3) (v : Domain)‖)
    change c * ‖(v : Domain)‖ ^ 2 ≤ q + C * ‖physical (Fin 3) (v : Domain)‖ ^ 2
    dsimp only [q, C]
    nlinarith
  have hgv : g * ‖physical (Fin 3) (v : Domain)‖ ^ 2 ≤ q :=
    hgap v ((mem_complement φ v).mp v.property)
  have hq : (restrictedShifted s ε Z A φ v v).re = q := by
    rw [restrictedShifted_re, Research.HFCoulombOperator.massForm_diagonal]
    rfl
  rw [hq]
  calc
    c * g / (g + C) * ‖v‖ ^ 2 = (c * ‖v‖ ^ 2 * g) / (g + C) := by ring
    _ ≤ q := (div_le_iff₀ hden).mpr (by
      have h₁ := mul_le_mul_of_nonneg_right hbasic hg.le
      have h₂ := mul_le_mul_of_nonneg_right hgv hC.le
      nlinarith)

/-- The coercive form package is instantiated by the actual Coulomb
operator on its full physical orthogonal H¹ complement. -/
def virtualForm (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : ε ≤ 0)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (φ : Domain)
    (g : ℝ) (hg : 0 < g)
    (hgap : ∀ u : Domain, ⟪physical (Fin 3) φ, physical (Fin 3) u⟫_ℂ = 0 →
      g * ‖physical (Fin 3) u‖ ^ 2 ≤
        Research.HFCoulombOperator.coulombForm s Z A u u - ε * ‖physical (Fin 3) u‖ ^ 2) :
    CoerciveHermitianForm (complement φ) where
  form := restrictedShifted s ε Z A φ
  hermitian u v := shiftedComplex_hermitian s ε Z A u v
  lower := restrictedShifted_lower s hs ε hε Z hZ A φ g hg hgap

/-- All reference properties here except the one-dimensional orthogonal gap
are already supplied by the actual negative-ground-state construction. -/
structure GroundReference (s : ℝ) (Z : N → ℝ) (A : N → Position) where
  orbital : Domain
  energy : ℝ
  energy_neg : energy < 0
  normalized : massSquared orbital = 1
  equation : ∀ v : Domain, Research.HFCoulombOperator.coulombForm s Z A orbital v =
    energy * Research.HFCoulombOperator.massForm orbital v
  lower : ∀ v : Domain, energy * massSquared v ≤ Research.HFCoulombOperator.coulombForm s Z A v v

/-- A genuine normalized negative Coulomb ground state, chosen from the
proved full-domain variational existence theorem. -/
def actualGround (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) : GroundReference s Z A :=
  Classical.choice (by
    obtain ⟨ε, u, hε, hu, _, heq, hlow⟩ :=
      Research.HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos
    exact ⟨⟨u, ε, hε, hu, heq, hlow⟩⟩)


namespace GroundReference

variable {s : ℝ} {Z : N → ℝ} {A : N → Position} (r : GroundReference s Z A)

local instance : NormedAddCommGroup (complement r.orbital) := inferInstance
local instance : NormedSpace ℂ (complement r.orbital) := inferInstance

theorem physical_norm_sq : ‖physical (Fin 3) r.orbital‖ ^ 2 = 1 := r.normalized

theorem physical_inner_self :
    ⟪physical (Fin 3) r.orbital, physical (Fin 3) r.orbital⟫_ℂ = 1 := by
  apply Complex.ext
  · change (⟪physical (Fin 3) r.orbital, physical (Fin 3) r.orbital⟫_ℂ).re = 1
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (physical (Fin 3) r.orbital)).symm.trans r.physical_norm_sq
  · exact inner_self_im (𝕜 := ℂ) (physical (Fin 3) r.orbital)

theorem massOverlap_self : massOverlap r.orbital r.orbital = 1 := r.physical_inner_self

def complementProjection : Domain →L[ℂ] complement r.orbital :=
  (ContinuousLinearMap.id ℂ Domain - (massOverlap r.orbital).smulRight r.orbital).codRestrict
    (complement r.orbital) (by
      intro u
      apply (mem_complement r.orbital _).mpr
      change massOverlap r.orbital (u - massOverlap r.orbital u • r.orbital) = 0
      rw [map_sub, map_smul, r.massOverlap_self, smul_eq_mul, mul_one, sub_self])

theorem complementProjection_apply (u : Domain) :
    (r.complementProjection u : Domain) = u - massOverlap r.orbital u • r.orbital := rfl

/-- The only spectral input still needed for the single spatial orbital HF
reference. This is an inequality for the actual Coulomb form on its complete
physical L² orthogonal H¹ complement. -/
structure OrthogonalGap where
  value : ℝ
  positive : 0 < value
  bound : ∀ u : Domain, ⟪physical (Fin 3) r.orbital, physical (Fin 3) u⟫_ℂ = 0 →
    value * ‖physical (Fin 3) u‖ ^ 2 ≤
      Research.HFCoulombOperator.coulombForm s Z A u u - r.energy * ‖physical (Fin 3) u‖ ^ 2

/-- Simplicity is stated for the actual full weak Coulomb eigenspace. -/
def IsSimple : Prop :=
  ∀ u : Domain, Research.HFCoulombGap.IsWeakEigenstate s Z A r.energy u →
    ∃ c : ℂ, u = c • r.orbital

/-- The spectral gap is supplied by the proved actual whole-eigenspace
isolation theorem. Only simplicity of the actual ground eigenspace remains
as a spectral premise for the single-orbital graph model. -/
theorem exists_orthogonalGap_of_simple (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (hsimple : r.IsSimple) : Nonempty r.OrthogonalGap := by
  obtain ⟨ε, δ, u, _, hδ, hu, heu, heigen, hlower, hgap⟩ :=
    Research.HFCoulombGap.exists_isolated_negative_ground s hs Z hZ A hpos
  have he : ε = r.energy := by
    have h₁ := r.lower u
    rw [hu, mul_one, heu] at h₁
    have h₂ := hlower r.orbital
    rw [r.normalized, mul_one, r.equation, Research.HFCoulombOperator.massForm_diagonal,
      r.normalized, mul_one] at h₂
    exact le_antisymm h₂ h₁
  rw [he] at hgap
  refine ⟨⟨δ, hδ, ?_⟩⟩
  intro v hv
  have hh := hgap v (by
    intro w hw
    obtain ⟨c, rfl⟩ := hsimple w hw
    rw [map_smul, inner_smul_right, ← inner_conj_symm, hv, map_zero, mul_zero])
  change (r.energy + δ) * ‖physical (Fin 3) v‖ ^ 2 ≤
    Research.HFCoulombOperator.coulombForm s Z A v v at hh
  nlinarith

/-- A gap chosen from actual Coulomb isolation, with no assumed gap bound. -/
def gapOfSimple (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (hsimple : r.IsSimple) : r.OrthogonalGap :=
  Classical.choice (r.exists_orthogonalGap_of_simple hs hZ hpos hsimple)

def energyForm (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap) :
    CoerciveHermitianForm (complement r.orbital) :=
  virtualForm s hs r.energy r.energy_neg.le Z hZ A r.orbital G.value G.positive G.bound

/-- The full physical virtual form domain, with its genuine Coulomb energy norm. -/
abbrev Virtual (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap) :=
  EnergySpace (r.energyForm hs hZ G)

variable (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (r.Virtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (r.Virtual hs hZ G) := inferInstance
local instance : NormedSpace ℂ (r.Virtual hs hZ G) := inferInstance
local instance : CompleteSpace (r.Virtual hs hZ G) := inferInstance

def virtualToH1 : r.Virtual hs hZ G →L[ℂ] Domain :=
  (complement r.orbital).subtypeL.comp (EnergySpace.toOriginal (r.energyForm hs hZ G))

def virtualToL2 : r.Virtual hs hZ G →L[ℂ] Physical :=
  (physical (Fin 3)).comp (r.virtualToH1 hs hZ G)

def virtualCoordinate : Domain →L[ℂ] r.Virtual hs hZ G :=
  (EnergySpace.fromOriginal (r.energyForm hs hZ G)).comp r.complementProjection

theorem virtualToH1_injective : Function.Injective (r.virtualToH1 hs hZ G) := by
  intro u v h
  apply (EnergySpace.valueEquiv (r.energyForm hs hZ G)).injective
  exact Subtype.ext h

theorem virtualToL2_orthogonal (v : r.Virtual hs hZ G) :
    ⟪physical (Fin 3) r.orbital, r.virtualToL2 hs hZ G v⟫_ℂ = 0 :=
  (mem_complement r.orbital _).mp v.val.property

theorem virtual_norm_sq (v : r.Virtual hs hZ G) :
    ‖v‖ ^ 2 = Research.HFCoulombOperator.coulombForm s Z A
      (r.virtualToH1 hs hZ G v) (r.virtualToH1 hs hZ G v) -
      r.energy * ‖r.virtualToL2 hs hZ G v‖ ^ 2 := by
  rw [EnergySpace.norm_sq]
  change (restrictedShifted s r.energy Z A r.orbital v.val v.val).re = _
  rw [restrictedShifted_re, Research.HFCoulombOperator.massForm_diagonal]
  rfl

theorem virtual_gap (v : r.Virtual hs hZ G) :
    G.value * ‖r.virtualToL2 hs hZ G v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [r.virtual_norm_sq]
  exact G.bound _ (r.virtualToL2_orthogonal hs hZ G v)

theorem virtualCoordinate_apply (u : Domain) :
    r.virtualToH1 hs hZ G (r.virtualCoordinate hs hZ G u) =
      u - massOverlap r.orbital u • r.orbital := rfl

def affineOrbital (a : ℂ) (v : r.Virtual hs hZ G) : Domain :=
  a • r.orbital + r.virtualToH1 hs hZ G v

theorem every_orbital_decomposes (u : Domain) :
    u = r.affineOrbital hs hZ G (massOverlap r.orbital u) (r.virtualCoordinate hs hZ G u) := by
  rw [affineOrbital, r.virtualCoordinate_apply, add_sub_cancel]

theorem affineOrbital_overlap (a : ℂ) (v : r.Virtual hs hZ G) :
    massOverlap r.orbital (r.affineOrbital hs hZ G a v) = a := by
  change massOverlap r.orbital (a • r.orbital + r.virtualToH1 hs hZ G v) = a
  rw [map_add, map_smul, r.massOverlap_self]
  have hz : massOverlap r.orbital (r.virtualToH1 hs hZ G v) = 0 :=
    r.virtualToL2_orthogonal hs hZ G v
  rw [hz, smul_eq_mul, mul_one, add_zero]

theorem affineOrbital_mass (a : ℂ) (v : r.Virtual hs hZ G) :
    ‖physical (Fin 3) (r.affineOrbital hs hZ G a v)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖r.virtualToL2 hs hZ G v‖ ^ 2 := by
  change ‖physical (Fin 3) (a • r.orbital + r.virtualToH1 hs hZ G v)‖ ^ 2 = _
  rw [map_add, map_smul]
  have hz : ⟪a • physical (Fin 3) r.orbital, r.virtualToL2 hs hZ G v⟫_ℂ = 0 := by
    rw [inner_smul_left, r.virtualToL2_orthogonal, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  have hp' : ‖a • physical (Fin 3) r.orbital + r.virtualToL2 hs hZ G v‖ ^ 2 =
      ‖a • physical (Fin 3) r.orbital‖ ^ 2 + ‖r.virtualToL2 hs hZ G v‖ ^ 2 := by
    simpa only [pow_two] using hp
  rw [norm_smul, mul_pow, r.physical_norm_sq, mul_one] at hp'
  exact hp'

theorem shiftedComplex_affine (a b : ℂ) (u v : Domain) :
    shiftedComplex s r.energy Z A (a • r.orbital + u) (b • r.orbital + v) =
      shiftedComplex s r.energy Z A u v := by
  have hz (w : Domain) : shiftedComplex s r.energy Z A r.orbital w = 0 :=
    shiftedComplex_ground_zero s r.energy Z A r.orbital r.equation w
  have hzr (w : Domain) : shiftedComplex s r.energy Z A w r.orbital = 0 := by
    rw [← shiftedComplex_hermitian, hz, map_zero]
  simp only [map_add, ContinuousLinearMap.add_apply, map_smulₛₗ,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hz, hzr,
    mul_zero, zero_add, add_zero]

/-- The full-domain scalar one-body identity before choosing any energy norm. -/
theorem affine_oneBody_domain (a : ℂ) (u : Domain) :
    Research.HFCoulombOperator.coulombForm s Z A (a • r.orbital + u) (a • r.orbital + u) =
      r.energy * ‖physical (Fin 3) (a • r.orbital + u)‖ ^ 2 +
        (Research.HFCoulombOperator.coulombForm s Z A u u -
          r.energy * ‖physical (Fin 3) u‖ ^ 2) := by
  have he := congrArg Complex.re (r.shiftedComplex_affine a a u u)
  rw [shiftedComplex_re, shiftedComplex_re,
    Research.HFCoulombOperator.massForm_diagonal,
    Research.HFCoulombOperator.massForm_diagonal] at he
  change Research.HFCoulombOperator.coulombForm s Z A (a • r.orbital + u) (a • r.orbital + u) -
      r.energy * ‖physical (Fin 3) (a • r.orbital + u)‖ ^ 2 =
    Research.HFCoulombOperator.coulombForm s Z A u u - r.energy * ‖physical (Fin 3) u‖ ^ 2 at he
  linarith

/-- The actual one-body Coulomb energy is exactly its ground energy times
physical mass plus the constructed virtual energy norm. -/
theorem affineOrbital_oneBody (a : ℂ) (v : r.Virtual hs hZ G) :
    Research.HFCoulombOperator.coulombForm s Z A
      (r.affineOrbital hs hZ G a v) (r.affineOrbital hs hZ G a v) =
      r.energy * ‖physical (Fin 3) (r.affineOrbital hs hZ G a v)‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [r.virtual_norm_sq]
  exact r.affine_oneBody_domain a (r.virtualToH1 hs hZ G v)

/-- Full complex polarization of the physical orthogonal decomposition. -/
theorem affineOrbital_inner (a b : ℂ) (v w : r.Virtual hs hZ G) :
    ⟪physical (Fin 3) (r.affineOrbital hs hZ G a v),
      physical (Fin 3) (r.affineOrbital hs hZ G b w)⟫_ℂ =
        starRingEnd ℂ a * b + ⟪r.virtualToL2 hs hZ G v, r.virtualToL2 hs hZ G w⟫_ℂ := by
  have hz (x : r.Virtual hs hZ G) := r.virtualToL2_orthogonal hs hZ G x
  have hzr (x : r.Virtual hs hZ G) :
      ⟪r.virtualToL2 hs hZ G x, physical (Fin 3) r.orbital⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hz, map_zero]
  change ⟪physical (Fin 3) (a • r.orbital + r.virtualToH1 hs hZ G v),
    physical (Fin 3) (b • r.orbital + r.virtualToH1 hs hZ G w)⟫_ℂ = _
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  change b * (starRingEnd ℂ a *
      ⟪physical (Fin 3) r.orbital, physical (Fin 3) r.orbital⟫_ℂ +
      ⟪r.virtualToL2 hs hZ G v, physical (Fin 3) r.orbital⟫_ℂ) +
    (starRingEnd ℂ a * ⟪physical (Fin 3) r.orbital, r.virtualToL2 hs hZ G w⟫_ℂ +
      ⟪r.virtualToL2 hs hZ G v, r.virtualToL2 hs hZ G w⟫_ℂ) = _
  rw [r.physical_inner_self, hz, hzr]
  ring


/-- The scalar decomposition applies to every original H¹ orbital. -/
theorem physical_inner_decomposition (u v : Domain) :
    ⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ =
      starRingEnd ℂ (massOverlap r.orbital u) * massOverlap r.orbital v +
      ⟪r.virtualToL2 hs hZ G (r.virtualCoordinate hs hZ G u),
        r.virtualToL2 hs hZ G (r.virtualCoordinate hs hZ G v)⟫_ℂ := by
  have h := r.affineOrbital_inner hs hZ G (massOverlap r.orbital u) (massOverlap r.orbital v)
    (r.virtualCoordinate hs hZ G u) (r.virtualCoordinate hs hZ G v)
  rw [← r.every_orbital_decomposes hs hZ G u, ← r.every_orbital_decomposes hs hZ G v] at h
  exact h

theorem oneBody_decomposition (u : Domain) :
    Research.HFCoulombOperator.coulombForm s Z A u u =
      r.energy * ‖physical (Fin 3) u‖ ^ 2 + ‖r.virtualCoordinate hs hZ G u‖ ^ 2 := by
  have h := r.affineOrbital_oneBody hs hZ G (massOverlap r.orbital u)
    (r.virtualCoordinate hs hZ G u)
  rw [← r.every_orbital_decomposes hs hZ G u] at h
  exact h

/-- Spin uses the Hilbert sum norm; occupied columns retain their distinct
finite-frame role. No spatial or virtual truncation is made. -/
abbrev SpinVirtual := PiLp 2 (fun _ : Fin 2 => r.Virtual hs hZ G)

abbrev SpinPhysical := PiLp 2 (fun _ : Fin 2 => Physical)

def spinToL2 : r.SpinVirtual hs hZ G →L[ℂ] SpinPhysical :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => Physical)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun σ => (r.virtualToL2 hs hZ G).comp
      (PiLp.proj 2 (fun _ : Fin 2 => r.Virtual hs hZ G) σ)))

theorem spinToL2_apply (v : r.SpinVirtual hs hZ G) (σ : Fin 2) :
    r.spinToL2 hs hZ G v σ = r.virtualToL2 hs hZ G (v σ) := rfl

theorem spin_gap (v : r.SpinVirtual hs hZ G) :
    G.value * ‖r.spinToL2 hs hZ G v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum (fun σ _ => r.virtual_gap hs hZ G (v σ))

open Research.HFCoulombInteraction
open Research.HFNonlinear.CoulombModel

def frameCoefficients (F : SpinFrame) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun σ i => massOverlap r.orbital (F (i, σ))

def frameVirtual (F : SpinFrame) : Fin 2 → r.SpinVirtual hs hZ G :=
  fun i => WithLp.toLp 2 (fun σ => r.virtualCoordinate hs hZ G (F (i, σ)))

/-- The Gram identity formerly assumed at the graph-entry interface now
follows from the actual physical H¹ orbitals and their true L² overlaps. -/
theorem actual_frame_gram (F : SpinFrame) :
    occupiedGram F = (r.frameCoefficients F).conjTranspose * r.frameCoefficients F +
      Matrix.gram ℂ (fun i => r.spinToL2 hs hZ G (r.frameVirtual hs hZ G F i)) := by
  ext i k
  change (∑ σ : Fin 2, ⟪physical (Fin 3) (F (i, σ)), physical (Fin 3) (F (k, σ))⟫_ℂ) =
    (∑ σ : Fin 2, starRingEnd ℂ (massOverlap r.orbital (F (i, σ))) *
      massOverlap r.orbital (F (k, σ))) +
    ∑ σ : Fin 2, ⟪r.virtualToL2 hs hZ G (r.virtualCoordinate hs hZ G (F (i, σ))),
      r.virtualToL2 hs hZ G (r.virtualCoordinate hs hZ G (F (k, σ)))⟫_ℂ
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun σ _ => r.physical_inner_decomposition hs hZ G _ _)

/-- Actual one-body energy of any full complex occupied frame, with no
normalization or graph-chart assumption. -/
theorem actual_frame_oneBody (F : SpinFrame) :
    (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) =
        r.energy * (∑ i : Fin 2, ‖occupiedOrbitals F i‖ ^ 2) +
          ∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2 := by
  simp only [occupiedOrbitals, frameVirtual, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  exact r.oneBody_decomposition hs hZ G (F (i, σ))

/-- Normalized frames have precisely the virtual norm energy budget used by
the global HF graph argument. -/
theorem normalized_frame_oneBody (F : SpinFrame) (hF : occupiedGram F = 1) :
    (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) =
        2 * r.energy + ∑ i : Fin 2, ‖r.frameVirtual hs hZ G F i‖ ^ 2 := by
  rw [r.actual_frame_oneBody hs hZ G F]
  have hn (i : Fin 2) : ‖occupiedOrbitals F i‖ ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i i).re) hF
    simp only [occupiedGram, Matrix.gram_apply, Matrix.one_apply] at hh
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (occupiedOrbitals F i)).trans hh
  simp only [hn, Fin.sum_univ_two]
  ring

/-- Every genuinely competitive normalized physical frame enters the graph
chart by its actual overlap matrix. The graph-coordinate existence is proved,
not postulated for the original Slater class. -/
theorem competitive_actual_frame_has_graph (F : SpinFrame) (hF : occupiedGram F = 1)
    {e : ℝ} (he : e < G.value)
    (hbudget : (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) ≤
        2 * r.energy + e) :
    IsUnit (r.frameCoefficients F) ∧
      ∃! X : Fin 2 → r.SpinVirtual hs hZ G,
        Research.HFGlobalCore.frameRightMul X (r.frameCoefficients F) =
          r.frameVirtual hs hZ G F := by
  apply Research.HFGlobalCore.competitive_frame_has_unique_graph
    (r.spinToL2 hs hZ G) (r.frameVirtual hs hZ G F) (r.frameCoefficients F)
    G.positive he (r.spin_gap hs hZ G)
  · exact (r.actual_frame_gram hs hZ G F).symm.trans hF
  · rw [r.normalized_frame_oneBody hs hZ G F hF] at hbudget
    linarith


/-- The actual coefficient and virtual-coordinate maps are inverse to the
full orthogonal affine decomposition. -/
theorem virtualCoordinate_affine (a : ℂ) (v : r.Virtual hs hZ G) :
    r.virtualCoordinate hs hZ G (r.affineOrbital hs hZ G a v) = v := by
  apply r.virtualToH1_injective hs hZ G
  rw [r.virtualCoordinate_apply, r.affineOrbital_overlap]
  change a • r.orbital + r.virtualToH1 hs hZ G v - a • r.orbital = _
  abel

def referenceFrame : SpinFrame :=
  fun p => (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 p.1 • r.orbital

def graphLift : (Fin 2 → r.SpinVirtual hs hZ G) →L[ℂ] SpinFrame :=
  ContinuousLinearMap.pi (fun p => (r.virtualToH1 hs hZ G).comp
    ((PiLp.proj 2 (fun _ : Fin 2 => r.Virtual hs hZ G) p.2).comp
      (ContinuousLinearMap.proj p.1)))

local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)

local instance : NormedSpace ℝ (r.SpinVirtual hs hZ G) := inferInstance

def graphLiftReal : (Fin 2 → r.SpinVirtual hs hZ G) →L[ℝ] SpinFrame :=
  (r.graphLift hs hZ G).restrictScalars ℝ

def rawFrame (X : Fin 2 → r.SpinVirtual hs hZ G) : SpinFrame :=
  r.referenceFrame + r.graphLiftReal hs hZ G X

theorem rawFrame_apply (X : Fin 2 → r.SpinVirtual hs hZ G) (i σ : Fin 2) :
    r.rawFrame hs hZ G X (i, σ) =
      r.affineOrbital hs hZ G ((1 : Matrix (Fin 2) (Fin 2) ℂ) σ i) (X i σ) := rfl

theorem rawFrame_coefficients (X : Fin 2 → r.SpinVirtual hs hZ G) :
    r.frameCoefficients (r.rawFrame hs hZ G X) = 1 := by
  ext σ i
  exact r.affineOrbital_overlap hs hZ G _ _

theorem rawFrame_virtual (X : Fin 2 → r.SpinVirtual hs hZ G) :
    r.frameVirtual hs hZ G (r.rawFrame hs hZ G X) = X := by
  funext i
  ext σ
  exact r.virtualCoordinate_affine hs hZ G _ _

/-- The actual affine H¹ graph has exactly the Gram matrix required by the
nonlinear Hartree–Fock theorem, with its actual continuous embedding. -/
theorem rawFrame_gram (X : Fin 2 → r.SpinVirtual hs hZ G) :
    occupiedGram (r.rawFrame hs hZ G X) =
      1 + Matrix.gram ℂ (fun i => r.spinToL2 hs hZ G (X i)) := by
  have h := congrArg₂
    (fun (C : Matrix (Fin 2) (Fin 2) ℂ) (Y : Fin 2 → r.SpinVirtual hs hZ G) =>
      C.conjTranspose * C + Matrix.gram ℂ (fun i => r.spinToL2 hs hZ G (Y i)))
    (r.rawFrame_coefficients hs hZ G X) (r.rawFrame_virtual hs hZ G X)
  simp only [Matrix.conjTranspose_one, one_mul] at h
  exact (r.actual_frame_gram hs hZ G (r.rawFrame hs hZ G X)).trans h

/-- A normalizing occupied change of frame exists for every full virtual
H¹ graph. Its construction uses only the positive two-by-two occupied Gram
matrix; the underlying physical virtual space remains infinite dimensional. -/
theorem exists_graph_normalizer (X : Fin 2 → r.SpinVirtual hs hZ G) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧
      S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1 := by
  have hp : (occupiedGram (r.rawFrame hs hZ G X)).PosDef := by
    rw [r.rawFrame_gram hs hZ G X]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_gram ℂ _)
  obtain ⟨B, hB, heq⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hp
  have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBS : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdB
  have hS : IsUnit B⁻¹ := by
    apply (Matrix.isUnit_iff_isUnit_det B⁻¹).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hdet := congrArg Matrix.det hBS
    simp only [Matrix.det_mul, hzero, mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  refine ⟨B⁻¹, hS, ?_⟩
  rw [heq]
  calc
    B⁻¹.conjTranspose * (B.conjTranspose * B) * B⁻¹ =
        (B * B⁻¹).conjTranspose * (B * B⁻¹) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hBS, Matrix.conjTranspose_one, one_mul]


theorem frameCoefficients_mixed (F : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    r.frameCoefficients (mixedFrame F S) = r.frameCoefficients F * S := by
  ext σ i
  simp only [frameCoefficients, mixedFrame, map_add, map_smul, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem frameVirtual_mixed (F : SpinFrame) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    r.frameVirtual hs hZ G (mixedFrame F S) =
      Research.HFGlobalCore.frameRightMul (r.frameVirtual hs hZ G F) S := by
  funext i
  ext σ
  simp [frameVirtual, mixedFrame, Research.HFGlobalCore.frameRightMul, Fin.sum_univ_two]

theorem frame_eq_of_coordinates (F H : SpinFrame)
    (hC : r.frameCoefficients F = r.frameCoefficients H)
    (hV : r.frameVirtual hs hZ G F = r.frameVirtual hs hZ G H) : F = H := by
  funext p
  have hc := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℂ => C p.2 p.1) hC
  have hv := congrArg (fun Y : Fin 2 → r.SpinVirtual hs hZ G => Y p.1 p.2) hV
  exact (r.every_orbital_decomposes hs hZ G (F p)).trans
    ((congrArg₂ (r.affineOrbital hs hZ G) hc hv).trans
      (r.every_orbital_decomposes hs hZ G (H p)).symm)

/-- The graph entry reconstructs the exact original H¹ frame, not merely its
norms or an abstract Gram matrix. -/
theorem graph_reconstructs_frame (F : SpinFrame) (X : Fin 2 → r.SpinVirtual hs hZ G)
    (hX : Research.HFGlobalCore.frameRightMul X (r.frameCoefficients F) =
      r.frameVirtual hs hZ G F) :
    mixedFrame (r.rawFrame hs hZ G X) (r.frameCoefficients F) = F := by
  apply r.frame_eq_of_coordinates hs hZ G
  · rw [r.frameCoefficients_mixed (r.rawFrame hs hZ G X) (r.frameCoefficients F),
      r.rawFrame_coefficients hs hZ G X, one_mul]
  · rw [r.frameVirtual_mixed hs hZ G (r.rawFrame hs hZ G X) (r.frameCoefficients F),
      r.rawFrame_virtual hs hZ G X]
    exact hX

/-- The physical total energy of a full complex occupied H¹ frame. -/
def frameEnergy (lam : ℝ) (F : SpinFrame) : ℝ :=
  (∑ i : Fin 2, ∑ σ : Fin 2,
    Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) +
      lam * physicalQuartic F F F F

theorem frameEnergy_oneBody_le {lam : ℝ} (hlam : 0 ≤ lam) (F : SpinFrame) :
    (∑ i : Fin 2, ∑ σ : Fin 2,
      Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) ≤
        frameEnergy (s := s) (Z := Z) (A := A) lam F :=
  le_add_of_nonneg_right (mul_nonneg hlam (physicalQuartic_nonneg F))

/-- Exact equality between the nonlinear graph energy and the original
normalized Coulomb frame energy, including the one-body term. -/
theorem normalized_graph_energy (lam : ℝ) (X : Fin 2 → r.SpinVirtual hs hZ G)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hSunit : IsUnit S)
    (hS : S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1) :
    frameEnergy (s := s) (Z := Z) (A := A) lam (mixedFrame (r.rawFrame hs hZ G X) S) =
      2 * r.energy + Research.HFNonlinear.quarticGraphEnergy (r.spinToL2 hs hZ G)
        physicalQuartic r.referenceFrame (r.graphLiftReal hs hZ G) lam X := by
  let F := mixedFrame (r.rawFrame hs hZ G X) S
  have hF : occupiedGram F = 1 := (occupiedGram_mixedFrame _ S).trans hS
  have hC : r.frameCoefficients F = S := by
    change r.frameCoefficients (mixedFrame (r.rawFrame hs hZ G X) S) = S
    rw [r.frameCoefficients_mixed (r.rawFrame hs hZ G X) S,
      r.rawFrame_coefficients hs hZ G X, one_mul]
  have hV : r.frameVirtual hs hZ G F = Research.HFGlobalCore.frameRightMul X S := by
    change r.frameVirtual hs hZ G (mixedFrame (r.rawFrame hs hZ G X) S) = _
    rw [r.frameVirtual_mixed hs hZ G (r.rawFrame hs hZ G X) S,
      r.rawFrame_virtual hs hZ G X]
  have hg := Research.HFGlobalCore.graph_energy_of_normalized_frame (r.spinToL2 hs hZ G)
    (r.frameVirtual hs hZ G F) X S hSunit
    (by rw [← hC]; exact (r.actual_frame_gram hs hZ G F).symm.trans hF) hV.symm
  have hQ := (actual_graph_interaction_identity (r.spinToL2 hs hZ G)
    r.referenceFrame (r.graphLiftReal hs hZ G) X S (r.rawFrame_gram hs hZ G X) hS).2
  change (∑ i : Fin 2, ∑ σ : Fin 2,
    Research.HFCoulombOperator.coulombForm s Z A (F (i, σ)) (F (i, σ))) +
      lam * physicalQuartic F F F F = _
  have hb := (r.normalized_frame_oneBody hs hZ G F hF).trans
    (congrArg (fun t : ℝ => 2 * r.energy + t) hg.2.symm)
  have he := congrArg₂ (fun a b : ℝ => a + lam * b) hb hQ
  exact he.trans (by
    unfold Research.HFNonlinear.quarticGraphEnergy
    ring)


/-- Identification with the already proved exact orbital energy on the
original physical Slater class. -/
theorem frameEnergy_eq_orbitalEnergy (lam : ℝ) (F : SpinFrame) :
    frameEnergy (s := s) (Z := Z) (A := A) lam F =
      Research.HFSlaterEnergy.orbitalEnergy s lam Z A (fun σ => F (0, σ)) (fun σ => F (1, σ)) := by
  have hF : Research.HFSlaterEnergy.occupiedFrame (fun σ => F (0, σ)) (fun σ => F (1, σ)) = F := by
    funext p
    rcases p with ⟨i, σ⟩
    fin_cases i <;> simp [Research.HFSlaterEnergy.occupiedFrame]
  simp only [frameEnergy, Research.HFSlaterEnergy.orbitalEnergy,
    Research.HFSlaterEnergy.orbitalOneBody, Research.HFSlaterEnergy.orbitalInteraction, hF,
    Fin.sum_univ_two]

/-- Actual occupied Gram normalization is exactly arbitrary complex spin
orbital orthonormality. -/
theorem occupiedGram_eq_one_iff (F : SpinFrame) :
    occupiedGram F = 1 ↔
      Research.HFSlaterEnergy.OrthonormalPair (fun σ => F (0, σ)) (fun σ => F (1, σ)) := by
  constructor
  · intro hF
    refine ⟨?_, ?_, ?_⟩
    · rw [Research.HFWedgeDomain.spinMass_eq_re_inner]
      change (occupiedGram F 0 0).re = 1
      rw [hF]
      norm_num
    · rw [Research.HFWedgeDomain.spinMass_eq_re_inner]
      change (occupiedGram F 1 1).re = 1
      rw [hF]
      norm_num
    · change occupiedGram F 0 1 = 0
      rw [hF]
      norm_num
  · intro hF
    have hdiag (i : Fin 2)
        (hi : Research.HFWedgeDomain.spinMass (fun σ => physical (Fin 3) (F (i, σ))) = 1) :
        occupiedGram F i i = 1 := by
      apply Complex.ext
      · exact (Research.HFWedgeDomain.spinMass_eq_re_inner _).symm.trans hi
      · exact inner_self_im (𝕜 := ℂ) (occupiedOrbitals F i)
    have h01 : occupiedGram F 0 1 = 0 := hF.2.2
    have h10 : occupiedGram F 1 0 = 0 := by
      change ⟪occupiedOrbitals F 1, occupiedOrbitals F 0⟫_ℂ = 0
      rw [← inner_conj_symm]
      change starRingEnd ℂ (occupiedGram F 0 1) = 0
      rw [h01, map_zero]
    ext i k
    fin_cases i <;> fin_cases k
    · simpa only [Matrix.one_apply, ite_true] using hdiag 0 hF.1
    · simpa only [Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, ite_false] using h01
    · simpa only [Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false] using h10
    · simpa only [Matrix.one_apply, ite_true] using hdiag 1 hF.2.1

/-- Every normalized actual frame yields an original finite-energy Slater
state having precisely the same full Coulomb energy. -/
theorem frame_energy_attained_by_HFState (lam : ℝ) (F : SpinFrame) (hF : occupiedGram F = 1) :
    ∃ p : Research.HFDilationVariational.HFState,
      Research.HFDilationVariational.hfEnergy Z A s lam p =
        frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  let h := (occupiedGram_eq_one_iff F).mp hF
  refine ⟨Research.HFSlaterEnergy.stateOfOrthonormalPair (fun σ => F (0, σ))
    (fun σ => F (1, σ)) h, ?_⟩
  rw [Research.HFSlaterEnergy.stateOfOrthonormalPair_energy, frameEnergy_eq_orbitalEnergy]

/-- Every original physical HF competitor is represented by a normalized
actual H¹ frame with identical full energy. -/
theorem HFState_energy_frame (lam : ℝ) (p : Research.HFDilationVariational.HFState) :
    ∃ F : SpinFrame, occupiedGram F = 1 ∧
      Research.HFDilationVariational.hfEnergy Z A s lam p =
        frameEnergy (s := s) (Z := Z) (A := A) lam F := by
  obtain ⟨f, g, hfg, he⟩ := Research.HFSlaterEnergy.hfState_energy_representation s lam Z A p
  let F := Research.HFSlaterEnergy.occupiedFrame f g
  have h0 : (fun σ => F (0, σ)) = f := by funext σ; simp [F, Research.HFSlaterEnergy.occupiedFrame]
  have h1 : (fun σ => F (1, σ)) = g := by funext σ; simp [F, Research.HFSlaterEnergy.occupiedFrame]
  have hF : occupiedGram F = 1 := (occupiedGram_eq_one_iff F).mpr (by rwa [h0, h1])
  refine ⟨F, hF, ?_⟩
  rw [frameEnergy_eq_orbitalEnergy, h0, h1]
  exact he

end GroundReference

end CoulombForms

end Research.HFVirtualSpace
