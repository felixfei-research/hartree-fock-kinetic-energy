import Research.HFCoulombGroundState
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The actual densely defined self-adjoint Coulomb operator

The operator is the inverse of the constructed complex weak resolvent,
with the fixed positive shift removed. Its partial domain is its genuine
operator domain, not all of L² and not a finite orbital space.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFUnboundedCoulomb

open Function Set LinearPMap
open scoped InnerProductSpace ComplexConjugate

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def rangeEquiv (R : E →L[ℂ] E) (hR : Injective R) :
    E ≃ₗ[ℂ] LinearMap.range R.toLinearMap := LinearEquiv.ofInjective R.toLinearMap hR

def rangeInverse (R : E →L[ℂ] E) (hR : Injective R) :
    LinearMap.range R.toLinearMap →ₗ[ℂ] E := (rangeEquiv R hR).symm.toLinearMap

theorem rangeInverse_right (R : E →L[ℂ] E) (hR : Injective R)
    (x : LinearMap.range R.toLinearMap) : R (rangeInverse R hR x) = x :=
  LinearEquiv.ofInjective_symm_apply R.toLinearMap x

def inverseShift (R : E →L[ℂ] E) (hR : Injective R) (c : ℝ) : E →ₗ.[ℂ] E where
  domain := LinearMap.range R.toLinearMap
  toFun := rangeInverse R hR - (c : ℂ) • (LinearMap.range R.toLinearMap).subtype

theorem inverseShift_apply (R : E →L[ℂ] E) (hR : Injective R) (c : ℝ)
    (x : (inverseShift R hR c).domain) :
    inverseShift R hR c x = rangeInverse R hR x - (c : ℂ) • (x : E) := rfl

theorem inverseShift_apply_of_preimage (R : E →L[ℂ] E) (hR : Injective R) (c : ℝ)
    (x : (inverseShift R hR c).domain) (f : E) (hf : R f = x) :
    inverseShift R hR c x = f - (c : ℂ) • (x : E) := by
  have he : rangeInverse R hR x = f := hR ((rangeInverse_right R hR x).trans hf.symm)
  rw [inverseShift_apply, he]

theorem inverseShift_formalAdjoint (R : E →L[ℂ] E) (hR : Injective R) (c : ℝ)
    (hsym : ∀ f g, ⟪R f, g⟫_ℂ = ⟪f, R g⟫_ℂ) :
    (inverseShift R hR c).IsFormalAdjoint (inverseShift R hR c) := by
  intro x y
  rw [inverseShift_apply, inverseShift_apply]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  have h := hsym (rangeInverse R hR x) (rangeInverse R hR y)
  rw [rangeInverse_right, rangeInverse_right] at h
  rw [h]

variable [CompleteSpace E]

theorem inverseShift_selfAdjoint (R : E →L[ℂ] E) (hR : Injective R) (c : ℝ)
    (hd : DenseRange R) (hsym : ∀ f g, ⟪R f, g⟫_ℂ = ⟪f, R g⟫_ℂ) :
    IsSelfAdjoint (inverseShift R hR c) := by
  let T := inverseShift R hR c
  have hdom : Dense (T.domain : Set E) := hd
  have hfor : T.IsFormalAdjoint T := inverseShift_formalAdjoint R hR c hsym
  have hfwd : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hdom hfor
  have hback (y : T.adjoint.domain) :
      ∃ hy : (y : E) ∈ T.domain, T ⟨y, hy⟩ = T.adjoint y := by
    let z := T.adjoint y
    let w := z + (c : ℂ) • (y : E)
    have hw : R w = (y : E) := by
      apply ext_inner_right ℂ
      intro f
      have hf : R f ∈ T.domain := ⟨f, rfl⟩
      have h := LinearPMap.adjoint_isFormalAdjoint hdom y ⟨R f, hf⟩
      rw [inverseShift_apply_of_preimage R hR c ⟨R f, hf⟩ f rfl] at h
      change ⟪z, R f⟫_ℂ = ⟪(y : E), f - (c : ℂ) • R f⟫_ℂ at h
      rw [hsym]
      simp only [w, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      rw [h, inner_sub_right, inner_smul_right]
      ring
    have hy : (y : E) ∈ T.domain := ⟨w, hw⟩
    refine ⟨hy, ?_⟩
    rw [inverseShift_apply_of_preimage R hR c ⟨y, hy⟩ w hw]
    simp only [w, add_sub_cancel_right, z]
  have hrev : T.adjoint ≤ T := by
    refine ⟨fun y hy => (hback ⟨y, hy⟩).choose, ?_⟩
    intro y x hyx
    obtain ⟨hy, he⟩ := hback y
    have heq : (⟨(y : E), hy⟩ : T.domain) = x := Subtype.ext hyx
    exact he.symm.trans (congrArg T heq)
  exact LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hrev hfwd)

end Inverse

open MeasureTheory Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator

abbrev Position := Research.HFFormExtension.Position

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : InnerProductSpace ℝ HFCoulombOperator.Physical := inferInstance
local instance : NormedSpace ℝ HFCoulombOperator.Physical := inferInstance

variable {N : Type*} [Fintype N]

def coulombOperator (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : HFCoulombOperator.Physical →ₗ.[ℂ] HFCoulombOperator.Physical :=
  inverseShift (complexResolvent s hs Z hZ A) (shiftedResolvent_injective s hs Z hZ A)
    (coerciveShift s hs Z hZ)

theorem coulombOperator_selfAdjoint (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : IsSelfAdjoint (coulombOperator s hs Z hZ A) :=
  inverseShift_selfAdjoint (complexResolvent s hs Z hZ A) (shiftedResolvent_injective s hs Z hZ A)
    (coerciveShift s hs Z hZ) (complexResolvent_denseRange s hs Z hZ A)
    (complexResolvent_symmetric s hs Z hZ A)

theorem coulombOperator_denseDomain (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : Dense ((coulombOperator s hs Z hZ A).domain : Set HFCoulombOperator.Physical) :=
  (coulombOperator_selfAdjoint s hs Z hZ A).dense_domain

theorem coulombOperator_closed (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) : (coulombOperator s hs Z hZ A).IsClosed :=
  (coulombOperator_selfAdjoint s hs Z hZ A).isClosed

theorem coulombOperator_form (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (x : (coulombOperator s hs Z hZ A).domain) :
    ∃ u : Domain, physical (Fin 3) u = (x : HFCoulombOperator.Physical) ∧
      ∀ v : Domain, coulombForm s Z A u v =
        ⟪coulombOperator s hs Z hZ A x, physical (Fin 3) v⟫_ℝ := by
  obtain ⟨f, hf⟩ := x.property
  let u := weakInverse s hs Z hZ A f
  have hu : physical (Fin 3) u = (x : HFCoulombOperator.Physical) := hf
  have hx : coulombOperator s hs Z hZ A x =
      f - (coerciveShift s hs Z hZ : ℂ) • (x : HFCoulombOperator.Physical) :=
    inverseShift_apply_of_preimage (complexResolvent s hs Z hZ A)
      (shiftedResolvent_injective s hs Z hZ A) (coerciveShift s hs Z hZ) x f hf
  refine ⟨u, hu, ?_⟩
  intro v
  have he := weakInverse_equation s hs Z hZ A f v
  change coulombForm s Z A u v + coerciveShift s hs Z hZ * massForm u v =
    ⟪f, physical (Fin 3) v⟫_ℝ at he
  rw [hx, Complex.coe_smul, inner_sub_left, real_inner_smul_left, ← hu]
  rw [massForm, pullbackInner_apply] at he
  linarith

/-- The full weak-form representability condition implies membership in the
actual unbounded operator domain and identifies the operator value. -/
theorem operator_of_weak_representation
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position)
    (u : Domain) (f : HFCoulombOperator.Physical)
    (hf : ∀ v : Domain, coulombForm s Z A u v = ⟪f, physical (Fin 3) v⟫_ℝ) :
    ∃ hx : physical (Fin 3) u ∈ (coulombOperator s hs Z hZ A).domain,
      coulombOperator s hs Z hZ A ⟨physical (Fin 3) u, hx⟩ = f := by
  let g := f + (coerciveShift s hs Z hZ : ℂ) • physical (Fin 3) u
  have hshift (v : Domain) : shiftedForm s hs Z hZ A u v =
      ⟪g, physical (Fin 3) v⟫_ℝ := by
    simp only [shiftedForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hf, g, inner_add_left, Complex.coe_smul, real_inner_smul_left,
      massForm, pullbackInner_apply]
  have hu := weakInverse_unique s hs Z hZ A g u hshift
  have hRg : complexResolvent s hs Z hZ A g = physical (Fin 3) u := by
    change physical (Fin 3) (weakInverse s hs Z hZ A g) = physical (Fin 3) u
    rw [hu]
  have hx : physical (Fin 3) u ∈ (coulombOperator s hs Z hZ A).domain := ⟨g, hRg⟩
  refine ⟨hx, ?_⟩
  calc
    _ = g - (coerciveShift s hs Z hZ : ℂ) • physical (Fin 3) u :=
      inverseShift_apply_of_preimage (complexResolvent s hs Z hZ A)
        (shiftedResolvent_injective s hs Z hZ A) (coerciveShift s hs Z hZ)
        ⟨physical (Fin 3) u, hx⟩ g hRg
    _ = f := by simp only [g, add_sub_cancel_right]

/-- This is the complete operator-domain characterization by the actual
Coulomb form, including both directions. -/
theorem coulombOperator_domain_iff
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position)
    (x : HFCoulombOperator.Physical) :
    x ∈ (coulombOperator s hs Z hZ A).domain ↔
      ∃ (u : Domain) (f : HFCoulombOperator.Physical), physical (Fin 3) u = x ∧
        ∀ v : Domain, coulombForm s Z A u v = ⟪f, physical (Fin 3) v⟫_ℝ := by
  constructor
  · intro hx
    obtain ⟨u, hu, he⟩ := coulombOperator_form s hs Z hZ A ⟨x, hx⟩
    exact ⟨u, coulombOperator s hs Z hZ A ⟨x, hx⟩, hu, he⟩
  · rintro ⟨u, f, hu, hf⟩
    obtain ⟨hx, _⟩ := operator_of_weak_representation s hs Z hZ A u f hf
    rwa [hu] at hx

/-- The negative ground state is an actual eigenvector of the densely
defined self-adjoint Coulomb operator. -/
theorem exists_negative_operator_ground
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → Position)
    (hpos : ∃ j, 0 < Z j) :
    ∃ (ε : ℝ) (x : (coulombOperator s hs Z hZ A).domain), ε < 0 ∧
      ‖(x : HFCoulombOperator.Physical)‖ = 1 ∧
      coulombOperator s hs Z hZ A x = (ε : ℂ) • (x : HFCoulombOperator.Physical) ∧
      ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨ε, u, hε, hm, _, heq, hb⟩ := HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos
  have hw (v : Domain) : coulombForm s Z A u v =
      ⟪(ε : ℂ) • physical (Fin 3) u, physical (Fin 3) v⟫_ℝ := by
    rw [Complex.coe_smul, real_inner_smul_left]
    simpa only [massForm, pullbackInner_apply] using heq v
  obtain ⟨hx, he⟩ := operator_of_weak_representation s hs Z hZ A u
    ((ε : ℂ) • physical (Fin 3) u) hw
  refine ⟨ε, ⟨physical (Fin 3) u, hx⟩, hε, ?_, he, hb⟩
  change ‖physical (Fin 3) u‖ ^ 2 = 1 at hm
  change ‖physical (Fin 3) u‖ = 1
  nlinarith [norm_nonneg (physical (Fin 3) u)]

end Research.HFUnboundedCoulomb
