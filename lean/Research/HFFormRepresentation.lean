import Research.HFVirtualSpace
import Research.HFUnboundedCoulomb

/-!
# Self-adjoint representation of a complete coercive complex form

The bounded weak inverse is constructed from the adjoint of the actual
dense inclusion after equipping the unchanged form domain with its proved
energy norm. The unbounded operator has its full weak-representability
domain. This general construction is instantiated on the complete physical
fermionic Coulomb space in `HFExactOperator`.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFFormRepresentation

open Function Set Research.HFVirtualSpace Research.HFUnboundedCoulomb
open scoped InnerProductSpace ComplexConjugate

variable {V H : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Q : CoerciveHermitianForm V) (j : V →L[ℂ] H)

def energyInclusion : EnergySpace Q →L[ℂ] H := j.comp (EnergySpace.toOriginal Q)

def weakInverse : H →L[ℂ] V :=
  (EnergySpace.toOriginal Q).comp (energyInclusion Q j).adjoint

def resolvent : H →L[ℂ] H := j.comp (weakInverse Q j)

theorem weakInverse_equation (f : H) (v : V) :
    Q.form (weakInverse Q j f) v = ⟪f, j v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_left (energyInclusion Q j)
    (EnergySpace.fromOriginal Q v) f
  exact h

theorem weakInverse_unique (f : H) (u : V)
    (hu : ∀ v : V, Q.form u v = ⟪f, j v⟫_ℂ) : u = weakInverse Q j f := by
  have he : EnergySpace.fromOriginal Q u = (energyInclusion Q j).adjoint f := by
    apply ext_inner_right ℂ
    intro v
    change Q.form u v.val = ⟪(energyInclusion Q j).adjoint f, v⟫_ℂ
    rw [hu, ContinuousLinearMap.adjoint_inner_left]
    rfl
  exact congrArg (EnergySpace.toOriginal Q) he

omit [CompleteSpace V] [CompleteSpace H] in
/-- Testing every complex direction recovers the imaginary equation from
the real equation. -/
theorem complex_equation_of_real (f : H) (u : V)
    (hu : ∀ v : V, (Q.form u v).re = (⟪f, j v⟫_ℂ).re) :
    ∀ v : V, Q.form u v = ⟪f, j v⟫_ℂ := by
  intro v
  apply Complex.ext
  · exact hu v
  · have hi := hu (Complex.I • v)
    simp only [map_smul, smul_eq_mul, inner_smul_right, Complex.I_mul_re] at hi
    exact neg_injective hi

theorem weakInverse_unique_real (f : H) (u : V)
    (hu : ∀ v : V, (Q.form u v).re = (⟪f, j v⟫_ℂ).re) :
    u = weakInverse Q j f :=
  weakInverse_unique Q j f u (complex_equation_of_real Q j f u hu)

theorem resolvent_symmetric (f g : H) :
    ⟪resolvent Q j f, g⟫_ℂ = ⟪f, resolvent Q j g⟫_ℂ := by
  change ⟪energyInclusion Q j ((energyInclusion Q j).adjoint f), g⟫_ℂ =
    ⟪f, energyInclusion Q j ((energyInclusion Q j).adjoint g)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent Q j) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (resolvent_symmetric Q j)

theorem resolvent_injective (hj : Injective j) (hd : DenseRange j) :
    Injective (resolvent Q j) := by
  apply (resolvent Q j).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hu : weakInverse Q j f = 0 := by
    apply hj
    simpa only [map_zero] using hf
  have hz (v : V) : ⟪f, j v⟫_ℂ = 0 := by
    have h := weakInverse_equation Q j f v
    rw [hu, map_zero, ContinuousLinearMap.zero_apply] at h
    exact h.symm
  have hself : ⟪f, f⟫_ℂ = 0 :=
    hd.induction_on (p := fun y : H => ⟪f, y⟫_ℂ = 0) f
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hz
  exact inner_self_eq_zero.mp hself

theorem resolvent_denseRange (hj : Injective j) (hd : DenseRange j) :
    DenseRange (resolvent Q j) := by
  have hk : LinearMap.ker (resolvent Q j) = ⊥ :=
    (resolvent Q j).ker_eq_bot.mpr (resolvent_injective Q j hj hd)
  have h := (resolvent Q j).orthogonal_ker
  rw [(resolvent_selfAdjoint Q j).adjoint_eq, hk, Submodule.bot_orthogonal_eq_top] at h
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun S : Submodule ℂ H => (S : Set H)) h.symm

def operator (hj : Injective j) (hd : DenseRange j) (c : ℝ) : H →ₗ.[ℂ] H :=
  inverseShift (resolvent Q j) (resolvent_injective Q j hj hd) c

theorem operator_selfAdjoint (hj : Injective j) (hd : DenseRange j) (c : ℝ) :
    IsSelfAdjoint (operator Q j hj hd c) :=
  inverseShift_selfAdjoint (resolvent Q j) (resolvent_injective Q j hj hd) c
    (resolvent_denseRange Q j hj hd) (resolvent_symmetric Q j)

theorem operator_denseDomain (hj : Injective j) (hd : DenseRange j) (c : ℝ) :
    Dense ((operator Q j hj hd c).domain : Set H) :=
  (operator_selfAdjoint Q j hj hd c).dense_domain

theorem operator_closed (hj : Injective j) (hd : DenseRange j) (c : ℝ) :
    (operator Q j hj hd c).IsClosed :=
  (operator_selfAdjoint Q j hj hd c).isClosed

theorem operator_form (hj : Injective j) (hd : DenseRange j) (c : ℝ)
    (x : (operator Q j hj hd c).domain) :
    ∃ u : V, j u = (x : H) ∧ ∀ v : V,
      Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ =
        ⟪operator Q j hj hd c x, j v⟫_ℂ := by
  obtain ⟨f, hf⟩ := x.property
  let u := weakInverse Q j f
  have hu : j u = (x : H) := hf
  have hx : operator Q j hj hd c x = f - (c : ℂ) • (x : H) :=
    inverseShift_apply_of_preimage (resolvent Q j)
      (resolvent_injective Q j hj hd) c x f hf
  refine ⟨u, hu, ?_⟩
  intro v
  rw [weakInverse_equation, hx, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hu]

theorem operator_of_weak_representation (hj : Injective j) (hd : DenseRange j) (c : ℝ)
    (u : V) (f : H)
    (hf : ∀ v : V, Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ = ⟪f, j v⟫_ℂ) :
    ∃ hx : j u ∈ (operator Q j hj hd c).domain,
      operator Q j hj hd c ⟨j u, hx⟩ = f := by
  let g := f + (c : ℂ) • j u
  have hshift (v : V) : Q.form u v = ⟪g, j v⟫_ℂ := by
    simp only [g, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    exact sub_eq_iff_eq_add.mp (hf v)
  have hu := weakInverse_unique Q j g u hshift
  have hRg : resolvent Q j g = j u := by
    change j (weakInverse Q j g) = j u
    rw [← hu]
  have hx : j u ∈ (operator Q j hj hd c).domain := ⟨g, hRg⟩
  refine ⟨hx, ?_⟩
  calc
    _ = g - (c : ℂ) • j u := inverseShift_apply_of_preimage (resolvent Q j)
      (resolvent_injective Q j hj hd) c ⟨j u, hx⟩ g hRg
    _ = f := by simp only [g, add_sub_cancel_right]

omit [CompleteSpace V] [CompleteSpace H] in
theorem complex_representation_of_real (c : ℝ) (u : V) (f : H)
    (hf : ∀ v : V, (Q.form u v).re - c * (⟪j u, j v⟫_ℂ).re = (⟪f, j v⟫_ℂ).re) :
    ∀ v : V, Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ = ⟪f, j v⟫_ℂ := by
  let g := f + (c : ℂ) • j u
  have hg (v : V) : (Q.form u v).re = (⟪g, j v⟫_ℂ).re := by
    simp only [g, inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith only [hf v]
  intro v
  have h := complex_equation_of_real Q j g u hg v
  simp only [g, inner_add_left, inner_smul_left, Complex.conj_ofReal] at h
  exact sub_eq_iff_eq_add.mpr h

theorem operator_of_weak_representation_real (hj : Injective j) (hd : DenseRange j) (c : ℝ)
    (u : V) (f : H)
    (hf : ∀ v : V, (Q.form u v).re - c * (⟪j u, j v⟫_ℂ).re = (⟪f, j v⟫_ℂ).re) :
    ∃ hx : j u ∈ (operator Q j hj hd c).domain,
      operator Q j hj hd c ⟨j u, hx⟩ = f :=
  operator_of_weak_representation Q j hj hd c u f (complex_representation_of_real Q j c u f hf)

theorem operator_domain_iff (hj : Injective j) (hd : DenseRange j) (c : ℝ) (x : H) :
    x ∈ (operator Q j hj hd c).domain ↔ ∃ (u : V) (f : H), j u = x ∧
      ∀ v : V, Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ = ⟪f, j v⟫_ℂ := by
  constructor
  · intro hx
    obtain ⟨u, hu, he⟩ := operator_form Q j hj hd c ⟨x, hx⟩
    exact ⟨u, operator Q j hj hd c ⟨x, hx⟩, hu, he⟩
  · rintro ⟨u, f, hu, hf⟩
    obtain ⟨hx, _⟩ := operator_of_weak_representation Q j hj hd c u f hf
    rwa [hu] at hx

/-- The entire complex form domain is tested; no restriction to real
functions is present in this real-part characterization. -/
theorem operator_domain_iff_real (hj : Injective j) (hd : DenseRange j) (c : ℝ) (x : H) :
    x ∈ (operator Q j hj hd c).domain ↔ ∃ (u : V) (f : H), j u = x ∧
      ∀ v : V, (Q.form u v).re - c * (⟪j u, j v⟫_ℂ).re = (⟪f, j v⟫_ℂ).re := by
  constructor
  · intro hx
    obtain ⟨u, f, hu, hf⟩ := (operator_domain_iff Q j hj hd c x).mp hx
    refine ⟨u, f, hu, ?_⟩
    intro v
    have h := congrArg Complex.re (hf v)
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  · rintro ⟨u, f, hu, hf⟩
    exact (operator_domain_iff Q j hj hd c x).mpr
      ⟨u, f, hu, complex_representation_of_real Q j c u f hf⟩

end Research.HFFormRepresentation
