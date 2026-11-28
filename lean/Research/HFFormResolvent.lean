import Research.HFFormRepresentation

/-!
# A full-domain resolvent from a positive rank-one correction

The corrected form remains on the entire original complex form domain.
Removing its one-dimensional ground correction gives a bounded inverse of
the original unbounded operator minus the chosen real spectral parameter.
Both inverse identities are proved on the full operator domain.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFFormResolvent

open Function Set Research.HFVirtualSpace Research.HFFormRepresentation
open scoped InnerProductSpace ComplexConjugate

variable {V H : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def massForm (j : V →L[ℂ] H) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp j j

def shiftedForm (Q : CoerciveHermitianForm V) (j : V →L[ℂ] H) (c a : ℝ) :
    V →L⋆[ℂ] V →L[ℂ] ℂ := Q.form - ((c + a : ℝ) : ℂ) • massForm j

theorem shiftedForm_apply (Q : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (c a : ℝ) (u v : V) :
    shiftedForm Q j c a u v = Q.form u v - ((c + a : ℝ) : ℂ) * ⟪j u, j v⟫_ℂ := rfl

theorem shiftedForm_hermitian (Q : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (c a : ℝ) (u v : V) :
    starRingEnd ℂ (shiftedForm Q j c a v u) = shiftedForm Q j c a u v := by
  simp only [shiftedForm_apply, map_sub, map_mul, Q.hermitian,
    Complex.conj_ofReal, inner_conj_symm]

/-- These identities are supplied by the actual ground equation and the
actual positive corrected form in the Coulomb application. -/
structure CorrectionData (Q Qa : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (c E a : ℝ) (p : V) : Prop where
  normalized : ‖j p‖ ^ 2 = 1
  parameter_gt : E < a
  eigen : ∀ v : V, Q.form p v - (c : ℂ) * ⟪j p, j v⟫_ℂ = (E : ℂ) * ⟪j p, j v⟫_ℂ
  corrected : ∀ u v : V, Qa.form u v = Q.form u v - ((c + a : ℝ) : ℂ) * ⟪j u, j v⟫_ℂ +
    ((2 * (a - E) : ℝ) : ℂ) * starRingEnd ℂ (⟪j p, j u⟫_ℂ) * ⟪j p, j v⟫_ℂ

variable {Q Qa : CoerciveHermitianForm V} {j : V →L[ℂ] H} {c E a : ℝ} {p : V}

namespace CorrectionData

variable (D : CorrectionData Q Qa j c E a p)
include D

theorem ground_inner : ⟪j p, j p⟫_ℂ = 1 := by
  apply Complex.ext
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (j p)).symm.trans D.normalized
  · exact inner_self_im (𝕜 := ℂ) (j p)

theorem parameter_ne : ((a - E : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sub_pos.mpr D.parameter_gt).ne'

theorem shifted_ground (v : V) :
    shiftedForm Q j c a p v = ((E - a : ℝ) : ℂ) * ⟪j p, j v⟫_ℂ := by
  have h := D.eigen v
  rw [shiftedForm_apply]
  push_cast
  calc
    _ = (Q.form p v - (c : ℂ) * ⟪j p, j v⟫_ℂ) - (a : ℂ) * ⟪j p, j v⟫_ℂ := by ring
    _ = _ := by rw [h]; ring

theorem shifted_ground_right (u : V) :
    shiftedForm Q j c a u p = ((E - a : ℝ) : ℂ) * ⟪j u, j p⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (D.shifted_ground u)
  simpa only [shiftedForm_hermitian, map_mul, Complex.conj_ofReal, inner_conj_symm] using h

theorem corrected_ground (v : V) :
    Qa.form p v = ((a - E : ℝ) : ℂ) * ⟪j p, j v⟫_ℂ := by
  rw [D.corrected, D.ground_inner, map_one, mul_one]
  change shiftedForm Q j c a p v + _ = _
  rw [D.shifted_ground]
  push_cast
  ring

variable [CompleteSpace V] [CompleteSpace H]

theorem weakInverse_overlap (f : H) :
    ((a - E : ℝ) : ℂ) * ⟪j (weakInverse Qa j f), j p⟫_ℂ = ⟪f, j p⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (D.corrected_ground (weakInverse Qa j f))
  have he : Qa.form (weakInverse Qa j f) p =
      ((a - E : ℝ) : ℂ) * ⟪j (weakInverse Qa j f), j p⟫_ℂ := by
    simpa only [Qa.hermitian, map_mul, Complex.conj_ofReal, inner_conj_symm] using h
  exact he.symm.trans (weakInverse_equation Qa j f p)

end CorrectionData

variable [CompleteSpace V] [CompleteSpace H]

def correctedWeakInverse (Qa : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (E a : ℝ) (p : V) : H →L[ℂ] V :=
  weakInverse Qa j - ((2 : ℂ) / ((a - E : ℝ) : ℂ)) • (innerSL ℂ (j p)).smulRight p

def boundedResolvent (Qa : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (E a : ℝ) (p : V) : H →L[ℂ] H := j.comp (correctedWeakInverse Qa j E a p)

theorem correctedWeakInverse_apply (Qa : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (E a : ℝ) (p : V) (f : H) :
    correctedWeakInverse Qa j E a p f = weakInverse Qa j f -
      (((2 : ℂ) / ((a - E : ℝ) : ℂ)) * ⟪j p, f⟫_ℂ) • p := by
  simp only [correctedWeakInverse, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, smul_smul]

namespace CorrectionData

variable (D : CorrectionData Q Qa j c E a p)
include D

theorem correctedWeakInverse_equation (f : H) (v : V) :
    shiftedForm Q j c a (correctedWeakInverse Qa j E a p f) v = ⟪f, j v⟫_ℂ := by
  let w := weakInverse Qa j f
  have hw : shiftedForm Q j c a w v = ⟪f, j v⟫_ℂ -
      ((2 * (a - E) : ℝ) : ℂ) * ⟪j w, j p⟫_ℂ * ⟪j p, j v⟫_ℂ := by
    have h := D.corrected w v
    rw [inner_conj_symm] at h
    change Qa.form w v = shiftedForm Q j c a w v + _ at h
    have he : Qa.form w v = ⟪f, j v⟫_ℂ := weakInverse_equation Qa j f v
    exact eq_sub_of_add_eq (h.symm.trans he)
  have ho := D.weakInverse_overlap f
  have hk := D.parameter_ne
  rw [correctedWeakInverse_apply, map_sub, ContinuousLinearMap.sub_apply,
    map_smulₛₗ, ContinuousLinearMap.smul_apply, smul_eq_mul, D.shifted_ground]
  change shiftedForm Q j c a w v - _ = _
  rw [hw]
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, inner_conj_symm]
  rw [← ho]
  push_cast
  push_cast at hk
  field_simp
  ring

theorem shifted_kernel_zero (u : V) (hu : ∀ v : V, shiftedForm Q j c a u v = 0) : u = 0 := by
  have hpu : ⟪j u, j p⟫_ℂ = 0 := by
    have h := (D.shifted_ground_right u).symm.trans (hu p)
    apply (mul_eq_zero.mp h).resolve_left
    exact Complex.ofReal_ne_zero.mpr (sub_neg.mpr D.parameter_gt).ne
  have hq (v : V) : Qa.form u v = 0 := by
    rw [D.corrected, inner_conj_symm, hpu, mul_zero, zero_mul, add_zero]
    exact hu v
  have h := weakInverse_unique Qa j 0 u (by intro v; simp only [hq, inner_zero_left])
  simpa only [map_zero] using h

theorem correctedWeakInverse_unique (f : H) (u : V)
    (hu : ∀ v : V, shiftedForm Q j c a u v = ⟪f, j v⟫_ℂ) :
    u = correctedWeakInverse Qa j E a p f := by
  apply sub_eq_zero.mp
  apply D.shifted_kernel_zero
  intro v
  simp only [map_sub, ContinuousLinearMap.sub_apply, hu, D.correctedWeakInverse_equation, sub_self]

theorem boundedResolvent_right_inverse (hj : Injective j) (hd : DenseRange j) (f : H) :
    ∃ hx : boundedResolvent Qa j E a p f ∈ (operator Q j hj hd c).domain,
      operator Q j hj hd c ⟨boundedResolvent Qa j E a p f, hx⟩ -
        (a : ℂ) • boundedResolvent Qa j E a p f = f := by
  let u := correctedWeakInverse Qa j E a p f
  have hu (v : V) : Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ =
      ⟪f + (a : ℂ) • j u, j v⟫_ℂ := by
    calc
      _ = shiftedForm Q j c a u v + (a : ℂ) * ⟪j u, j v⟫_ℂ := by
        rw [shiftedForm_apply]
        push_cast
        ring
      _ = ⟪f, j v⟫_ℂ + (a : ℂ) * ⟪j u, j v⟫_ℂ :=
        congrArg (fun z : ℂ => z + (a : ℂ) * ⟪j u, j v⟫_ℂ) (D.correctedWeakInverse_equation f v)
      _ = _ := by rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]
  obtain ⟨hx, he⟩ := operator_of_weak_representation Q j hj hd c u (f + (a : ℂ) • j u) hu
  refine ⟨hx, ?_⟩
  change operator Q j hj hd c ⟨j u, hx⟩ - (a : ℂ) • j u = f
  rw [he, add_sub_cancel_right]

theorem boundedResolvent_left_inverse (hj : Injective j) (hd : DenseRange j)
    (x : (operator Q j hj hd c).domain) :
    boundedResolvent Qa j E a p (operator Q j hj hd c x - (a : ℂ) • (x : H)) = (x : H) := by
  obtain ⟨u, hu, he⟩ := operator_form Q j hj hd c x
  let f := operator Q j hj hd c x - (a : ℂ) • (x : H)
  have hf (v : V) : shiftedForm Q j c a u v = ⟪f, j v⟫_ℂ := by
    calc
      _ = (Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ) - (a : ℂ) * ⟪j u, j v⟫_ℂ := by
        rw [shiftedForm_apply]
        push_cast
        ring
      _ = ⟪operator Q j hj hd c x, j v⟫_ℂ - (a : ℂ) * ⟪j u, j v⟫_ℂ :=
        congrArg (fun z : ℂ => z - (a : ℂ) * ⟪j u, j v⟫_ℂ) (he v)
      _ = _ := by simp only [f, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hu]
  have hsol := D.correctedWeakInverse_unique f u hf
  exact (congrArg j hsol).symm.trans hu

/-- A bounded two-sided inverse on the entire physical space and the
entire original unbounded operator domain. -/
theorem exists_bounded_two_sided_inverse (hj : Injective j) (hd : DenseRange j) :
    ∃ R : H →L[ℂ] H,
      (∀ f : H, ∃ hx : R f ∈ (operator Q j hj hd c).domain,
        operator Q j hj hd c ⟨R f, hx⟩ - (a : ℂ) • R f = f) ∧
      (∀ x : (operator Q j hj hd c).domain,
        R (operator Q j hj hd c x - (a : ℂ) • (x : H)) = (x : H)) :=
  ⟨boundedResolvent Qa j E a p, D.boundedResolvent_right_inverse hj hd,
    D.boundedResolvent_left_inverse hj hd⟩

end CorrectionData

/-- A coercive shift alone supplies a bounded full-domain inverse. This
also excludes every real parameter below an actual global ground energy. -/
theorem exists_bounded_inverse_of_coercive_shift
    (Q Qa : CoerciveHermitianForm V) (j : V →L[ℂ] H)
    (hj : Injective j) (hd : DenseRange j) (c a : ℝ)
    (hshift : ∀ u v : V, Qa.form u v =
      Q.form u v - ((c + a : ℝ) : ℂ) * ⟪j u, j v⟫_ℂ) :
    ∃ R : H →L[ℂ] H,
      (∀ f : H, ∃ hx : R f ∈ (operator Q j hj hd c).domain,
        operator Q j hj hd c ⟨R f, hx⟩ - (a : ℂ) • R f = f) ∧
      (∀ x : (operator Q j hj hd c).domain,
        R (operator Q j hj hd c x - (a : ℂ) • (x : H)) = (x : H)) := by
  refine ⟨resolvent Qa j, ?_, ?_⟩
  · intro f
    let u := weakInverse Qa j f
    have hu (v : V) : Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ =
        ⟪f + (a : ℂ) • j u, j v⟫_ℂ := by
      calc
        _ = Qa.form u v + (a : ℂ) * ⟪j u, j v⟫_ℂ := by
          rw [hshift]
          push_cast
          ring
        _ = ⟪f, j v⟫_ℂ + (a : ℂ) * ⟪j u, j v⟫_ℂ :=
          congrArg (fun z : ℂ => z + (a : ℂ) * ⟪j u, j v⟫_ℂ) (weakInverse_equation Qa j f v)
        _ = _ := by rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]
    obtain ⟨hx, he⟩ := operator_of_weak_representation Q j hj hd c u (f + (a : ℂ) • j u) hu
    refine ⟨hx, ?_⟩
    change operator Q j hj hd c ⟨j u, hx⟩ - (a : ℂ) • j u = f
    rw [he, add_sub_cancel_right]
  · intro x
    obtain ⟨u, hu, he⟩ := operator_form Q j hj hd c x
    let f := operator Q j hj hd c x - (a : ℂ) • (x : H)
    have hf (v : V) : Qa.form u v = ⟪f, j v⟫_ℂ := by
      calc
        _ = (Q.form u v - (c : ℂ) * ⟪j u, j v⟫_ℂ) - (a : ℂ) * ⟪j u, j v⟫_ℂ := by
          rw [hshift]
          push_cast
          ring
        _ = ⟪operator Q j hj hd c x, j v⟫_ℂ - (a : ℂ) * ⟪j u, j v⟫_ℂ :=
          congrArg (fun z : ℂ => z - (a : ℂ) * ⟪j u, j v⟫_ℂ) (he v)
        _ = _ := by simp only [f, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hu]
    exact (congrArg j (weakInverse_unique Qa j f u hf)).symm.trans hu

end Research.HFFormResolvent
