import Research.HFCompactSpectral

/-!
# A gap below the full top eigenspace of a compact positive operator

The ambient real Hilbert space is unrestricted in dimension.  The orthogonal
complement is the complement of the entire eigenspace at eigenvalue one; no
simplicity hypothesis is used.
-/

noncomputable section

namespace Research.HFCompactGap

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The whole eigenspace at eigenvalue one. -/
def topSpace (T : E →L[ℝ] E) : Submodule ℝ E :=
  LinearMap.ker (T - ContinuousLinearMap.id ℝ E)

@[simp] theorem topSpace_mem_iff (T : E →L[ℝ] E) (f : E) :
    f ∈ topSpace T ↔ T f = f := by
  simp [topSpace, LinearMap.mem_ker, sub_eq_zero]

theorem topSpace_isClosed (T : E →L[ℝ] E) : IsClosed (topSpace T : Set E) :=
  ContinuousLinearMap.isClosed_ker (T - ContinuousLinearMap.id ℝ E)

instance topSpace_complete [CompleteSpace E] (T : E →L[ℝ] E) :
    CompleteSpace (topSpace T) :=
  (topSpace_isClosed T).completeSpace_coe

theorem orthogonal_mem_iff (T : E →L[ℝ] E) (f : E) :
    f ∈ (topSpace T)ᗮ ↔ ∀ g, T g = g → ⟪f, g⟫_ℝ = 0 := by
  simp only [Submodule.mem_orthogonal', topSpace_mem_iff]

theorem preserves_orthogonal (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (f : E) (hf : f ∈ (topSpace T)ᗮ) : T f ∈ (topSpace T)ᗮ := by
  rw [orthogonal_mem_iff] at hf ⊢
  intro g hg
  rw [hsym, hg]
  exact hf g hg

/-- The actual continuous restriction to the invariant orthogonal complement. -/
def complementOperator (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    (topSpace T)ᗮ →L[ℝ] (topSpace T)ᗮ :=
  (T.comp (topSpace T)ᗮ.subtypeL).codRestrict (topSpace T)ᗮ
    (fun f => preserves_orthogonal T hsym f f.property)

@[simp] theorem complementOperator_coe (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (f : (topSpace T)ᗮ) :
    (complementOperator T hsym f : E) = T f := rfl

theorem complementOperator_norm_le (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    ‖complementOperator T hsym‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro f
  exact T.le_opNorm f

theorem complementOperator_compact (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    IsCompactOperator (complementOperator T hsym) :=
  (hc.comp_clm (topSpace T)ᗮ.subtypeL).codRestrict
    (fun f => preserves_orthogonal T hsym f f.property) (topSpace T).isClosed_orthogonal

/-- Compactness forces a strict loss of operator norm on the complement of
the full top eigenspace. -/
theorem complementOperator_norm_lt_one (T : E →L[ℝ] E)
    (hc : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : ‖T‖ = 1) :
    ‖complementOperator T hsym‖ < 1 := by
  have hle : ‖complementOperator T hsym‖ ≤ 1 := by
    simpa only [hT] using complementOperator_norm_le T hsym
  apply lt_of_le_of_ne hle
  intro heq
  have hn : complementOperator T hsym ≠ 0 := by
    intro hz
    have hnz : ‖complementOperator T hsym‖ = 0 := by
      rw [hz]
      exact ContinuousLinearMap.opNorm_zero
    linarith
  obtain ⟨f, hfn, hfe⟩ := HFCompactSpectral.exists_unit_top_eigenvector
    (complementOperator T hsym) (complementOperator_compact T hc hsym)
    (fun x y => hsym x y) (fun x => hpos x) hn
  have hfixed : T (f : E) = (f : E) := by
    have h := congrArg (fun v : (topSpace T)ᗮ => (v : E)) hfe
    simpa only [complementOperator_coe, heq, one_smul] using h
  have horth : ⟪(f : E), (f : E)⟫_ℝ = 0 :=
    (orthogonal_mem_iff T f).mp f.property f hfixed
  have hfzero : (f : E) = 0 := inner_self_eq_zero.mp horth
  have hnormzero : ‖f‖ = 0 := by
    change ‖(f : E)‖ = 0
    rw [hfzero, norm_zero]
  linarith

/-- A uniform strict quadratic-form gap on the orthogonal complement of all
fixed vectors, including when the top eigenvalue has multiplicity greater than one. -/
theorem exists_strict_bound_on_orthogonal (T : E →L[ℝ] E)
    (hc : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : ‖T‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ f : E,
      (∀ g, T g = g → ⟪f, g⟫_ℝ = 0) → ⟪T f, f⟫_ℝ ≤ r * ‖f‖ ^ 2 := by
  let S := complementOperator T hsym
  have hlt : ‖S‖ < 1 := complementOperator_norm_lt_one T hc hsym hpos hT
  refine ⟨(1 + ‖S‖) / 2, by positivity, by linarith, ?_⟩
  intro f hf
  let v : (topSpace T)ᗮ := ⟨f, (orthogonal_mem_iff T f).mpr hf⟩
  have hnorm : ‖T f‖ ≤ ‖S‖ * ‖f‖ := S.le_opNorm v
  calc
    ⟪T f, f⟫_ℝ ≤ ‖T f‖ * ‖f‖ := real_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)
    _ = ‖S‖ * ‖f‖ ^ 2 := by ring
    _ ≤ ((1 + ‖S‖) / 2) * ‖f‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith

end Research.HFCompactGap
