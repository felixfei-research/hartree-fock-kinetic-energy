import Research.HFExactResponse

/-!
# Joint analytic response in the complete form space

The parameter pair consists of the kinetic coefficient displacement and the
Coulomb interaction strength.  The state variable is an arbitrary complete
real Banach space, including the full complex Sobolev occupied graph.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFJointRegularity

open Research.HFNonlinear Research.HFGlobalCore Filter
open scoped Topology InnerProductSpace BigOperators ComplexOrder MatrixOrder

abbrev Parameter := ℝ × ℝ

section Branch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def energy (F J K : E → ℝ) (p : Parameter) (x : E) : ℝ :=
  F x + p.1 * J x + p.2 * K x

omit [CompleteSpace E] in
theorem fderiv_energy (F J K : E → ℝ)
    (hF : Differentiable ℝ F) (hJ : Differentiable ℝ J) (hK : Differentiable ℝ K)
    (p : Parameter) (x : E) :
    fderiv ℝ (energy F J K p) x =
      fderiv ℝ F x + p.1 • fderiv ℝ J x + p.2 • fderiv ℝ K x := by
  unfold energy
  have hFJ : DifferentiableAt ℝ (fun y => F y + p.1 * J y) x :=
    (hF x).add ((hJ x).const_mul p.1)
  rw [fderiv_fun_add hFJ ((hK x).const_mul p.2),
    fderiv_fun_add (hF x) ((hJ x).const_mul p.1),
    fderiv_const_mul (hJ x), fderiv_const_mul (hK x)]

/-- The actual two-parameter analytic stationary branch is obtained by a
Banach inverse function theorem, without a finite-dimensional state space. -/
theorem analytic_stationary_branch (F J K : E → ℝ)
    (hFa : ContDiff ℝ ⊤ F) (hJa : ContDiff ℝ ⊤ J) (hKa : ContDiff ℝ ⊤ K)
    (hF0 : fderiv ℝ F 0 = 0)
    (hB : Function.Bijective (fderiv ℝ (fderiv ℝ F) 0))
    (r : ℝ) (hr : 0 < r) :
    ∃ O : Set (Parameter × E), IsOpen O ∧ (0, 0) ∈ O ∧
      (∀ p ∈ O, ‖p.2‖ < r) ∧
      ∃ I : Set Parameter, IsOpen I ∧ 0 ∈ I ∧ ∃ b : Parameter → E,
        ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun p => energy F J K p (b p)) 0 ∧
        ∀ p ∈ I, (p, b p) ∈ O ∧ fderiv ℝ (energy F J K p) (b p) = 0 ∧
          ∀ x : E, (p, x) ∈ O → fderiv ℝ (energy F J K p) x = 0 → x = b p := by
  let B := fderiv ℝ (fderiv ℝ F) 0
  let d₁ := fderiv ℝ J 0
  let d₂ := fderiv ℝ K 0
  let fst := ContinuousLinearMap.fst ℝ Parameter E
  let snd := ContinuousLinearMap.snd ℝ Parameter E
  let p₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp fst
  let p₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp fst
  let A : (Parameter × E) →L[ℝ] Parameter × (E →L[ℝ] ℝ) :=
    fst.prod (B.comp snd + p₁.smulRight d₁ + p₂.smulRight d₂)
  let G : (Parameter × E) → Parameter × (E →L[ℝ] ℝ) := fun p =>
    (p.1, fderiv ℝ F p.2 + p.1.1 • fderiv ℝ J p.2 + p.1.2 • fderiv ℝ K p.2)
  have hF : ContDiff ℝ 2 F := hFa.of_le le_top
  have hJ : ContDiff ℝ 2 J := hJa.of_le le_top
  have hK : ContDiff ℝ 2 K := hKa.of_le le_top
  have hA : Function.Bijective A := by
    constructor
    · intro p q hpq
      have hfirst : p.1 = q.1 :=
        congrArg (fun z : Parameter × (E →L[ℝ] ℝ) => z.1) hpq
      have hsecond : B p.2 + p.1.1 • d₁ + p.1.2 • d₂ =
          B q.2 + q.1.1 • d₁ + q.1.2 • d₂ := congrArg Prod.snd hpq
      rw [hfirst] at hsecond
      exact Prod.ext hfirst (hB.1 (add_right_cancel (add_right_cancel hsecond)))
    · intro q
      obtain ⟨x, hx⟩ := hB.2 (q.2 - q.1.1 • d₁ - q.1.2 • d₂)
      refine ⟨(q.1, x), Prod.ext rfl ?_⟩
      change B x + q.1.1 • d₁ + q.1.2 • d₂ = q.2
      rw [hx]
      abel
  let ae : (Parameter × E) ≃L[ℝ] Parameter × (E →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt
    (x := 0) (by norm_num)
  have hDJ := (hJ.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt
    (x := 0) (by norm_num)
  have hDK := (hK.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt
    (x := 0) (by norm_num)
  have hG : HasStrictFDerivAt G (ae : (Parameter × E) →L[ℝ]
      Parameter × (E →L[ℝ] ℝ)) (0, 0) := by
    have h1 := hDF.comp (0, 0) snd.hasStrictFDerivAt
    have h2 := p₁.hasStrictFDerivAt.fun_smul (hDJ.comp (0, 0) snd.hasStrictFDerivAt)
    have h3 := p₂.hasStrictFDerivAt.fun_smul (hDK.comp (0, 0) snd.hasStrictFDerivAt)
    have hh := fst.hasStrictFDerivAt.prodMk ((h1.add h2).add h3)
    simpa only [ae, ContinuousLinearEquiv.coe_ofBijective, fst, snd, p₁, p₂,
      G, A, B, d₁, d₂, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_comp', Function.comp_apply, Pi.add_apply,
      zero_smul, zero_add, Prod.fst_zero, Prod.snd_zero] using hh
  have hG0 : G (0, 0) = (0, 0) := by
    change (0, fderiv ℝ F 0 + (0 : ℝ) • fderiv ℝ J 0 + (0 : ℝ) • fderiv ℝ K 0) = _
    simp only [zero_smul, add_zero, hF0]
  let e0 := hG.toOpenPartialHomeomorph G
  let S : Set (Parameter × E) := {p | ‖p.2‖ < r}
  have hS : IsOpen S := isOpen_lt continuous_snd.norm continuous_const
  let e := e0.restrOpen S hS
  have hsource : (0, 0) ∈ e.source :=
    ⟨hG.mem_toOpenPartialHomeomorph_source, by simpa [S] using hr⟩
  have htarget : (0, 0) ∈ e.target := by
    rw [← hG0]
    exact e.map_source hsource
  have hinv0 : e.symm (0, 0) = (0, 0) := by
    rw [← hG0]
    exact e.left_inv hsource
  have hGa : ContDiff ℝ ⊤ G := by
    exact contDiff_fst.prodMk
      ((((hFa.fderiv_right (m := ⊤) le_top).comp contDiff_snd).add
        ((contDiff_fst.fst).smul
          ((hJa.fderiv_right (m := ⊤) le_top).comp contDiff_snd))).add
        ((contDiff_fst.snd).smul
          ((hKa.fderiv_right (m := ⊤) le_top).comp contDiff_snd)))
  have hinva : ContDiffAt ℝ ⊤ e.symm (0, 0) := by
    apply e.contDiffAt_symm htarget (f₀' := ae)
    · simpa only [hinv0] using hG.hasFDerivAt
    · simpa only [hinv0] using hGa.contDiffAt
  let b : Parameter → E := fun p => (e.symm (p, (0 : E →L[ℝ] ℝ))).2
  have hmap : ContDiffAt ℝ ⊤ (fun p : Parameter => (p, (0 : E →L[ℝ] ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp := hinva.comp (f := fun p : Parameter => (p, (0 : E →L[ℝ] ℝ))) 0 hmap
  have hba : ContDiffAt ℝ ⊤ b 0 := contDiffAt_snd.comp 0 hcomp
  have hb0 : b 0 = 0 := by simp only [b, hinv0]
  have he : ContDiffAt ℝ ⊤ (fun p => energy F J K p (b p)) 0 := by
    exact ((hFa.contDiffAt.comp 0 hba).add
      (contDiffAt_fst.mul (hJa.contDiffAt.comp 0 hba))).add
      (contDiffAt_snd.mul (hKa.contDiffAt.comp 0 hba))
  let I : Set Parameter := {p | (p, (0 : E →L[ℝ] ℝ)) ∈ e.target}
  have hI : IsOpen I := e.open_target.preimage (continuous_id.prodMk continuous_const)
  refine ⟨e.source, e.open_source, hsource, (fun p hp => hp.2), I, hI,
    htarget, b, hba, hb0, he, ?_⟩
  intro p hp
  let q := e.symm (p, (0 : E →L[ℝ] ℝ))
  have hq : q ∈ e.source := e.map_target hp
  have hGq : G q = (p, 0) := e.right_inv hp
  have hqfirst : q.1 = p := congrArg Prod.fst hGq
  have hcrit : fderiv ℝ (energy F J K p) q.2 = 0 := by
    rw [fderiv_energy F J K (hF.differentiable (by norm_num))
      (hJ.differentiable (by norm_num)) (hK.differentiable (by norm_num))]
    have hh := congrArg Prod.snd hGq
    change fderiv ℝ F q.2 + q.1.1 • fderiv ℝ J q.2 + q.1.2 • fderiv ℝ K q.2 = 0 at hh
    rwa [hqfirst] at hh
  refine ⟨?_, hcrit, ?_⟩
  · change (p, q.2) ∈ e.source
    simpa only [← hqfirst, Prod.mk.eta] using hq
  · intro x hx hxc
    have hGx : G (p, x) = (p, 0) := by
      apply Prod.ext
      · rfl
      change fderiv ℝ F x + p.1 • fderiv ℝ J x + p.2 • fderiv ℝ K x = 0
      rwa [← fderiv_energy F J K (hF.differentiable (by norm_num))
        (hJ.differentiable (by norm_num)) (hK.differentiable (by norm_num))]
    exact congrArg Prod.snd (e.injOn hx hq (hGx.trans hGq.symm))

omit [CompleteSpace E] in
theorem hessian_energy (F J K : E → ℝ)
    (hF : ContDiff ℝ 2 F) (hJ : ContDiff ℝ 2 J) (hK : ContDiff ℝ 2 K)
    (p : Parameter) (x : E) :
    fderiv ℝ (fderiv ℝ (energy F J K p)) x =
      fderiv ℝ (fderiv ℝ F) x + p.1 • fderiv ℝ (fderiv ℝ J) x +
        p.2 • fderiv ℝ (fderiv ℝ K) x := by
  have heq : fderiv ℝ (energy F J K p) = fun y =>
      fderiv ℝ F y + p.1 • fderiv ℝ J y + p.2 • fderiv ℝ K y := by
    funext y
    exact fderiv_energy F J K (hF.differentiable (by norm_num))
      (hJ.differentiable (by norm_num)) (hK.differentiable (by norm_num)) p y
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDJ := (hJ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDK := (hK.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDFJ : DifferentiableAt ℝ
      (fun y => fderiv ℝ F y + p.1 • fderiv ℝ J y) x :=
    (hDF x).add ((hDJ x).fun_const_smul p.1)
  rw [heq, fderiv_fun_add hDFJ ((hDK x).fun_const_smul p.2),
    fderiv_fun_add (hDF x) ((hDJ x).fun_const_smul p.1),
    fderiv_fun_const_smul (hDJ x), fderiv_fun_const_smul (hDK x)]

omit [CompleteSpace E] in
/-- A positive reference Hessian remains uniformly positive on a genuine
parameter and state neighborhood; compactness of a Banach ball is not used. -/
theorem exists_positive_hessian_box (F J K : E → ℝ)
    (hF : ContDiff ℝ 2 F) (hJ : ContDiff ℝ 2 J) (hK : ContDiff ℝ 2 K)
    (hbase : ∀ y : E, 2 * ‖y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) 0 y y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Parameter, ‖p‖ < δ →
      ∀ x : E, ‖x‖ < δ → ∀ y : E,
        ‖y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (energy F J K p)) x y y := by
  let B : (Parameter × E) → E →L[ℝ] E →L[ℝ] ℝ := fun q =>
    fderiv ℝ (fderiv ℝ F) q.2 + q.1.1 • fderiv ℝ (fderiv ℝ J) q.2 +
      q.1.2 • fderiv ℝ (fderiv ℝ K) q.2
  have hCF : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hCJ : Continuous (fderiv ℝ (fderiv ℝ J)) :=
    ((hJ.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hCK : Continuous (fderiv ℝ (fderiv ℝ K)) :=
    ((hK.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hCB : Continuous B :=
    ((hCF.comp continuous_snd).add
      (continuous_fst.fst.smul (hCJ.comp continuous_snd))).add
      (continuous_fst.snd.smul (hCK.comp continuous_snd))
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.continuousAt_iff (f := B) (a := (0, (0 : E)))).mp
      hCB.continuousAt 1 (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro p hp x hx y
  have hdist : dist (p, x) (0, (0 : E)) < δ := by
    change dist (p, x) (0 : Parameter × E) < δ
    simpa only [dist_zero_right, Prod.norm_def] using max_lt hp hx
  have hn : ‖B (p, x) - B (0, 0)‖ < 1 := by
    simpa only [dist_eq_norm] using hball hdist
  have he : |(B (p, x) - B (0, 0)) y y| ≤ ‖y‖ ^ 2 := by
    calc
      _ = ‖(B (p, x) - B (0, 0)) y y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(B (p, x) - B (0, 0)) y‖ * ‖y‖ :=
        ((B (p, x) - B (0, 0)) y).le_opNorm y
      _ ≤ (‖B (p, x) - B (0, 0)‖ * ‖y‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((B (p, x) - B (0, 0)).le_opNorm y) (norm_nonneg _)
      _ ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hzero : B (0, 0) = fderiv ℝ (fderiv ℝ F) 0 := by
    simp only [B, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
  have hvalue : B (p, x) = fderiv ℝ (fderiv ℝ (energy F J K p)) x :=
    (hessian_energy F J K hF hJ hK p x).symm
  have hl := neg_le_of_abs_le he
  simp only [ContinuousLinearMap.sub_apply, hzero, hvalue] at hl
  linarith [hbase y]

/-- A jointly analytic local minimum in both physical parameters. -/
theorem exists_joint_strict_minimum_on_ball (F J K : E → ℝ)
    (hFa : ContDiff ℝ ⊤ F) (hJa : ContDiff ℝ ⊤ J) (hKa : ContDiff ℝ ⊤ K)
    (hF0 : fderiv ℝ F 0 = 0)
    (hB : Function.Bijective (fderiv ℝ (fderiv ℝ F) 0))
    (hbase : ∀ y : E, 2 * ‖y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) 0 y y) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ b : Parameter → E,
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ⊤ (fun p => energy F J K p (b p)) 0 ∧
      ∀ p : Parameter, ‖p‖ < δ → ‖b p‖ < r ∧
        fderiv ℝ (energy F J K p) (b p) = 0 ∧
        ∀ y : E, ‖y‖ < r → b p ≠ y → energy F J K p (b p) < energy F J K p y := by
  have hF : ContDiff ℝ 2 F := hFa.of_le le_top
  have hJ : ContDiff ℝ 2 J := hJa.of_le le_top
  have hK : ContDiff ℝ 2 K := hKa.of_le le_top
  obtain ⟨r, hr, hH⟩ := exists_positive_hessian_box F J K hF hJ hK hbase
  obtain ⟨O, _, _, hOball, I, hI, hI0, b, hba, hb0, he, hbranch⟩ :=
    analytic_stationary_branch F J K hFa hJa hKa hF0 hB r hr
  obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hI 0 hI0
  refine ⟨r, min r d, hr, lt_min hr hd, b, hba, hb0, he, ?_⟩
  intro p hp
  have hpr : ‖p‖ < r := lt_of_lt_of_le hp (min_le_left _ _)
  have hpd : ‖p‖ < d := lt_of_lt_of_le hp (min_le_right _ _)
  have hpI : p ∈ I := hdball (by simpa using hpd)
  have hb := hbranch p hpI
  have hbr := hOball (p, b p) hb.1
  refine ⟨hbr, hb.2.1, ?_⟩
  intro y hy hne
  apply critical_strict_min_of_positive_hessian
    ((hF.add (contDiff_const.mul hJ)).add (contDiff_const.mul hK))
    (convex_ball (0 : E) r) ?_ (by simpa using hbr) hb.2.1 (by simpa using hy) hne
  intro x hx z hz
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (hH p hpr x (by simpa using hx) z)

theorem competitive_parameter_budget {q T W T₀ W₀ C δ τ lam : ℝ}
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hT₀ : 0 ≤ T₀) (hW₀ : 0 ≤ W₀) (hδ : 0 ≤ δ)
    (hTbound : T ≤ C * (q + 1)) (hτ : |τ| ≤ δ)
    (hlam : 0 ≤ lam) (hlamδ : lam ≤ δ) (hδC : δ * C ≤ 1 / 2)
    (hcomp : q + τ * T + lam * W ≤ τ * T₀ + lam * W₀) :
    q ≤ 2 * δ * (C + T₀ + W₀) := by
  have hτlo : -δ ≤ τ := le_trans (neg_le_neg hτ) (neg_abs_le τ)
  have hτhi : τ ≤ δ := (le_abs_self τ).trans hτ
  have h1 := mul_le_mul_of_nonneg_right hτlo hT
  have h2 := mul_le_mul_of_nonneg_left hTbound hδ
  have h3 := mul_le_mul_of_nonneg_right hτhi hT₀
  have h4 := mul_le_mul_of_nonneg_right hlamδ hW₀
  have h5 := mul_nonneg hlam hW
  have h6 := mul_le_mul_of_nonneg_right hδC hq
  nlinarith

end Branch

section Graph

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

def freeGraph (j : V →L[ℂ] H) (X : Fin 2 → V) : ℝ :=
  graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)

theorem freeGraph_zero (j : V →L[ℂ] H) : freeGraph j 0 = 0 := by
  rw [freeGraph, graphFormEnergy_eq_quotient]
  simp [graphNumerator, formOverlap]

theorem freeGraph_nonneg (j : V →L[ℂ] H) (X : Fin 2 → V) : 0 ≤ freeGraph j X :=
  realTrace_mul_nonneg
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_gram ℂ (fun i => j (X i)))).inv.posSemidef
    (Matrix.posSemidef_gram ℂ X)

omit [InnerProductSpace ℂ V] [InnerProductSpace ℂ H] [NormedAddCommGroup H] in
theorem frame_norm_sq_le_sum (X : Fin 2 → V) : ‖X‖ ^ 2 ≤ ∑ i, ‖X i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖X i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : ‖X‖ ≤ Real.sqrt (∑ i, ‖X i‖ ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) => sq_nonneg ‖X k‖)
      (Finset.mem_univ i))
  nlinarith [norm_nonneg X, Real.sqrt_nonneg (∑ i, ‖X i‖ ^ 2), Real.sq_sqrt hs]

variable [CompleteSpace V]

/-- Joint globality on the full graph space.  The kinetic perturbation may
have either sign; its actual form-relative bound and nonnegative repulsion
force every competitive graph into the same strict-convexity ball. -/
theorem exists_joint_global_graph_minimum
    (j : V →L[ℂ] H) (T W : (Fin 2 → V) → ℝ)
    (hTa : ContDiff ℝ ⊤ T) (hWa : ContDiff ℝ ⊤ W)
    (hT : ∀ X, 0 ≤ T X) (hW : ∀ X, 0 ≤ W X)
    (C : ℝ) (hC : 0 < C) (hbound : ∀ X, T X ≤ C * (freeGraph j X + 1))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : Parameter → (Fin 2 → V),
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ⊤ (fun p => energy (freeGraph j) T W p (b p)) 0 ∧
      ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
        (∀ Y, energy (freeGraph j) T W p (b p) ≤ energy (freeGraph j) T W p Y) ∧
        ∀ X, (∀ Y, energy (freeGraph j) T W p X ≤ energy (freeGraph j) T W p Y) → X = b p := by
  have hFa : ContDiff ℝ ⊤ (freeGraph j) := contDiff_graphFormEnergy j ⊤
  have hF0 : fderiv ℝ (freeGraph j) 0 = 0 := fderiv_graphFormEnergy_zero j
  have hbase (Y : Fin 2 → V) :
      2 * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (freeGraph j)) 0 Y Y := by
    rw [show fderiv ℝ (fderiv ℝ (freeGraph j)) 0 Y Y =
      2 * ∑ i, ‖Y i‖ ^ 2 from hessian_graphFormEnergy_zero j Y]
    nlinarith [frame_norm_sq_le_sum Y]
  obtain ⟨r, d, hr, hd, b, hba, hb0, he, hlocal⟩ :=
    exists_joint_strict_minimum_on_ball (freeGraph j) T W hFa hTa hWa hF0
      (Research.HFNonlinear.reference_hessian_bijective j) hbase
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
  have hcompetitive (Y : Fin 2 → V)
      (hY : energy (freeGraph j) T W p Y ≤ energy (freeGraph j) T W p 0) : ‖Y‖ < r := by
    have hc : freeGraph j Y + p.1 * T Y + p.2 * W Y ≤ p.1 * T 0 + p.2 * W 0 := by
      simpa only [energy, freeGraph_zero, zero_add] using hY
    have hbudget := competitive_parameter_budget (freeGraph_nonneg j Y) (hT Y) (hW Y)
      (hT 0) (hW 0) hδ.le (hbound Y) hp₁ hlam hp₂ hδC hc
    have hbudget' : freeGraph j Y ≤ ε := by
      have hh : C + T 0 + W 0 ≤ a := by dsimp [a]; linarith
      exact hbudget.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have hb := (competitive_hilbert_graph_form_control j Y hg hεg hgap hbudget').2.2
    have hs := frame_norm_sq_le_sum Y
    nlinarith [norm_nonneg Y]
  obtain ⟨hbr, _, hstrict⟩ := hlocal p (lt_of_lt_of_le hp hδd)
  have hbref : energy (freeGraph j) T W p (b p) ≤ energy (freeGraph j) T W p 0 := by
    by_cases hz : b p = 0
    · rw [hz]
    · exact (hstrict 0 (by simpa using hr) hz).le
  have hstrictall (Y : Fin 2 → V) (hne : b p ≠ Y) :
      energy (freeGraph j) T W p (b p) < energy (freeGraph j) T W p Y := by
    by_cases hY : energy (freeGraph j) T W p Y ≤ energy (freeGraph j) T W p 0
    · exact hstrict Y (hcompetitive Y hY) hne
    · exact lt_of_le_of_lt hbref (lt_of_not_ge hY)
  refine ⟨?_, ?_⟩
  · intro Y
    by_cases hY : b p = Y
    · rw [hY]
    · exact (hstrictall Y hY).le
  · intro X hX
    by_contra hne
    exact not_lt_of_ge (hX (b p)) (hstrictall X (Ne.symm hne))

end Graph

end Research.HFJointRegularity
