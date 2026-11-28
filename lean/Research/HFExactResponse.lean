import Research.HFNonlinear
import Research.HFTwoElectronOperator

/-!
# Exact Rayleigh response on a complete infinite-dimensional form complement

The one-dimensional reference is removed by an exact normalized-state chart.
The virtual form space is unrestricted. Spectral ground-state data and its
identification with the physical two-electron form are explicit interfaces.
No perturbation expansion or energy-response coefficient is an input.
-/

noncomputable section

namespace Research.HFExactResponse

open Research.HFGlobalCore Research.HFNonlinear Filter
open scoped BigOperators InnerProductSpace Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

def singleFrame : V →L[ℝ] (Fin 2 → V) :=
  ContinuousLinearMap.single ℝ (fun _ : Fin 2 => V) 0

def freeRayleigh (j : V →L[ℂ] H) (x : V) : ℝ :=
  graphFormEnergy (Matrix.gram ℂ (fun i => j (singleFrame x i)))
    (Matrix.gram ℂ (singleFrame x))

/-- The exact normalized-state Rayleigh quotient, with no spatial truncation. -/
theorem freeRayleigh_eq (j : V →L[ℂ] H) (x : V) :
    freeRayleigh j x = ‖x‖ ^ 2 / (1 + ‖j x‖ ^ 2) := by
  rw [freeRayleigh, graphFormEnergy_eq_quotient]
  have hq : graphNumerator j (singleFrame x) / graphDenominator j (singleFrame x) =
      ((‖x‖ ^ 2 / (1 + ‖j x‖ ^ 2) : ℝ) : ℂ) := by
    simp [graphNumerator, graphDenominator, overlap, formOverlap, singleFrame,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
  rw [hq]
  rfl

theorem contDiff_freeRayleigh (j : V →L[ℂ] H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (freeRayleigh j) :=
  (contDiff_graphFormEnergy j n).comp (singleFrame (V := V)).contDiff

private theorem fderiv_freeRayleigh (j : V →L[ℂ] H) (x : V) :
    fderiv ℝ (freeRayleigh j) x =
      (fderiv ℝ (fun X : Fin 2 → V =>
        graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X))
        (singleFrame x)).comp singleFrame := by
  exact (((contDiff_graphFormEnergy j 1).differentiable (by norm_num) (singleFrame x)).hasFDerivAt.comp
    x (singleFrame (V := V)).hasFDerivAt).fderiv

theorem fderiv_freeRayleigh_zero (j : V →L[ℂ] H) :
    fderiv ℝ (freeRayleigh j) 0 = 0 := by
  rw [fderiv_freeRayleigh, map_zero, fderiv_graphFormEnergy_zero]
  rfl

set_option maxHeartbeats 1000000 in
/-- The full Fréchet Hessian of the genuine Rayleigh chart at the reference. -/
theorem hessian_freeRayleigh_zero_apply (j : V →L[ℂ] H) (y z : V) :
    fderiv ℝ (fderiv ℝ (freeRayleigh j)) 0 y z = 2 * (⟪z, y⟫_ℂ).re := by
  let F : (Fin 2 → V) → ℝ := fun X =>
    graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X)
  let C : ((Fin 2 → V) →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (Fin 2 → V) ℝ).flip singleFrame
  have heq : fderiv ℝ (freeRayleigh j) = fun x => C (fderiv ℝ F (singleFrame x)) := by
    funext x
    exact fderiv_freeRayleigh j x
  have hDF := ((contDiff_graphFormEnergy j 2).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num)
  have hDFzero : HasFDerivAt (𝕜 := ℝ) (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0)
      (singleFrame (0 : V)) := by
    simpa only [map_zero] using (hDF (0 : Fin 2 → V)).hasFDerivAt
  have hC := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := (Fin 2 → V) →L[ℝ] ℝ) (F := V →L[ℝ] ℝ)
    (x := fderiv ℝ F (singleFrame (0 : V))) C
  have hs : HasFDerivAt (𝕜 := ℝ) (singleFrame (V := V)) singleFrame (0 : V) :=
    (singleFrame (V := V)).hasFDerivAt
  have hA := HasFDerivAt.comp (𝕜 := ℝ) (f := singleFrame (V := V))
    (g := fderiv ℝ F) (0 : V) hDFzero hs
  have hd : HasFDerivAt (𝕜 := ℝ) (fun x : V => C (fderiv ℝ F (singleFrame x)))
      (C.comp ((fderiv ℝ (fderiv ℝ F) 0).comp singleFrame)) (0 : V) :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := fun x : V => fderiv ℝ F (singleFrame x))
      (g := C) (0 : V) hC hA
  have hv : fderiv ℝ (fderiv ℝ (freeRayleigh j)) 0 =
      C.comp ((fderiv ℝ (fderiv ℝ F) 0).comp singleFrame) := by
    rw [heq]
    exact hd.fderiv
  rw [hv]
  change fderiv ℝ (fderiv ℝ F) 0 (singleFrame y) (singleFrame z) = _
  rw [hessian_graphFormEnergy_zero_apply]
  simp [singleFrame, Fin.sum_univ_two]

theorem hessian_freeRayleigh_zero (j : V →L[ℂ] H) (y : V) :
    fderiv ℝ (fderiv ℝ (freeRayleigh j)) 0 y y = 2 * ‖y‖ ^ 2 := by
  rw [hessian_freeRayleigh_zero_apply]
  exact congrArg (fun t : ℝ => 2 * t) (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

def rayleighInteraction (j : V →L[ℂ] H) (B : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℝ] K) (x : V) : ℝ :=
  B (U + L x) (U + L x) / (1 + ‖j x‖ ^ 2)

def rayleighEnergy (j : V →L[ℂ] H) (B : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℝ] K) (lam : ℝ) (x : V) : ℝ :=
  freeRayleigh j x + lam * rayleighInteraction j B U L x

theorem contDiff_rayleighInteraction (j : V →L[ℂ] H) (B : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℝ] K) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rayleighInteraction j B U L) := by
  have hU : ContDiff ℝ n (fun x => U + L x) := contDiff_const.add L.contDiff
  have hB := (B.contDiff.comp hU).clm_apply hU
  have hD : ContDiff ℝ n (fun x => 1 + ‖j x‖ ^ 2) :=
    contDiff_const.add ((j.restrictScalars ℝ).contDiff.norm_sq ℂ)
  exact hB.div hD (fun x => ne_of_gt (by positivity))

section GeneralBranch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Banach-space analytic critical branch, with response and optimized energy
identities derived from its actual stationary equation. -/
theorem analytic_stationary_branch (F J : E → ℝ)
    (hFanalytic : ContDiff ℝ ⊤ F) (hJanalytic : ContDiff ℝ ⊤ J)
    (hFzero : fderiv ℝ F 0 = 0)
    (hB : Function.Bijective (fderiv ℝ (fderiv ℝ F) 0)) (r : ℝ) (hr : 0 < r) :
    ∃ O : Set (ℝ × E), IsOpen O ∧ (0, 0) ∈ O ∧ (∀ p ∈ O, ‖p.2‖ < r) ∧
      ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ ∃ b : ℝ → E,
        ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧
        ContDiffAt ℝ ⊤ (fun lam => F (b lam) + lam * J (b lam)) 0 ∧
        (fderiv ℝ (fderiv ℝ F) 0 (deriv b 0) + fderiv ℝ J 0 = 0) ∧
        HasDerivAt (fun lam => F (b lam) + lam * J (b lam)) (J 0) 0 ∧
        deriv (deriv (fun lam => F (b lam) + lam * J (b lam))) 0 =
          -fderiv ℝ (fderiv ℝ F) 0 (deriv b 0) (deriv b 0) ∧
        ∀ lam ∈ I, (lam, b lam) ∈ O ∧
          fderiv ℝ (fun x => F x + lam * J x) (b lam) = 0 ∧
          ∀ x : E, (lam, x) ∈ O → fderiv ℝ (fun y => F y + lam * J y) x = 0 → x = b lam := by
  let B := fderiv ℝ (fderiv ℝ F) 0
  let d := fderiv ℝ J 0
  let fst := ContinuousLinearMap.fst ℝ ℝ E
  let snd := ContinuousLinearMap.snd ℝ ℝ E
  let A : (ℝ × E) →L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
    fst.prod (B.comp snd + fst.smulRight d)
  let G : (ℝ × E) → ℝ × (E →L[ℝ] ℝ) := fun p =>
    (p.1, fderiv ℝ F p.2 + p.1 • fderiv ℝ J p.2)
  have hF : ContDiff ℝ 2 F := hFanalytic.of_le le_top
  have hJ : ContDiff ℝ 2 J := hJanalytic.of_le le_top
  have hA : Function.Bijective A := by
    constructor
    · intro p q hpq
      have hfirst : p.1 = q.1 :=
        congrArg (fun z : ℝ × (E →L[ℝ] ℝ) => z.1) hpq
      have hsecond : B p.2 + p.1 • d = B q.2 + q.1 • d :=
        congrArg (fun z : ℝ × (E →L[ℝ] ℝ) => z.2) hpq
      rw [hfirst] at hsecond
      exact Prod.ext hfirst (hB.1 (add_right_cancel hsecond))
    · intro q
      obtain ⟨x, hx⟩ := hB.2 (q.2 - q.1 • d)
      refine ⟨(q.1, x), ?_⟩
      apply Prod.ext
      · rfl
      · change B x + q.1 • d = q.2
        rw [hx, sub_add_cancel]
  let ae : (ℝ × E) ≃L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (x := 0)
    (by norm_num)
  have hDJ := (hJ.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (x := 0)
    (by norm_num)
  have hG : HasStrictFDerivAt G (ae : (ℝ × E) →L[ℝ] ℝ × (E →L[ℝ] ℝ)) (0, 0) := by
    have h1 := hDF.comp (0, 0) snd.hasStrictFDerivAt
    have h2 := fst.hasStrictFDerivAt.fun_smul (hDJ.comp (0, 0) snd.hasStrictFDerivAt)
    have h3 := fst.hasStrictFDerivAt.prodMk (h1.add h2)
    simpa only [ae, ContinuousLinearEquiv.coe_ofBijective, fst, snd, G, A, B, d,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, zero_smul, zero_add] using h3
  have hGzero : G (0, 0) = (0, 0) := by
    apply Prod.ext
    · rfl
    · change fderiv ℝ F 0 + (0 : ℝ) • fderiv ℝ J 0 = 0
      rw [zero_smul, add_zero]
      exact hFzero
  let e0 := hG.toOpenPartialHomeomorph G
  let S : Set (ℝ × E) := {p | ‖p.2‖ < r}
  have hS : IsOpen S := isOpen_lt continuous_snd.norm continuous_const
  let e := e0.restrOpen S hS
  have hsource : (0, 0) ∈ e.source :=
    ⟨hG.mem_toOpenPartialHomeomorph_source, by simpa [S] using hr⟩
  have htarget : (0, 0) ∈ e.target := by
    rw [← hGzero]
    exact e.map_source hsource
  have hinvzero : e.symm (0, 0) = (0, 0) := by
    rw [← hGzero]
    exact e.left_inv hsource
  have hGanalytic : ContDiff ℝ ⊤ G := by
    exact contDiff_fst.prodMk
      (((hFanalytic.fderiv_right (m := ⊤) le_top).comp contDiff_snd).add
        (contDiff_fst.smul ((hJanalytic.fderiv_right (m := ⊤) le_top).comp contDiff_snd)))
  have hinvanalytic : ContDiffAt ℝ ⊤ e.symm (0, 0) := by
    apply e.contDiffAt_symm htarget (f₀' := ae)
    · simpa only [hinvzero] using hG.hasFDerivAt
    · simpa only [hinvzero] using hGanalytic.contDiffAt
  let b : ℝ → E := fun lam => (e.symm (lam, (0 : E →L[ℝ] ℝ))).2
  have hmap : ContDiffAt ℝ ⊤ (fun lam : ℝ => (lam, (0 : E →L[ℝ] ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp : ContDiffAt ℝ ⊤ (fun lam : ℝ => e.symm (lam, (0 : E →L[ℝ] ℝ))) 0 :=
    hinvanalytic.comp (f := fun lam : ℝ => (lam, (0 : E →L[ℝ] ℝ))) 0 hmap
  have hbanalytic : ContDiffAt ℝ ⊤ b 0 := contDiffAt_snd.comp 0 hcomp
  have hbzero : b 0 = 0 := by simp only [b, hinvzero]
  have henergy : ContDiffAt ℝ ⊤ (fun lam => F (b lam) + lam * J (b lam)) 0 := by
    exact (hFanalytic.contDiffAt.comp 0 hbanalytic).add
      (contDiffAt_id.mul (hJanalytic.contDiffAt.comp 0 hbanalytic))
  let I : Set ℝ := {lam | (lam, (0 : E →L[ℝ] ℝ)) ∈ e.target}
  have hcrit (lam : ℝ) (X : E) :
      fderiv ℝ (fun W => F W + lam * J W) X =
        fderiv ℝ F X + lam • fderiv ℝ J X := by
    rw [fderiv_fun_add (hF.differentiable (by norm_num) X)
      ((hJ.differentiable (by norm_num) X).const_mul lam),
      fderiv_const_mul (hJ.differentiable (by norm_num) X) lam]
  have hbranch (lam : ℝ) (hlam : lam ∈ I) :
      (lam, b lam) ∈ e.source ∧
      fderiv ℝ (fun W => F W + lam * J W) (b lam) = 0 ∧
      ∀ X : E, (lam, X) ∈ e.source →
        fderiv ℝ (fun W => F W + lam * J W) X = 0 → X = b lam := by
    let p := e.symm (lam, (0 : E →L[ℝ] ℝ))
    have hp : p ∈ e.source := e.map_target hlam
    have hgp : G p = (lam, 0) := e.right_inv hlam
    have hpfirst : p.1 = lam := congrArg Prod.fst hgp
    have hpderiv : fderiv ℝ F p.2 + lam • fderiv ℝ J p.2 = 0 := by
      have hh := congrArg Prod.snd hgp
      change fderiv ℝ F p.2 + p.1 • fderiv ℝ J p.2 = 0 at hh
      rwa [hpfirst] at hh
    refine ⟨?_, ?_, ?_⟩
    · change (lam, p.2) ∈ e.source
      simpa only [← hpfirst, Prod.mk.eta] using hp
    · change fderiv ℝ (fun W => F W + lam * J W) p.2 = 0
      rw [hcrit]
      exact hpderiv
    · intro X hX hXcrit
      have hXg : G (lam, X) = (lam, 0) := by
        apply Prod.ext
        · rfl
        · change fderiv ℝ F X + lam • fderiv ℝ J X = 0
          rw [← hcrit]
          exact hXcrit
      have heq : (lam, X) = p := e.injOn hX hp (hXg.trans hgp.symm)
      exact congrArg Prod.snd heq
  have hIopen : IsOpen I :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hstationary : ∀ᶠ lam in 𝓝 (0 : ℝ),
      fderiv ℝ (fun W => F W + lam * J W) (b lam) = 0 := by
    filter_upwards [hIopen.mem_nhds htarget] with lam hlam
    exact (hbranch lam hlam).2.1
  have hresponse := stationary_branch_second_derivative hF hJ
    (hbanalytic.of_le (show (2 : WithTop ℕ∞) ≤ ⊤ from le_top)) hbzero hstationary
  exact ⟨e.source, e.open_source, hsource, (fun p hp => hp.2), I, hIopen, htarget,
    b, hbanalytic, hbzero, henergy, hresponse.1, hresponse.2.1, hresponse.2.2, hbranch⟩

end GeneralBranch

section CompleteRayleigh
variable [CompleteSpace V]

/-- Riesz representation proves invertibility of the exact reference
Hessian on the entire infinite-dimensional form complement. -/
theorem reference_hessian_bijective (j : V →L[ℂ] H) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (freeRayleigh j)) 0) := by
  let B := fderiv ℝ (fderiv ℝ (freeRayleigh j)) 0
  constructor
  · intro x y hxy
    have hz : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hv : B (x - y) (x - y) = 0 := by rw [hz]; rfl
    have hh := hessian_freeRayleigh_zero j (x - y)
    have hn : ‖x - y‖ = 0 := by change B (x - y) (x - y) = _ at hh; nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro d
    let x := (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ V).symm d
    refine ⟨x, ?_⟩
    ext z
    rw [hessian_freeRayleigh_zero_apply]
    change 2 * ⟪z, x⟫_ℝ = d z
    rw [real_inner_comm]
    simp only [x, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    ring

end CompleteRayleigh

/-- The actual first variation of the normalized quadratic interaction. -/
theorem fderiv_rayleighInteraction_zero_apply (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℝ] K) (y : V) :
    fderiv ℝ (rayleighInteraction j B U L) 0 y = B (L y) U + B U (L y) := by
  have ha : HasFDerivAt (fun x => U + L x) L (0 : V) := by
    simpa only [zero_add] using (hasFDerivAt_const (𝕜 := ℝ) U (0 : V)).add L.hasFDerivAt
  have hn : HasFDerivAt (fun x : V => B (U + L x) (U + L x))
      ((B U).comp L + (B.comp L).flip U) (0 : V) := by
    simpa only [map_zero, add_zero, Function.comp_apply] using
      (B.hasFDerivAt.comp (0 : V) ha).clm_apply ha
  have hd : HasFDerivAt (fun x : V => 1 + ‖j x‖ ^ 2) (0 : V →L[ℝ] ℝ) (0 : V) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : V)).add
      (j.restrictScalars ℝ).hasFDerivAt.norm_sq
    simpa only [map_zero, ContinuousLinearMap.zero_comp, smul_zero, zero_add] using h
  have hi : HasFDerivAt (fun x : V => (1 + ‖j x‖ ^ 2)⁻¹) (0 : V →L[ℝ] ℝ) (0 : V) := by
    simpa only [smul_zero, Function.comp_apply] using
      (hasDerivAt_inv (by simp : (1 : ℝ) + ‖j (0 : V)‖ ^ 2 ≠ 0)).comp_hasFDerivAt (0 : V) hd
  have hdiv := hn.fun_mul hi
  have hh := congrArg (fun d : V →L[ℝ] ℝ => d y) hdiv.fderiv
  change fderiv ℝ (fun x : V => B (U + L x) (U + L x) / (1 + ‖j x‖ ^ 2)) 0 y = _
  simpa only [div_eq_mul_inv, map_zero, add_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    inv_one, smul_zero, zero_add, one_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using hh

section ExactBranch
variable [CompleteSpace V]

/-- Construct the exact Rayleigh critical branch and its response coefficient
and analytic cubic remainder. The data are a form complement, its embedding,
and a continuous interaction form; neither an eigenvector branch nor any
energy expansion is assumed. -/
theorem exists_exact_rayleigh_branch (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℝ] K)
    (r : ℝ) (hr : 0 < r) :
    ∃ O : Set (ℝ × V), IsOpen O ∧ (0, 0) ∈ O ∧ (∀ p ∈ O, ‖p.2‖ < r) ∧
      ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ ∃ b : ℝ → V, ∃ R : ℝ → ℝ,
        ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
        (∀ y : V, 2 * (⟪y, deriv b 0⟫_ℂ).re + B (L y) U + B U (L y) = 0) ∧
        HasDerivAt (fun lam => rayleighEnergy j B U L lam (b lam)) (B U U) 0 ∧
        deriv (deriv (fun lam => rayleighEnergy j B U L lam (b lam))) 0 =
          -2 * ‖deriv b 0‖ ^ 2 ∧
        (∀ lam : ℝ, rayleighEnergy j B U L lam (b lam) =
          lam * B U U - lam ^ 2 * ‖deriv b 0‖ ^ 2 + lam ^ 3 * R lam) ∧
        ∀ lam ∈ I, (lam, b lam) ∈ O ∧
          fderiv ℝ (rayleighEnergy j B U L lam) (b lam) = 0 ∧
          ∀ x : V, (lam, x) ∈ O → fderiv ℝ (rayleighEnergy j B U L lam) x = 0 → x = b lam := by
  obtain ⟨O, hO, hOzero, hball, I, hI, hIzero, b, hb, hbzero, hE,
    hlinear, hfirst, hsecond, hbranch⟩ := analytic_stationary_branch
      (freeRayleigh j) (rayleighInteraction j B U L)
      (contDiff_freeRayleigh j ⊤) (contDiff_rayleighInteraction j B U L ⊤)
      (fderiv_freeRayleigh_zero j) (reference_hessian_bijective j) r hr
  have hweak (y : V) : 2 * (⟪y, deriv b 0⟫_ℂ).re + B (L y) U + B U (L y) = 0 := by
    have hh := congrArg (fun d : V →L[ℝ] ℝ => d y) hlinear
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      hessian_freeRayleigh_zero_apply, fderiv_rayleighInteraction_zero_apply] at hh
    linarith
  have hEzero : rayleighEnergy j B U L 0 (b 0) = 0 := by
    simp [rayleighEnergy, hbzero, freeRayleigh_eq]
  have hfirst' : HasDerivAt (fun lam => rayleighEnergy j B U L lam (b lam)) (B U U) 0 := by
    simpa only [rayleighInteraction, map_zero, add_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, div_one] using hfirst
  have hsecond' : deriv (deriv (fun lam => rayleighEnergy j B U L lam (b lam))) 0 =
      -2 * ‖deriv b 0‖ ^ 2 := by
    change deriv (deriv (fun lam => freeRayleigh j (b lam) +
      lam * rayleighInteraction j B U L (b lam))) 0 = _
    rw [hsecond, hessian_freeRayleigh_zero]
    ring
  obtain ⟨R, hR, hfactor⟩ := analytic_cubic_factorization hE.analyticAt
  have hfactor' (lam : ℝ) : rayleighEnergy j B U L lam (b lam) =
      lam * B U U - lam ^ 2 * ‖deriv b 0‖ ^ 2 + lam ^ 3 * R lam := by
    calc
      _ = rayleighEnergy j B U L 0 (b 0) +
          lam * deriv (fun t => rayleighEnergy j B U L t (b t)) 0 +
          lam ^ 2 / 2 * deriv (deriv (fun t => rayleighEnergy j B U L t (b t))) 0 +
          lam ^ 3 * R lam := hfactor lam
      _ = _ := by
        rw [hEzero, hfirst'.deriv, hsecond']
        ring
  exact ⟨O, hO, hOzero, hball, I, hI, hIzero, b, R, hb, hR.contDiffAt,
    hbzero, hweak, hfirst', hsecond', hfactor', hbranch⟩

end ExactBranch

private theorem hessian_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (lam : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y + lam * g y)) x =
      fderiv ℝ (fderiv ℝ f) x + lam • fderiv ℝ (fderiv ℝ g) x := by
  have hd : fderiv ℝ (fun y => f y + lam * g y) =
      fun y => fderiv ℝ f y + lam • fderiv ℝ g y := by
    funext y
    rw [fderiv_fun_add (hf.differentiable (by norm_num) y)
      ((hg.differentiable (by norm_num) y).const_mul lam),
      fderiv_const_mul (hg.differentiable (by norm_num) y) lam]
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [hd, fderiv_fun_add (hdf x) ((hdg x).fun_const_smul lam),
    fderiv_fun_const_smul (hdg x) lam]

/-- Joint Hessian continuity gives one strictly convex form ball and one
coupling interval for the exact nonlinear Rayleigh quotient. -/
theorem exists_positive_rayleigh_hessian_ball (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℝ] K) :
    ∃ r lam0 : ℝ, 0 < r ∧ 0 < lam0 ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
      ∀ x : V, ‖x‖ < r → ∀ y : V,
        ‖y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (rayleighEnergy j B U L lam)) x y y := by
  let F := freeRayleigh j
  let J := rayleighInteraction j B U L
  let A := fderiv ℝ (fderiv ℝ F)
  let C := fderiv ℝ (fderiv ℝ J)
  let M : ℝ × V → V →L[ℝ] V →L[ℝ] ℝ := fun p => A p.2 + p.1 • C p.2
  have hA : Continuous A :=
    (((contDiff_freeRayleigh j 2).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hC : Continuous C :=
    (((contDiff_rayleighInteraction j B U L 2).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hM : Continuous M := (hA.comp continuous_snd).add
    (continuous_fst.smul (hC.comp continuous_snd))
  obtain ⟨d, hd, hball⟩ :=
    (Metric.continuousAt_iff (f := M) (a := (0, (0 : V)))).mp hM.continuousAt 1 (by norm_num)
  refine ⟨d / 2, d / 2, by positivity, by positivity, ?_⟩
  intro lam hlam hsmall x hx y
  have hp : dist (lam, x) (0, (0 : V)) < d := by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hlam]
    exact max_lt (lt_of_le_of_lt hsmall (by linarith)) (lt_trans hx (by linarith))
  have hnear : ‖M (lam, x) - M (0, 0)‖ < 1 := by
    simpa only [dist_eq_norm] using hball hp
  have herr : ‖(M (lam, x) - M (0, 0)) y y‖ ≤ ‖y‖ ^ 2 := by
    calc
      _ ≤ ‖(M (lam, x) - M (0, 0)) y‖ * ‖y‖ :=
        ((M (lam, x) - M (0, 0)) y).le_opNorm y
      _ ≤ (‖M (lam, x) - M (0, 0)‖ * ‖y‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((M (lam, x) - M (0, 0)).le_opNorm y) (norm_nonneg y)
      _ ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hzero : M (0, 0) y y = 2 * ‖y‖ ^ 2 := by
    simpa only [M, zero_smul, add_zero] using hessian_freeRayleigh_zero j y
  have hlower := neg_abs_le (M (lam, x) y y - M (0, 0) y y)
  simp only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] at herr
  change ‖y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => F z + lam * J z)) x y y
  rw [hessian_affine (contDiff_freeRayleigh j 2) (contDiff_rayleighInteraction j B U L 2)]
  change ‖y‖ ^ 2 ≤ M (lam, x) y y
  linarith

section GlobalRayleigh
variable [CompleteSpace V]

/-- The exact Rayleigh graph has a unique global minimizing analytic branch
for small repulsive coupling, with its response-derived coefficient and a
constructed analytic cubic remainder. No attained infimum is assumed. -/
theorem exists_unique_rayleigh_minimizer (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℝ] K)
    (hB : ∀ u : K, 0 ≤ B u u) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ b : ℝ → V, ∃ R : ℝ → ℝ,
      ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
      (∀ y : V, 2 * (⟪y, deriv b 0⟫_ℂ).re + B (L y) U + B U (L y) = 0) ∧
      HasDerivAt (fun lam => rayleighEnergy j B U L lam (b lam)) (B U U) 0 ∧
      deriv (deriv (fun lam => rayleighEnergy j B U L lam (b lam))) 0 =
        -2 * ‖deriv b 0‖ ^ 2 ∧
      (∀ lam : ℝ, rayleighEnergy j B U L lam (b lam) =
        lam * B U U - lam ^ 2 * ‖deriv b 0‖ ^ 2 + lam ^ 3 * R lam) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        (∀ y : V, rayleighEnergy j B U L lam (b lam) ≤ rayleighEnergy j B U L lam y) ∧
        ∀ x : V, (∀ y : V, rayleighEnergy j B U L lam x ≤ rayleighEnergy j B U L lam y) → x = b lam := by
  obtain ⟨r, lamH, hr, hlamH, hH⟩ := exists_positive_rayleigh_hessian_ball j B U L
  obtain ⟨O, _, _, hOball, I, hI, hIzero, b, R, hb, hR, hbzero, hweak,
    hfirst, hsecond, hfactor, hbranch⟩ := exists_exact_rayleigh_branch j B U L r hr
  obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hI 0 hIzero
  let J := rayleighInteraction j B U L
  let F := rayleighEnergy j B U L
  have hJ (x : V) : 0 ≤ J x := div_nonneg (hB (U + L x)) (by positivity)
  have hJzero : J 0 = B U U := by simp [J, rayleighInteraction]
  let a := J 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [hJ 0]
  have hden : 0 < 4 * a := by positivity
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let lamB := min lamH (min (d / 2) (min (g / (4 * a)) (r ^ 2 / (4 * a))))
  have hlamB : 0 < lamB := lt_min hlamH (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  refine ⟨lamB, hlamB, b, R, hb, hR, hbzero, hweak, hfirst, hsecond, hfactor, ?_⟩
  intro lam hlam hsmall
  have hlamH' : lam ≤ lamH := hsmall.trans (min_le_left _ _)
  have hlamd : lam < d := lt_of_le_of_lt
    ((hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)) (by linarith)
  have hlamI : lam ∈ I := hdball (by simpa [Real.dist_eq, abs_of_nonneg hlam] using hlamd)
  have hlamg : lam ≤ g / (4 * a) :=
    ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlamr : lam ≤ r ^ 2 / (4 * a) :=
    ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let eps := lam * J 0
  have heps0 : 0 ≤ eps := mul_nonneg hlam (hJ 0)
  have hepsa : eps ≤ lam * a := by apply mul_le_mul_of_nonneg_left _ hlam; dsimp [a]; linarith
  have hepsg : eps ≤ g / 4 := by have hh := (le_div_iff₀ hden).mp hlamg; nlinarith
  have hepsr : eps ≤ r ^ 2 / 4 := by have hh := (le_div_iff₀ hden).mp hlamr; nlinarith
  have hepssmall : eps < g := by linarith
  have hratio : eps / g ≤ 1 / 2 := (div_le_iff₀ hg).mpr (by linarith)
  have hweight : 0 < 1 - eps / g := by linarith
  have hepsbound : eps / (1 - eps / g) ≤ 2 * eps := by
    apply (div_le_iff₀ hweight).mpr
    have hh := mul_le_mul_of_nonneg_left hratio heps0
    nlinarith
  have hFzero : F lam 0 = eps := by simp [F, rayleighEnergy, freeRayleigh_eq, eps, J]
  have hcompetitive (y : V) (hy : F lam y ≤ F lam 0) : ‖y‖ < r := by
    have hbudget : freeRayleigh j y ≤ eps := by
      have hn := mul_nonneg hlam (hJ y)
      rw [hFzero] at hy
      change freeRayleigh j y + lam * J y ≤ eps at hy
      linarith
    have hh := (competitive_hilbert_graph_form_control j (singleFrame y)
      hg hepssmall hgap hbudget).2.2
    have hbound : ‖y‖ ^ 2 ≤ eps / (1 - eps / g) := by
      simpa [singleFrame, Fin.sum_univ_two] using hh
    nlinarith [norm_nonneg y]
  have hbranchlam := hbranch lam hlamI
  have hbball := hOball (lam, b lam) hbranchlam.1
  have hmin (y : V) (hy : ‖y‖ < r) (hne : b lam ≠ y) : F lam (b lam) < F lam y := by
    apply critical_strict_min_of_positive_hessian
      ((contDiff_freeRayleigh j 2).add (contDiff_const.mul (contDiff_rayleighInteraction j B U L 2)))
      (convex_ball (0 : V) r) ?_ (by simpa using hbball) hbranchlam.2.1 (by simpa using hy) hne
    intro x hx z hz
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz))
      (hH lam hlam hlamH' x (by simpa using hx) z)
  have href : F lam (b lam) ≤ F lam 0 := by
    by_cases hzero : b lam = 0
    · rw [hzero]
    · exact (hmin 0 (by simpa using hr) hzero).le
  have hstrict (y : V) (hne : b lam ≠ y) : F lam (b lam) < F lam y := by
    by_cases hy : F lam y ≤ F lam 0
    · exact hmin y (hcompetitive y hy) hne
    · exact lt_of_le_of_lt href (lt_of_not_ge hy)
  constructor
  · intro y
    by_cases heq : b lam = y
    · rw [heq]
    · exact (hstrict y heq).le
  · intro x hx
    by_contra hne
    exact not_lt_of_ge (hx (b lam)) (hstrict x (Ne.symm hne))

end GlobalRayleigh

section FormDualResponse
variable [CompleteSpace V]

/-- The response lives in the dual of the form space. A square-integrable
vector representing the singular Coulomb forcing is not required. -/
theorem response_eq_negative_riesz (B : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℝ] K) (hsym : ∀ u v, B u v = B v u)
    (z : V) (hz : ∀ y : V, 2 * (⟪y, z⟫_ℂ).re + B (L y) U + B U (L y) = 0) :
    z = -(InnerProductSpace.toDual ℝ V).symm ((B U).comp L) := by
  apply (InnerProductSpace.toDual ℝ V).injective
  ext y
  have h := hz y
  rw [hsym (L y) U] at h
  change ⟪z, y⟫_ℝ = _
  simp only [map_neg, ContinuousLinearMap.neg_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply]
  change 2 * ⟪y, z⟫_ℝ + B U (L y) + B U (L y) = 0 at h
  rw [real_inner_comm] at h
  linarith

/-- The quadratic energy response is controlled solely by a continuous
functional on the complete form domain. -/
theorem response_norm_eq_dual_norm (B : K →L[ℝ] K →L[ℝ] ℝ)
    (U : K) (L : V →L[ℝ] K) (hsym : ∀ u v, B u v = B v u)
    (z : V) (hz : ∀ y : V, 2 * (⟪y, z⟫_ℂ).re + B (L y) U + B U (L y) = 0) :
    ‖z‖ = ‖(B U).comp L‖ := by
  rw [response_eq_negative_riesz B U L hsym z hz, norm_neg]
  exact (InnerProductSpace.toDual ℝ V).symm.norm_map _

end FormDualResponse

namespace CoulombModel

abbrev Domain := Research.HFTwoElectronForms.Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

open Research.HFTwoElectronOperator

def forcing (U : Domain) (L : V →L[ℝ] Domain) : V →L[ℝ] ℝ :=
  (repulsionForm U).comp L

/-- Actual R⁶ Coulomb forcing is a bounded form-dual functional. -/
theorem forcing_norm_bound (U : Domain) (L : V →L[ℝ] Domain) :
    ‖forcing U L‖ ≤ ‖repulsionForm‖ * ‖U‖ * ‖L‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (repulsionForm.le_opNorm U) (norm_nonneg L))

section Complete
variable [CompleteSpace V]

set_option maxHeartbeats 1000000 in
/-- For the actual six-dimensional Coulomb interaction, the full Rayleigh
graph minimum, response coefficient, and analytic remainder are constructed.
The only spectral inputs are the complete virtual form space, its inclusion,
and the gap. Their realization from a physical reference eigenstate is not
asserted by this theorem. -/
theorem exists_unique_coulomb_rayleigh_minimizer (j : V →L[ℂ] H)
    (U : Domain) (L : V →L[ℝ] Domain) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ b : ℝ → V, ∃ R : ℝ → ℝ,
      ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
      deriv b 0 = -(InnerProductSpace.toDual ℝ V).symm (forcing U L) ∧
      HasDerivAt (fun lam => rayleighEnergy j repulsionForm U L lam (b lam))
        (repulsionForm U U) 0 ∧
      deriv (deriv (fun lam => rayleighEnergy j repulsionForm U L lam (b lam))) 0 =
        -2 * ‖forcing U L‖ ^ 2 ∧
      (∀ lam : ℝ, rayleighEnergy j repulsionForm U L lam (b lam) =
        lam * repulsionForm U U - lam ^ 2 * ‖forcing U L‖ ^ 2 + lam ^ 3 * R lam) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        (∀ y : V, rayleighEnergy j repulsionForm U L lam (b lam) ≤
          rayleighEnergy j repulsionForm U L lam y) ∧
        ∀ x : V, (∀ y : V, rayleighEnergy j repulsionForm U L lam x ≤
          rayleighEnergy j repulsionForm U L lam y) → x = b lam := by
  obtain ⟨lam0, hlam0, b, R, hb, hR, hbzero, hweak, hfirst, hsecond, hfactor, hmin⟩ :=
    exists_unique_rayleigh_minimizer j repulsionForm U L repulsionForm_nonnegative hg hgap
  have hresponse := response_eq_negative_riesz repulsionForm U L repulsionForm_symmetric
    (deriv b 0) hweak
  have hnorm : ‖deriv b 0‖ = ‖forcing U L‖ :=
    response_norm_eq_dual_norm repulsionForm U L repulsionForm_symmetric (deriv b 0) hweak
  refine ⟨lam0, hlam0, b, R, hb, hR, hbzero, hresponse, hfirst, ?_, ?_, hmin⟩
  · simpa only [hnorm] using hsecond
  · intro lam
    simpa only [hnorm] using hfactor lam

end Complete
end CoulombModel

end Research.HFExactResponse


noncomputable section
set_option maxHeartbeats 1000000
namespace Research.HFExactResponse
open scoped BigOperators InnerProductSpace
variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedSpace ℝ K]
  [IsScalarTower ℝ ℂ K]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

/-- Homogeneous form energy in the reference line plus the entire virtual
space. The scalar is complex; no overlap or phase restriction is imposed. -/
def homogeneousEnergy (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K)
    (L : V →L[ℂ] K) (lam : ℝ) (a : ℂ) (x : V) : ℝ :=
  ‖x‖ ^ 2 + lam * B (a • U + L x) (a • U + L x)

/-- Nonzero reference overlap gives the exact Rayleigh coordinate formula,
including its complex scalar normalization. -/
theorem normalized_chart_energy_identity (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hscale : ∀ (c : ℂ) (u : K), B (c • u) (c • u) = ‖c‖ ^ 2 * B u u)
    (lam : ℝ) (a : ℂ) (x : V) (ha : a ≠ 0)
    (hnorm : ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1) :
    homogeneousEnergy B U L lam a x =
      rayleighEnergy j B U (L.restrictScalars ℝ) lam (a⁻¹ • x) := by
  let y := a⁻¹ • x
  have hy : a • y = x := smul_inv_smul₀ ha x
  have hx : ‖x‖ ^ 2 = ‖a‖ ^ 2 * ‖y‖ ^ 2 := by
    calc
      _ = ‖a • y‖ ^ 2 := congrArg (fun v : V => ‖v‖ ^ 2) hy.symm
      _ = _ := by rw [norm_smul, mul_pow]
  have hj : ‖j x‖ ^ 2 = ‖a‖ ^ 2 * ‖j y‖ ^ 2 := by
    calc
      _ = ‖j (a • y)‖ ^ 2 := congrArg (fun v : V => ‖j v‖ ^ 2) hy.symm
      _ = _ := by rw [map_smul, norm_smul, mul_pow]
  have horb : a • U + L x = a • (U + L y) := by
    rw [smul_add, ← map_smul, hy]
  have hD : 0 < 1 + ‖j y‖ ^ 2 := by positivity
  have hweight : ‖a‖ ^ 2 * (1 + ‖j y‖ ^ 2) = 1 := by
    rw [hj] at hnorm
    nlinarith
  have hE : homogeneousEnergy B U L lam a x =
      ‖a‖ ^ 2 * (‖y‖ ^ 2 + lam * B (U + L y) (U + L y)) := by
    rw [homogeneousEnergy, hx, horb, hscale]
    ring
  have hR : rayleighEnergy j B U (L.restrictScalars ℝ) lam y =
      (‖y‖ ^ 2 + lam * B (U + L y) (U + L y)) / (1 + ‖j y‖ ^ 2) := by
    rw [rayleighEnergy, freeRayleigh_eq, rayleighInteraction]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    ring
  rw [hR]
  apply (eq_div_iff hD.ne').mpr
  rw [hE]
  calc
    _ = (‖a‖ ^ 2 * (1 + ‖j y‖ ^ 2)) *
        (‖y‖ ^ 2 + lam * B (U + L y) (U + L y)) := by ring
    _ = _ := by rw [hweight, one_mul]

/-- Every graph point is an attained normalized homogeneous state. -/
theorem normalized_chart_attains (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hscale : ∀ (c : ℂ) (u : K), B (c • u) (c • u) = ‖c‖ ^ 2 * B u u)
    (lam : ℝ) (y : V) :
    ∃ a : ℂ, ∃ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 ∧
      homogeneousEnergy B U L lam a x = rayleighEnergy j B U (L.restrictScalars ℝ) lam y ∧
      a ≠ 0 ∧ x = a • y := by
  let d := 1 + ‖j y‖ ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  let a : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact_mod_cast (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hd)))
  have ha2 : ‖a‖ ^ 2 = d⁻¹ := by
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)),
      inv_pow, Real.sq_sqrt hd.le]
  have hn : ‖a‖ ^ 2 + ‖j (a • y)‖ ^ 2 = 1 := by
    rw [map_smul, norm_smul, mul_pow]
    calc
      _ = ‖a‖ ^ 2 * d := by dsimp [d]; ring
      _ = 1 := by rw [ha2, inv_mul_cancel₀ hd.ne']
  refine ⟨a, a • y, hn, ?_, ha, rfl⟩
  simpa only [inv_smul_smul₀ ha] using normalized_chart_energy_identity j B U L hscale lam a (a • y) ha hn

/-- The gap excludes every normalized state of zero reference overlap.
Together with global graph uniqueness this covers the entire reference-line
plus virtual-space sphere, including arbitrary complex phases. -/
theorem normalized_minimum_of_graph_minimum (j : V →L[ℂ] H)
    (B : K →L[ℝ] K →L[ℝ] ℝ) (U : K) (L : V →L[ℂ] K)
    (hscale : ∀ (c : ℂ) (u : K), B (c • u) (c • u) = ‖c‖ ^ 2 * B u u)
    (hB : ∀ u : K, 0 ≤ B u u) {g lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam * B U U < g) (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (b : V) (hmin : ∀ y : V, rayleighEnergy j B U (L.restrictScalars ℝ) lam b ≤
      rayleighEnergy j B U (L.restrictScalars ℝ) lam y)
    (hunique : ∀ x : V, (∀ y : V, rayleighEnergy j B U (L.restrictScalars ℝ) lam x ≤
      rayleighEnergy j B U (L.restrictScalars ℝ) lam y) → x = b) :
    ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
      rayleighEnergy j B U (L.restrictScalars ℝ) lam b ≤ homogeneousEnergy B U L lam a x ∧
      (homogeneousEnergy B U L lam a x = rayleighEnergy j B U (L.restrictScalars ℝ) lam b →
        a ≠ 0 ∧ x = a • b) := by
  have href : rayleighEnergy j B U (L.restrictScalars ℝ) lam b ≤ lam * B U U := by
    simpa [rayleighEnergy, freeRayleigh_eq, rayleighInteraction] using hmin 0
  intro a x hn
  by_cases ha : a = 0
  · have hj : ‖j x‖ ^ 2 = 1 := by simpa [ha] using hn
    have hE : g ≤ homogeneousEnergy B U L lam a x := by
      calc
        g = g * ‖j x‖ ^ 2 := by rw [hj, mul_one]
        _ ≤ ‖x‖ ^ 2 := hgap x
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hlam (hB _))
    have hstrict := lt_of_le_of_lt href (lt_of_lt_of_le hsmall hE)
    refine ⟨hstrict.le, ?_⟩
    intro heq
    exact False.elim ((ne_of_lt hstrict) heq.symm)
  · have he := normalized_chart_energy_identity j B U L hscale lam a x ha hn
    refine ⟨he.symm ▸ hmin (a⁻¹ • x), ?_⟩
    intro heq
    have hy : a⁻¹ • x = b := hunique _ (fun y => (he.symm.trans heq).trans_le (hmin y))
    refine ⟨ha, ?_⟩
    calc
      x = a • (a⁻¹ • x) := (smul_inv_smul₀ ha x).symm
      _ = a • b := congrArg (fun z : V => a • z) hy

end Research.HFExactResponse


noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
namespace Research.HFExactResponse.CoulombModel
open Research.HFTwoElectronOperator Research.HFTwoElectronForms Research.HFDilation
open Research.HFSobolev MeasureTheory
open scoped BigOperators InnerProductSpace

abbrev SpinIndex := Fin 2 × Fin 2
abbrev SpinDomain := SpinIndex → Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance

def spinRepulsionForm : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  ∑ st : SpinIndex, repulsionForm.bilinearComp
    (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem spinRepulsionForm_apply (u v : SpinDomain) :
    spinRepulsionForm u v = ∑ st, repulsionForm (u st) (v st) := by
  simp [spinRepulsionForm, ContinuousLinearMap.bilinearComp_apply]

theorem spinRepulsionForm_symmetric (u v : SpinDomain) :
    spinRepulsionForm u v = spinRepulsionForm v u := by
  simp only [spinRepulsionForm_apply]
  exact Finset.sum_congr rfl (fun st _ => repulsionForm_symmetric (u st) (v st))

theorem spinRepulsionForm_nonnegative (u : SpinDomain) : 0 ≤ spinRepulsionForm u u := by
  rw [spinRepulsionForm_apply]
  exact Finset.sum_nonneg (fun st _ => repulsionForm_nonnegative (u st))

/-- Complex phase and amplitude scaling are exact for the singular form. -/
theorem repulsionForm_complex_smul (c : ℂ) (u : Domain) :
    repulsionForm (c • u) (c • u) = ‖c‖ ^ 2 * repulsionForm u u := by
  simp only [repulsionForm, potentialForm, pullbackInner_diagonal, map_smul, norm_smul, mul_pow]

theorem spinRepulsionForm_complex_smul (c : ℂ) (u : SpinDomain) :
    spinRepulsionForm (c • u) (c • u) = ‖c‖ ^ 2 * spinRepulsionForm u u := by
  simp only [spinRepulsionForm_apply, Pi.smul_apply, repulsionForm_complex_smul, Finset.mul_sum]

def spinRepresentative (u : SpinDomain) (x : Configuration) : EuclideanSpace ℂ SpinIndex :=
  WithLp.toLp 2 (fun st => physical Coord (u st) x)

/-- The direct-sum form is exactly the genuine four-spin Coulomb integral. -/
theorem spinRepulsionForm_diagonal (u : SpinDomain) :
    spinRepulsionForm u u = ∫ x, repulsionKernel x * ‖spinRepresentative u x‖ ^ 2 := by
  have hi (st : SpinIndex) : Integrable
      (fun x => repulsionKernel x * ‖physical Coord (u st) x‖ ^ 2) volume :=
    weightedDensity_integrable repulsion (u st)
  rw [spinRepulsionForm_apply]
  simp only [repulsionForm_diagonal]
  rw [← integral_finset_sum Finset.univ (fun st _ => hi st)]
  apply integral_congr_ae
  exact .of_forall (fun x => by simp [spinRepresentative, PiLp.norm_sq_eq_of_L2, Finset.mul_sum])

/-- Every actual weak-H¹ four-spin state has this same interaction energy
under the componentwise complete-domain representation. -/
theorem spinRepulsionForm_weakH1_diagonal
    {u : Configuration → EuclideanSpace ℂ SpinIndex}
    {Du : Coord → Configuration → EuclideanSpace ℂ SpinIndex} (hu : WeakH1 u Du) :
    spinRepulsionForm (fun st => spinComponentDomain hu st) (fun st => spinComponentDomain hu st) =
      ∫ x, repulsionKernel x * ‖u x‖ ^ 2 := by
  have heq (st : SpinIndex) : weightedDensity repulsionKernel (spinComponentDomain hu st) =ᵐ[volume]
      (fun x => repulsionKernel x * ‖u x st‖ ^ 2) := by
    filter_upwards [spinComponentDomain_physical hu st] with x hx
    simp only [weightedDensity, hx]
  have hi (st : SpinIndex) : Integrable (fun x => repulsionKernel x * ‖u x st‖ ^ 2) volume :=
    (weightedDensity_integrable repulsion (spinComponentDomain hu st)).congr (heq st)
  rw [spinRepulsionForm_apply]
  simp only [repulsionForm_diagonal]
  calc
    _ = ∑ st : SpinIndex, ∫ x, repulsionKernel x * ‖u x st‖ ^ 2 :=
      Finset.sum_congr rfl (fun st _ => integral_congr_ae (heq st))
    _ = _ := by
      rw [← integral_finset_sum Finset.univ (fun st _ => hi st)]
      exact integral_congr_ae (.of_forall (fun x => by
        dsimp only
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]))

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

def spinForcing (U : SpinDomain) (L : V →L[ℝ] SpinDomain) : V →L[ℝ] ℝ :=
  (spinRepulsionForm U).comp L

theorem spinForcing_norm_bound (U : SpinDomain) (L : V →L[ℝ] SpinDomain) :
    ‖spinForcing U L‖ ≤ ‖spinRepulsionForm‖ * ‖U‖ * ‖L‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (spinRepulsionForm.le_opNorm U) (norm_nonneg L))

variable [CompleteSpace V]

/-- The continuous R⁶ four-spin repulsion, with no spin restriction, enters
the constructed analytic global Rayleigh minimum and its exact response. -/
theorem exists_unique_spin_coulomb_rayleigh_minimizer (j : V →L[ℂ] H)
    (U : SpinDomain) (L : V →L[ℝ] SpinDomain) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ b : ℝ → V, ∃ R : ℝ → ℝ,
      ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
      deriv b 0 = -(InnerProductSpace.toDual ℝ V).symm (spinForcing U L) ∧
      HasDerivAt (fun lam => rayleighEnergy j spinRepulsionForm U L lam (b lam))
        (spinRepulsionForm U U) 0 ∧
      deriv (deriv (fun lam => rayleighEnergy j spinRepulsionForm U L lam (b lam))) 0 =
        -2 * ‖spinForcing U L‖ ^ 2 ∧
      (∀ lam : ℝ, rayleighEnergy j spinRepulsionForm U L lam (b lam) =
        lam * spinRepulsionForm U U - lam ^ 2 * ‖spinForcing U L‖ ^ 2 + lam ^ 3 * R lam) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        (∀ y : V, rayleighEnergy j spinRepulsionForm U L lam (b lam) ≤
          rayleighEnergy j spinRepulsionForm U L lam y) ∧
        ∀ x : V, (∀ y : V, rayleighEnergy j spinRepulsionForm U L lam x ≤
          rayleighEnergy j spinRepulsionForm U L lam y) → x = b lam := by
  obtain ⟨lam0, hlam0, b, R, hb, hR, hbzero, hweak, hfirst, hsecond, hfactor, hmin⟩ :=
    exists_unique_rayleigh_minimizer j spinRepulsionForm U L spinRepulsionForm_nonnegative hg hgap
  have hresponse := response_eq_negative_riesz spinRepulsionForm U L spinRepulsionForm_symmetric
    (deriv b 0) hweak
  have hnorm : ‖deriv b 0‖ = ‖spinForcing U L‖ :=
    response_norm_eq_dual_norm spinRepulsionForm U L spinRepulsionForm_symmetric (deriv b 0) hweak
  refine ⟨lam0, hlam0, b, R, hb, hR, hbzero, hresponse, hfirst, ?_, ?_, hmin⟩
  · simpa only [hnorm] using hsecond
  · intro lam
    simpa only [hnorm] using hfactor lam

end Research.HFExactResponse.CoulombModel

namespace Research.HFExactResponse.CoulombModel
open Research.HFTwoElectronOperator
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance

/-- The exact graph energy with the actual four-spin repulsion. -/
def spinGraphEnergy (j : V →L[ℂ] H) (U : SpinDomain) (L : V →L[ℂ] SpinDomain)
    (lam : ℝ) (x : V) : ℝ :=
  rayleighEnergy j spinRepulsionForm U (L.restrictScalars ℝ) lam x

/-- The normalized homogeneous energy with the actual four-spin repulsion. -/
def spinSphereEnergy (U : SpinDomain) (L : V →L[ℂ] SpinDomain)
    (lam : ℝ) (a : ℂ) (x : V) : ℝ :=
  homogeneousEnergy spinRepulsionForm U L lam a x

/-- The actual four-spin Coulomb response is an attained minimum on the
whole normalized reference-line plus virtual-space sphere. All minimizing
vectors lie on the single complex line generated by the constructed branch.
The virtual form space and maps remain parameters. Their identification with
the physical ground state and its orthogonal complement is still a separate
obligation; no branch, expansion, or attained infimum is an input. -/
theorem exists_unique_normalized_spin_coulomb_minimizer (j : V →L[ℂ] H)
    (U : SpinDomain) (L : V →L[ℂ] SpinDomain) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ x : V, g * ‖j x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ b : ℝ → V, ∃ R : ℝ → ℝ,
      ContDiffAt ℝ ⊤ b 0 ∧ ContDiffAt ℝ ⊤ R 0 ∧ b 0 = 0 ∧
      deriv b 0 = -(InnerProductSpace.toDual ℝ V).symm (spinForcing U (L.restrictScalars ℝ)) ∧
      HasDerivAt (fun lam => spinGraphEnergy j U L lam (b lam))
        (spinRepulsionForm U U) 0 ∧
      deriv (deriv (fun lam => spinGraphEnergy j U L lam (b lam))) 0 =
        -2 * ‖spinForcing U (L.restrictScalars ℝ)‖ ^ 2 ∧
      (∀ lam : ℝ, spinGraphEnergy j U L lam (b lam) =
        lam * spinRepulsionForm U U - lam ^ 2 * ‖spinForcing U (L.restrictScalars ℝ)‖ ^ 2 + lam ^ 3 * R lam) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        (∃ a : ℂ, ∃ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 ∧
          spinSphereEnergy U L lam a x =
            spinGraphEnergy j U L lam (b lam)) ∧
        ∀ a : ℂ, ∀ x : V, ‖a‖ ^ 2 + ‖j x‖ ^ 2 = 1 →
          spinGraphEnergy j U L lam (b lam) ≤
            spinSphereEnergy U L lam a x ∧
          (spinSphereEnergy U L lam a x =
              spinGraphEnergy j U L lam (b lam) →
            a ≠ 0 ∧ x = a • b lam) := by
  obtain ⟨lamH, hlamH, b, R, hb, hR, hbzero, hresponse, hfirst, hsecond, hfactor, hmin⟩ :=
    exists_unique_spin_coulomb_rayleigh_minimizer j U (L.restrictScalars ℝ) hg hgap
  let a := spinRepulsionForm U U + 1
  have hW := spinRepulsionForm_nonnegative U
  have ha : 0 < a := by dsimp [a]; linarith
  let lam0 := min lamH (g / (2 * a))
  have hlam0 : 0 < lam0 := lt_min hlamH (by positivity)
  refine ⟨lam0, hlam0, b, R, hb, hR, hbzero, hresponse, hfirst, hsecond, hfactor, ?_⟩
  intro lam hlam hsmall
  have hlamH' : lam ≤ lamH := hsmall.trans (min_le_left _ _)
  have hlamg : lam ≤ g / (2 * a) := hsmall.trans (min_le_right _ _)
  have hbudget : lam * spinRepulsionForm U U < g := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp hlamg
    have haW : spinRepulsionForm U U ≤ a := by dsimp [a]; linarith
    have hw := mul_le_mul_of_nonneg_left haW hlam
    nlinarith
  obtain ⟨hm, hu⟩ := hmin lam hlam hlamH'
  constructor
  · obtain ⟨c, x, hn, he, _, _⟩ := normalized_chart_attains j spinRepulsionForm U L
      spinRepulsionForm_complex_smul lam (b lam)
    exact ⟨c, x, hn, he⟩
  · exact normalized_minimum_of_graph_minimum j spinRepulsionForm U L
      spinRepulsionForm_complex_smul spinRepulsionForm_nonnegative hlam hbudget hgap (b lam) hm hu

end Research.HFExactResponse.CoulombModel
