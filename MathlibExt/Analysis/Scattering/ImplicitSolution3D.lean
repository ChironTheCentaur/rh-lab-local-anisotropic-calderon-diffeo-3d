/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import MathlibExt.Analysis.Scattering.LocalDiffeo3D

/-!
# A smooth solution of an equation with a parameter

Let `q(v, t)` vanish to second order at `t = 0`. For small `λ` the equation
`t + q(v, t) - λ p(v, t) = 0` has a solution `t = S(v)` that is smooth on the whole parameter space
and solves the equation where `v` is in a given ball and `S(v)` is small. It is the last component
of the inverse of a cut-off of `(v, t) ↦ (v, t + q - λ p)`, a map covered by
`LocalDiffeo3D.exists_inverse_of_small`.

## Main results

* `exists_cutoff_bound`: the cut-off of `q` has a small derivative.
* `exists_implicit_solution`: the statement above, with a Lipschitz bound for `S`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace MathlibExt.Analysis.Scattering.ImplicitSolution3D

open MathlibExt.Analysis.Scattering.LocalDiffeo3D

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- `(v, t) ↦ (v, t / r)`. -/
def scale (r : ℝ) : V × T →L[ℝ] V × T :=
  (ContinuousLinearMap.fst ℝ V T).prod (r⁻¹ • ContinuousLinearMap.snd ℝ V T)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ T] in
theorem scale_apply (r : ℝ) (z : V × T) : scale r z = (z.1, r⁻¹ • z.2) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ T] in
theorem norm_scale_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖(scale r : V × T →L[ℝ] V × T)‖ ≤ r⁻¹ := by
  have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [scale_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖z.1‖ ≤ 1 * ‖z‖ := by rw [one_mul]; exact norm_fst_le z
      _ ≤ _ := by gcongr
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr; exact norm_snd_le z

/-- A function that vanishes to second order at `t = 0`, near a ball of parameters. -/
theorem exists_quadratic_bound {q : V × T → T} (hq : ContDiff ℝ ∞ q) {R R₁ : ℝ} (hRR : R < R₁)
    (h0 : ∀ v ∈ Metric.ball (0 : V) R₁, q (v, 0) = 0)
    (h1 : ∀ v ∈ Metric.ball (0 : V) R₁, fderiv ℝ q (v, 0) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Metric.closedBall (0 : V) R, ∀ t ∈ Metric.closedBall (0 : T) R,
      ‖fderiv ℝ q (v, t)‖ ≤ B * ‖t‖ ∧ ‖q (v, t)‖ ≤ B * ‖t‖ * ‖t‖ := by
  have hdq : ContDiff ℝ ∞ (fderiv ℝ q) := hq.fderiv_right (m := ∞) (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V × T) R).exists_bound_of_continuousOn
    (hdq.continuous_fderiv (by simp)).continuousOn
  refine ⟨|B|, abs_nonneg B, fun v hv t ht => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg v).trans (mem_closedBall_zero_iff.1 hv)
  have hv' : v ∈ Metric.ball (0 : V) R₁ := Metric.closedBall_subset_ball hRR hv
  have hin : ∀ s ∈ Metric.closedBall (0 : T) R, (v, s) ∈ Metric.closedBall (0 : V × T) R :=
    fun s hs => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hs)
  have h00 : (0 : T) ∈ Metric.closedBall (0 : T) R := by simpa using hR
  have hn : ∀ s : T, ‖((v, s) : V × T) - (v, 0)‖ = ‖s‖ := fun s => by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def]; simp
  have d1 : ∀ s ∈ Metric.closedBall (0 : T) R, ‖fderiv ℝ q (v, s)‖ ≤ |B| * ‖s‖ := fun s hs => by
    have h := (convex_closedBall (0 : V × T) R).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ q) (C := |B|) (fun z _ => hdq.differentiable (by simp) z)
      (fun z hz => (hB z hz).trans (le_abs_self B)) (hin 0 h00) (hin s hs)
    rwa [h1 v hv', sub_zero, hn] at h
  refine ⟨d1 t ht, ?_⟩
  have ht' := mem_closedBall_zero_iff.1 ht
  have h := (convex_closedBall (0 : T) ‖t‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun s => q (v, s)) (C := |B| * ‖t‖)
    (f' := fun s => (fderiv ℝ q (v, s)).comp (ContinuousLinearMap.inr ℝ V T))
    (fun s _ => (((hq.differentiable (by simp) (v, s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right v s))).hasFDerivWithinAt) (fun s hs => ?_)
    (x := 0) (y := t) (by simp) (by simp)
  · simpa [h0 v hv'] using h
  · have hs' := mem_closedBall_zero_iff.1 hs
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ |B| * ‖s‖ * 1 := mul_le_mul (d1 s (mem_closedBall_zero_iff.2 (hs'.trans ht')))
            (ContinuousLinearMap.norm_inr_le_one ℝ V T) (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr

/-- **The cut-off of a quadratic term has a small derivative.** -/
theorem exists_cutoff_bound {q : V × T → T} (hq : ContDiff ℝ ∞ q) {R R₁ : ℝ} (hR : 0 < R)
    (hRR : R < R₁) (h0 : ∀ v ∈ Metric.ball (0 : V) R₁, q (v, 0) = 0)
    (h1 : ∀ v ∈ Metric.ball (0 : V) R₁, fderiv ℝ q (v, 0) = 0) {χ : V × T → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    (hχs : tsupport χ ⊆ Metric.closedBall (0 : V × T) R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z, ‖fderiv ℝ (fun z => χ (scale r z) • q z) z‖ ≤ 1 / 4 := by
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : V × T) R).of_isClosed_subset (isClosed_tsupport χ) hχs
  obtain ⟨G, hG⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  obtain ⟨B, hB0, hB⟩ := exists_quadratic_bound hq hRR h0 h1
  set M : ℝ := B * R + G * (B * R * R)
  have hM : 0 ≤ M := by positivity
  set r : ℝ := (4 * M + 1)⁻¹
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrM : M * r ≤ 1 / 4 := by
    simp only [r]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  refine ⟨r, hr, hr1, fun z => ?_⟩
  by_cases hz : scale r z ∈ tsupport χ
  · obtain ⟨v, t⟩ := z
    have hz1 := mem_closedBall_zero_iff.1 (hχs hz)
    rw [scale_apply] at hz1
    have hv : ‖v‖ ≤ R := (norm_fst_le _).trans hz1
    have ht : ‖t‖ ≤ r * R := by
      have h2 : ‖r⁻¹ • t‖ ≤ R := (norm_snd_le _).trans hz1
      rwa [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr] at h2
    have ht' : ‖t‖ ≤ R := ht.trans (mul_le_of_le_one_left hR.le hr1)
    obtain ⟨b1, b2⟩ := hB v (mem_closedBall_zero_iff.2 hv) t (mem_closedBall_zero_iff.2 ht')
    have d1 : HasFDerivAt (fun z => χ (scale r z)) ((fderiv ℝ χ (scale r (v, t))).comp (scale r))
        (v, t) := (hχ.differentiable (by simp) _).hasFDerivAt.comp (v, t)
          (scale r : V × T →L[ℝ] V × T).hasFDerivAt
    rw [(d1.fun_smul
      (hq.differentiable (by simp) (v, t)).hasFDerivAt).fderiv]
    have b3 : ‖(fderiv ℝ χ (scale r (v, t))).comp (scale r)‖ ≤ G * r⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hG _) (norm_scale_le hr hr1) (norm_nonneg _) hG0)
    calc _ ≤ ‖χ (scale r (v, t))‖ * ‖fderiv ℝ q (v, t)‖ +
          ‖(fderiv ℝ χ (scale r (v, t))).comp (scale r)‖ * ‖q (v, t)‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le ?_)
          exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
      _ ≤ 1 * (B * (r * R)) + G * r⁻¹ * (B * (r * R) * (r * R)) := by
          refine add_le_add (mul_le_mul (hχ1 _) (b1.trans (by gcongr)) (norm_nonneg _) zero_le_one)
            (mul_le_mul b3 (b2.trans (by gcongr)) (norm_nonneg _) (by positivity))
      _ = M * r := by simp only [M]; field_simp
      _ ≤ _ := hrM
  · have : (fun z => χ (scale r z) • q z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(scale r).continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    rw [this.fderiv_eq]; simp

/-- **A smooth solution.** -/
theorem exists_implicit_solution {q p : V × T → T} (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p)
    {R R₁ : ℝ} (hR : 0 < R) (hRR : R < R₁) (h0 : ∀ v ∈ Metric.ball (0 : V) R₁, q (v, 0) = 0)
    (h1 : ∀ v ∈ Metric.ball (0 : V) R₁, fderiv ℝ q (v, 0) = 0) :
    ∃ lam r : ℝ, 0 < lam ∧ 0 < r ∧ ∃ S : V → T, ContDiff ℝ ∞ S ∧
      (∀ v v', ‖S v - S v'‖ ≤ ‖v - v'‖) ∧ (∀ v, q (v, 0) = 0 → p (v, 0) = 0 → S v = 0) ∧
      ∀ v, ‖v‖ ≤ R → ‖S v‖ ≤ r → S v + q (v, S v) - lam • p (v, S v) = 0 := by
  obtain ⟨R₂, hR2, hR21⟩ := exists_between hRR
  let χ : ContDiffBump (0 : V × T) := ⟨R, R₂, hR, hR2⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨r, hr, hr1, hb⟩ := exists_cutoff_bound hq (hR.trans hR2) hR21 h0 h1 hχ
    (fun z => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) χ.tsupport_eq.le
  have hχr : ContDiff ℝ ∞ fun z => χ (scale r z) := hχ.comp (scale r : V × T →L[ℝ] V × T).contDiff
  have hm : ContDiff ℝ ∞ fun z => χ (scale r z) • p z := hχr.smul hp
  have hmc : HasCompactSupport fun z => χ (scale r z) • p z := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V × T) (max R₂ (r * R₂)))
      fun z hz => ?_
    rw [χ.zero_of_le_dist, zero_smul]
    rw [dist_zero_right, scale_apply]
    by_contra hcon
    push Not at hcon
    refine hz (mem_closedBall_zero_iff.2 ?_)
    rw [Prod.norm_def] at hcon ⊢
    have h2 := (max_lt_iff.1 hcon).2
    simp only at h2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr] at h2
    exact max_le_max (max_lt_iff.1 hcon).1.le h2.le
  obtain ⟨M, hM⟩ := (hmc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hm.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set lam : ℝ := (4 * M + 1)⁻¹
  have hlam : 0 < lam := by positivity
  have hlM : lam * M ≤ 1 / 4 := by
    simp only [lam]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  set k : V × T → T := fun z => χ (scale r z) • q z - lam • (χ (scale r z) • p z)
  have hqs : ContDiff ℝ ∞ fun z => χ (scale r z) • q z := hχr.smul hq
  have hk : ContDiff ℝ ∞ k := hqs.sub (contDiff_const.smul hm)
  have hkb : ∀ z, ‖fderiv ℝ k z‖ ≤ 1 / 2 := fun z => by
    have d1 := (hqs.differentiable (by simp) z).hasFDerivAt
    have d2 := ((hm.differentiable (by simp) z).hasFDerivAt.const_smul lam)
    rw [show fderiv ℝ k z = _ from (d1.sub d2).fderiv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have : lam * ‖fderiv ℝ (fun z => χ (scale r z) • p z) z‖ ≤ lam * M := by gcongr; exact hM z
    linarith [hb z]
  have hkL : ∀ z z', ‖k z - k z'‖ ≤ 1 / 2 * ‖z - z'‖ := fun z z' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hk.differentiable (by simp) z) (fun z _ => hkb z) (mem_univ z') (mem_univ z)
  obtain ⟨X, hX, hX1, hX2⟩ := exists_inverse_of_small (k := fun z => ((0 : V), k z))
    (contDiff_const.prodMk hk) fun z => by
      have d := (hasFDerivAt_const (0 : V) z).prodMk (hk.differentiable (by simp) z).hasFDerivAt
      rw [d.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
      rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
      refine max_le (by simp) ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      gcongr; exact hkb z
  set S : V → T := fun v => (X (v, 0)).2
  have hXv : ∀ v, X (v, 0) = (v, S v) := fun v => by
    have := congrArg Prod.fst (hX2 (v, 0))
    ext1
    · simpa using this
    · rfl
  have hS : ∀ v, S v = -k (v, S v) := fun v => by
    have := congrArg Prod.snd (hX2 (v, 0))
    rw [hXv] at this
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨lam, r * R, hlam, by positivity, S,
    contDiff_snd.comp (hX.comp (contDiff_id.prodMk contDiff_const)),
    fun v v' => ?_, fun v e1 e2 => ?_, fun v hv hSv => ?_⟩
  · have h := hkL (v', S v') (v, S v)
    have e : S v - S v' = k (v', S v') - k (v, S v) :=
      (congrArg₂ (· - ·) (hS v) (hS v')).trans (by abel)
    rw [← e, Prod.mk_sub_mk, Prod.norm_def, norm_sub_rev v' v,
      norm_sub_rev (S v') (S v)] at h
    rcases le_total ‖v - v'‖ ‖S v - S v'‖ with h2 | h2
    · rw [max_eq_right h2] at h
      linarith [norm_nonneg (S v - S v'), norm_nonneg (v - v')]
    · exact h2
  · have h := hX1 (v, 0)
    have hk0 : k (v, 0) = 0 := by simp only [k]; rw [e1, e2]; simp
    rw [hk0, Prod.mk_add_mk, add_zero, add_zero] at h
    simp only [S, h]
  · have hc : χ (scale r (v, S v)) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, scale_apply, Prod.norm_def]
      refine max_le hv ?_
      simp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr]
      exact hSv)
    have h := hS v
    simp only [k, hc, one_smul] at h
    rw [eq_neg_iff_add_eq_zero] at h
    rw [← h]; abel

end MathlibExt.Analysis.Scattering.ImplicitSolution3D
