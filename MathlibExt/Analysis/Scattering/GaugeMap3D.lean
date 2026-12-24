/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ImplicitSolution3D
public import MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
public import MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

/-!
# A change of coordinates fixed by more than three functions

Let `y_l`, `l ∈ ι`, be smooth functions on `ℝ³` with a smooth left inverse `a` of `(∂ₖ y_l)` on a
ball. For small numbers `s_l` there is a point `x + Ψ(x, s)` near `x` at which the vector
`y(x) + s - y(x + Ψ)` is annihilated by `a(x + Ψ)`. The map `Ψ` is smooth and `Ψ(x, 0) = 0`.

## Main results

* `exists_gauge_map`: the map `Ψ`.
* `small_comp_param`: `x ↦ f(x, v(x)) - f(x, 0)` is small in `Cⁿ` if `v` is.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

namespace MathlibExt.Analysis.Scattering.GaugeMap3D

open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D (pd)
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D
open MathlibExt.Analysis.Scattering.ImplicitSolution3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

variable {ι : Type*} [Fintype ι]

/-- **The gauge map.** -/
theorem exists_gauge_map {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ ∞ (y l)) {R R₁ : ℝ} (hR : 0 < R)
    (hRR : R < R₁) {a : Fin 3 → ι → R3 → ℝ} (ha : IsFrame y R₁ a) :
    ∃ Ψ : R3 × (ι → ℝ) → R3, ContDiff ℝ ∞ Ψ ∧ (∀ x, Ψ (x, 0) = 0) ∧ ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ Metric.closedBall (0 : R3) R, ∀ s : ι → ℝ, ‖s‖ ≤ d → ∀ k,
        ∑ l, a k l (x + Ψ (x, s)) * (y l x + s l - y l (x + Ψ (x, s))) = 0 := by
  -- the quadratic part and the part linear in `s`
  set q₁ : Fin 3 → (R3 × (ι → ℝ)) × R3 → ℝ := fun k z =>
    ∑ l, a k l (z.1.1 + z.2) * (y l (z.1.1 + z.2) - y l z.1.1) - z.2 k
  set p₁ : Fin 3 → (R3 × (ι → ℝ)) × R3 → ℝ := fun k z => ∑ l, a k l (z.1.1 + z.2) * z.1.2 l
  set q : (R3 × (ι → ℝ)) × R3 → R3 := fun z => WithLp.toLp 2 fun k => q₁ k z
  set p : (R3 × (ι → ℝ)) × R3 → R3 := fun z => WithLp.toLp 2 fun k => p₁ k z
  have hx : ContDiff ℝ ∞ fun z : (R3 × (ι → ℝ)) × R3 => z.1.1 := contDiff_fst.fst
  have hxt : ContDiff ℝ ∞ fun z : (R3 × (ι → ℝ)) × R3 => z.1.1 + z.2 := hx.add contDiff_snd
  have hcoord : ∀ k : Fin 3, ContDiff ℝ ∞ fun z : (R3 × (ι → ℝ)) × R3 => z.2 k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hq₁ : ∀ k, ContDiff ℝ ∞ (q₁ k) := fun k => (ContDiff.sum fun l _ =>
    ((ha.1 k l).comp hxt).mul (((hy l).comp hxt).sub ((hy l).comp hx))).sub (hcoord k)
  have hp₁ : ∀ k, ContDiff ℝ ∞ (p₁ k) := fun k => ContDiff.sum fun l _ =>
    ((ha.1 k l).comp hxt).mul ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) l).contDiff.comp contDiff_fst.snd)
  have hq : ContDiff ℝ ∞ q := contDiff_euclidean.2 hq₁
  have hp : ContDiff ℝ ∞ p := contDiff_euclidean.2 hp₁
  have hq0 : ∀ v, q (v, 0) = 0 := fun v => by
    ext k; simp [q, q₁]
  have hq1 : ∀ v ∈ Metric.ball (0 : R3 × (ι → ℝ)) R₁, fderiv ℝ q (v, 0) = 0 := fun v hv => by
    have hv1 : v.1 ∈ Metric.closedBall (0 : R3) R₁ := by
      rw [mem_closedBall_zero_iff]
      exact (norm_fst_le v).trans (mem_ball_zero_iff.1 hv).le
    have hqd := (hq.differentiable (by simp) (v, 0)).hasFDerivAt
    refine ContinuousLinearMap.ext fun w => ?_
    ext k
    have h1 : fderiv ℝ q (v, 0) w k = fderiv ℝ (q₁ k) (v, 0) w := by
      rw [show q₁ k = (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) ∘ q from rfl,
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp (v, 0) hqd).fderiv]; rfl
    rw [h1]
    have hdx : HasFDerivAt (fun z : (R3 × (ι → ℝ)) × R3 => z.1.1)
        ((ContinuousLinearMap.fst ℝ R3 (ι → ℝ)).comp (ContinuousLinearMap.fst ℝ _ R3)) (v, 0) :=
      ((ContinuousLinearMap.fst ℝ R3 (ι → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (R3 × (ι → ℝ)) R3)).hasFDerivAt
    have hdt : HasFDerivAt (fun z : (R3 × (ι → ℝ)) × R3 => z.2)
        (ContinuousLinearMap.snd ℝ _ R3) (v, 0) := hasFDerivAt_snd
    have hdxt := hdx.add hdt
    have hdy : ∀ l, HasFDerivAt (fun z : (R3 × (ι → ℝ)) × R3 => y l (z.1.1 + z.2)) _ (v, 0) :=
      fun l => HasFDerivAt.comp (g := y l) (g' := fderiv ℝ (y l) v.1) (v, 0)
        (by simpa using ((hy l).differentiable (by simp) v.1).hasFDerivAt) hdxt
    have hdy0 : ∀ l, HasFDerivAt (fun z : (R3 × (ι → ℝ)) × R3 => y l z.1.1) _ (v, 0) :=
      fun l => HasFDerivAt.comp (g := y l) (g' := fderiv ℝ (y l) v.1) (v, 0)
        ((hy l).differentiable (by simp) v.1).hasFDerivAt hdx
    have hda : ∀ l, HasFDerivAt (fun z : (R3 × (ι → ℝ)) × R3 => a k l (z.1.1 + z.2)) _ (v, 0) :=
      fun l => HasFDerivAt.comp (g := a k l) (g' := fderiv ℝ (a k l) v.1) (v, 0)
        (by simpa using ((ha.1 k l).differentiable (by simp) v.1).hasFDerivAt)
          hdxt
    have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hda l).fun_mul ((hdy l).fun_sub (hdy0 l))).fun_sub
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp (v, 0) hdt)
    rw [show fderiv ℝ (q₁ k) (v, 0) = _ from hd.fderiv]
    have h2 : ∀ l, fderiv ℝ (y l) v.1 w.2 = ∑ j, pd (y l) j v.1 * w.2 j := fun l =>
      fderiv_apply_eq _ _ _
    simp only [add_zero, sub_self, zero_smul, _root_.sub_apply, _root_.sum_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_add, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_sub_cancel_left, h2,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 : ∀ j, ∑ l, a k l v.1 * (pd (y l) j v.1 * w.2 j) = (if k = j then 1 else 0) * w.2 j :=
      fun j => by
      rw [← ha.2 v.1 hv1 k j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp [h3]
  obtain ⟨lam, r, hlam, hr, S, hS, hSL, hS0, hSe⟩ :=
    exists_implicit_solution hq hp hR hRR (fun v _ => hq0 v) hq1
  have hSx : ∀ x : R3, S (x, 0) = 0 := fun x => hS0 _ (hq0 _) (by ext k; simp [p, p₁])
  refine ⟨fun z => S (z.1, lam⁻¹ • z.2), hS.comp (contDiff_fst.prodMk
    (by fun_prop)), fun x => by simp only [smul_zero, hSx],
    lam * min R r, by positivity, fun x hx s hs k => ?_⟩
  set σ : ι → ℝ := lam⁻¹ • s
  have hσ : ‖σ‖ ≤ min R r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hlam]; exact hs
  have hSσ : ‖S (x, σ)‖ ≤ r := by
    have h := hSL (x, σ) (x, 0)
    rw [hSx, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def] at h
    refine h.trans (max_le (by simpa using hr.le) (hσ.trans (min_le_right _ _)))
  have h := hSe (x, σ) (by
    rw [Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.1 hx) (hσ.trans (min_le_left _ _))) hSσ
  have hk : S (x, σ) k + q₁ k ((x, σ), S (x, σ)) - lam * p₁ k ((x, σ), S (x, σ)) = 0 :=
    congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) h) k
  simp only [q₁, p₁] at hk
  have hs' : ∀ l, s l = lam * σ l := fun l => by simp [σ, hlam.ne']
  have e : ∑ l, a k l (x + S (x, σ)) * (y l x + s l - y l (x + S (x, σ))) =
      lam * ∑ l, a k l (x + S (x, σ)) * σ l -
        ∑ l, a k l (x + S (x, σ)) * (y l (x + S (x, σ)) - y l x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hs']; ring
  change ∑ l, a k l (x + S (x, σ)) * (y l x + s l - y l (x + S (x, σ))) = 0
  rw [e]; linarith

omit [Fintype ι] in
/-- A finite sum of small functions. -/
theorem small_sum {n : ℕ} {c : ι → ℝ} {f : ι → R3 → ℝ} (h : ∀ l, Small n (c l) (f l))
    (s : Finset ι) : Small n (∑ l ∈ s, c l) fun x => ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiff_const, fun k _ x => ?_⟩
    have : iteratedFDeriv ℝ k (fun _ : R3 => (0 : ℝ)) = 0 := iteratedFDeriv_fun_zero
    rw [this]; simp
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (h l).add ih

/-- **Composition with small parameters.** -/
theorem small_comp_param (n : ℕ) {f : R3 × (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (v : ι → R3 → ℝ), 0 ≤ δ → δ ≤ 1 →
      (∀ l, Small n δ (v l)) → (∀ l x, x ∉ Metric.closedBall (0 : R3) R → v l x = 0) →
      Small n (C * δ) fun x => f (x, fun l => v l x) - f (x, 0) := by
  classical
  induction n generalizing f with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3 × (ι → ℝ))
      (|R| + 1)).exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
    refine ⟨|B|, abs_nonneg B, fun δ v hδ0 hδ hv hv0 => ?_⟩
    have cv : Continuous fun x => fun l => v l x := continuous_pi fun l => (hv l).1.continuous
    refine ⟨contDiff_zero.2 ((hf.continuous.comp (continuous_id.prodMk cv)).sub
      (hf.continuous.comp (continuous_id.prodMk continuous_const))), fun k hk x => ?_⟩
    obtain rfl : k = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    have h3 : ‖fun l => v l x‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ0).2 fun l => (hv l).abs_le x
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have hx' : ‖x‖ ≤ |R| + 1 := (mem_closedBall_zero_iff.1 hx).trans (by linarith [le_abs_self R])
      have h4 := (convex_closedBall (0 : R3 × (ι → ℝ))
        (|R| + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
        (C := |B|) (fun z _ => hf.differentiable (by simp) z)
        (fun z hz => (hB z hz).trans (le_abs_self B)) (x := (x, 0)) (y := (x, fun l => v l x))
        (by rw [mem_closedBall_zero_iff, Prod.norm_def]
            exact max_le hx' (by rw [norm_zero]; positivity))
        (by rw [mem_closedBall_zero_iff, Prod.norm_def]
            exact max_le hx' (h3.trans (by linarith [abs_nonneg R])))
      refine h4.trans ?_
      gcongr
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def]
      exact max_le (by simpa using hδ0) h3
    · have h5 : (fun l => v l x) = 0 := funext fun l => hv0 l x hx
      rw [h5, sub_self, norm_zero]
      positivity
  | succ n ih =>
    have hdf : ∀ w, ContDiff ℝ ∞ fun z => fderiv ℝ f z w := fun w =>
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    choose C hC0 hC using fun i : Fin 3 => ih (hdf (𝐞 i, 0))
    choose C' hC0' hC' using fun l : ι => ih (hdf (0, Pi.single l 1))
    obtain ⟨χ, hχ, hχc, hχ1⟩ := IsotropicSmallComposition3D.exists_cutoff R
    choose A hA using fun l : ι => exists_small (n := n) (f := fun x => χ x *
      fderiv ℝ f (x, 0) (0, Pi.single l 1)) ((hχ.mul ((hdf _).comp
        (contDiff_id.prodMk contDiff_const))).of_le (by exact_mod_cast le_top)) hχc.mul_right
    obtain ⟨C₀, hC₀, h0⟩ := ih hf
    have hAn : ∀ l, 0 ≤ A l := fun l => (hA l).nonneg
    set D : ℝ := C₀ + ∑ i, C i + ∑ l, (2 ^ n * C' l + 2 ^ n * A l)
    have s1 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun k _ => hC0 k
    have s2 : 0 ≤ ∑ l, (2 ^ n * C' l + 2 ^ n * A l) := Finset.sum_nonneg fun l _ => by
      have := hC0' l; have := hAn l; positivity
    refine ⟨3 * D, by positivity, fun δ v hδ0 hδ hv hv0 => ?_⟩
    have hvn : ∀ l, Small n δ (v l) := fun l =>
      IsotropicSmallComposition3D.Small.of_le (hv l) (Nat.le_succ n)
    have hvd : ∀ l i, Small n δ fun x => fderiv ℝ (v l) x (𝐞 i) := fun l i => small_deriv (hv l) i
    have hdv : ∀ l, Differentiable ℝ (v l) := fun l => (hv l).1.differentiable (by simp)
    have hvd0 : ∀ l i x, x ∉ Metric.closedBall (0 : R3) R → fderiv ℝ (v l) x (𝐞 i) = 0 := by
      intro l i x hx
      have : v l =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        exact hv0 l z hz
      rw [this.fderiv_eq]; simp
    have hsm : ContDiff ℝ (n + 1 : ℕ) fun x => f (x, fun l => v l x) - f (x, 0) :=
      ((hf.of_le (by exact_mod_cast le_top)).comp (contDiff_id.prodMk (contDiff_pi.2 fun l =>
        (hv l).1))).sub ((hf.of_le (by exact_mod_cast le_top)).comp
          (contDiff_id.prodMk contDiff_const))
    rw [mul_assoc]
    refine Small.of_deriv hsm (fun x => ((h0 δ v hδ0 hδ hvn hv0).abs_le x).trans (by
      gcongr; simp only [D]; linarith)) fun i => ?_
    have e : (fun x => fderiv ℝ (fun x => f (x, fun l => v l x) - f (x, 0)) x (𝐞 i)) = fun x =>
        (fderiv ℝ f (x, fun l => v l x) (𝐞 i, 0) - fderiv ℝ f (x, 0) (𝐞 i, 0)) +
          ∑ l, ((fderiv ℝ f (x, fun l => v l x) (0, Pi.single l 1) -
            fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i) +
          (χ x * fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i)) := by
      funext x
      have hvv : HasFDerivAt (fun x => fun l => v l x)
          (ContinuousLinearMap.pi fun l => fderiv ℝ (v l) x) x :=
        hasFDerivAt_pi.2 fun l => (hdv l x).hasFDerivAt
      have d1 := HasFDerivAt.comp (g := f) (f := fun x => (x, fun l => v l x)) x
        (hf.differentiable (by simp) (x, fun l => v l x)).hasFDerivAt
        ((hasFDerivAt_id x).prodMk hvv)
      have d2 := HasFDerivAt.comp (g := f) (f := fun x => (x, (0 : ι → ℝ))) x
        (hf.differentiable (by simp) (x, 0)).hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ι → ℝ) x))
      have d3 : HasFDerivAt (fun x => f (x, fun l => v l x) - f (x, 0)) _ x := d1.sub d2
      rw [d3.fderiv]
      have hw : ((𝐞 i, fun l => fderiv ℝ (v l) x (𝐞 i)) : R3 × (ι → ℝ)) =
          (𝐞 i, 0) + ∑ l, fderiv ℝ (v l) x (𝐞 i) • ((0, Pi.single l 1) : R3 × (ι → ℝ)) := by
        ext1
        · simp [Prod.fst_sum]
        · ext m; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have h1 : fderiv ℝ f (x, fun l => v l x) (𝐞 i, fun l => fderiv ℝ (v l) x (𝐞 i)) =
          fderiv ℝ f (x, fun l => v l x) (𝐞 i, 0) + ∑ l, fderiv ℝ (v l) x (𝐞 i) *
            fderiv ℝ f (x, fun l => v l x) (0, Pi.single l 1) := by
        rw [hw, map_add, map_sum]; simp only [map_smul, smul_eq_mul]
      have h2 : ∀ l, (fderiv ℝ f (x, fun l => v l x) (0, Pi.single l 1) -
            fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i) +
          (χ x * fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i) =
          fderiv ℝ (v l) x (𝐞 i) * fderiv ℝ f (x, fun l => v l x) (0, Pi.single l 1) :=
        fun l => by
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R
        · rw [hχ1 x hx]; ring
        · rw [hvd0 l i x hx]; ring
      simp only [h2]
      change fderiv ℝ f (x, fun l => v l x) (𝐞 i, fun l => fderiv ℝ (v l) x (𝐞 i)) -
        fderiv ℝ f (x, 0) (𝐞 i, 0) = _
      rw [h1]; ring
    rw [e]
    have ht : ∀ l, Small n ((2 ^ n * C' l + 2 ^ n * A l) * δ) fun x =>
        (fderiv ℝ f (x, fun l => v l x) (0, Pi.single l 1) -
            fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i) +
          (χ x * fderiv ℝ f (x, 0) (0, Pi.single l 1)) * fderiv ℝ (v l) x (𝐞 i) := fun l => by
      refine (((hC' l δ v hδ0 hδ hvn hv0).mul (hvd l i)).add ((hA l).mul (hvd l i))).mono ?_
      have : C' l * δ * δ ≤ C' l * δ * 1 := by have := hC0' l; gcongr
      have p2 : (0 : ℝ) ≤ 2 ^ n := by positivity
      have := mul_le_mul_of_nonneg_left this p2
      linarith
    have hsum := small_sum ht Finset.univ
    rw [← Finset.sum_mul] at hsum
    refine ((hC i δ v hδ0 hδ hvn hv0).add hsum).mono ?_
    have := Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_univ i)
    rw [← add_mul]; gcongr; simp only [D]; linarith

end MathlibExt.Analysis.Scattering.GaugeMap3D
