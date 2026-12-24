/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D

/-!
# Composition with a small change of the argument

For smooth `f : ℝ³ → ℝ` and `y : ℝ³ → ℝ³`, and a vector field `v` supported in a fixed ball and
bounded by `δ ≤ 1` in `Cⁿ`, the function `f ∘ (y + v) - f ∘ y` is bounded by `C δ` in `Cⁿ`, with `C`
independent of `v`.

## Route

Induction on `n`. A partial derivative of `f ∘ (y + v) - f ∘ y` is a sum of products of differences
of the same kind, for the partial derivatives of `f`, with fixed functions and with derivatives of
`v`.

## Main results

* `exists_small`: a compactly supported `Cⁿ` function is bounded in `Cⁿ`.
* `Small.of_deriv`: a bound for the partial derivatives gives one for the next order.
* `small_comp_sub`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ContDiff

namespace MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- A compactly supported `Cⁿ` function is bounded in `Cⁿ`. -/
theorem exists_small {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, Small n C f := by
  have hB : ∀ k ≤ n, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := fun k hk =>
    (hc.iteratedFDeriv k).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hk))
  choose! B hB using hB
  exact ⟨∑ k ∈ Finset.range (n + 1), |B k|, hf, fun k hk x => (hB k hk x).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))⟩

theorem Small.of_le {n m : ℕ} {a : ℝ} {f : R3 → ℝ} (hf : Small n a f) (h : m ≤ n) : Small m a f :=
  ⟨hf.1.of_le (by exact_mod_cast h), fun k hk x => hf.2 k (hk.trans h) x⟩

theorem fderiv_eq_sum (f : R3 → ℝ) (x : R3) :
    fderiv ℝ f x = ∑ i, fderiv ℝ f x (𝐞 i) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = ∑ i, w i • 𝐞 i := by
    ext l
    fin_cases l <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hw, map_sum]
  simp [mul_comm]

theorem fderiv_apply_eq (f : R3 → ℝ) (x w : R3) :
    fderiv ℝ f x w = ∑ i, fderiv ℝ f x (𝐞 i) * w i := by
  conv_lhs => rw [fderiv_eq_sum f x]
  simp

/-- Bounds for `f` and its partial derivatives give a bound in one more derivative. -/
theorem Small.of_deriv {n : ℕ} {a : ℝ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (h0 : ∀ x, |f x| ≤ a) (h : ∀ i, Small n a fun x => fderiv ℝ f x (𝐞 i)) :
    Small (n + 1) (3 * a) f := by
  have ha : 0 ≤ a := (h 0).nonneg
  refine ⟨hf, fun k hk x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    linarith [h0 x]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk0
  have hj : j ≤ n := by omega
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ f = fun x => ∑ i, fderiv ℝ f x (𝐞 i) •
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) from funext (fderiv_eq_sum f)]
  have hc : ∀ i, ContDiff ℝ j fun x => fderiv ℝ f x (𝐞 i) •
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) := fun i => ((h i).1.of_le hj').smul contDiff_const
  rw [iteratedFDeriv_fun_sum_apply fun i _ => (hc i).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i : Fin 3, ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ f x (𝐞 i) •
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x‖ ≤ a := fun i => by
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)).norm_iteratedFDeriv_comp_left (h i).1.contDiffAt hj'
        (x := x)
    have h2 : ‖ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le w i
    refine h1.trans ((mul_le_mul h2 ((h i).2 j hj x) (norm_nonneg _) zero_le_one).trans ?_)
    rw [one_mul]
  calc _ ≤ ∑ _i : Fin 3, a := Finset.sum_le_sum fun i _ => h1 i
    _ = 3 * a := by simp

theorem Small.sum {n : ℕ} {a : ℝ} {f : Fin 3 → R3 → ℝ} (hf : ∀ i, Small n a (f i)) :
    Small n (3 * a) fun x => ∑ i, f i x := by
  have h := ((hf 0).add (hf 1)).add (hf 2)
  simp only [Fin.sum_univ_three]
  exact h.mono (by linarith)

theorem norm_vecOf_le {δ : ℝ} {v : Fin 3 → R3 → ℝ} {x : R3} (h : ∀ l, |v l x| ≤ δ) :
    ‖vecOf v x‖ ≤ 3 * δ := by
  have h1 : ∀ l, ‖v l x • 𝐞 l‖ ≤ δ := fun l => by rw [norm_smul]; simpa using h l
  exact (norm_add₃_le).trans (by linarith [h1 0, h1 1, h1 2])

/-- A cut-off function for a ball. -/
theorem exists_cutoff (R : ℝ) : ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    ∀ x ∈ Metric.closedBall (0 : R3) R, χ x = 1 := by
  let χ : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x hx => χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) hx)⟩

theorem fderiv_vecOf {v : Fin 3 → R3 → ℝ} (hv : ∀ l, Differentiable ℝ (v l)) (x w : R3) :
    fderiv ℝ (vecOf v) x w = vecOf (fun l x => fderiv ℝ (v l) x w) x := by
  have h : HasFDerivAt (vecOf v) (((fderiv ℝ (v 0) x).smulRight (𝐞 0) +
      (fderiv ℝ (v 1) x).smulRight (𝐞 1)) + (fderiv ℝ (v 2) x).smulRight (𝐞 2)) x :=
    (((hv 0 x).hasFDerivAt.smul_const _).add ((hv 1 x).hasFDerivAt.smul_const _)).add
      ((hv 2 x).hasFDerivAt.smul_const _)
  rw [h.fderiv]
  simp [vecOf]

/-- **Composition with a small change of the argument.** -/
theorem small_comp_sub (n : ℕ) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {y : R3 → R3}
    (hy : ContDiff ℝ ∞ y) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (v : Fin 3 → R3 → ℝ), δ ≤ 1 →
      (∀ l, Small n δ (v l)) → (∀ l x, x ∉ Metric.closedBall (0 : R3) R → v l x = 0) →
      Small n (C * δ) fun x => f (y x + vecOf v x) - f (y x) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨Ry, hRy⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
      hy.continuous.continuousOn
    have cd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Ry + 3)).exists_bound_of_continuousOn
      cd.continuousOn
    refine ⟨|B| * 3, by positivity, fun δ v hδ hv hv0 => ?_⟩
    have hδ0 := (hv 0).nonneg
    have cv : Continuous (vecOf v) := (contDiff_vecOf hv).continuous
    refine ⟨contDiff_zero.2 (by fun_prop), fun k hk x => ?_⟩
    obtain rfl : k = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    have h3 : ‖vecOf v x‖ ≤ 3 * δ := norm_vecOf_le fun l => (hv l).abs_le x
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have h4 := (convex_closedBall (0 : R3) (Ry + 3)).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := f) (C := |B|) (fun z _ => hf.differentiable (by simp) z)
        (fun z hz => (hB z hz).trans (le_abs_self B)) (x := y x) (y := y x + vecOf v x)
        (by rw [mem_closedBall_zero_iff]; linarith [hRy x hx])
        (by rw [mem_closedBall_zero_iff]
            exact (norm_add_le _ _).trans (by linarith [hRy x hx]))
      rw [add_sub_cancel_left] at h4
      refine h4.trans ?_
      calc |B| * ‖vecOf v x‖ ≤ |B| * (3 * δ) := by gcongr
        _ = _ := by ring
    · have h5 : vecOf v x = 0 := by ext l; rw [vecOf_apply, hv0 l x hx]; rfl
      rw [h5, add_zero, sub_self, norm_zero]
      positivity
  | succ n ih =>
    have hdf : ∀ k, ContDiff ℝ ∞ fun x => fderiv ℝ f x (𝐞 k) := fun k =>
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    choose C hC0 hC using fun k => ih (hdf k)
    obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff R
    have hyk : ∀ i k, ContDiff ℝ ∞ fun x => fderiv ℝ y x (𝐞 i) k := fun i k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp
        ((hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    choose A hA using fun i k => exists_small (n := n) (f := fun x => χ x *
      fderiv ℝ y x (𝐞 i) k) ((hχ.mul (hyk i k)).of_le (by exact_mod_cast le_top)) hχc.mul_right
    choose A' hA' using fun k => exists_small (n := n) (f := fun x => χ x *
      fderiv ℝ f (y x) (𝐞 k)) ((hχ.mul ((hdf k).comp hy)).of_le (by exact_mod_cast le_top))
        hχc.mul_right
    obtain ⟨C₀, hC₀, h0⟩ := ih hf
    set D : ℝ := 1 + ∑ k, C k + ∑ i, ∑ k, A i k + ∑ k, A' k
    have hAn : ∀ i k, 0 ≤ A i k := fun i k => (hA i k).nonneg
    have hAn' : ∀ k, 0 ≤ A' k := fun k => (hA' k).nonneg
    have s1 : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ => hC0 k
    have s2 : 0 ≤ ∑ i, ∑ k, A i k :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hAn i k
    have s3 : 0 ≤ ∑ k, A' k := Finset.sum_nonneg fun k _ => hAn' k
    have hD1 : 1 ≤ D := by simp only [D]; linarith
    have hCD : ∀ k, C k ≤ D := fun k => by
      have := Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_univ k)
      simp only [D]; linarith
    have hAD : ∀ i k, A i k ≤ D := fun i k => by
      have h1 := Finset.single_le_sum (f := A i) (fun k _ => hAn i k) (Finset.mem_univ k)
      have h2 := Finset.single_le_sum (f := fun i => ∑ k, A i k)
        (fun i _ => Finset.sum_nonneg fun k _ => hAn i k) (Finset.mem_univ i)
      simp only [D]; linarith
    have hAD' : ∀ k, A' k ≤ D := fun k => by
      have := Finset.single_le_sum (f := A') (fun k _ => hAn' k) (Finset.mem_univ k)
      simp only [D]; linarith
    refine ⟨3 * (C₀ + 9 * (2 ^ n * D ^ 2)), by positivity, fun δ v hδ hv hv0 => ?_⟩
    have hδ0 := (hv 0).nonneg
    have hvn : ∀ l, Small n δ (v l) := fun l => Small.of_le (hv l) (Nat.le_succ n)
    have hvd : ∀ l i, Small n δ fun x => fderiv ℝ (v l) x (𝐞 i) := fun l i => small_deriv (hv l) i
    have hdv : ∀ l, Differentiable ℝ (v l) := fun l => (hv l).1.differentiable (by simp)
    have hvd0 : ∀ l i x, x ∉ Metric.closedBall (0 : R3) R → fderiv ℝ (v l) x (𝐞 i) = 0 := by
      intro l i x hx
      have : v l =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        exact hv0 l z hz
      rw [this.fderiv_eq]; simp
    have hz0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → vecOf v x = 0 := fun x hx => by
      ext l; rw [vecOf_apply, hv0 l x hx]; rfl
    have cv : ContDiff ℝ (n + 1 : ℕ) (vecOf v) := contDiff_vecOf hv
    have hsm : ContDiff ℝ (n + 1 : ℕ) fun x => f (y x + vecOf v x) - f (y x) :=
      ((hf.of_le (by exact_mod_cast le_top)).comp
        ((hy.of_le (by exact_mod_cast le_top)).add cv)).sub
          ((hf.of_le (by exact_mod_cast le_top)).comp (hy.of_le (by exact_mod_cast le_top)))
    have hle : C₀ * δ ≤ (C₀ + 9 * (2 ^ n * D ^ 2)) * δ := by
      gcongr; linarith [show 0 ≤ 9 * (2 ^ n * D ^ 2) by positivity]
    rw [mul_assoc]
    refine Small.of_deriv hsm (fun x => ((h0 δ v hδ hvn hv0).abs_le x).trans hle) fun i => ?_
    -- the partial derivative
    set q : Fin 3 → R3 → ℝ := fun k x =>
      fderiv ℝ f (y x + vecOf v x) (𝐞 k) - fderiv ℝ f (y x) (𝐞 k)
    have hq : ∀ k, Small n (D * δ) (q k) := fun k =>
      (hC k δ v hδ hvn hv0).mono (by gcongr; exact hCD k)
    have e : (fun x => fderiv ℝ (fun x => f (y x + vecOf v x) - f (y x)) x (𝐞 i)) = fun x =>
        ∑ k, (q k x * (χ x * fderiv ℝ y x (𝐞 i) k) + q k x * fderiv ℝ (v k) x (𝐞 i) +
          (χ x * fderiv ℝ f (y x) (𝐞 k)) * fderiv ℝ (v k) x (𝐞 i)) := by
      funext x
      have hyd := (hy.differentiable (by simp) x).hasFDerivAt
      have hvv := (cv.differentiable (by simp) x).hasFDerivAt
      have d1 := (hf.differentiable (by simp) (y x + vecOf v x)).hasFDerivAt.comp x (hyd.add hvv)
      have d2 := (hf.differentiable (by simp) (y x)).hasFDerivAt.comp x hyd
      have d3 : HasFDerivAt (fun x => f (y x + vecOf v x) - f (y x)) _ x := d1.sub d2
      rw [d3.fderiv]
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.add_apply]
      rw [fderiv_apply_eq f (y x + vecOf v x), fderiv_apply_eq f (y x) (fderiv ℝ y x (𝐞 i)),
        fderiv_vecOf hdv]
      simp only [PiLp.add_apply, vecOf_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [q, hχ1 x hx]; ring
      · simp only [q, hz0 x hx, hvd0 k i x hx, add_zero]; ring
    rw [e]
    have ht : ∀ k, Small n (3 * (2 ^ n * D ^ 2) * δ) fun x =>
        q k x * (χ x * fderiv ℝ y x (𝐞 i) k) + q k x * fderiv ℝ (v k) x (𝐞 i) +
          (χ x * fderiv ℝ f (y x) (𝐞 k)) * fderiv ℝ (v k) x (𝐞 i) := fun k => by
      have t1 := (hq k).mul ((hA i k).mono (hAD i k))
      have t2 := (hq k).mul (hvd k i)
      have t3 := ((hA' k).mono (hAD' k)).mul (hvd k i)
      refine ((t1.add t2).add t3).mono ?_
      have a1 : D * δ * δ ≤ D ^ 2 * δ := by
        have : δ * δ ≤ 1 * δ := by gcongr
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 1) (by positivity : 0 ≤ D * δ)]
      have a2 : D * δ ≤ D ^ 2 * δ := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 1) (by positivity : 0 ≤ D * δ)]
      have p2 : (0 : ℝ) ≤ 2 ^ n := by positivity
      have b1 := mul_le_mul_of_nonneg_left a1 p2
      have b2 := mul_le_mul_of_nonneg_left a2 p2
      calc 2 ^ n * (D * δ * D) + 2 ^ n * (D * δ * δ) + 2 ^ n * (D * δ)
          ≤ 2 ^ n * (D ^ 2 * δ) + 2 ^ n * (D ^ 2 * δ) + 2 ^ n * (D ^ 2 * δ) := by
            linarith [show 2 ^ n * (D * δ * D) = 2 ^ n * (D ^ 2 * δ) by ring]
        _ = _ := by ring
    exact (Small.sum ht).mono (by nlinarith [mul_nonneg hC₀ hδ0])

end MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D
