/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D

/-!
# Functions on `ℝ³` with small derivatives

Bookkeeping for the change of coordinates near a constant background. `Small n δ f` says that `f` is
`Cⁿ` with all derivatives up to order `n` bounded by `δ`. The bounds are far from sharp; what
matters is that every constant depends only on `n` and on the radius of the support.

## Main results

* `Small.mul`, `MSmall.mul`: products.
* `Small.inv_one_add`: `(1 + d)⁻¹ - 1` is small when `d` is.
* `norm_iteratedFDeriv_inverse_le`: if `G` inverts `id + v` with `v` small, then `‖DᵏG‖ ≤ 2ᵏ`.
* `Small.comp`: composition with such a `G`.
* `Small.decay`: `(1 + |κ|)ⁿ |f̂(κ)|` is small when `f` is and has bounded support.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform Nat Matrix

namespace MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D

open MathlibExt.Analysis.Scattering.NearConstantVanishing3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `f` is `Cⁿ` with derivatives up to order `n` bounded by `δ`. -/
def Small (n : ℕ) (δ : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ n f ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ δ

namespace Small

variable {n : ℕ} {a b δ : ℝ} {f g : R3 → ℝ}

theorem nonneg (hf : Small n a f) : 0 ≤ a :=
  (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n) 0)

theorem mono (hf : Small n a f) (h : a ≤ b) : Small n b f :=
  ⟨hf.1, fun k hk x => (hf.2 k hk x).trans h⟩

theorem abs_le (hf : Small n a f) (x : R3) : |f x| ≤ a := by
  simpa using hf.2 0 (Nat.zero_le n) x

theorem add (hf : Small n a f) (hg : Small n b g) : Small n (a + b) fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, fun k hk x => ?_⟩
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (x := x) (hf.1.of_le hk').contDiffAt
    (hg.1.of_le hk').contDiffAt
  rw [show (fun x => f x + g x) = f + g from rfl, h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk x) (hg.2 k hk x))

theorem neg (hf : Small n a f) : Small n a fun x => -f x := by
  refine ⟨hf.1.neg, fun k hk x => ?_⟩
  rw [show (fun x => -f x) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]
  exact hf.2 k hk x

theorem mul (hf : Small n a f) (hg : Small n b g) :
    Small n (2 ^ n * (a * b)) fun x => f x * g x := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hf.1.mul hg.1, fun k hk x => ?_⟩
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x hk').trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (a * b) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        gcongr
        · exact hf.2 i (hi'.trans hk) x
        · exact hg.2 (k - i) ((Nat.sub_le _ _).trans hk) x
    _ = 2 ^ k * (a * b) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k
    _ ≤ _ := by gcongr; norm_num

/-- `(1 + d)⁻¹ - 1` is small if `d` is small and has compact support. -/
theorem inv_one_add {d : R3 → ℝ} (hd : Small n δ d) (hδ : 2 ^ n * δ ≤ 1 / 2)
    (hc : HasCompactSupport d) : Small n (2 * δ) fun x => (1 + d x)⁻¹ - 1 := by
  have hδ0 := hd.nonneg
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hpos : ∀ x, 0 < 1 + d x := fun x => by
    have := _root_.abs_le.1 (hd.abs_le x); nlinarith
  set r : R3 → ℝ := fun x => (1 + d x)⁻¹ - 1
  have hr : ContDiff ℝ n r :=
    ((contDiff_const.add hd.1).inv fun x => (hpos x).ne').sub contDiff_const
  have hrc : HasCompactSupport r := hc.comp_left (g := fun t => (1 + t)⁻¹ - 1) (by simp)
  have heq : r = fun x => -d x + -(d x * r x) := by
    funext x; simp only [r]; field_simp [(hpos x).ne']; ring
  have hB : ∀ k ≤ n, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k r x‖ ≤ B := fun k hk =>
    (hrc.iteratedFDeriv k).exists_bound_of_continuous
      (hr.continuous_iteratedFDeriv (by exact_mod_cast hk))
  choose! B hB using hB
  set M := ∑ k ∈ Finset.range (n + 1), |B k|
  have h0 : Small n M r := ⟨hr, fun k hk x => (hB k hk x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))⟩
  have step : ∀ C, Small n C r → Small n (δ + C / 2) r := fun C hC => by
    have h1 := hd.neg.add (hd.mul hC).neg
    rw [← heq] at h1
    refine h1.mono ?_
    have := hC.nonneg
    nlinarith
  have iter : ∀ j : ℕ, Small n (2 * δ + M * (1 / 2) ^ j) r := fun j => by
    induction j with
    | zero => exact h0.mono (by rw [pow_zero, mul_one]; linarith)
    | succ j ih => exact (step _ ih).mono (by rw [pow_succ]; linarith)
  refine ⟨hr, fun k hk x => ?_⟩
  have hl : Tendsto (fun j : ℕ => 2 * δ + M * (1 / 2 : ℝ) ^ j) atTop (nhds (2 * δ + M * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M).const_add _
  rw [mul_zero, add_zero] at hl
  exact ge_of_tendsto' hl fun j => (iter j).2 k hk x

theorem comp {G : R3 → R3} (hf : Small n δ f) (hG : ContDiff ℝ n G)
    (hb : ∀ k, 1 ≤ k → k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ 2 ^ k) :
    Small n (n ! * δ * 2 ^ n) fun x => f (G x) := by
  have h0 := hf.nonneg
  refine ⟨hf.1.comp hG, fun k hk x => ?_⟩
  refine (norm_iteratedFDeriv_comp_le (g := f) (f := G) hf.1 hG (by exact_mod_cast hk) x
    (fun i hi => hf.2 i (hi.trans hk) _) (fun i h1 hi => hb i h1 (hi.trans hk) x)).trans ?_
  gcongr
  norm_num

/-- Decay of the transform of a small function supported in a ball. -/
theorem decay (n : ℕ) (R : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (f : R3 → ℝ), Small n δ f →
    (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
    ∀ κ, (1 + ‖κ‖) ^ n * ‖hat (fun x => (f x : ℂ)) κ‖ ≤ K * δ := by
  set V := volume.real (Metric.closedBall (0 : R3) R)
  have hV : 0 ≤ V := measureReal_nonneg
  set T : ℝ := 2 ^ n * ((n + 1) * V)
  have hT : 0 ≤ T := by positivity
  refine ⟨2 ^ n * ((2 * Real.pi) ^ n * T + T) + 1, by positivity, fun δ f hf hs κ => ?_⟩
  have hδ := hf.nonneg
  set F : R3 → ℂ := fun x => (f x : ℂ)
  have hF : ContDiff ℝ n F := ofRealCLM.contDiff.comp hf.1
  have hs' : tsupport F ⊆ Metric.closedBall (0 : R3) R :=
    closure_minimal (fun x hx => by_contra fun h => hx (by simp [F, hs x h]))
      Metric.isClosed_closedBall
  have hb : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤
      (Metric.closedBall (0 : R3) R).indicator (fun _ => δ) x := fun k hk x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
      exact (ofRealLI.norm_iteratedFDeriv_comp_left
        (hf.1.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ n)).contDiffAt le_rfl).trans_le
        (hf.2 k hk x)
    · rw [indicator_of_notMem hx]
      have h : iteratedFDeriv ℝ k F x = 0 := by
        by_contra h
        exact hx (hs' (support_iteratedFDeriv_subset k h))
      simp [h]
  have hI : Integrable ((Metric.closedBall (0 : R3) R).indicator fun _ => δ) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hIv : ∫ x, (Metric.closedBall (0 : R3) R).indicator (fun _ => δ) x = V * δ := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hD : ∀ k ≤ n, Integrable fun x => ‖iteratedFDeriv ℝ k F x‖ := fun k hk =>
    hI.mono' (hF.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hb k hk x)
  have key : ∀ j ≤ n, ∀ w, ‖w‖ ^ j * ‖𝓕 F w‖ ≤ T * δ := fun j hj w => by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := (n : ℕ∞)) (f := F)
      (by exact_mod_cast hF) (fun k l hk hl => by
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simpa using hD l (by exact_mod_cast hl)) (k := 0) (n := j) (by simp)
      (by exact_mod_cast hj) w
    simp only [norm_iteratedFDeriv_zero] at h
    refine h.trans ?_
    calc _ = 2 ^ j * ∑ l ∈ Finset.range (j + 1), ∫ x, ‖iteratedFDeriv ℝ l F x‖ := by
          rw [Finset.sum_product]; simp
      _ ≤ 2 ^ j * ∑ l ∈ Finset.range (j + 1), V * δ := by
          gcongr with l hl
          have hl' : l ≤ n := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans hj
          rw [← hIv]
          exact integral_mono (hD l hl') hI (hb l hl')
      _ = 2 ^ j * ((j + 1) * V) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ T * δ := by
          simp only [T]
          gcongr
          norm_num
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set w : R3 := (-(2 * Real.pi)⁻¹) • κ
  have hw : ‖κ‖ = 2 * Real.pi * ‖w‖ := by
    simp only [w, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hp.le]
    field_simp
  have e : hat F κ = 𝓕 F w := hat_eq_fourier F κ
  have h1 := key 0 (Nat.zero_le n) w
  have h2 := key n le_rfl w
  rw [pow_zero, one_mul] at h1
  have h3 : (1 + ‖κ‖) ^ n ≤ 2 ^ n * (‖κ‖ ^ n + 1) := by
    have ht := norm_nonneg κ
    rcases le_total ‖κ‖ 1 with h | h
    · calc (1 + ‖κ‖) ^ n ≤ 2 ^ n := by gcongr; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht n])
    · calc (1 + ‖κ‖) ^ n ≤ (2 * ‖κ‖) ^ n := by gcongr; linarith
        _ = 2 ^ n * ‖κ‖ ^ n := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
  rw [e]
  calc (1 + ‖κ‖) ^ n * ‖𝓕 F w‖ ≤ 2 ^ n * (‖κ‖ ^ n + 1) * ‖𝓕 F w‖ := by gcongr
    _ = 2 ^ n * ((2 * Real.pi) ^ n * (‖w‖ ^ n * ‖𝓕 F w‖) + ‖𝓕 F w‖) := by rw [hw, mul_pow]; ring
    _ ≤ 2 ^ n * ((2 * Real.pi) ^ n * (T * δ) + T * δ) := by gcongr
    _ ≤ _ := by nlinarith

end Small

/-! ### Matrices -/

/-- All entries are small. -/
def MSmall (n : ℕ) (δ : ℝ) (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i j, Small n δ fun x => M x i j

namespace MSmall

variable {n : ℕ} {a b δ : ℝ} {M N : R3 → Matrix (Fin 3) (Fin 3) ℝ}

theorem nonneg (hM : MSmall n a M) : 0 ≤ a := (hM 0 0).nonneg

theorem mono (hM : MSmall n a M) (h : a ≤ b) : MSmall n b M := fun i j => (hM i j).mono h

theorem add (hM : MSmall n a M) (hN : MSmall n b N) : MSmall n (a + b) fun x => M x + N x :=
  fun i j => (hM i j).add (hN i j)

theorem transpose (hM : MSmall n a M) : MSmall n a fun x => (M x)ᵀ := fun i j => hM j i

theorem mul (hM : MSmall n a M) (hN : MSmall n b N) :
    MSmall n (3 * (2 ^ n * (a * b))) fun x => M x * N x := fun i j => by
  have h := (((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))).add ((hM i 2).mul (hN 2 j))
  have e : (fun x => (M x * N x) i j) = fun x => M x i 0 * N x 0 j + M x i 1 * N x 1 j +
      M x i 2 * N x 2 j := by funext x; rw [Matrix.mul_apply, Fin.sum_univ_three]
  rw [e]
  exact h.mono (by linarith)

/-- `det (1 + V) - 1` is small. -/
theorem det_one_add (hM : MSmall n δ M) (hδ : δ ≤ 1) :
    Small n (15 * 4 ^ n * δ) fun x => (1 + M x).det - 1 := by
  have h0 := hM.nonneg
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have q : ∀ i j k l, Small n (4 ^ n * δ) fun x => M x i j * M x k l := fun i j k l =>
    ((hM i j).mul (hM k l)).mono (by
      rw [h4]
      have : δ * δ ≤ δ := by nlinarith
      have : 2 ^ n * (δ * δ) ≤ 2 ^ n * δ := by gcongr
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 ^ n - 1)
        (by positivity : 0 ≤ 2 ^ n * δ)])
  have t : ∀ i j k l p q, Small n (4 ^ n * δ) fun x => M x i j * M x k l * M x p q :=
    fun i j k l p q => (((hM i j).mul (hM k l)).mul (hM p q)).mono (by
      rw [h4]
      have h5 : δ * δ ≤ 1 := by nlinarith
      have h6 : δ * δ * δ ≤ 1 * δ := by gcongr
      calc 2 ^ n * (2 ^ n * (δ * δ) * δ) = 2 ^ n * 2 ^ n * (δ * δ * δ) := by ring
        _ ≤ 2 ^ n * 2 ^ n * (1 * δ) := by gcongr
        _ = _ := by ring)
  have l : ∀ i j, Small n (4 ^ n * δ) fun x => M x i j := fun i j =>
    (hM i j).mono (le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num)))
  have h := ((((((((((((((l 0 0).add (l 1 1)).add (l 2 2)).add (q 0 0 1 1)).add (q 0 0 2 2)).add
    (q 1 1 2 2)).add (q 0 1 1 0).neg).add (q 0 2 2 0).neg).add (q 1 2 2 1).neg).add
    (t 0 0 1 1 2 2)).add (t 0 0 1 2 2 1).neg).add (t 0 1 1 0 2 2).neg).add (t 0 1 1 2 2 0)).add
    (t 0 2 1 0 2 1)).add (t 0 2 1 1 2 0).neg
  have e : (fun x => (1 + M x).det - 1) = fun x => M x 0 0 + M x 1 1 + M x 2 2 +
      M x 0 0 * M x 1 1 + M x 0 0 * M x 2 2 +
      M x 1 1 * M x 2 2 + -(M x 0 1 * M x 1 0) + -(M x 0 2 * M x 2 0) + -(M x 1 2 * M x 2 1) +
      M x 0 0 * M x 1 1 * M x 2 2 + -(M x 0 0 * M x 1 2 * M x 2 1) +
      -(M x 0 1 * M x 1 0 * M x 2 2) + M x 0 1 * M x 1 2 * M x 2 0 +
      M x 0 2 * M x 1 0 * M x 2 1 + -(M x 0 2 * M x 1 1 * M x 2 0) := by
    funext x
    rw [Matrix.det_fin_three]
    simp
    ring
  rw [e]
  exact h.mono (by linarith)

/-- `(1 + V) (1 + P) (1 + V)ᵀ - 1` is small. -/
theorem sandwich (hV : MSmall n δ M) (hP : MSmall n δ N) (hδ : δ ≤ 1) :
    MSmall n (63 * 4 ^ n * δ) fun x => (1 + M x) * (1 + N x) * (1 + M x)ᵀ - 1 := by
  have h0 := hV.nonneg
  set K : ℝ := 3 * 2 ^ n with hK
  have hK3 : 3 ≤ K := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have h4 : 63 * (4 : ℝ) ^ n = 7 * K ^ 2 := by
    rw [hK, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
  have hVt := hV.transpose
  have q : ∀ {A B : R3 → Matrix (Fin 3) (Fin 3) ℝ}, MSmall n δ A → MSmall n δ B →
      MSmall n (K * δ) fun x => A x * B x := fun hA hB => (hA.mul hB).mono (by
    have : δ * δ ≤ δ := by nlinarith
    calc 3 * (2 ^ n * (δ * δ)) = K * (δ * δ) := by rw [hK]; ring
      _ ≤ K * δ := by gcongr)
  have h := (((((hV.add hVt).add hP).add (q hV hVt)).add (q hP hVt)).add (q hV hP)).add
    ((q hV hP).mul hVt)
  have e : (fun x => (1 + M x) * (1 + N x) * (1 + M x)ᵀ - 1) = fun x => M x + (M x)ᵀ + N x +
      M x * (M x)ᵀ + N x * (M x)ᵀ + M x * N x + M x * N x * (M x)ᵀ := by
    funext x
    rw [Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  rw [e]
  refine h.mono ?_
  have h5 : δ * δ ≤ δ := by nlinarith
  have h6 : 3 * (2 ^ n * (K * δ * δ)) ≤ K ^ 2 * δ := by
    calc 3 * (2 ^ n * (K * δ * δ)) = K ^ 2 * (δ * δ) := by rw [hK]; ring
      _ ≤ _ := by gcongr
  rw [h4]
  nlinarith [mul_nonneg (by linarith : 0 ≤ K - 3) h0,
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ K - 3) (by linarith : 0 ≤ K)) h0]

end MSmall

/-! ### Derivatives of an inverse map -/

theorem norm_iteratedFDeriv_id_le {k : ℕ} (hk : 1 ≤ k) (x : R3) :
    ‖iteratedFDeriv ℝ k (id : R3 → R3) x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : R3 → R3) =
    fun _ => ContinuousLinearMap.id ℝ R3 from funext fun y => fderiv_id]
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne h.ne']; simp

/-- If `G` is `Cⁿ` with `G + v ∘ G = id` and `v` has small derivatives, then `‖DᵏG‖ ≤ 2ᵏ` for
`1 ≤ k ≤ n`. -/
theorem norm_iteratedFDeriv_inverse_le {n : ℕ} {δ : ℝ} {v G : R3 → R3} (hv : ContDiff ℝ n v)
    (hG : ContDiff ℝ n G) (hb : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ δ)
    (hδ : n ! * δ ≤ 1 / 4) (h : ∀ y, G y + v (G y) = y) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ 2 ^ k := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (hb 0 (Nat.zero_le n) 0)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h1 hk x
    by_contra! hlt
    set M := ‖iteratedFDeriv ℝ k G x‖
    have hM : 0 ≤ M := norm_nonneg _
    set D : ℝ := M ^ ((1 : ℝ) / k)
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hDk : D ^ k = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM, one_div_mul_cancel hk0, Real.rpow_one]
    have hD0 : 0 ≤ D := Real.rpow_nonneg hM _
    have hD2 : 2 ≤ D := by
      by_contra! h2
      have := pow_le_pow_left₀ hD0 h2.le k
      rw [hDk] at this; linarith
    have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    have hcomp := norm_iteratedFDeriv_comp_le (g := v) (f := G) hv hG hk' x (C := δ) (D := D)
      (fun i hi => hb i (hi.trans hk) _) (fun i hi1 hi => by
        rcases hi.eq_or_lt with rfl | hi
        · rw [hDk]
        · exact (ih i hi hi1 (hi.le.trans hk) x).trans (pow_le_pow_left₀ (by norm_num) hD2 i))
    rw [hDk] at hcomp
    have heq : G = id - v ∘ G := by
      funext y; simp only [Pi.sub_apply, id, Function.comp_apply]; exact eq_sub_of_add_eq (h y)
    have hM' : M ≤ 1 + k ! * δ * M := by
      calc M = ‖iteratedFDeriv ℝ k (id - v ∘ G) x‖ := by rw [← heq]
        _ ≤ _ := by
          rw [iteratedFDeriv_sub_apply contDiff_id.contDiffAt
            ((hv.comp hG).of_le hk').contDiffAt]
          exact (norm_sub_le _ _).trans (add_le_add (norm_iteratedFDeriv_id_le h1 x) hcomp)
    have hf : (k ! : ℝ) * δ ≤ 1 / 4 := by
      refine le_trans ?_ hδ
      gcongr
    have h3 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h1
    nlinarith [mul_le_mul_of_nonneg_right hf hM]

end MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
