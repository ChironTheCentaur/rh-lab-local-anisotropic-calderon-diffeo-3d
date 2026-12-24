/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D

/-!
# Expanding `1` on a box in exponentials with shifted lattice frequencies (`AH79B` rung 5)

`ex θ κ x = e^{iθ κ·x}`, `wt k = ∏ᵢ (1 + |kᵢ|)³`. `exists_shifted_unit` (**capstone**): if
`θ ℓ < π` there is `β : ℤ³ → [0,∞)` with `Σ wt β < ∞` such that for every shift `t ∈ [-1,1]³`
there are `|c_k| ≤ β_k` with `Σ_k c_k e^{iθ(k+t)·x} = 1` on the box `|xᵢ| ≤ ℓ`. The majorant `β`
does not depend on `t`.

Proof: one coordinate at a time, `c = 𝓕χ(k + t)` for a smooth cutoff `χ` that is `1` on the box
and supported in one period (Poisson summation for `χ(y) e^{-2πity}`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace FourierTransform Real ContDiff SchwartzMap

namespace MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `e^{iθ κ·x}`. -/
def ex (θ : ℝ) (κ x : R3) : ℂ := Complex.exp (((θ * ⟪κ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)

theorem norm_ex (θ : ℝ) (κ x : R3) : ‖ex θ κ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex_add (θ : ℝ) (κ κ' x : R3) : ex θ (κ + κ') x = ex θ κ x * ex θ κ' x := by
  rw [ex, ex, ex, ← Complex.exp_add, inner_add_left]
  congr 1; push_cast; ring

theorem ex_zero (θ : ℝ) (x : R3) : ex θ 0 x = 1 := by simp [ex]

/-- The weight `∏ᵢ (1 + |kᵢ|)³`. -/
def wt (k : Fin 3 → ℤ) : ℝ := ∏ i, (1 + |(k i : ℝ)|) ^ 3

theorem one_le_wt (k : Fin 3 → ℤ) : 1 ≤ wt k :=
  Finset.one_le_prod₀ fun i _ => one_le_pow₀ (by linarith [abs_nonneg (k i : ℝ)])

theorem wt_pos (k : Fin 3 → ℤ) : 0 < wt k := one_pos.trans_le (one_le_wt k)

theorem wt_add_le (k l : Fin 3 → ℤ) : wt (k + l) ≤ wt k * wt l := by
  rw [wt, wt, wt, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have h := abs_add_le (k i : ℝ) (l i)
  have h2 : 0 ≤ |(k i : ℝ)| * |(l i : ℝ)| := by positivity
  simp only [Pi.add_apply, Int.cast_add]
  nlinarith

/-! ## Sums over `ℤ³` of products -/

/-- `ℤ³ ≃ ℤ × ℤ × ℤ`. -/
def e3Z : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun k := (k 0, k 1, k 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem hasSum_prod_three {f : Fin 3 → ℤ → ℂ} {s : Fin 3 → ℂ} (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : Fin 3 → ℤ => ∏ i, f i (k i)) (∏ i, s i) := by
  have hn : ∀ i, Summable fun n => ‖f i n‖ := fun i => (hf i).summable.norm
  have h12 := (hf 1).mul (hf 2) (summable_mul_of_summable_norm (hn 1) (hn 2))
  have h := (hf 0).mul h12 (summable_mul_of_summable_norm (hn 0) h12.summable.norm)
  have h' := (e3Z.hasSum_iff).2 h
  rw [Fin.prod_univ_three, mul_assoc]
  refine h'.congr_fun fun k => ?_
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

theorem summable_prod_three {f : ℤ → ℝ} (hf : Summable f) :
    Summable fun k : Fin 3 → ℤ => ∏ i, f (k i) := by
  have hc : Summable fun n => ((f n : ℝ) : ℂ) := Complex.summable_ofReal.2 hf
  have h := (hasSum_prod_three (f := fun _ n => ((f n : ℝ) : ℂ)) fun _ => hc.hasSum).summable
  rw [← Complex.summable_ofReal]
  simpa using h

theorem summable_inv_sq : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two))
    simpa [add_comm] using this
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

/-! ## One coordinate -/

theorem exists_unit_one {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) :
    ∃ (C : ℝ) (F : ℝ → ℂ), 0 ≤ C ∧ (∀ s, ‖F s‖ ≤ C * ((1 + |s|) ^ 5)⁻¹) ∧
      ∀ t x : ℝ, |x| ≤ ℓ →
        HasSum (fun n : ℤ => F (n + t) * Complex.exp (((θ * ((n + t) * x) : ℝ) : ℂ) * Complex.I))
          1 := by
  set b := θ * ℓ / (2 * π) with hb
  have hb2 : b < 1 / 2 := by rw [hb, div_lt_iff₀ (by positivity)]; linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨max b (1 / 4), 1 / 2, by positivity, max_lt hb2 (by norm_num)⟩
  have hχc : HasCompactSupport fun y => (χ y : ℂ) :=
    χ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hχs : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  let Χ : 𝓢(ℝ, ℂ) := hχc.toSchwartzMap hχs
  have hΧ : ∀ y, Χ y = (χ y : ℂ) := fun y => rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, (1 + ‖s‖) ^ 5 * ‖(𝓕 Χ : 𝓢(ℝ, ℂ)) s‖ ≤ C := by
    refine ⟨2 ^ 5 * (Finset.Iic ((5, 0) : ℕ × ℕ)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 Χ), fun s => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0)
      le_rfl le_rfl (𝓕 Χ) s
    rw [norm_iteratedFDeriv_zero] at this
    exact this
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC 0)
  have hF : ∀ s, ‖(𝓕 Χ : 𝓢(ℝ, ℂ)) s‖ ≤ C * ((1 + |s|) ^ 5)⁻¹ := fun s => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hC s
  refine ⟨C, fun s => (𝓕 Χ : 𝓢(ℝ, ℂ)) s, hC0, hF, fun t x hx => ?_⟩
  set u := θ * x / (2 * π) with hu
  have hub : |u| ≤ b := by
    rw [hu, hb, abs_div, abs_mul, abs_of_pos hθ, abs_of_pos (by positivity : 0 < 2 * π)]
    gcongr
  have hu1 : ∀ n : ℤ, n ≠ 0 → χ (u + n) = 0 := fun n hn => by
    refine χ.zero_of_le_dist ?_
    change (1 / 2 : ℝ) ≤ _
    rw [dist_zero_right, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 := abs_sub_abs_le_abs_sub (n : ℝ) (-u)
    rw [abs_neg, sub_neg_eq_add, add_comm (n : ℝ) u] at h2
    linarith
  -- the modulated cutoff
  have hms : ContDiff ℝ ∞ fun y : ℝ => (χ y : ℂ) * Complex.exp (((-(2 * π * t * y) : ℝ) : ℂ) *
      Complex.I) := by
    have hl : ContDiff ℝ ∞ fun y : ℝ => -(2 * π * t * y) :=
      (contDiff_const.mul contDiff_id).neg
    exact hχs.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hl).mul
      contDiff_const))
  let f : 𝓢(ℝ, ℂ) := (hχc.mul_right (f' := fun y : ℝ => Complex.exp (((-(2 * π * t * y) : ℝ) : ℂ) *
    Complex.I))).toSchwartzMap hms
  have hf : ∀ y, f y = (χ y : ℂ) * Complex.exp (((-(2 * π * t * y) : ℝ) : ℂ) * Complex.I) :=
    fun y => rfl
  have hFf : ∀ s : ℝ, (𝓕 f : 𝓢(ℝ, ℂ)) s = (𝓕 Χ : 𝓢(ℝ, ℂ)) (s + t) := fun s => by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hf, hΧ, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hsum : Summable fun n : ℤ => (𝓕 f : 𝓢(ℝ, ℂ)) n * fourier n (u : UnitAddCircle) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => C * (1 + |t|) ^ 2 *
      ((1 + |(n : ℝ)|) ^ 2)⁻¹) (summable_inv_sq.mul_left _) fun n => ?_
    rw [norm_mul, hFf]
    have h1 : ‖fourier n (u : UnitAddCircle)‖ ≤ 1 := by
      have := (fourier (T := (1 : ℝ)) n).norm_coe_le_norm (u : UnitAddCircle)
      rwa [fourier_norm] at this
    refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ((hF _).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h2 : 1 + |(n : ℝ)| ≤ (1 + |(n : ℝ) + t|) * (1 + |t|) := by
      have := abs_sub (n + t : ℝ) t
      have h3 : 0 ≤ |(n : ℝ) + t| * |t| := by positivity
      have h4 : |(n : ℝ)| ≤ |(n : ℝ) + t| + |t| := by
        simpa using abs_sub (n + t : ℝ) t
      nlinarith
    calc (1 + |(n : ℝ)|) ^ 2 ≤ ((1 + |(n : ℝ) + t|) * (1 + |t|)) ^ 2 := by gcongr
      _ = (1 + |(n : ℝ) + t|) ^ 2 * (1 + |t|) ^ 2 := by ring
      _ ≤ (1 + |(n : ℝ) + t|) ^ 5 * (1 + |t|) ^ 2 := by
          gcongr
          · linarith [abs_nonneg ((n : ℝ) + t)]
          · norm_num
  have hP := SchwartzMap.tsum_eq_tsum_fourier f u
  have hL : ∑' n : ℤ, f (u + n) = f u := by
    rw [tsum_eq_single 0 fun n hn => by rw [hf, hu1 n hn]; simp]
    simp
  have hχ1 : χ u = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hub.trans (le_max_left _ _))
  have hS := hsum.hasSum
  rw [← hP, hL, hf, hχ1] at hS
  have hS' := hS.mul_left (Complex.exp (((2 * π * t * u : ℝ) : ℂ) * Complex.I))
  have hone : Complex.exp (((2 * π * t * u : ℝ) : ℂ) * Complex.I) *
      (((1 : ℝ) : ℂ) * Complex.exp (((-(2 * π * t * u) : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.ofReal_one, one_mul, ← Complex.exp_add]
    push_cast; simp
  rw [hone] at hS'
  refine hS'.congr_fun fun n => ?_
  rw [hFf, fourier_coe_apply, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  rw [hu]
  push_cast
  field_simp
  ring

/-! ## Three coordinates -/

/-- **A shifted expansion of `1` on a box, with a shift-independent majorant.** -/
theorem exists_shifted_unit {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) :
    ∃ β : (Fin 3 → ℤ) → ℝ, (∀ k, 0 ≤ β k) ∧ Summable (fun k => wt k * β k) ∧
      ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → ∃ c : (Fin 3 → ℤ) → ℂ, (∀ k, ‖c k‖ ≤ β k) ∧
        ∀ x : R3, (∀ i, |x i| ≤ ℓ) → HasSum (fun k => c k * ex θ (lat k t) x) 1 := by
  obtain ⟨C, F, hC, hF, hsum⟩ := exists_unit_one hθ h
  refine ⟨fun k => ∏ i, (32 * C * ((1 + |(k i : ℝ)|) ^ 5)⁻¹), fun k => by positivity, ?_,
    fun t ht => ⟨fun k => ∏ i, F (k i + t i), fun k => ?_, fun x hx => ?_⟩⟩
  · have h1 := summable_prod_three (summable_inv_sq.mul_left (32 * C))
    refine h1.congr fun k => ?_
    rw [wt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (1 + |(k i : ℝ)|) ≠ 0 := by positivity
    field_simp
  · rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hF _).trans ?_
    rw [mul_comm (32 : ℝ) C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h2 : 1 + |(k i : ℝ)| ≤ 2 * (1 + |(k i : ℝ) + t i|) := by
      have h4 : |(k i : ℝ)| ≤ |(k i : ℝ) + t i| + |t i| := by
        simpa using abs_sub (k i + t i : ℝ) (t i)
      linarith [ht i, abs_nonneg ((k i : ℝ) + t i)]
    calc (1 + |(k i : ℝ)|) ^ 5 ≤ (2 * (1 + |(k i : ℝ) + t i|)) ^ 5 := by gcongr
      _ = _ := by ring
  · have h3 := hasSum_prod_three (f := fun i n => F (n + t i) *
      Complex.exp (((θ * ((n + t i) * x i) : ℝ) : ℂ) * Complex.I)) (s := fun _ => 1)
      fun i => hsum (t i) (x i) (hx i)
    simp only [Finset.prod_const_one] at h3
    refine h3.congr_fun fun k => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ex]
    congr 2
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    congr 3
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, lat_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
