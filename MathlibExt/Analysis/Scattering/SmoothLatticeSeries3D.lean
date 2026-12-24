/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Fourier.PoissonSummation
public import MathlibExt.Analysis.Scattering.WienerCGO3D

/-!
# Smooth functions as weighted lattice series on a cube (`AH79B` rung 6)

`exists_smooth_series` (**capstone**): if `θ ℓ < π`, every `C^∞` function on `ℝ³` agrees on
`|xᵢ| ≤ ℓ` with a lattice series `∑ qₖ e^{iθ k·x}` of finite weighted norm `wn q`. The function is
cut off inside one period and Poisson summation gives the coefficients; they are samples of the
Fourier transform of a Schwartz function.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Real SchwartzMap

namespace MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D

/-- Samples of a Schwartz function on the lattice have finite weighted norm. -/
theorem wn_schwartz_ne_top (f : 𝓢(R3, ℂ)) : wn (fun k => f (lat k 0)) ≠ ⊤ := by
  set C := 2 ^ 15 * (Finset.Iic ((15, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f with hC
  have hb : ∀ x : R3, (1 + ‖x‖) ^ 15 * ‖f x‖ ≤ C := fun x => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (15, 0)) (k := 15) (n := 0)
      le_rfl le_rfl f x
    simpa using this
  have hC0 : 0 ≤ C := le_trans (by positivity) (hb 0)
  have hs : Summable fun k : K3 => C * ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ :=
    (summable_prod_three summable_inv_sq).mul_left C
  have hle : ∀ k : K3, wt k * ‖f (lat k 0)‖ ≤ C * ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ := fun k => by
    have h1 : ∀ i, 1 + |(k i : ℝ)| ≤ 1 + ‖lat k 0‖ := fun i => by
      have := PiLp.norm_apply_le (lat k 0) i
      simpa using this
    have h2 : ∏ i : Fin 3, (1 + |(k i : ℝ)|) ^ 5 ≤ (1 + ‖lat k 0‖) ^ 15 := by
      refine (Finset.prod_le_prod₀ (fun i _ => by positivity)
        fun i _ => pow_le_pow_left₀ (by positivity) (h1 i) 5).trans (le_of_eq ?_)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have h3 : wt k = (∏ i : Fin 3, (1 + |(k i : ℝ)|) ^ 5) * ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ := by
      rw [wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (1 + |(k i : ℝ)|) ≠ 0 := by positivity
      field_simp
    have h4 : 0 ≤ ∏ i : Fin 3, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ :=
      Finset.prod_nonneg fun i _ => by positivity
    calc wt k * ‖f (lat k 0)‖ = ((∏ i : Fin 3, (1 + |(k i : ℝ)|) ^ 5) * ‖f (lat k 0)‖) *
          ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ := by rw [h3]; ring
      _ ≤ C * ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (hb _)) h4
  have hs' : Summable fun k : K3 => wt k * ‖f (lat k 0)‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (wt_pos k).le (norm_nonneg _)) hle hs
  have e : wn (fun k => f (lat k 0)) = ∑' k : K3, ENNReal.ofReal (wt k * ‖f (lat k 0)‖) := by
    rw [wn]
    exact tsum_congr fun k => by rw [ENNReal.ofReal_mul (wt_pos k).le, ofReal_norm]
  rw [e]
  exact hs'.tsum_ofReal_ne_top

/-- A smooth cutoff supported in the open unit cell and equal to `1` on a smaller cube. -/
theorem exists_cell_cutoff {b : ℝ} (hb : b < 1 / 2) : ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ (∀ x, (∀ i, |x i| ≤ b) → χ x = 1) ∧
      ∀ x, (∃ i, 1 / 2 ≤ |x i|) → χ x = 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨max b (1 / 4), 1 / 2, by positivity, max_lt hb (by norm_num)⟩
  have hz : ∀ x : R3, (∃ i, 1 / 2 ≤ |x i|) → ∏ i : Fin 3, φ (x i) = 0 := fun x ⟨i, hi⟩ =>
    Finset.prod_eq_zero (Finset.mem_univ i)
      (φ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hi))
  refine ⟨fun x => ∏ i : Fin 3, φ (x i), ?_, ?_, fun x hx => ?_, hz⟩
  · exact contDiff_prod fun i _ => φ.contDiff.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun x hx => hz x ?_
    by_contra h
    push Not at h
    refine hx (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hs : ∀ i, ‖x i‖ ^ 2 ≤ (1 / 2) ^ 2 := fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (h i).le 2
    linarith [hs 0, hs 1, hs 2]
  · refine Finset.prod_eq_one fun i _ => φ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    exact (hx i).trans (le_max_left _ _)

/-- **Smooth functions are weighted lattice series on the cube.** -/
theorem exists_smooth_series {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) {Q : R3 → ℂ}
    (hQ : ContDiff ℝ ∞ Q) :
    ∃ q : K3 → ℂ, wn q ≠ ⊤ ∧ ∀ x : R3, (∀ i, |x i| ≤ ℓ) → ser θ 0 q x = Q x := by
  have hpi := Real.pi_pos
  set b := θ * ℓ / (2 * π) with hb
  have hb2 : b < 1 / 2 := by rw [hb, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨χ, cχ, sχ, hχ1, hχ0⟩ := exists_cell_cutoff hb2
  have cf : ContDiff ℝ ∞ fun y : R3 => (χ y : ℂ) * Q ((2 * π / θ) • y) :=
    (Complex.ofRealCLM.contDiff.comp cχ).mul (hQ.comp (contDiff_const_smul _))
  have sf : HasCompactSupport fun y : R3 => (χ y : ℂ) * Q ((2 * π / θ) • y) :=
    (sχ.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  let f : 𝓢(R3, ℂ) := sf.toSchwartzMap cf
  have hf : ∀ y, f y = (χ y : ℂ) * Q ((2 * π / θ) • y) := fun _ => rfl
  refine ⟨fun k => 𝓕 f (lat k 0), wn_schwartz_ne_top _, fun x hx => ?_⟩
  set y : R3 := (θ / (2 * π)) • x with hy
  have hyb : ∀ i, |y i| ≤ b := fun i => by
    rw [hy, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), hb]
    have := mul_le_mul_of_nonneg_left (hx i) (by positivity : 0 ≤ θ / (2 * π))
    exact this.trans (le_of_eq (by ring))
  have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace f y
  have hlat : ∀ k : K3, (WithLp.toLp 2 fun i => (k i : ℝ) : R3) = lat k 0 := fun k => by
    ext i; simp
  have h0 : lat (0 : K3) 0 = 0 := by ext i; simp
  rw [tsum_eq_single 0 fun k hk => ?_] at key
  · rw [hlat, h0, add_zero, hf, hχ1 y hyb, hy, smul_smul,
      show 2 * π / θ * (θ / (2 * π)) = 1 by field_simp, one_smul, Complex.ofReal_one, one_mul]
      at key
    rw [key, ser]
    refine tsum_congr fun k => ?_
    rw [hlat, ex, Real.fourierChar_apply, inner_smul_right]
    congr 4
    field_simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
      have := Int.one_le_abs hi
      exact_mod_cast this
    rw [hf, hχ0 _ ⟨i, ?_⟩, Complex.ofReal_zero, zero_mul]
    simp only [PiLp.add_apply]
    have h2 := abs_sub_abs_le_abs_sub (k i : ℝ) (-(y i))
    rw [abs_neg, sub_neg_eq_add, add_comm] at h2
    linarith [hyb i]

end MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D
