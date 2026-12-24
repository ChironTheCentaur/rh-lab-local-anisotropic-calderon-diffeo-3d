/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantVanishing3D

/-!
# Regularity of the harmonic coordinates near a constant background

Let `P` be a continuous matrix field with compact support whose Fourier transform is small in a
weighted `L¹` norm. Let `x_l + v` solve `div ((1 + P) ∇(x_l + v)) = 0` on `ℝ³`, with `v` compactly
supported and only `∇v ∈ L²` known. Then `∫ (1 + |κ|)ᵐ |(∇v)^(κ)| dκ` is finite and bounded by a
weighted norm of `P̂`, for every `m` allowed by `P`.

## Route

At each frequency `(∇v)^` is minus the projection onto `κ` of the transform of `P (e_l + ∇v)`, so
`a = |(∇v)^|` satisfies `a ≤ 2 (p + p ⋆ a)` with `p = |P̂|`. The weights
`(1 + |κ|)ᵐ (1 + ε |κ|)^{-(m+4)}` are submultiplicative up to a factor that does not depend on `ε`,
and the weighted integral of `a` is finite because `a` is bounded. For small `P` the convolution
term is absorbed, uniformly in `ε`, and `ε → 0` gives the bound. No solution is constructed and no
regularity up to a boundary is used.

## Main results

* `norm_hat_mul_le`: the transform of a product is bounded by a convolution.
* `bootstrap`: the absorption argument.
* `lintegral_grad_le`: the bound for `∇v`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace MathlibExt.Analysis.Scattering.NearConstantBootstrap3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The transform of a product -/

theorem integrable_fourier_of_hat {f : R3 → ℂ} (hh : Integrable (hat f)) : Integrable (𝓕 f) := by
  have h0 : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
  refine (integrable_comp_smul_iff volume (𝓕 f) h0).1 ?_
  simpa only [← hat_eq_fourier] using hh

/-- Fourier inversion in the variable `κ`. -/
theorem inversion_hat {f : R3 → ℂ} (hf : Continuous f) (hf1 : Integrable f)
    (hh : Integrable (hat f)) (x : R3) :
    ((2 * Real.pi) ^ 3 : ℝ) • f x = ∫ κ, hat f κ * cexp ((-⟪x, κ⟫ : ℝ) * I) := by
  have hF := integrable_fourier_of_hat hh
  have h1 : f x = ∫ v, cexp ((2 * Real.pi * ⟪v, x⟫ : ℝ) * I) • 𝓕 f v := by
    conv_lhs => rw [← hf.fourierInv_fourier_eq hf1 hF, Real.fourierInv_eq']
  have h2 := Measure.integral_comp_smul volume
    (fun v : R3 => cexp ((2 * Real.pi * ⟪v, x⟫ : ℝ) * I) • 𝓕 f v) (-(2 * Real.pi)⁻¹)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
  rw [show ((-(2 * Real.pi)⁻¹) ^ 3)⁻¹ = -((2 * Real.pi) ^ 3) by field_simp, abs_neg,
    abs_of_pos (by positivity), ← h1] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  simp only [hat_eq_fourier, smul_eq_mul, inner_smul_left, conj_trivial]
  rw [mul_comm]
  congr 3
  rw [real_inner_comm x κ]
  have := Real.pi_pos.ne'
  field_simp

theorem ew_sub_freq (κ μ x : R3) :
    ew (cvec 0 (-(κ - μ))) x = cexp ((-⟪x, μ⟫ : ℝ) * I) * ew (cvec 0 (-κ)) x := by
  rw [ew_eq, ew_eq, ← Complex.exp_add, inner_sub_right]
  congr 1; push_cast; ring

/-- The transform of a product is a convolution. -/
theorem hat_mul {P f : R3 → ℂ} (hP : Continuous P) (hP1 : Integrable P)
    (hPh : Integrable (hat P)) (hf : Integrable f) (κ : R3) :
    ((2 * Real.pi) ^ 3 : ℝ) • hat (fun x => P x * f x) κ = ∫ μ, hat P μ * hat f (κ - μ) := by
  have hsw : Integrable (Function.uncurry fun (x μ : R3) =>
      hat P μ * cexp ((-⟪x, μ⟫ : ℝ) * I) * f x * ew (cvec 0 (-κ)) x) (volume.prod volume) := by
    refine (hf.mul_prod hPh).norm.mono' ?_ (Eventually.of_forall fun q => ?_)
    · have h1 : AEStronglyMeasurable (fun q : R3 × R3 => f q.1 * hat P q.2)
        (volume.prod volume) := (hf.mul_prod hPh).aestronglyMeasurable
      have h2 : Continuous fun q : R3 × R3 =>
          cexp ((-⟪q.1, q.2⟫ : ℝ) * I) * ew (cvec 0 (-κ)) q.1 := by
        have := (contDiff_ew (cvec 0 (-κ))).continuous
        fun_prop
      refine (h1.mul h2.aestronglyMeasurable).congr (Eventually.of_forall fun q => ?_)
      simp only [Function.uncurry, Pi.mul_apply]; ring
    · simp only [Function.uncurry, norm_mul, norm_ew_imag, mul_one]
      rw [norm_exp_ofReal_mul_I, mul_one, mul_comm]
  calc ((2 * Real.pi) ^ 3 : ℝ) • hat (fun x => P x * f x) κ
      = ∫ x, ∫ μ, hat P μ * cexp ((-⟪x, μ⟫ : ℝ) * I) * f x * ew (cvec 0 (-κ)) x := by
        rw [hat, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [integral_mul_const, integral_mul_const, ← inversion_hat hP hP1 hPh x]
        simp only [Complex.real_smul]; ring
    _ = ∫ μ, ∫ x, hat P μ * cexp ((-⟪x, μ⟫ : ℝ) * I) * f x * ew (cvec 0 (-κ)) x :=
        integral_integral_swap hsw
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun μ => ?_)
        simp only
        rw [show hat f (κ - μ) = ∫ x, f x * ew (cvec 0 (-(κ - μ))) x from rfl, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ew_sub_freq]; ring

theorem norm_hat_mul_le {P f : R3 → ℂ} (hP : Continuous P) (hP1 : Integrable P)
    (hPh : Integrable (hat P)) (hf : Integrable f) (κ : R3) :
    ‖hat (fun x => P x * f x) κ‖ₑ ≤ ∫⁻ μ, ‖hat P μ‖ₑ * ‖hat f (κ - μ)‖ₑ := by
  have h := hat_mul hP hP1 hPh hf κ
  have h1 : ‖hat (fun x => P x * f x) κ‖ₑ ≤
      ‖((2 * Real.pi) ^ 3 : ℝ) • hat (fun x => P x * f x) κ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_smul]
    refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _) ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_le_pow₀ (by linarith [Real.pi_gt_three])
  rw [h] at h1
  refine h1.trans ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_)
  simp only [eNorm_mul]

/-! ### Absorbing the convolution -/

/-- The regularized weight `(1 + |κ|)ᵐ (1 + ε |κ|)^{-(m+4)}`, with `ε = 1 / (n + 1)`. -/
def wt (m n : ℕ) (κ : R3) : ℝ := (1 + ‖κ‖) ^ m / (1 + (1 / ((n : ℝ) + 1)) * ‖κ‖) ^ (m + 4)

theorem wt_nonneg (m n : ℕ) (κ : R3) : 0 ≤ wt m n κ := by unfold wt; positivity

theorem continuous_wt (m n : ℕ) : Continuous (wt m n) := by
  unfold wt
  exact Continuous.div (by fun_prop) (by fun_prop) fun κ => by positivity

theorem wt_add_le (m n : ℕ) (μ ν : R3) :
    wt m n (μ + ν) ≤ (1 + ‖μ‖) ^ (2 * m + 4) * wt m n ν := by
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have a1 : 1 + ‖μ + ν‖ ≤ (1 + ‖μ‖) * (1 + ‖ν‖) := by
    nlinarith [norm_add_le μ ν, norm_nonneg μ, norm_nonneg ν,
      mul_nonneg (norm_nonneg μ) (norm_nonneg ν)]
  have a2 : 1 + ε * ‖ν‖ ≤ (1 + ‖μ‖) * (1 + ε * ‖μ + ν‖) := by
    have h : ‖ν‖ ≤ ‖μ + ν‖ + ‖μ‖ := by
      calc ‖ν‖ = ‖(μ + ν) - μ‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h1 : ε * ‖ν‖ ≤ ε * ‖μ + ν‖ + ‖μ‖ := by nlinarith [norm_nonneg μ]
    nlinarith [mul_nonneg (norm_nonneg μ) (mul_nonneg hε.le (norm_nonneg (μ + ν)))]
  have b1 := pow_le_pow_left₀ (by positivity) a1 m
  have b2 := pow_le_pow_left₀ (by positivity) a2 (m + 4)
  rw [mul_pow] at b1 b2
  unfold wt
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1 + ‖μ + ν‖) ^ m * (1 + ε * ‖ν‖) ^ (m + 4)
      ≤ ((1 + ‖μ‖) ^ m * (1 + ‖ν‖) ^ m) *
        ((1 + ‖μ‖) ^ (m + 4) * (1 + ε * ‖μ + ν‖) ^ (m + 4)) := by gcongr
    _ = _ := by ring

theorem lintegral_wt_lt_top (m n : ℕ) : ∫⁻ κ, ENNReal.ofReal (wt m n κ) < ⊤ := by
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := (integrable_one_add_norm (E := R3) (μ := volume) (r := 4)
    (by simp; norm_num)).const_mul ((ε ^ (m + 4))⁻¹)
  have hi : Integrable (wt m n) := by
    refine h.mono' (continuous_wt m n).aestronglyMeasurable (Eventually.of_forall fun κ => ?_)
    have ht : 0 ≤ ‖κ‖ := norm_nonneg κ
    rw [Real.norm_of_nonneg (wt_nonneg m n κ), Real.rpow_neg (by positivity),
      show ((1 + ‖κ‖) ^ (4 : ℝ)) = (1 + ‖κ‖) ^ 4 by exact_mod_cast Real.rpow_natCast _ 4,
      ← mul_inv, wt, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (1 + ‖κ‖) ^ m * (ε ^ (m + 4) * (1 + ‖κ‖) ^ 4) = (ε * (1 + ‖κ‖)) ^ (m + 4) := by
          rw [mul_pow, pow_add (1 + ‖κ‖)]; ring
      _ ≤ _ := by gcongr; nlinarith
  exact hi.lintegral_lt_top

/-- **Absorption.** If `a` is bounded and `a ≤ 2 (p + p ⋆ a)`, with `p` small in the norm with
weight `(1 + |κ|)^{2m+4}`, then `a` is integrable with weight `(1 + |κ|)ᵐ`, with a bound. -/
theorem bootstrap (m : ℕ) {a p : R3 → ℝ≥0∞} (ha : Measurable a) (hp : Measurable p) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (haM : ∀ κ, a κ ≤ M)
    (h : ∀ κ, a κ ≤ 2 * (p κ + ∫⁻ μ, p μ * a (κ - μ)))
    (hs : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ ≤ 1 / 4) :
    ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * a κ ≤
      4 * ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ := by
  set Θ := ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ
  have hWm : ∀ n, Measurable fun κ => ENNReal.ofReal (wt m n κ) :=
    fun n => (continuous_wt m n).measurable.ennreal_ofReal
  have hVm : Measurable fun κ : R3 => ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) := by fun_prop
  -- the bound for each regularized weight
  have key : ∀ n, ∫⁻ κ, ENNReal.ofReal (wt m n κ) * a κ ≤ 4 * Θ := by
    intro n
    set A := ∫⁻ κ, ENNReal.ofReal (wt m n κ) * a κ
    have hA : A ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (lintegral_wt_lt_top m n).ne hM) ?_
      rw [← lintegral_mul_const _ (hWm n)]
      exact lintegral_mono fun κ => by gcongr; exact haM κ
    have hle : ∀ κ, ENNReal.ofReal (wt m n κ) * a κ ≤
        2 * (ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ) +
        2 * ∫⁻ μ, (ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4)) * p μ) *
          (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) := by
      intro κ
      have h1 : wt m n κ ≤ (1 + ‖κ‖) ^ (2 * m + 4) := by
        have := wt_add_le m n κ 0
        simpa [wt] using this
      calc ENNReal.ofReal (wt m n κ) * a κ
          ≤ ENNReal.ofReal (wt m n κ) * (2 * (p κ + ∫⁻ μ, p μ * a (κ - μ))) := by
            gcongr; exact h κ
        _ = 2 * (ENNReal.ofReal (wt m n κ) * p κ) +
            2 * ∫⁻ μ, ENNReal.ofReal (wt m n κ) * (p μ * a (κ - μ)) := by
            have hmm : Measurable fun μ => p μ * a (κ - μ) :=
              hp.mul (ha.comp (measurable_const.sub measurable_id))
            rw [lintegral_const_mul _ hmm]
            ring
        _ ≤ _ := by
            refine add_le_add (by gcongr) (mul_le_mul' le_rfl (lintegral_mono fun μ => ?_))
            have h2 := wt_add_le m n μ (κ - μ)
            rw [add_sub_cancel] at h2
            calc ENNReal.ofReal (wt m n κ) * (p μ * a (κ - μ))
                ≤ ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4) * wt m n (κ - μ)) *
                  (p μ * a (κ - μ)) := by gcongr
              _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
    have hconv : ∫⁻ κ, ∫⁻ μ, (ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4)) * p μ) *
        (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) = Θ * A := by
      rw [lintegral_lintegral_swap]
      · have : ∀ μ, ∫⁻ κ, (ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4)) * p μ) *
            (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) =
            (ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4)) * p μ) * A := fun μ => by
          have hmm : Measurable fun κ => ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ) :=
            ((hWm n).mul ha).comp (measurable_id.sub_const μ)
          rw [lintegral_const_mul _ hmm,
            lintegral_sub_right_eq_self (fun κ => ENNReal.ofReal (wt m n κ) * a κ) μ]
        simp only [this]
        exact lintegral_mul_const _ (hVm.mul hp)
      · exact (((hVm.mul hp).comp measurable_snd).mul
          (((hWm n).mul ha).comp (measurable_fst.sub measurable_snd))).aemeasurable
    have hfin : A ≤ 2 * Θ + 2 * (Θ * A) := by
      have h3 := lintegral_mono (μ := volume) hle
      have hmm : Measurable fun κ : R3 =>
          2 * (ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ) := (hVm.mul hp).const_mul 2
      have hmm2 : Measurable fun κ : R3 =>
          ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * p κ := hVm.mul hp
      rwa [lintegral_add_left hmm, lintegral_const_mul _ hmm2,
        lintegral_const_mul' _ _ (by simp), hconv] at h3
    have hΘ : Θ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hs
    clear_value A Θ
    lift A to NNReal using hA
    lift Θ to NNReal using hΘ
    have hs' : (Θ : ℝ) ≤ 1 / 4 := by
      have := ENNReal.toReal_mono (by simp) hs
      simpa using this
    have hf' : (A : ℝ) ≤ 2 * Θ + 2 * (Θ * A) := by exact_mod_cast hfin
    have : (A : ℝ) ≤ 4 * Θ := by nlinarith [A.coe_nonneg, Θ.coe_nonneg]
    exact_mod_cast this
  -- remove the regularization
  have hlim : ∀ κ : R3, Tendsto (fun n => ENNReal.ofReal (wt m n κ) * a κ) atTop
      (nhds (ENNReal.ofReal ((1 + ‖κ‖) ^ m) * a κ)) := fun κ => by
    have h1 : Tendsto (fun n : ℕ => wt m n κ) atTop (nhds ((1 + ‖κ‖) ^ m)) := by
      have h0 : Tendsto (fun n : ℕ => (1 + ‖κ‖) ^ m / (1 + (1 / ((n : ℝ) + 1)) * ‖κ‖) ^ (m + 4))
          atTop (nhds ((1 + ‖κ‖) ^ m / (1 + 0 * ‖κ‖) ^ (m + 4))) :=
        tendsto_const_nhds.div (((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).const_add
          _).pow _) (by simp)
      simpa [wt] using h0
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
      (Or.inr (ne_top_of_le_ne_top hM (haM κ)))
  calc ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * a κ
      = ∫⁻ κ, liminf (fun n => ENNReal.ofReal (wt m n κ) * a κ) atTop :=
        lintegral_congr fun κ => (hlim κ).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ κ, ENNReal.ofReal (wt m n κ) * a κ) atTop :=
        lintegral_liminf_le fun n => (hWm n).mul ha
    _ ≤ 4 * Θ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (key n)

/-! ### The gradient of the coordinates -/

/-- `∑ |P̂_ij|`. -/
def pHat (P : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) : ℝ≥0∞ :=
  ∑ i, ∑ j, ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ

theorem isWeakDivFree_const (l : Fin 3) :
    IsWeakDivFree fun i _ => if i = l then (1 : ℂ) else 0 := by
  intro φ hφ hφc
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have hd : Continuous fun x => fderiv ℝ φ x (𝐞 i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := φ) (v := 𝐞 i) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _))
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφc)
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  simp only [one_mul] at h
  rw [h]; simp

/-- **Regularity of the coordinates.** Let `P` be continuous and zero off the ball of radius `R`,
with `∫ (1 + |κ|)^{2m+4} ∑ |P̂_ij| ≤ 1/4`. If `div ((1 + P) (e_l + g)) = 0` on `ℝ³`, with
`g = ∇w ∈ L²` and `w`, `g` zero off the ball, then `∫ (1 + |κ|)ᵐ ∑ |ĝ_i|` is at most four times
that norm of `P`. -/
theorem lintegral_grad_le (m : ℕ) {R : ℝ} {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hPc : ∀ i j, Continuous fun x => P x i j)
    (hPs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → P x = 0) {l : Fin 3} {w : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hdiv : IsWeakDivFree fun i x =>
      ∑ j, ((1 + P x) i j : ℂ) * ((if j = l then 1 else 0) + g j x))
    (hs : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * pHat P κ ≤ 1 / 4) :
    ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ∑ i, ‖hat (g i) κ‖ₑ ≤
      4 * ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4)) * pHat P κ := by
  have hK : IsCompact (Metric.closedBall (0 : R3) R) := isCompact_closedBall _ _
  have hcs : ∀ {f : R3 → ℂ}, (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      HasCompactSupport f := fun hf => HasCompactSupport.intro hK hf
  have hPcc : ∀ i j, Continuous fun x => (P x i j : ℂ) :=
    fun i j => continuous_ofReal.comp (hPc i j)
  have hP0 : ∀ i j x, x ∉ Metric.closedBall (0 : R3) R → (P x i j : ℂ) = 0 :=
    fun i j x hx => by simp [hPs x hx]
  have hP1 : ∀ i j, Integrable fun x => (P x i j : ℂ) :=
    fun i j => (hPcc i j).integrable_of_hasCompactSupport (hcs (hP0 i j))
  have hg1 : ∀ i, Integrable (g i) := fun i => by
    have h1 : Integrable (g i) (volume.restrict (Metric.closedBall (0 : R3) R)) :=
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
        ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
      ((hg i).restrict _).integrable (by norm_num)
    exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra h; exact hx (hgs i x h)).1 h1
  have hPhm : ∀ i j, Measurable fun κ => ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ :=
    fun i j => (continuous_hat (hP1 i j)).measurable.eNorm
  have hpm : Measurable (pHat P) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hPhm i j
  have ham : Measurable fun κ => ∑ i, ‖hat (g i) κ‖ₑ :=
    Finset.measurable_fun_sum _ fun i _ => (continuous_hat (hg1 i)).measurable.eNorm
  have hPle : ∀ i j κ, ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ ≤ pHat P κ := fun i j κ =>
    (Finset.single_le_sum (f := fun j => ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have hPh : ∀ i j, Integrable (hat fun x => (P x i j : ℂ)) := fun i j => by
    refine ⟨(continuous_hat (hP1 i j)).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun κ => ?_) (hs.trans_lt (by simp))
    refine (hPle i j κ).trans (le_mul_of_one_le_left (zero_le) ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [norm_nonneg κ]))
  -- the source term
  set W : Fin 3 → R3 → ℂ := fun i x =>
    ∑ j, (P x i j : ℂ) * ((if j = l then 1 else 0) + g j x) with hW
  have hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0 := fun i x hx => by
    simp [hW, hPs x hx]
  have hPg : ∀ i j, Integrable fun x => (P x i j : ℂ) * g j x := fun i j => by
    obtain ⟨c, hc⟩ := (hcs (hP0 i j)).exists_bound_of_continuous (hPcc i j)
    exact (hg1 j).bdd_mul (hPcc i j).aestronglyMeasurable (Eventually.of_forall hc)
  have hWh : ∀ i κ, hat (W i) κ = ∑ j, ((if j = l then hat (fun x => (P x i j : ℂ)) κ else 0) +
      hat (fun x => (P x i j : ℂ) * g j x) κ) := fun i κ => by
    have hb : ∀ {f : R3 → ℂ}, Integrable f → Integrable fun x => f x * ew (cvec 0 (-κ)) x :=
      fun hf => (hf.norm.mono' (hf.aestronglyMeasurable.mul
        (contDiff_ew _).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => by
          simp only [norm_mul, norm_ew_imag, mul_one, le_refl]))
    have h1 : ∀ j, Integrable fun x =>
        (if j = l then (P x i j : ℂ) * ew (cvec 0 (-κ)) x else 0) := fun j => by
      split_ifs
      · exact hb (hP1 i j)
      · exact integrable_zero _ _ _
    calc hat (W i) κ = ∫ x, ∑ j, ((if j = l then (P x i j : ℂ) * ew (cvec 0 (-κ)) x else 0) +
          (P x i j : ℂ) * g j x * ew (cvec 0 (-κ)) x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hW, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = _ := by
          have h2 : ∀ j, Integrable fun x =>
              (if j = l then (P x i j : ℂ) * ew (cvec 0 (-κ)) x else 0) +
                (P x i j : ℂ) * g j x * ew (cvec 0 (-κ)) x := fun j => (h1 j).add (hb (hPg i j))
          rw [integral_finsetSum _ fun j _ => h2 j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_add (h1 j) (hb (hPg i j))]
          congr 1
          split_ifs
          · rfl
          · simp
  -- the equation without the constant part
  have hdiv' : IsWeakDivFree fun i x => g i x + W i x := by
    intro φ hφ hφc
    have h1 : ∑ i, ∫ x, (∑ j, ((1 + P x) i j : ℂ) * ((if j = l then 1 else 0) + g j x)) *
        fderiv ℝ φ x (𝐞 i) = 0 := hdiv φ hφ hφc
    have h2 : ∑ i, ∫ x, (if i = l then (1 : ℂ) else 0) * fderiv ℝ φ x (𝐞 i) = 0 :=
      isWeakDivFree_const l φ hφ hφc
    have hd : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdc : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) :=
      fun i => hφc.fderiv_apply (𝕜 := ℝ) _
    have i0 : ∀ i, Integrable fun x => (if i = l then (1 : ℂ) else 0) * fderiv ℝ φ x (𝐞 i) :=
      fun i => ((hd i).integrable_of_hasCompactSupport (hdc i)).const_mul _
    have iW : ∀ i, Integrable (W i) := fun i => by
      refine integrable_finsetSum _ fun j _ => ?_
      simp only [mul_add]
      exact ((hP1 i j).mul_const _).add (hPg i j)
    have i1 : ∀ i, Integrable fun x => (g i x + W i x) * fderiv ℝ φ x (𝐞 i) := fun i => by
      obtain ⟨c, hc⟩ := (hdc i).exists_bound_of_continuous (hd i)
      exact ((hg1 i).add (iW i)).mul_bdd (hd i).aestronglyMeasurable (Eventually.of_forall hc)
    have h3 : ∀ i x, ∑ j, ((1 + P x) i j : ℂ) * ((if j = l then 1 else 0) + g j x) =
        (if i = l then (1 : ℂ) else 0) + (g i x + W i x) := fun i x => by
      simp only [hW, Matrix.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib]
      simp [Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), add_assoc]
    have h4 : ∀ i, ∫ x, (∑ j, ((1 + P x) i j : ℂ) * ((if j = l then 1 else 0) + g j x)) *
        fderiv ℝ φ x (𝐞 i) = (∫ x, (if i = l then (1 : ℂ) else 0) * fderiv ℝ φ x (𝐞 i)) +
          ∫ x, (g i x + W i x) * fderiv ℝ φ x (𝐞 i) := fun i => by
      rw [← integral_add (i0 i) (i1 i)]
      simp only [h3, add_mul]
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, zero_add] at h1
    exact h1
  -- one frequency
  have hfreq : ∀ κ, ∑ i, ‖hat (g i) κ‖ ≤ 2 * ∑ i, ‖hat (W i) κ‖ := by
    intro κ
    set z := cvec 0 (-κ)
    have hzn : ∀ x, ‖ew z x‖ = 1 := norm_ew_imag (-κ)
    have hz : ∑ j, ‖z j‖ ^ 2 ≤ 1 * ‖∑ j, z j ^ 2‖ := by
      have h1 : ∑ j, z j ^ 2 = ((-‖κ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [z, cvec, Fin.sum_univ_three, PiLp.zero_apply, PiLp.neg_apply,
          Real.norm_eq_abs, sq_abs]
        push_cast
        linear_combination (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 : ℂ) * I_sq
      rw [sum_norm_sq_cvec, h1, norm_real]
      simp
    have hG : ∀ i, hat (g i) κ = z i * ∫ x, w x * ew z x :=
      fun i => coeff_grad hgrad hws hgs z i
    have hE := coeff_div (R := R) hdiv' (fun i x hx => by simp [hgs i x hx, hWs i x hx]) z
    have iW : ∀ i, Integrable fun x => W i x * ew z x := fun i => by
      have : Integrable (W i) := by
        refine integrable_finsetSum _ fun j _ => ?_
        simp only [mul_add]
        exact ((hP1 i j).mul_const _).add (hPg i j)
      exact this.norm.mono' (this.aestronglyMeasurable.mul
        (contDiff_ew _).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => by
          simp only [norm_mul, hzn, mul_one, le_refl])
    have iG : ∀ i, Integrable fun x => g i x * ew z x := fun i =>
      (hg1 i).norm.mono' ((hg1 i).aestronglyMeasurable.mul
        (contDiff_ew _).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => by
          simp only [norm_mul, hzn, mul_one, le_refl])
    have hmb := mode_bound (z := z) (W := fun i => hat (W i) κ) (c := ∫ x, w x * ew z x) hz (by
      rw [← hE]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hG i]
      simp only [add_mul]
      rw [integral_add (iG i) (iW i)]; rfl)
    simp only [← hG, one_pow, one_mul] at hmb
    have h3 : (∑ i, ‖hat (g i) κ‖) ^ 2 ≤ (2 * ∑ i, ‖hat (W i) κ‖) ^ 2 := by
      simp only [Fin.sum_univ_three] at hmb ⊢
      nlinarith [sq_nonneg (‖hat (g 0) κ‖ - ‖hat (g 1) κ‖),
        sq_nonneg (‖hat (g 0) κ‖ - ‖hat (g 2) κ‖), sq_nonneg (‖hat (g 1) κ‖ - ‖hat (g 2) κ‖),
        mul_nonneg (norm_nonneg (hat (W 0) κ)) (norm_nonneg (hat (W 1) κ)),
        mul_nonneg (norm_nonneg (hat (W 0) κ)) (norm_nonneg (hat (W 2) κ)),
        mul_nonneg (norm_nonneg (hat (W 1) κ)) (norm_nonneg (hat (W 2) κ)),
        sq_nonneg ‖hat (W 0) κ‖, sq_nonneg ‖hat (W 1) κ‖, sq_nonneg ‖hat (W 2) κ‖]
    exact le_of_sq_le_sq h3 (by positivity)
  refine bootstrap m ham hpm (M := ∑ i, ENNReal.ofReal (∫ x, ‖g i x‖)) (by simp)
    (fun κ => Finset.sum_le_sum fun i _ => ?_) (fun κ => ?_) hs
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_integral_le_integral_norm _).trans_eq ?_)
    simp only [norm_mul, norm_ew_imag, mul_one]
  · have h1 : ∑ i, ‖hat (g i) κ‖ₑ ≤ 2 * ∑ i, ‖hat (W i) κ‖ₑ := by
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hfreq κ)
    refine h1.trans ?_
    gcongr
    have h2 : ∀ i j, ‖(if j = l then hat (fun x => (P x i j : ℂ)) κ else 0) +
        hat (fun x => (P x i j : ℂ) * g j x) κ‖ₑ ≤ ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ +
        ∫⁻ μ, ‖hat (fun x => (P x i j : ℂ)) μ‖ₑ * ∑ k, ‖hat (g k) (κ - μ)‖ₑ := fun i j => by
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> simp
      · refine (norm_hat_mul_le (hPcc i j) (hP1 i j) (hPh i j) (hg1 j) κ).trans ?_
        refine lintegral_mono fun μ => ?_
        gcongr
        exact Finset.single_le_sum (f := fun k => ‖hat (g k) (κ - μ)‖ₑ) (fun _ _ => zero_le)
          (Finset.mem_univ j)
    have hmeas : ∀ i j, Measurable fun μ => ‖hat (fun x => (P x i j : ℂ)) μ‖ₑ *
        ∑ k, ‖hat (g k) (κ - μ)‖ₑ := fun i j =>
      (hPhm i j).mul (ham.comp (measurable_const.sub measurable_id))
    calc ∑ i, ‖hat (W i) κ‖ₑ ≤ ∑ i, ∑ j, (‖hat (fun x => (P x i j : ℂ)) κ‖ₑ +
          ∫⁻ μ, ‖hat (fun x => (P x i j : ℂ)) μ‖ₑ * ∑ k, ‖hat (g k) (κ - μ)‖ₑ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hWh]
          exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 i j)
      _ = _ := by
          simp only [Finset.sum_add_distrib, pHat, Finset.sum_mul]
          congr 1
          rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hmeas i j]
          exact Finset.sum_congr rfl fun i _ =>
            (lintegral_finsetSum _ fun j _ => hmeas i j).symm

end MathlibExt.Analysis.Scattering.NearConstantBootstrap3D
