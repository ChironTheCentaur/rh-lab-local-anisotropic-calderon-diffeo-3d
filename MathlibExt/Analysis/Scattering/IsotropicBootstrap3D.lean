/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D

/-!
# Regularity of the coordinates near a variable isotropic background

Let `g = ∇w`, with `w` compactly supported, solve

  `div (g + S + M g) = -(T + e · g)`

on `ℝ³`, where `M` is small and `S`, `T`, `e` are continuous with compact support. If the transforms
of `S`, `T`, `M`, `e` are integrable with the weight `(1 + |κ|)^{2m+4}`, then
`∫ (1 + |κ|)ᵐ |ĝ| dκ` is bounded by those of `S` and `T` and by `∫ |g|`.

## Route

As in `NearConstantBootstrap3D`, at each frequency `ĝ` is parallel to `κ`, so
`|ĝ| ≤ 2 (|Ŝ| + |(M g)^| + |κ|⁻¹ |T̂ + (e · g)^|)`. The term with `e` is not small, but for
`|κ| ≥ K` it carries the factor `1/K`, and for `|κ| ≤ K` one uses `|ĝ| ≤ ∫ |g|`. So
`a = |ĝ|` satisfies `a ≤ s + q ⋆ a` with `q` small, and the convolution is absorbed.

## Main results

* `bootstrap`: the absorption argument for `a ≤ s + q ⋆ a`.
* `lintegral_grad_le`: the bound for `g`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.IsotropicBootstrap3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantBootstrap3D hiding bootstrap lintegral_grad_le
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D (integrable_of_ball)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The weight `(1 + |κ|)^{2m+4}`. -/
def bigWt (m : ℕ) (κ : R3) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * m + 4))

theorem measurable_bigWt (m : ℕ) : Measurable (bigWt m) := by unfold bigWt; fun_prop

theorem one_le_bigWt (m : ℕ) (κ : R3) : 1 ≤ bigWt m κ := by
  rw [bigWt, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [norm_nonneg κ]))

theorem meas_mul {f g : R3 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x := hf.mul hg

theorem meas_add {f g : R3 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x + g x := hf.add hg

/-- If `a ≤ s + q ⋆ a` with `a` bounded and `∫ (1 + |κ|)^{2m+4} q ≤ 1/2`, then
`∫ (1 + |κ|)ᵐ a ≤ 2 ∫ (1 + |κ|)^{2m+4} s`. -/
theorem bootstrap (m : ℕ) {a s q : R3 → ℝ≥0∞} (ha : Measurable a) (hs : Measurable s)
    (hq : Measurable q) {M : ℝ≥0∞} (hM : M ≠ ⊤) (haM : ∀ κ, a κ ≤ M)
    (h : ∀ κ, a κ ≤ s κ + ∫⁻ μ, q μ * a (κ - μ)) (hq1 : ∫⁻ κ, bigWt m κ * q κ ≤ 1 / 2) :
    ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * a κ ≤ 2 * ∫⁻ κ, bigWt m κ * s κ := by
  set Θ := ∫⁻ κ, bigWt m κ * s κ
  set Q := ∫⁻ κ, bigWt m κ * q κ
  rcases eq_or_ne Θ ⊤ with hΘ | hΘ
  · rw [hΘ]; simp
  have hWm : ∀ n, Measurable fun κ => ENNReal.ofReal (wt m n κ) :=
    fun n => (continuous_wt m n).measurable.ennreal_ofReal
  have hVm := measurable_bigWt m
  -- the bound for each regularized weight
  have key : ∀ n, ∫⁻ κ, ENNReal.ofReal (wt m n κ) * a κ ≤ 2 * Θ := by
    intro n
    set A := ∫⁻ κ, ENNReal.ofReal (wt m n κ) * a κ
    have hA : A ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (lintegral_wt_lt_top m n).ne hM) ?_
      rw [← lintegral_mul_const _ (hWm n)]
      exact lintegral_mono fun κ => by gcongr; exact haM κ
    have hle : ∀ κ, ENNReal.ofReal (wt m n κ) * a κ ≤ bigWt m κ * s κ +
        ∫⁻ μ, (bigWt m μ * q μ) * (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) := by
      intro κ
      have h1 : wt m n κ ≤ (1 + ‖κ‖) ^ (2 * m + 4) := by
        have := wt_add_le m n κ 0
        simpa [wt] using this
      have hmm : Measurable fun μ => q μ * a (κ - μ) :=
        hq.mul (ha.comp (measurable_const.sub measurable_id))
      calc ENNReal.ofReal (wt m n κ) * a κ
          ≤ ENNReal.ofReal (wt m n κ) * (s κ + ∫⁻ μ, q μ * a (κ - μ)) := by gcongr; exact h κ
        _ = ENNReal.ofReal (wt m n κ) * s κ +
            ∫⁻ μ, ENNReal.ofReal (wt m n κ) * (q μ * a (κ - μ)) := by
            rw [lintegral_const_mul _ hmm, mul_add]
        _ ≤ _ := by
            refine add_le_add (by unfold bigWt; gcongr) (lintegral_mono fun μ => ?_)
            have h2 := wt_add_le m n μ (κ - μ)
            rw [add_sub_cancel] at h2
            calc ENNReal.ofReal (wt m n κ) * (q μ * a (κ - μ))
                ≤ ENNReal.ofReal ((1 + ‖μ‖) ^ (2 * m + 4) * wt m n (κ - μ)) *
                  (q μ * a (κ - μ)) := by gcongr
              _ = _ := by rw [ENNReal.ofReal_mul (by positivity), bigWt]; ring
    have hconv : ∫⁻ κ, ∫⁻ μ, (bigWt m μ * q μ) *
        (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) = Q * A := by
      rw [lintegral_lintegral_swap]
      · have : ∀ μ, ∫⁻ κ, (bigWt m μ * q μ) * (ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ)) =
            (bigWt m μ * q μ) * A := fun μ => by
          have hmm : Measurable fun κ => ENNReal.ofReal (wt m n (κ - μ)) * a (κ - μ) :=
            ((hWm n).mul ha).comp (measurable_id.sub_const μ)
          rw [lintegral_const_mul _ hmm,
            lintegral_sub_right_eq_self (fun κ => ENNReal.ofReal (wt m n κ) * a κ) μ]
        simp only [this]
        exact lintegral_mul_const _ (hVm.mul hq)
      · exact (((hVm.mul hq).comp measurable_snd).mul
          (((hWm n).mul ha).comp (measurable_fst.sub measurable_snd))).aemeasurable
    have hfin : A ≤ Θ + Q * A := by
      have h3 := lintegral_mono (μ := volume) hle
      rwa [lintegral_add_left (meas_mul hVm hs), hconv] at h3
    have hQ : Q ≠ ⊤ := ne_top_of_le_ne_top (by simp) hq1
    clear_value A Θ Q
    lift A to NNReal using hA
    lift Θ to NNReal using hΘ
    lift Q to NNReal using hQ
    have hs' : (Q : ℝ) ≤ 1 / 2 := by
      have := ENNReal.toReal_mono (by simp) hq1
      simpa using this
    have hf' : (A : ℝ) ≤ Θ + Q * A := by exact_mod_cast hfin
    have : (A : ℝ) ≤ 2 * Θ := by nlinarith [A.coe_nonneg, Θ.coe_nonneg]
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
    _ ≤ 2 * Θ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (key n)

/-! ### Functions with integrable weighted transform -/

/-- `f` is continuous, zero off the ball of radius `R`, and `∫ (1 + |κ|)^{2m+4} |f̂| ≤ θ`. -/
structure Nice (m : ℕ) (R : ℝ) (θ : ℝ≥0∞) (f : R3 → ℂ) : Prop where
  cont : Continuous f
  zero_off : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0
  hat_le : ∫⁻ κ, bigWt m κ * ‖hat f κ‖ₑ ≤ θ

namespace Nice

variable {m : ℕ} {R : ℝ} {θ : ℝ≥0∞} {f g : R3 → ℂ}

theorem integrable (hf : Nice m R θ f) : Integrable f :=
  hf.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) hf.zero_off)

theorem measurable (hf : Nice m R θ f) : Measurable fun κ => ‖hat f κ‖ₑ :=
  (continuous_hat hf.integrable).measurable.eNorm

theorem integrable_hat (hf : Nice m R θ f) (hθ : θ ≠ ⊤) : Integrable (hat f) := by
  refine ⟨(continuous_hat hf.integrable).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun κ => ?_) (hf.hat_le.trans_lt hθ.lt_top)
  exact le_mul_of_one_le_left zero_le (one_le_bigWt m κ)

theorem integrable_mul (hf : Nice m R θ f) (hg : Integrable g) : Integrable fun x => f x * g x := by
  obtain ⟨c, hc⟩ := (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R)
    hf.zero_off).exists_bound_of_continuous hf.cont
  exact hg.bdd_mul hf.cont.aestronglyMeasurable (Eventually.of_forall hc)

end Nice

/-! ### The gradient -/

theorem integrable_mul_ew {f : R3 → ℂ} (hf : Integrable f) (κ : R3) :
    Integrable fun x => f x * ew (cvec 0 (-κ)) x :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul (contDiff_ew _).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp only [norm_mul, norm_ew_imag, mul_one, le_refl])

theorem hat_add {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (κ : R3) :
    hat (fun x => f x + g x) κ = hat f κ + hat g κ := by
  simp only [hat, add_mul]
  exact integral_add (integrable_mul_ew hf κ) (integrable_mul_ew hg κ)

theorem hat_sum {f : Fin 3 → R3 → ℂ} (hf : ∀ j, Integrable (f j)) (κ : R3) :
    hat (fun x => ∑ j, f j x) κ = ∑ j, hat (f j) κ := by
  simp only [hat, Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => integrable_mul_ew (hf j) κ

/-- The weak equation `div F = -t` at one frequency. -/
theorem coeff_div_rhs {F : Fin 3 → R3 → ℂ} {t : R3 → ℂ} {R : ℝ}
    (h : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = ∫ x, t x * φ x)
    (hF : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0)
    (ht : ∀ x, x ∉ Metric.closedBall (0 : R3) R → t x = 0) (z : Fin 3 → ℂ) :
    ∑ i, z i * ∫ x, F i x * ew z x = -∫ x, t x * ew z x := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_ew z R
  have hh := h φ h1 h2
  have e : ∀ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = -(z i * ∫ x, F i x * ew z x) := fun i => by
    rw [← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp only [(h3 x hx).2 i]; ring
    · simp [hF i x hx]
  have e2 : ∫ x, t x * φ x = ∫ x, t x * ew z x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [(h3 x hx).1]
      · simp [ht x hx])
  simp only [e, Finset.sum_neg_distrib, e2] at hh
  rw [← hh, neg_neg]

/-- Algebra at one frequency: `ĝ = c z`, `z·(ĝ + W) = -t`, `|z| = |κ| ≥ K`. -/
theorem mode_le {κ : R3} {W : Fin 3 → ℂ} {c t : ℂ} {K : ℝ} (hK : 0 < K) (hκ : K ≤ ‖κ‖)
    (h : ∑ j, cvec 0 (-κ) j * (cvec 0 (-κ) j * c + W j) = -t) :
    ∑ j, ‖cvec 0 (-κ) j * c‖ ≤ 2 * ∑ j, ‖W j‖ + 2 / K * ‖t‖ := by
  set z := cvec 0 (-κ)
  have hκ0 : 0 < ‖κ‖ := hK.trans_le hκ
  have hz2 : ∑ j, ‖z j‖ ^ 2 = ‖κ‖ ^ 2 := by rw [sum_norm_sq_cvec]; simp
  have hz1 : ∀ j, ‖z j‖ ≤ ‖κ‖ := fun j => by
    refine le_of_sq_le_sq ?_ hκ0.le
    rw [← hz2]
    exact Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hzz : ‖∑ j, z j ^ 2‖ = ‖κ‖ ^ 2 := by
    rw [sum_sq_cvec]; simp
  have h1 : (∑ j, z j ^ 2) * c = -(t + ∑ j, z j * W j) := by
    rw [Finset.sum_mul, neg_add, ← h, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ‖κ‖ ^ 2 * ‖c‖ ≤ ‖t‖ + ‖κ‖ * ∑ j, ‖W j‖ := by
    rw [← hzz, ← norm_mul, h1, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [norm_mul]; gcongr; exact hz1 j
  have h3 : ‖κ‖ * ‖c‖ ≤ ‖t‖ / K + ∑ j, ‖W j‖ := by
    have h4 : ‖κ‖ * ‖c‖ ≤ ‖t‖ / ‖κ‖ + ∑ j, ‖W j‖ := by
      refine le_of_mul_le_mul_left ?_ hκ0
      calc ‖κ‖ * (‖κ‖ * ‖c‖) = ‖κ‖ ^ 2 * ‖c‖ := by ring
        _ ≤ _ := h2
        _ = _ := by field_simp
    refine h4.trans (add_le_add ?_ le_rfl)
    gcongr
  have h5 : ∑ j, ‖z j‖ ≤ 2 * ‖κ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← hz2]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖), sq_nonneg (‖z 1‖ - ‖z 2‖),
      sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]
  calc ∑ j, ‖z j * c‖ = (∑ j, ‖z j‖) * ‖c‖ := by simp only [norm_mul, Finset.sum_mul]
    _ ≤ 2 * ‖κ‖ * ‖c‖ := by gcongr
    _ = 2 * (‖κ‖ * ‖c‖) := by ring
    _ ≤ 2 * (‖t‖ / K + ∑ j, ‖W j‖) := by gcongr
    _ = _ := by ring

/-- **Regularity of the coordinates near a variable background.** If `g = ∇w`, zero off a ball,
solves `div (g + S + M g) = -(T + e · g)`, and the weighted transforms of `M` and `e / K` are small,
then `∫ (1 + |κ|)ᵐ ∑ |ĝ_i|` is bounded by those of `S` and `T` and by `∫ |g|`. -/
theorem lintegral_grad_le (m : ℕ) {R K : ℝ} (hK : 1 ≤ K) {θ μ η : ℝ≥0∞} (hμ : μ ≠ ⊤) (hη : η ≠ ⊤)
    {S e : Fin 3 → R3 → ℂ} {T : R3 → ℂ} {M : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i, Nice m R θ (S i))
    (hT : Nice m R θ T) (hM : ∀ i j, Nice m R μ (M i j)) (he : ∀ j, Nice m R η (e j))
    {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hdiv : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, (g i x + (S i x + ∑ j, M i j x * g j x)) * fderiv ℝ φ x (𝐞 i) =
        ∫ x, (T x + ∑ j, e j x * g j x) * φ x)
    (hs : 18 * μ + ENNReal.ofReal (2 / K) * (3 * η) ≤ 1 / 2) :
    ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ∑ i, ‖hat (g i) κ‖ₑ ≤
      16 * θ + 2 * ((∫⁻ κ in Metric.closedBall (0 : R3) K, bigWt m κ) *
        ∑ i, ENNReal.ofReal (∫ x, ‖g i x‖)) := by
  have hK0 : 0 < K := by linarith
  have hg1 : ∀ i, Integrable (g i) := fun i => integrable_of_ball (hg i) (hgs i)
  set a : R3 → ℝ≥0∞ := fun κ => ∑ i, ‖hat (g i) κ‖ₑ
  have ham : Measurable a :=
    Finset.measurable_fun_sum _ fun i _ => (continuous_hat (hg1 i)).measurable.eNorm
  set N := ∑ i, ENNReal.ofReal (∫ x, ‖g i x‖)
  have haN : ∀ κ, a κ ≤ N := fun κ => Finset.sum_le_sum fun i _ => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_integral_le_integral_norm _).trans_eq ?_)
    simp only [norm_mul, norm_ew_imag, mul_one]
  set q : R3 → ℝ≥0∞ := fun κ => 2 * (∑ i, ∑ j, ‖hat (M i j) κ‖ₑ) +
    ENNReal.ofReal (2 / K) * ∑ j, ‖hat (e j) κ‖ₑ
  set s : R3 → ℝ≥0∞ := fun κ => 2 * ((∑ i, ‖hat (S i) κ‖ₑ) + ‖hat T κ‖ₑ) +
    (Metric.closedBall (0 : R3) K).indicator (fun _ => N) κ
  have hMm : Measurable fun κ => ∑ i, ∑ j, ‖hat (M i j) κ‖ₑ :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (hM i j).measurable
  have hem : Measurable fun κ => ∑ j, ‖hat (e j) κ‖ₑ :=
    Finset.measurable_fun_sum _ fun j _ => (he j).measurable
  have hSm : Measurable fun κ => ∑ i, ‖hat (S i) κ‖ₑ :=
    Finset.measurable_fun_sum _ fun j _ => (hS j).measurable
  have hqm : Measurable q := (hMm.const_mul 2).add (hem.const_mul _)
  have him : Measurable ((Metric.closedBall (0 : R3) K).indicator fun _ => N) :=
    measurable_const.indicator measurableSet_closedBall
  have hsm : Measurable s := ((hSm.add hT.measurable).const_mul 2).add him
  have hB := measurable_bigWt m
  -- the convolution terms
  have hconv : ∀ {f : R3 → ℂ} {θ' : ℝ≥0∞}, θ' ≠ ⊤ → Nice m R θ' f → ∀ j κ,
      ‖hat (fun x => f x * g j x) κ‖ₑ ≤ ∫⁻ μ, ‖hat f μ‖ₑ * a (κ - μ) := by
    intro f θ' hθ' hf j κ
    refine (norm_hat_mul_le hf.cont hf.integrable (hf.integrable_hat hθ') (hg1 j) κ).trans ?_
    refine lintegral_mono fun μ => ?_
    gcongr
    exact Finset.single_le_sum (f := fun k => ‖hat (g k) (κ - μ)‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ j)
  have hshift : ∀ κ, Measurable fun μ => a (κ - μ) := fun κ =>
    ham.comp (measurable_const.sub measurable_id)
  -- the equation at one frequency
  have hMg : ∀ i j, Integrable fun x => M i j x * g j x := fun i j =>
    (hM i j).integrable_mul (hg1 j)
  have heg : ∀ j, Integrable fun x => e j x * g j x := fun j => (he j).integrable_mul (hg1 j)
  set W : Fin 3 → R3 → ℂ := fun i x => S i x + ∑ j, M i j x * g j x
  set t : R3 → ℂ := fun x => T x + ∑ j, e j x * g j x
  have hWi : ∀ i, Integrable (W i) := fun i =>
    (hS i).integrable.add (integrable_finsetSum _ fun j _ => hMg i j)
  have hWh : ∀ i κ, hat (W i) κ = hat (S i) κ + ∑ j, hat (fun x => M i j x * g j x) κ :=
    fun i κ => by
      rw [hat_add (hS i).integrable (integrable_finsetSum _ fun j _ => hMg i j), hat_sum (hMg i)]
  have hth : ∀ κ, hat t κ = hat T κ + ∑ j, hat (fun x => e j x * g j x) κ := fun κ => by
    rw [hat_add hT.integrable (integrable_finsetSum _ fun j _ => heg j), hat_sum heg]
  have hfreq : ∀ κ, K ≤ ‖κ‖ →
      ∑ i, ‖hat (g i) κ‖ ≤ 2 * ∑ i, ‖hat (W i) κ‖ + 2 / K * ‖hat t κ‖ := by
    intro κ hκ
    have hG : ∀ i, hat (g i) κ = cvec 0 (-κ) i * ∫ x, w x * ew (cvec 0 (-κ)) x :=
      fun i => coeff_grad hgrad hws hgs _ i
    have hE := coeff_div_rhs (R := R) hdiv (fun i x hx => by
      simp [hgs _ x hx, (hS i).zero_off x hx]) (fun x hx => by
      simp [hgs _ x hx, hT.zero_off x hx]) (cvec 0 (-κ))
    have h := mode_le (W := fun i => hat (W i) κ) (c := ∫ x, w x * ew (cvec 0 (-κ)) x)
      (t := hat t κ) hK0 hκ (by
        change _ = -∫ x, t x * ew (cvec 0 (-κ)) x
        rw [← hE]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hG i, ← hat_add (hg1 i) (hWi i)]; rfl)
    simpa only [← hG] using h
  have hpt : ∀ κ, a κ ≤ s κ + ∫⁻ μ, q μ * a (κ - μ) := by
    intro κ
    by_cases hκ : κ ∈ Metric.closedBall (0 : R3) K
    · refine (haN κ).trans (le_add_right (le_add_left ?_))
      rw [indicator_of_mem hκ]
    · have hκ' : K ≤ ‖κ‖ := by
        rw [mem_closedBall_zero_iff] at hκ; exact (not_le.1 hκ).le
      have h1 : a κ ≤ 2 * (∑ i, ‖hat (W i) κ‖ₑ) + ENNReal.ofReal (2 / K) * ‖hat t κ‖ₑ := by
        simp only [a, ← ofReal_norm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
          ← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hfreq κ hκ')
      have h2 : ∑ i, ‖hat (W i) κ‖ₑ ≤ (∑ i, ‖hat (S i) κ‖ₑ) +
          ∫⁻ μ, (∑ i, ∑ j, ‖hat (M i j) μ‖ₑ) * a (κ - μ) := by
        simp only [Finset.sum_mul]
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
          meas_mul (hM i j).measurable (hshift κ), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => meas_mul (hM i j).measurable (hshift κ), hWh]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl ((eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hconv hμ (hM i j) j κ)))
      have h3 : ‖hat t κ‖ₑ ≤ ‖hat T κ‖ₑ + ∫⁻ μ, (∑ j, ‖hat (e j) μ‖ₑ) * a (κ - μ) := by
        simp only [Finset.sum_mul]
        rw [lintegral_finsetSum _ fun j _ => meas_mul (he j).measurable (hshift κ), hth]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl ((eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hconv hη (he j) j κ)))
      have h4 : ∫⁻ μ, q μ * a (κ - μ) = 2 * (∫⁻ μ, (∑ i, ∑ j, ‖hat (M i j) μ‖ₑ) * a (κ - μ)) +
          ENNReal.ofReal (2 / K) * ∫⁻ μ, (∑ j, ‖hat (e j) μ‖ₑ) * a (κ - μ) := by
        rw [← lintegral_const_mul _ (meas_mul hMm (hshift κ)),
          ← lintegral_const_mul _ (meas_mul hem (hshift κ)),
          ← lintegral_add_left ((meas_mul hMm (hshift κ)).const_mul _)]
        exact lintegral_congr fun μ => by simp only [q]; ring
      have h5 : ENNReal.ofReal (2 / K) ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        exact ENNReal.ofReal_le_ofReal (div_le_self (by norm_num) hK)
      rw [h4]
      simp only [s, indicator_of_notMem hκ, add_zero]
      calc a κ ≤ _ := h1
        _ ≤ 2 * ((∑ i, ‖hat (S i) κ‖ₑ) + ∫⁻ μ, (∑ i, ∑ j, ‖hat (M i j) μ‖ₑ) * a (κ - μ)) +
            ENNReal.ofReal (2 / K) * (‖hat T κ‖ₑ + ∫⁻ μ, (∑ j, ‖hat (e j) μ‖ₑ) * a (κ - μ)) := by
            gcongr
        _ = 2 * (∑ i, ‖hat (S i) κ‖ₑ) + ENNReal.ofReal (2 / K) * ‖hat T κ‖ₑ +
            (2 * (∫⁻ μ, (∑ i, ∑ j, ‖hat (M i j) μ‖ₑ) * a (κ - μ)) +
              ENNReal.ofReal (2 / K) * ∫⁻ μ, (∑ j, ‖hat (e j) μ‖ₑ) * a (κ - μ)) := by ring
        _ ≤ _ := by
            rw [mul_add 2 (∑ i, ‖hat (S i) κ‖ₑ)]
            gcongr
  have hNtop : N ≠ ⊤ := by simp [N]
  refine (bootstrap m ham hsm hqm hNtop haN hpt ?_).trans ?_
  · -- the kernel is small
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add (mul_le_mul' (le_refl (2 : ℝ≥0∞))
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum
        fun j (_ : j ∈ Finset.univ) => (hM i j).hat_le)) (mul_le_mul' (le_refl (ENNReal.ofReal
        (2 / K))) (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (he j).hat_le)))
          (le_trans (le_of_eq ?_) hs))
    · simp only [← lintegral_finsetSum _ fun j _ => meas_mul hB (hM _ j).measurable,
        ← lintegral_finsetSum _ fun j _ => meas_mul hB (he j).measurable]
      rw [← lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        meas_mul hB (hM i j).measurable]
      simp only [← Finset.mul_sum]
      rw [← lintegral_const_mul _ (meas_mul hB hMm), ← lintegral_const_mul _ (meas_mul hB hem),
        ← lintegral_add_left ((meas_mul hB hMm).const_mul _)]
      exact lintegral_congr fun μ => by simp only [q]; ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  · have h1 : ∫⁻ κ, bigWt m κ * s κ = 2 * ((∑ i, ∫⁻ κ, bigWt m κ * ‖hat (S i) κ‖ₑ) +
        ∫⁻ κ, bigWt m κ * ‖hat T κ‖ₑ) + (∫⁻ κ in Metric.closedBall (0 : R3) K, bigWt m κ) * N := by
      rw [← lintegral_finsetSum _ fun i _ => meas_mul hB (hS i).measurable]
      simp only [← Finset.mul_sum]
      rw [← lintegral_add_left (meas_mul hB hSm), ← lintegral_const_mul _
        (meas_add (meas_mul hB hSm) (meas_mul hB hT.measurable)), ← lintegral_mul_const _ hB,
        ← lintegral_indicator measurableSet_closedBall, ← lintegral_add_left
          ((meas_add (meas_mul hB hSm) (meas_mul hB hT.measurable)).const_mul _)]
      refine lintegral_congr fun κ => ?_
      by_cases hκ : κ ∈ Metric.closedBall (0 : R3) K
      · simp only [s, indicator_of_mem hκ]; ring
      · simp only [s, indicator_of_notMem hκ]; ring
    rw [h1]
    calc _ ≤ 2 * (2 * ((∑ _i : Fin 3, θ) + θ) +
          (∫⁻ κ in Metric.closedBall (0 : R3) K, bigWt m κ) * N) := by
          gcongr
          · exact (hS _).hat_le
          · exact hT.hat_le
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

end MathlibExt.Analysis.Scattering.IsotropicBootstrap3D
