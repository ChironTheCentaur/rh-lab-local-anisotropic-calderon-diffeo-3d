/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D

/-!
# Interior smoothness for `Δu = ∑ β_i ∂_i u` on `ℝ³`

A `C²` function that solves `Δu = ∑ β_i ∂_i u` on a ball, with `β_i` smooth, agrees with a smooth
function near every smaller closed ball.

## Route

For a cut-off `χ` supported in the ball, `Δ(χ u) = ∑ ∂_i (p_i u) + r u` with `p_i` and `r` smooth
and supported where `χ` is. So `p_i` and `r` are again cut-offs, and the Fourier transform of `χ u`
gains one power of decay from those of `p_i u` and `r u`. Induction gives decay of every order.

## Main results

* `decay_all`: the transform of `χ u` decays faster than every power.
* `contDiff_cutoff_mul`: `χ u` is smooth.
* `exists_smooth_eq`: a smooth function equal to `u` on a smaller ball.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff Topology FourierTransform

namespace MathlibExt.Analysis.Scattering.EllipticSmoothness3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
/-- The standard basis vector `eᵢ`. -/
local notation "𝐞" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-- The partial derivative `∂ᵢ f`. -/
def dd (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (𝐞 i)

theorem contDiff_dd {n m : ℕ∞} (h : m + 1 ≤ n) {f : R3 → ℂ} (hf : ContDiff ℝ n f) (i : Fin 3) :
    ContDiff ℝ m (dd i f) :=
  (hf.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply contDiff_const

theorem dd_mul {f g : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : dd i (fun y => f y * g y) x = dd i f x * g x + f x * dd i g x := by
  simp only [dd]
  rw [fderiv_fun_mul hf hg]
  simp; ring

theorem dd_add {f g : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : dd i (fun y => f y + g y) x = dd i f x + dd i g x := by
  simp only [dd]
  rw [fderiv_fun_add hf hg]; rfl

theorem tsupport_dd (i : Fin 3) (f : R3 → ℂ) : tsupport (dd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

/-! ### Transforms -/

/-- The transform of a derivative. -/
theorem hat_dd {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 3) (κ : R3) :
    hat (dd i f) κ = cvec 0 (-κ) i * hat f κ := by
  set z := cvec 0 (-κ)
  have he := (contDiff_ew z).of_le (n := ∞) (m := 1) (by simp)
  have hd : Continuous (dd i f) := (contDiff_dd (n := 1) (m := 0) (by simp) hf i).continuous
  have hdc : HasCompactSupport (dd i f) := hc.fderiv_apply (𝕜 := ℝ) _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
    (f := ew z) (g := f) (v := EuclideanSpace.single i (1 : ℝ))
    ((((he.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((he.continuous.mul hd).integrable_of_hasCompactSupport hdc.mul_left)
    ((he.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => he.differentiable (by norm_num) x) (fun x _ => hf.differentiable (by norm_num) x)
  rw [hat, hat]
  have e1 : ∫ x, dd i f x * ew z x = ∫ x, ew z x * fderiv ℝ f x (𝐞 i) :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, h, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fderiv_ew]
  ring

/-- Decay of order `m` of the transform. -/
def Decays (m : ℕ) (f : R3 → ℂ) : Prop := ∃ C : ℝ, ∀ κ, (1 + ‖κ‖) ^ m * ‖hat f κ‖ ≤ C

theorem norm_ew_real (κ x : R3) : ‖ew (cvec 0 (-κ)) x‖ = 1 := by
  rw [ew_eq]; exact norm_exp_ofReal_mul_I _

theorem decays_zero (f : R3 → ℂ) : Decays 0 f := ⟨∫ x, ‖f x‖, fun κ => by
  rw [pow_zero, one_mul]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_ew_real, mul_one]⟩

/-- The transform of `f` in terms of those of `F_i` and `g`, for `Δf = ∑ ∂_i F_i + g`. -/
theorem Decays.step {m : ℕ} {f g : R3 → ℂ} {F : Fin 3 → R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hF : ∀ i, ContDiff ℝ 1 (F i)) (hFc : ∀ i, HasCompactSupport (F i))
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (h : ∀ x, ∑ i, dd i (dd i f) x = ∑ i, dd i (F i) x + g x)
    (df : Decays m f) (dF : ∀ i, Decays m (F i)) (dg : Decays m g) : Decays (m + 1) f := by
  obtain ⟨C, hC⟩ := df
  choose B hB using dF
  obtain ⟨G, hG⟩ := dg
  refine ⟨2 * (C + ∑ i, B i + G), fun κ => ?_⟩
  set z := cvec 0 (-κ)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ∀ i, ContDiff ℝ 1 (dd i f) := fun i =>
    contDiff_dd (n := 2) (m := 1) (by norm_num) hf i
  have hdfc : ∀ i, HasCompactSupport (dd i f) := fun i => hfc.fderiv_apply (𝕜 := ℝ) _
  have i1 : ∀ i, Integrable fun x => dd i (dd i f) x * ew z x := fun i =>
    ((contDiff_dd (n := 1) (m := 0) (by simp) (hdf i) i).continuous.mul
      (contDiff_ew z).continuous).integrable_of_hasCompactSupport
      ((hdfc i).fderiv_apply (𝕜 := ℝ) _).mul_right
  have i2 : ∀ i, Integrable fun x => dd i (F i) x * ew z x := fun i =>
    ((contDiff_dd (n := 1) (m := 0) (by simp) (hF i) i).continuous.mul
      (contDiff_ew z).continuous).integrable_of_hasCompactSupport
      ((hFc i).fderiv_apply (𝕜 := ℝ) _).mul_right
  have i3 : Integrable fun x => g x * ew z x :=
    (hg.mul (contDiff_ew z).continuous).integrable_of_hasCompactSupport hgc.mul_right
  have key : (∑ i, z i ^ 2) * hat f κ = ∑ i, z i * hat (F i) κ + hat g κ := by
    have h1 : ∑ i, hat (dd i (dd i f)) κ = ∑ i, hat (dd i (F i)) κ + hat g κ := by
      simp only [hat]
      rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i2 i,
        ← integral_add (integrable_finsetSum _ fun i _ => i2 i) i3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [← Finset.sum_mul, ← add_mul, h x]
    simp only [hat_dd (hdf _) (hdfc _), hat_dd hf1 hfc, hat_dd (hF _) (hFc _)] at h1
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz2 : ‖∑ j, z j ^ 2‖ = ‖κ‖ ^ 2 := by rw [sum_sq_cvec]; simp
  have hz1 : ∀ j, ‖z j‖ ≤ ‖κ‖ := fun j => by
    have h := Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    refine le_of_sq_le_sq (h.trans_eq ?_) (norm_nonneg _)
    rw [sum_norm_sq_cvec]; simp
  have k0 := norm_nonneg κ
  have h2 : ‖κ‖ ^ 2 * ‖hat f κ‖ ≤ ‖κ‖ * ∑ i, ‖hat (F i) κ‖ + ‖hat g κ‖ := by
    rw [← hz2, ← norm_mul, key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) le_rfl)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [norm_mul]; gcongr; exact hz1 j
  set a := ‖hat f κ‖
  set b := ∑ i, ‖hat (F i) κ‖
  set c := ‖hat g κ‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have h3 : (1 + ‖κ‖) * a ≤ 2 * (a + b + c) := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + ‖κ‖)
    nlinarith [mul_nonneg k0 ha, mul_nonneg k0 hb, mul_nonneg k0 hc, sq_nonneg (1 - ‖κ‖)]
  have h4 : (1 + ‖κ‖) ^ m * b ≤ ∑ i, B i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hB i κ
  have hp : 0 ≤ (1 + ‖κ‖) ^ m := by positivity
  calc (1 + ‖κ‖) ^ (m + 1) * a = (1 + ‖κ‖) ^ m * ((1 + ‖κ‖) * a) := by ring
    _ ≤ (1 + ‖κ‖) ^ m * (2 * (a + b + c)) := by gcongr
    _ = 2 * ((1 + ‖κ‖) ^ m * a + (1 + ‖κ‖) ^ m * b + (1 + ‖κ‖) ^ m * c) := by ring
    _ ≤ _ := by linarith [hC κ, hG κ]

/-- Decay of every order gives smoothness. -/
theorem contDiff_of_decays {f : R3 → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h : ∀ m, Decays m f) : ContDiff ℝ ∞ f := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hF : ∀ ξ, 𝓕 f ξ = hat f ((2 * Real.pi) • (-ξ)) := fun ξ => by rw [hat_two_pi, neg_neg]
  have hFc : Continuous (𝓕 f) := by
    rw [show 𝓕 f = fun ξ => hat f ((2 * Real.pi) • (-ξ)) from funext hF]
    have := continuous_hat hfi
    fun_prop
  have hint : ∀ n : ℕ, Integrable fun ξ => ‖ξ‖ ^ n * ‖𝓕 f ξ‖ := fun n => by
    obtain ⟨C, hC⟩ := h (n + 4)
    have hdom : Integrable fun ξ : R3 => C * (1 + ‖ξ‖) ^ (-(4 : ℝ)) :=
      (integrable_one_add_norm (by simp; norm_num)).const_mul C
    refine hdom.mono' (by fun_prop : Continuous fun ξ => ‖ξ‖ ^ n * ‖𝓕 f ξ‖).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    have h1 := hC ((2 * Real.pi) • (-ξ))
    rw [← hF, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 1 + ‖ξ‖ ≤ 1 + 2 * Real.pi * ‖ξ‖ := by
      have := Real.pi_gt_three
      nlinarith [norm_nonneg ξ]
    have h0 : 0 < 1 + ‖ξ‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h0.le,
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc ‖ξ‖ ^ n * ‖𝓕 f ξ‖ * (1 + ‖ξ‖) ^ 4 ≤ (1 + ‖ξ‖) ^ n * ‖𝓕 f ξ‖ * (1 + ‖ξ‖) ^ 4 := by
          gcongr; linarith
      _ = (1 + ‖ξ‖) ^ (n + 4) * ‖𝓕 f ξ‖ := by ring
      _ ≤ (1 + 2 * Real.pi * ‖ξ‖) ^ (n + 4) * ‖𝓕 f ξ‖ := by gcongr
      _ ≤ C := h1
  have hFi : Integrable (𝓕 f) := by
    have := hint 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff hFc.aestronglyMeasurable).1 this
  have hinv := hf.fourierInv_fourier_eq hfi hFi
  rw [← hinv]
  have h2 : ContDiff ℝ ∞ (𝓕 (𝓕 f)) := Real.contDiff_fourier fun n _ => hint n
  have h3 : 𝓕⁻ (𝓕 f) = fun x => 𝓕 (𝓕 f) (-x) := by
    funext x; rw [Real.fourierInv_eq_fourier_neg]
  rw [h3]
  exact h2.comp contDiff_neg

/-! ### Cut-offs of a solution -/

section Solution

variable {R' : ℝ} {u : R3 → ℂ} {β : Fin 3 → R3 → ℂ}

/-- The equation of `χ u`. -/
theorem laplace_cutoff (hu : ContDiff ℝ 2 u) (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (h : ∀ x ∈ Metric.ball (0 : R3) R', ∑ i, dd i (dd i u) x = ∑ i, β i x * dd i u x)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Metric.ball (0 : R3) R') (x : R3) :
    ∑ i, dd i (dd i fun y => χ y * u y) x =
      ∑ i, dd i (fun y => (2 * dd i χ y + χ y * β i y) * u y) x +
        (-∑ i, dd i (dd i χ) x - ∑ i, dd i (fun y => χ y * β i y) x) * u x := by
  have du : Differentiable ℝ u := hu.differentiable (by norm_num)
  have dχ : Differentiable ℝ χ := hχ.differentiable (by simp)
  have ddu : ∀ i, Differentiable ℝ (dd i u) := fun i =>
    (contDiff_dd (n := 2) (m := 1) (by norm_num) hu i).differentiable (by norm_num)
  have ddχ : ∀ i, Differentiable ℝ (dd i χ) := fun i =>
    (contDiff_dd (n := ⊤) (m := ⊤) (by simp) hχ i).differentiable (by simp)
  have dχβ : ∀ i, Differentiable ℝ fun y => χ y * β i y := fun i =>
    (hχ.mul (hβ i)).differentiable (by simp)
  have hz : χ x * (∑ i, dd i (dd i u) x - ∑ i, β i x * dd i u x) = 0 := by
    by_cases hx : x ∈ tsupport χ
    · rw [h x (hχs hx), sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have e1 : ∀ i, dd i (dd i fun y => χ y * u y) x =
      dd i (dd i χ) x * u x + 2 * (dd i χ x * dd i u x) + χ x * dd i (dd i u) x := fun i => by
    rw [show (dd i fun y => χ y * u y) = fun y => dd i χ y * u y + χ y * dd i u y from
      funext fun y => dd_mul (dχ y) (du y) i,
      dd_add (((ddχ i).fun_mul du) x) ((dχ.fun_mul (ddu i)) x), dd_mul (ddχ i x) (du x),
      dd_mul (dχ x) (ddu i x)]
    ring
  have e2 : ∀ i, dd i (fun y => (2 * dd i χ y + χ y * β i y) * u y) x =
      (2 * dd i (dd i χ) x + dd i (fun y => χ y * β i y) x) * u x +
        (2 * dd i χ x + χ x * β i x) * dd i u x := fun i => by
    have h2 : Differentiable ℝ fun y => 2 * dd i χ y := (ddχ i).const_mul 2
    have h3 : dd i (fun y => 2 * dd i χ y) x = 2 * dd i (dd i χ) x := by
      rw [dd, fderiv_const_mul (ddχ i x)]; rfl
    rw [dd_mul ((h2.fun_add (dχβ i)) x) (du x), dd_add (h2 x) (dχβ i x), h3]
  simp only [e1, e2, Fin.sum_univ_three] at hz ⊢
  linear_combination hz

/-- The transform of `χ u` decays faster than every power. -/
theorem decay_all (hu : ContDiff ℝ 2 u) (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (h : ∀ x ∈ Metric.ball (0 : R3) R', ∑ i, dd i (dd i u) x = ∑ i, β i x * dd i u x) (m : ℕ) :
    ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Metric.ball (0 : R3) R' →
      Decays m fun y => χ y * u y := by
  induction m with
  | zero => exact fun χ _ _ _ => decays_zero _
  | succ m ih =>
    intro χ hχ hχc hχs
    have cd : ∀ {f : R3 → ℂ}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ (dd i f) := fun hf i =>
      contDiff_dd (n := ⊤) (m := ⊤) (by simp) hf i
    set p : Fin 3 → R3 → ℂ := fun i y => 2 * dd i χ y + χ y * β i y
    set r : R3 → ℂ := fun y => -∑ i, dd i (dd i χ) y - ∑ i, dd i (fun y => χ y * β i y) y
    have hp : ∀ i, ContDiff ℝ ∞ (p i) := fun i =>
      (contDiff_const.mul (cd hχ i)).add (hχ.mul (hβ i))
    have hr : ContDiff ℝ ∞ r := (ContDiff.sum fun i _ => cd (cd hχ i) i).neg.sub
      (ContDiff.sum fun i _ => cd (hχ.mul (hβ i)) i)
    have z0 : ∀ x, x ∉ tsupport χ → ∀ i, dd i χ x = 0 := fun x hx i =>
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dd i χ h)
    have z1 : ∀ x, x ∉ tsupport χ → ∀ i, dd i (dd i χ) x = 0 := fun x hx i =>
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dd i χ (tsupport_dd i _ h))
    have z2 : ∀ x, x ∉ tsupport χ → ∀ i, dd i (fun y => χ y * β i y) x = 0 := fun x hx i =>
      image_eq_zero_of_notMem_tsupport fun h => hx
        (closure_mono (Function.support_mul_subset_left _ _) (tsupport_dd i _ h))
    have sp : ∀ i, tsupport (p i) ⊆ tsupport χ := fun i =>
      closure_minimal (fun x hx => by
        by_contra hx'
        exact hx (by simp [p, z0 x hx', image_eq_zero_of_notMem_tsupport hx']))
        (isClosed_tsupport _)
    have sr : tsupport r ⊆ tsupport χ := closure_minimal (fun x hx => by
        by_contra hx'
        exact hx (by simp [r, z1 x hx', z2 x hx'])) (isClosed_tsupport _)
    have cp : ∀ i, HasCompactSupport (p i) := fun i => hχc.of_isClosed_subset
      (isClosed_tsupport _) (sp i)
    have cr : HasCompactSupport r := hχc.of_isClosed_subset (isClosed_tsupport _) sr
    exact Decays.step (F := fun i y => p i y * u y) (g := fun y => r y * u y)
      ((hχ.of_le (by simp)).mul hu) hχc.mul_right
      (fun i => ((hp i).of_le (by simp)).mul (hu.of_le (by norm_num))) (fun i => (cp i).mul_right)
      (hr.continuous.mul hu.continuous) cr.mul_right (laplace_cutoff hu hβ h hχ hχs)
      (ih χ hχ hχc hχs) (fun i => ih (p i) (hp i) (cp i) ((sp i).trans hχs))
      (ih r hr cr (sr.trans hχs))

/-- **Interior smoothness.** Cut-offs of a solution are smooth. -/
theorem contDiff_cutoff_mul (hu : ContDiff ℝ 2 u) (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (h : ∀ x ∈ Metric.ball (0 : R3) R', ∑ i, dd i (dd i u) x = ∑ i, β i x * dd i u x)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball (0 : R3) R') : ContDiff ℝ ∞ fun y => χ y * u y :=
  contDiff_of_decays (hχ.continuous.mul hu.continuous) hχc.mul_right fun m =>
    decay_all hu hβ h m χ hχ hχc hχs

end Solution

/-- **A smooth representative on a smaller ball.** -/
theorem exists_smooth_eq {R R' : ℝ} (hR : 0 < R) (hRR : R < R') {u : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    {β : Fin 3 → R3 → ℝ} (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (h : ∀ x ∈ Metric.ball (0 : R3) R',
      ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (𝐞 i)) x (𝐞 i) = ∑ i, β i x * fderiv ℝ u x (𝐞 i)) :
    ∃ v : R3 → ℝ, ContDiff ℝ ∞ v ∧ ∀ x ∈ Metric.ball (0 : R3) R, v x = u x := by
  let χ : ContDiffBump (0 : R3) := ⟨R, (R + R') / 2, hR, by linarith⟩
  have cast_dd : ∀ (f : R3 → ℝ), Differentiable ℝ f → ∀ i x,
      dd i (fun y => (f y : ℂ)) x = (fderiv ℝ f x (𝐞 i) : ℂ) := fun f hf i x => by
    rw [dd, show (fun y => (f y : ℂ)) = ofRealCLM ∘ f from rfl,
      (ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]; rfl
  have du := hu.differentiable (by norm_num)
  have ddu : ∀ i, Differentiable ℝ fun y => fderiv ℝ u y (𝐞 i) := fun i =>
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have h1 : ContDiff ℝ ∞ fun y => (χ y : ℂ) * (u y : ℂ) := by
    refine contDiff_cutoff_mul (R' := R') (u := fun y => (u y : ℂ)) (β := fun i y => (β i y : ℂ))
      (ofRealCLM.contDiff.comp hu) (fun i => ofRealCLM.contDiff.comp (hβ i)) (fun x hx => ?_)
      (ofRealCLM.contDiff.comp χ.contDiff)
      (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)) ?_
    · have e : ∀ i, dd i (fun y => (u y : ℂ)) = fun y => ((fderiv ℝ u y (𝐞 i) : ℝ) : ℂ) :=
        fun i => funext fun y => cast_dd u du i y
      have e2 : ∀ i, dd i (dd i fun y => (u y : ℂ)) x =
          ((fderiv ℝ (fun y => fderiv ℝ u y (𝐞 i)) x (𝐞 i) : ℝ) : ℂ) := fun i => by
        rw [e i]; exact cast_dd _ (ddu i) i x
      simp only [e2, cast_dd u du]
      exact_mod_cast h x hx
    · refine (closure_mono ?_).trans (χ.tsupport_eq.le.trans
        (Metric.closedBall_subset_ball (by change (R + R') / 2 < R'; linarith)))
      intro x hx hx'
      exact hx (by simp [hx'])
  refine ⟨fun y => χ y * u y, ?_, fun x hx => ?_⟩
  · have h2 : ContDiff ℝ ∞ (reCLM ∘ fun y => (χ y : ℂ) * (u y : ℂ)) := reCLM.contDiff.comp h1
    have e : (reCLM ∘ fun y => (χ y : ℂ) * (u y : ℂ)) = fun y => χ y * u y := by
      funext y; simp
    rwa [e] at h2
  · simp only
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

end MathlibExt.Analysis.Scattering.EllipticSmoothness3D
