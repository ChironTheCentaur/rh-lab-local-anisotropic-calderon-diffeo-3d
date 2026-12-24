/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeGaugeStability3D

/-!
# Fields whose Fourier transform is a scalar plus a symmetrized product (`AH79B` rung 6)

`ScalarGaugeSym s`: for every `ξ ≠ 0`, `𝓕 sᵢⱼ(ξ) = δᵢⱼ a + ξᵢ wⱼ + ξⱼ wᵢ` for some `a, w`. This is
all that the leading order of large exponential solutions says about a perturbation.

* `scl S ξ = (tr Ŝ - ξᵀŜξ/|ξ|²)/2` recovers `a` (`scl_eq`) and is bounded by `Σ |Ŝₐᵦ|`.
* `exists_scalar_part` (**capstone**): if `s` is smooth and vanishes off a cube, then `a` is the
  Fourier transform of a continuous real function `p` that vanishes off **the same** cube.

Proof of the support claim: `ξⱼ² a` is a quadratic polynomial in `ξ` applied to `ŝ`
(`sq_mul_scl`, the Saint-Venant identity), so `∂ⱼ²p = 0` where `s` vanishes. A point off the cube
lies on a ray along `±eⱼ` that stays off the cube; `p` is affine on it and tends to `0` at infinity,
so `p` vanishes there.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D

open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ## The algebra of the symbol -/

/-- `𝓕 sᵢⱼ(ξ) = δᵢⱼ a + ξᵢ wⱼ + ξⱼ wᵢ` for every `ξ ≠ 0`. -/
def ScalarGaugeSym (S : Fin 3 → Fin 3 → R3 → ℂ) : Prop :=
  ∀ ξ : R3, ξ ≠ 0 → ∃ (a : ℂ) (w : Fin 3 → ℂ), ∀ i j : Fin 3,
    𝓕 (S i j) ξ = (if i = j then a else 0) + (ξ i : ℂ) * w j + (ξ j : ℂ) * w i

/-- The scalar part `(tr Ŝ - ξᵀŜξ/|ξ|²)/2`. -/
def scl (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) : ℂ :=
  (∑ i, 𝓕 (S i i) ξ -
    (∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * 𝓕 (S i j) ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) / 2

theorem scl_eq {S : Fin 3 → Fin 3 → R3 → ℂ} {ξ : R3} (hξ : ξ ≠ 0) {a : ℂ} {w : Fin 3 → ℂ}
    (h : ∀ i j : Fin 3,
      𝓕 (S i j) ξ = (if i = j then a else 0) + (ξ i : ℂ) * w j + (ξ j : ℂ) * w i) :
    scl S ξ = a := by
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have hq : ∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * 𝓕 (S i j) ξ =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (a + 2 * ∑ i, (ξ i : ℂ) * w i) := by
    rw [norm_sq_eq_sum]
    simp only [h, Fin.sum_univ_three]
    push_cast
    simp
    ring
  rw [scl, hq, mul_div_cancel_left₀ _ hn]
  simp only [h, Fin.sum_univ_three]
  simp
  ring

/-- **The Saint-Venant identity** for the scalar part, along one coordinate direction. -/
theorem sq_mul_scl {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ScalarGaugeSym S) (ξ : R3) (j : Fin 3) :
    (ξ j : ℂ) * (ξ j : ℂ) * scl S ξ =
      ∑ t : Fin 9, (![1 / 2, -1, 1 / 2, 1 / 2, -1, 1 / 2, -1 / 2, 1, -1 / 2] t : ℂ) *
        ((ξ (![j + 2, j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2] t) : ℂ) *
          (ξ (![j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2, j + 2] t) : ℂ) *
          𝓕 (S (![j, j + 2, j + 2, j + 1, j, j, j + 2, j + 1, j + 1] t)
            (![j, j, j + 2, j + 1, j + 1, j, j + 2, j + 2, j + 1] t)) ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  obtain ⟨a, w, h⟩ := hS ξ hξ
  rw [scl_eq hξ h]
  simp only [h, Fin.sum_univ_succ]
  fin_cases j <;> simp <;> ring

theorem norm_scl_le (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) :
    ‖scl S ξ‖ ≤ ∑ i, ∑ j, ‖𝓕 (S i j) ξ‖ := by
  set N := ∑ i, ∑ j, ‖𝓕 (S i j) ξ‖ with hN
  have h1 : ‖∑ i, 𝓕 (S i i) ξ‖ ≤ N := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖𝓕 (S i j) ξ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans h1
  have h2 : ‖(∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * 𝓕 (S i j) ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤ N := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine div_le_of_le_mul₀ (sq_nonneg _) hN0 ?_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
    rw [hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_comm, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
      (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [scl, norm_div]
  have h3 := norm_sub_le (∑ i, 𝓕 (S i i) ξ)
    ((∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * 𝓕 (S i j) ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  rw [show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ two_pos]
  linarith

theorem continuousAt_scl {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i j, Continuous (𝓕 (S i j)))
    {ξ : R3} (hξ : ξ ≠ 0) : ContinuousAt (scl S) ξ := by
  have hc : ∀ i : Fin 3, Continuous fun η : R3 => (η i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  unfold scl
  refine ContinuousAt.div_const (ContinuousAt.sub
    (continuous_finsetSum _ fun i _ => hS i i).continuousAt (ContinuousAt.div ?_ ?_ hn)) 2
  · exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hc i).mul (hc j)).mul (hS i j)).continuousAt
  · exact (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt

theorem aestronglyMeasurable_scl {S : Fin 3 → Fin 3 → R3 → ℂ}
    (hS : ∀ i j, Continuous (𝓕 (S i j))) : AEStronglyMeasurable (scl S) := by
  have hc : ∀ i : Fin 3, Continuous fun η : R3 => (η i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have h1 : Measurable fun ξ : R3 => ∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * 𝓕 (S i j) ξ :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hc i).mul (hc j)).mul (hS i j)).measurable
  have h2 : Measurable fun ξ : R3 => ((‖ξ‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have h0 : Measurable fun ξ : R3 => ∑ i, 𝓕 (S i i) ξ :=
    (continuous_finsetSum _ fun i _ => hS i i).measurable
  exact ((h0.sub (h1.div h2)).div_const 2).aestronglyMeasurable

/-! ## Second derivatives of an inverse Fourier transform -/

theorem coord_eq_inner (ξ : R3) (i : Fin 3) : ⟪ξ, 𝐞(i)⟫_ℝ = ξ i := by
  simp [EuclideanSpace.inner_single_right]

/-- `∂ⱼ∂ᵢ 𝓕⁻q = 𝓕⁻((2πi)² ξⱼ ξᵢ q)`, with `C¹` regularity of the first derivative. -/
theorem fderiv2_fourierInv {q : R3 → ℂ} (hm : AEStronglyMeasurable q)
    (hq : ∀ n : ℕ, Integrable fun ξ : R3 => ‖ξ‖ ^ n * ‖q ξ‖) (i j : Fin 3) (x : R3) :
    Integrable (fun ξ : R3 => (ξ j : ℂ) * (ξ i : ℂ) * q ξ) ∧
    HasFDerivAt (𝓕⁻ q) (fderiv ℝ (𝓕⁻ q) x) x ∧
    HasFDerivAt (fun y => fderiv ℝ (𝓕⁻ q) y 𝐞(i))
      (fderiv ℝ (fun y => fderiv ℝ (𝓕⁻ q) y 𝐞(i)) x) x ∧
    fderiv ℝ (fun y => fderiv ℝ (𝓕⁻ q) y 𝐞(i)) x 𝐞(j) =
      (2 * π * Complex.I) ^ 2 * 𝓕⁻ (fun ξ : R3 => (ξ j : ℂ) * (ξ i : ℂ) * q ξ) x := by
  have hc : ∀ i : Fin 3, Continuous fun η : R3 => (η i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have hq0 : Integrable q := by
    have := hq 0; simp only [pow_zero, one_mul] at this; exact (integrable_norm_iff hm).1 this
  have hq1 : Integrable fun ξ : R3 => ‖ξ‖ * ‖q ξ‖ := by simpa using hq 1
  have hle : ∀ (ξ : R3) (k : Fin 3), ‖(ξ k : ℂ)‖ ≤ ‖ξ‖ := fun ξ k => by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le ξ k
  have hI : Integrable fun ξ : R3 => (ξ j : ℂ) * (ξ i : ℂ) * q ξ := by
    refine (hq 2).mono' (((hc j).mul (hc i)).aestronglyMeasurable.mul hm)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, sq]
    gcongr <;> exact hle ξ _
  set g : R3 → ℂ := fun ξ => (2 * π * Complex.I) * (((ξ i : ℝ)) : ℂ) * q ξ with hg
  have hgm : AEStronglyMeasurable g := (continuous_const.mul (hc i)).aestronglyMeasurable.mul hm
  have hgn : ∀ ξ, ‖g ξ‖ ≤ 2 * π * (‖ξ‖ * ‖q ξ‖) := fun ξ => by
    have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [hg]; simp only
    rw [norm_mul, norm_mul, h2, mul_assoc]
    gcongr; exact hle ξ _
  have hg0 : Integrable g := (hq1.const_mul (2 * π)).mono' hgm (Eventually.of_forall hgn)
  have hg1 : Integrable fun ξ : R3 => ‖ξ‖ * ‖g ξ‖ := by
    refine ((hq 2).const_mul (2 * π)).mono' (continuous_norm.aestronglyMeasurable.mul hgm.norm)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    calc ‖ξ‖ * ‖g ξ‖ ≤ ‖ξ‖ * (2 * π * (‖ξ‖ * ‖q ξ‖)) := by gcongr; exact hgn ξ
      _ = _ := by ring
  have e1 : (fun y => fderiv ℝ (𝓕⁻ q) y 𝐞(i)) = 𝓕⁻ g := by
    funext y
    rw [(fderiv_fourierInv_apply hq0 hq1 y 𝐞(i)).2]
    refine congrArg (fun F : R3 → ℂ => 𝓕⁻ F y) (funext fun ξ => ?_)
    rw [coord_eq_inner]
  refine ⟨hI, (fderiv_fourierInv_apply hq0 hq1 x 𝐞(i)).1, ?_, ?_⟩
  · rw [e1]; exact (fderiv_fourierInv_apply hg0 hg1 x 𝐞(j)).1
  · rw [e1, (fderiv_fourierInv_apply hg0 hg1 x 𝐞(j)).2, Real.fourierInv_eq, Real.fourierInv_eq,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hg, coord_eq_inner, Circle.smul_def, smul_eq_mul]
    ring

/-! ## A function that is affine on a ray and decays -/

theorem eq_zero_of_affine_ray {f f' : ℝ → ℂ} (h1 : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h2 : ∀ t, 0 ≤ t → HasDerivAt f' 0 t) (hf : Tendsto f atTop (𝓝 0)) : f 0 = 0 := by
  have hc : ∀ b, 0 ≤ b → f' b = f' 0 := fun b hb =>
    constant_of_has_deriv_right_zero (fun t ht => (h2 t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (h2 t ht.1).hasDerivWithinAt) b ⟨hb, le_rfl⟩
  have hl : ∀ b, 0 ≤ b → f b - b * f' 0 = f 0 := fun b hb => by
    have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t : ℝ => f t - t * f' 0) 0 t := fun t ht => by
      have h := (h1 t ht).sub ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (f' 0))
      exact h.congr_deriv (by simp [hc t ht])
    have := constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ht.1).hasDerivWithinAt) b ⟨hb, le_rfl⟩
    simpa using this
  have hlim : Tendsto (fun t : ℝ => 2 * f t - f (2 * t)) atTop (𝓝 (2 * 0 - 0)) :=
    (hf.const_mul 2).sub (hf.comp (tendsto_id.const_mul_atTop two_pos))
  have he : (fun t : ℝ => 2 * f t - f (2 * t)) =ᶠ[atTop] fun _ => f 0 := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have a := hl t ht
    have b := hl (2 * t) (by positivity)
    push_cast at b
    linear_combination 2 * a - b
  have := tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds
  simpa using this.symm

/-! ## The scalar part of a smooth field -/

section Smooth

variable {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i j, ContDiff ℝ ∞ (S i j))
  (hSc : ∀ i j, HasCompactSupport (S i j))
include hS hSc

theorem integrable_pow_mul_scl (n : ℕ) : Integrable fun ξ : R3 => ‖ξ‖ ^ n * ‖scl S ξ‖ := by
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have h : Integrable fun ξ : R3 => ∑ i, ∑ j, ‖ξ‖ ^ n * ‖𝓕 (S i j) ξ‖ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).2.1 n
  refine h.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul
    (aestronglyMeasurable_scl fun i j => (hF i j).1).norm) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_scl_le S ξ) (by positivity)

/-- `∂ⱼ² 𝓕⁻(scl S)` vanishes at an interior zero of `S`. -/
theorem fderiv2_scl_eq_zero (hG : ScalarGaugeSym S) {x : R3}
    (hx : ∀ i j, S i j =ᶠ[𝓝 x] fun _ => 0) (j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (𝓕⁻ (scl S)) y 𝐞(j)) x 𝐞(j) = 0 := by
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have h0 : ∀ a b k l : Fin 3, Integrable (fun ξ : R3 => (ξ b : ℂ) * (ξ a : ℂ) * 𝓕 (S k l) ξ) ∧
      𝓕⁻ (fun ξ : R3 => (ξ b : ℂ) * (ξ a : ℂ) * 𝓕 (S k l) ξ) x = 0 := fun a b k l => by
    obtain ⟨hI, -, -, h⟩ := fderiv2_fourierInv (hF k l).1.aestronglyMeasurable (hF k l).2.1 a b x
    refine ⟨hI, ?_⟩
    rw [(hF k l).2.2.2] at h
    have e : (fun y => fderiv ℝ (S k l) y 𝐞(a)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hx k l).fderiv (𝕜 := ℝ)] with y hy
      rw [hy]; simp
    rw [e.fderiv_eq] at h
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at h
    have hne : (2 * π * Complex.I) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    exact (mul_eq_zero.1 h.symm).resolve_left hne
  obtain ⟨-, -, -, h⟩ := fderiv2_fourierInv
    (aestronglyMeasurable_scl fun i j => (hF i j).1) (integrable_pow_mul_scl hS hSc) j j x
  rw [h]
  refine mul_eq_zero_of_right _ ?_
  simp only [sq_mul_scl hG]
  rw [Real.fourierInv_eq]
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ fun t _ => ?_]
  · refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := (h0 _ _ _ _ :
      _ ∧ 𝓕⁻ (fun ξ : R3 => (ξ (![j + 2, j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2] t) : ℂ) *
          (ξ (![j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2, j + 2] t) : ℂ) *
          𝓕 (S (![j, j + 2, j + 2, j + 1, j, j, j + 2, j + 1, j + 1] t)
            (![j, j, j + 2, j + 1, j + 1, j, j + 2, j + 2, j + 1] t)) ξ) x = 0).2
    rw [Real.fourierInv_eq] at h1
    refine (integral_congr_ae (Eventually.of_forall fun ξ => (mul_smul_comm _ _ _).symm)).trans
      ((integral_const_mul _ _).trans ?_)
    rw [h1, mul_zero]
  · have hI := (h0 (![j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2, j + 2] t)
      (![j + 2, j + 2, j, j, j, j + 1, j + 1, j + 1, j + 2] t)
      (![j, j + 2, j + 2, j + 1, j, j, j + 2, j + 1, j + 1] t)
      (![j, j, j + 2, j + 1, j + 1, j, j + 2, j + 2, j + 1] t)).1.const_mul
      (![1 / 2, -1, 1 / 2, 1 / 2, -1, 1 / 2, -1 / 2, 1, -1 / 2] t : ℂ)
    simpa using (Real.fourierIntegral_convergent_iff (-x)).2 hI

theorem fourierInv_scl_eq_zero (hG : ScalarGaugeSym S) {a : ℝ}
    (hz : ∀ x : R3, (∃ j, a < |x j|) → ∀ i j, S i j x = 0) {x : R3} (hx : ∃ j, a < |x j|) :
    𝓕⁻ (scl S) x = 0 := by
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have hm := aestronglyMeasurable_scl fun i j => (hF i j).1
  have hq := integrable_pow_mul_scl hS hSc
  obtain ⟨j, hj⟩ := hx
  have hcont : Continuous fun y : R3 => |y j| :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.abs
  have hloc : ∀ y : R3, a < |y j| → ∀ i k, S i k =ᶠ[𝓝 y] fun _ => 0 := fun y hy i k => by
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hy] with z hzz
      using hz z ⟨j, hzz⟩ i k
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |x j| = σ * x j := by
    rcases le_or_gt 0 (x j) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hray : ∀ t : ℝ, 0 ≤ t → a < |(x + t • (σ • 𝐞(j))) j| := fun t ht => by
    have e : (x + t • (σ • 𝐞(j))) j = x j + t * σ := by simp
    rw [e]
    have h1 : σ * (x j + t * σ) = |x j| + t := by rw [hσx]; linear_combination t * hσ2
    have h2 : |x j + t * σ| = |σ * (x j + t * σ)| := by rw [abs_mul, hσa, one_mul]
    rw [h2, h1]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • (σ • 𝐞(j))) (σ • 𝐞(j)) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (σ • 𝐞(j))).const_add x
  set P := 𝓕⁻ (scl S) with hP
  have key := eq_zero_of_affine_ray (f := fun t => P (x + t • (σ • 𝐞(j))))
    (f' := fun t => σ • fderiv ℝ P (x + t • (σ • 𝐞(j))) 𝐞(j)) (fun t _ => ?_) (fun t ht => ?_) ?_
  · simpa using key
  · have h := (fderiv2_fourierInv hm hq j j (x + t • (σ • 𝐞(j)))).2.1
    have := h.comp_hasDerivAt t (hline t)
    simpa [Function.comp_def] using this
  · have h := (fderiv2_fourierInv hm hq j j (x + t • (σ • 𝐞(j)))).2.2.1
    have h' := (h.comp_hasDerivAt t (hline t)).const_smul σ
    rw [map_smul, fderiv2_scl_eq_zero hS hSc hG (hloc _ (hray t ht)) j, smul_zero, smul_zero] at h'
    exact h'
  · have hdec : Tendsto P (cocompact R3) (𝓝 0) := by
      rw [hP, Real.fourierInv_eq_fourier_comp_neg]
      exact tendsto_integral_exp_inner_smul_cocompact _
    refine hdec.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hn : Tendsto (fun t : ℝ => t - ‖x‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    refine tendsto_atTop_mono' _ (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht => ?_) hn
    have he : ‖t • (σ • 𝐞(j))‖ = t := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hσa, abs_of_nonneg ht]; simp
    have h1 : ‖t • (σ • 𝐞(j))‖ ≤ ‖x + t • (σ • 𝐞(j))‖ + ‖x‖ := by
      calc ‖t • (σ • 𝐞(j))‖ = ‖(x + t • (σ • 𝐞(j))) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    rw [he] at h1
    linarith

end Smooth

/-! ## Reality -/

theorem conj_fourier_real (f : R3 → ℝ) (ξ : R3) :
    (starRingEnd ℂ) (𝓕 (fun x => (f x : ℂ)) ξ) = 𝓕 (fun x => (f x : ℂ)) (-ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right]

theorem conj_scl (s : Fin 3 → Fin 3 → R3 → ℝ) (ξ : R3) :
    (starRingEnd ℂ) (scl (cast3 s) ξ) = scl (cast3 s) (-ξ) := by
  have h : ∀ i j, (starRingEnd ℂ) (𝓕 (cast3 s i j) ξ) = 𝓕 (cast3 s i j) (-ξ) := fun i j =>
    conj_fourier_real (s i j) ξ
  simp only [scl, map_div₀, map_sub, map_sum, map_mul, h, Complex.conj_ofReal, norm_neg,
    PiLp.neg_apply, Complex.ofReal_neg, neg_mul_neg, map_ofNat]

theorem conj_fourierInv_scl (s : Fin 3 → Fin 3 → R3 → ℝ) (x : R3) :
    (starRingEnd ℂ) (𝓕⁻ (scl (cast3 s)) x) = 𝓕⁻ (scl (cast3 s)) x := by
  rw [Real.fourierInv_eq, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, conj_scl, neg_neg]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_left, neg_neg]

/-- **The scalar part of a smooth field in a cube is a function in the same cube.** -/
theorem exists_scalar_part {s : Fin 3 → Fin 3 → R3 → ℝ} {a : ℝ}
    (hs : ∀ i j, ContDiff ℝ ∞ (s i j)) (hc : ∀ i j, HasCompactSupport (s i j))
    (hz : ∀ x : R3, (∃ j, a < |x j|) → ∀ i j, s i j x = 0) (hG : ScalarGaugeSym (cast3 s)) :
    ∃ p : R3 → ℝ, Continuous p ∧ (∀ x : R3, (∃ j, a < |x j|) → p x = 0) ∧
      ∀ ξ : R3, ξ ≠ 0 → 𝓕 (fun x => (p x : ℂ)) ξ = scl (cast3 s) ξ := by
  have hS : ∀ i j, ContDiff ℝ ∞ (cast3 s i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hs i j)
  have hSc : ∀ i j, HasCompactSupport (cast3 s i j) := fun i j =>
    (hc i j).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have hm := aestronglyMeasurable_scl fun i j => (hF i j).1
  have hq := integrable_pow_mul_scl hS hSc
  have hq0 : Integrable (scl (cast3 s)) := by
    have := hq 0; simp only [pow_zero, one_mul] at this; exact (integrable_norm_iff hm).1 this
  have hzP : ∀ x : R3, (∃ j, a < |x j|) → 𝓕⁻ (scl (cast3 s)) x = 0 := fun x hx =>
    fourierInv_scl_eq_zero hS hSc hG (fun y hy i j => by simp [cast3, hz y hy i j]) hx
  have hcont : Continuous (𝓕⁻ (scl (cast3 s))) :=
    continuous_iff_continuousAt.2 fun x => (fderiv2_fourierInv hm hq 0 0 x).2.1.continuousAt
  have hre : (fun x => ((𝓕⁻ (scl (cast3 s)) x).re : ℂ)) = 𝓕⁻ (scl (cast3 s)) :=
    funext fun x => Complex.conj_eq_iff_re.1 (conj_fourierInv_scl s x)
  refine ⟨fun x => (𝓕⁻ (scl (cast3 s)) x).re, Complex.continuous_re.comp hcont,
    fun x hx => by simp [hzP x hx], fun ξ hξ => ?_⟩
  rw [hre]
  have hcs : HasCompactSupport (𝓕⁻ (scl (cast3 s))) := by
    refine HasCompactSupport.intro
      (ShrinkSmoothFourierGauge3D.isCompact_closedCube3 (2 * a)) fun x hx => hzP x ?_
    obtain ⟨j, hj⟩ := CubeGaugeStability3D.not_mem_closedCube3_iff.1 hx
    exact ⟨j, by linarith⟩
  have hFi : Integrable (𝓕 (scl (cast3 s))) := by
    refine (hcont.integrable_of_hasCompactSupport hcs).comp_neg.congr
      (Eventually.of_forall fun ξ => ?_)
    simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
  exact hq0.fourier_fourierInv_eq hFi
    (continuousAt_scl (fun i j => (hF i j).1) hξ)

end MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D
