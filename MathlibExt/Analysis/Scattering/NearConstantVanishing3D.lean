/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-!
# Small divergence-free perturbations of the identity are determined by exponential data

Closing step of the local uniqueness argument for the anisotropic Calderón problem near a constant
background, in coordinates where the perturbation is divergence free. For every `R` there is
`ε > 0` with the following property. Let `H` be a continuous symmetric matrix field on `ℝ³`,
supported in the ball of radius `R`, with `div H = 0` and

  `∑ ∫ (1 + |κ|⁵) |Ĥ(κ)|² dκ ≤ ε`   (an `H^{5/2}` norm).

If every exponential `e^{ζ·x}`, `ζ·ζ = 0`, has a solution of `div ((1 + H) ∇u) = 0` equal to it off
the ball, then `H = 0`.

## Route

Let `Y = ∫ |H|²`. For `|κ| ≤ ρ` the estimate `fourier_quadratic` gives `|Ĥ(κ)| ≤ C ρ Y`, so the
frequencies up to `ρ` contribute at most `C ρ⁵ Y²` to `Y`. The higher ones contribute at most
`ρ⁻⁵ ε` by the assumed norm; the data say nothing about them. With `ρ⁵ = η² / Y` both are small
multiples of `Y`, so `Y = 0`. The condition `ρ sup |H| ≤ c` of `fourier_quadratic` holds because
interpolation gives `ρ sup |H| ≤ C η`: the powers of `Y` cancel at the exponent `5/2`.

No stability estimate for the data and no limit of large frequencies at fixed `H` is used.

## Main results

* `eq_zero_of_hasExpSolutions`: the statement above.

The scheme is that of Lin (arXiv:2609.17261); no novelty is claimed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace MathlibExt.Analysis.Scattering.NearConstantVanishing3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The Fourier transform in the variable `κ` -/

/-- `f̂(κ) = ∫ f e^{iκ·x}`. -/
def hat (f : R3 → ℂ) (κ : R3) : ℂ := ∫ x, f x * ew (cvec 0 (-κ)) x

theorem ew_eq (κ x : R3) : ew (cvec 0 (-κ)) x = cexp ((⟪x, κ⟫ : ℝ) * I) := by
  rw [ew]
  congr 1
  simp only [cvec, PiLp.zero_apply, PiLp.neg_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three]
  push_cast; ring

theorem hat_eq_fourier (f : R3 → ℂ) (κ : R3) : hat f κ = 𝓕 f ((-(2 * Real.pi)⁻¹) • κ) := by
  rw [hat, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ew_eq, smul_eq_mul, inner_smul_right]
  rw [mul_comm]
  congr 3
  have := Real.pi_pos.ne'
  field_simp

theorem continuous_hat {f : R3 → ℂ} (hf : Integrable f) : Continuous (hat f) := by
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun κ => ?_) (fun κ => ?_) hf.norm ?_
  · exact hf.aestronglyMeasurable.mul (contDiff_ew _).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by rw [norm_mul, norm_ew_imag, mul_one]
  · refine Eventually.of_forall fun x => ?_
    simp only [ew_eq]
    fun_prop

theorem integral_comp_hat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E)
    (f : R3 → ℂ) : ∫ κ, F (hat f κ) = (2 * Real.pi) ^ 3 • ∫ κ, F (𝓕 f κ) := by
  simp only [hat_eq_fourier]
  rw [Measure.integral_comp_smul volume (fun κ => F (𝓕 f κ)) (-(2 * Real.pi)⁻¹)]
  congr 1
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show ((-(2 * Real.pi)⁻¹) ^ 3)⁻¹ = -((2 * Real.pi) ^ 3) by field_simp, abs_neg,
    abs_of_pos (by positivity)]

/-- Plancherel. -/
theorem integral_norm_sq_hat {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ κ, ‖hat f κ‖ ^ 2 = (2 * Real.pi) ^ 3 * ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_comp_hat (fun z => ‖z‖ ^ 2), smul_eq_mul,
    FourierPlancherelL1L2.integral_norm_sq_fourier_eq hf1 hf2]

/-- Sup bound by the `L¹` norm of the transform (the sharp factor `(2π)⁻³` is dropped). -/
theorem norm_le_integral_hat {f : R3 → ℂ} (hf : Continuous f) (hf1 : Integrable f)
    (hh : Integrable (hat f)) (x : R3) : ‖f x‖ ≤ ∫ κ, ‖hat f κ‖ := by
  have hF : Integrable (𝓕 f) := by
    have h0 : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
    refine (integrable_comp_smul_iff volume (𝓕 f) h0).1 ?_
    simpa only [← hat_eq_fourier] using hh
  have h1 : ‖f x‖ ≤ ∫ κ, ‖𝓕 f κ‖ := by
    conv_lhs => rw [← hf.fourierInv_fourier_eq hf1 hF, Real.fourierInv_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [norm_smul]
    rw [norm_exp_ofReal_mul_I, one_mul]
  rw [integral_comp_hat (fun z => ‖z‖), smul_eq_mul]
  refine h1.trans (le_mul_of_one_le_left (integral_nonneg fun _ => norm_nonneg _) ?_)
  exact one_le_pow₀ (by linarith [Real.pi_gt_three])

/-! ### Splitting the frequencies -/

/-- `c₀ = ∫ (1 + |κ|⁵)⁻¹`. -/
def c0 : ℝ := ∫ κ : R3, (1 + ‖κ‖ ^ 5)⁻¹

theorem c0_nonneg : 0 ≤ c0 := integral_nonneg fun κ => by positivity

theorem integrable_weight : Integrable fun κ : R3 => (1 + ‖κ‖ ^ 5)⁻¹ := by
  have h := integrable_one_add_norm (E := R3) (μ := volume) (r := 5) (by simp; norm_num)
  have hc : Continuous fun κ : R3 => (1 + ‖κ‖ ^ 5)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun κ => by positivity
  refine (h.const_mul 32).mono' hc.aestronglyMeasurable (Eventually.of_forall fun κ => ?_)
  have ht : 0 ≤ ‖κ‖ := norm_nonneg κ
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  rw [show ((1 + ‖κ‖) ^ (5 : ℝ)) = (1 + ‖κ‖) ^ 5 by exact_mod_cast Real.rpow_natCast _ 5]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases le_total ‖κ‖ 1 with h1 | h1
  · calc (1 + ‖κ‖) ^ 5 ≤ 2 ^ 5 := by gcongr; linarith
      _ ≤ _ := by have := pow_nonneg ht 5; linarith
  · calc (1 + ‖κ‖) ^ 5 ≤ (2 * ‖κ‖) ^ 5 := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; linarith

theorem weight_scale {ρ : ℝ} (hρ : 0 < ρ) (κ : R3) :
    (1 + ‖ρ⁻¹ • κ‖ ^ 5)⁻¹ = (1 + ‖κ‖ ^ 5 / ρ ^ 5)⁻¹ := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow]
  ring_nf

theorem integrable_weight_scale {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable fun κ : R3 => (1 + ‖κ‖ ^ 5 / ρ ^ 5)⁻¹ := by
  have h := (integrable_comp_smul_iff volume (fun κ : R3 => (1 + ‖κ‖ ^ 5)⁻¹)
    (inv_ne_zero hρ.ne')).2 integrable_weight
  simpa only [weight_scale hρ] using h

theorem integral_weight_scale {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ κ : R3, (1 + ‖κ‖ ^ 5 / ρ ^ 5)⁻¹ = ρ ^ 3 * c0 := by
  have h := Measure.integral_comp_smul volume (fun κ : R3 => (1 + ‖κ‖ ^ 5)⁻¹) ρ⁻¹
  simp only [weight_scale hρ, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul, c0]

section Split

variable {F : R3 → ℂ} (hF : Continuous F) (hF2 : Integrable fun κ => ‖F κ‖ ^ 2)
  (hF5 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2)

include hF hF2 hF5

/-- Interpolation: the `L¹` norm from `L²` and the weighted `L²` norm. -/
theorem integral_norm_le {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    Integrable F ∧ ∫ κ, ‖F κ‖ ≤ (s * ((∫ κ, ‖F κ‖ ^ 2) + (∫ κ, ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5) +
      s⁻¹ * (ρ ^ 3 * c0)) / 2 := by
  have hp : ∀ κ, ‖F κ‖ ≤ (s * (‖F κ‖ ^ 2 + (‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5) +
      s⁻¹ * (1 + ‖κ‖ ^ 5 / ρ ^ 5)⁻¹) / 2 := fun κ => by
    set W := 1 + ‖κ‖ ^ 5 / ρ ^ 5
    have hW : 0 < W := by positivity
    have e : s * (‖F κ‖ ^ 2 + (‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5) = (s * W) * ‖F κ‖ ^ 2 := by
      simp only [W]; ring
    rw [e, ← mul_inv]
    have hsW : 0 < s * W := by positivity
    have : 0 ≤ (s * W)⁻¹ * (s * W * ‖F κ‖ - 1) ^ 2 := by positivity
    have e2 : (s * W)⁻¹ * (s * W * ‖F κ‖ - 1) ^ 2 =
        s * W * ‖F κ‖ ^ 2 - 2 * ‖F κ‖ + (s * W)⁻¹ := by field_simp; ring
    linarith
  have h25 : Integrable fun κ => ‖F κ‖ ^ 2 + (‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5 :=
    hF2.add (hF5.div_const (ρ ^ 5))
  have hi := ((h25.const_mul s).add ((integrable_weight_scale hρ).const_mul s⁻¹)).div_const 2
  have hFi : Integrable F := hi.mono' hF.aestronglyMeasurable (Eventually.of_forall hp)
  refine ⟨hFi, (integral_mono hFi.norm hi hp).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (h25.const_mul s)
    ((integrable_weight_scale hρ).const_mul s⁻¹), integral_const_mul, integral_const_mul,
    integral_weight_scale hρ, integral_add hF2 (hF5.div_const _), integral_div]

omit hF in
/-- Low frequencies from a sup bound, high frequencies from the weighted norm. -/
theorem integral_norm_sq_split {ρ B : ℝ} (hρ : 0 < ρ)
    (hB : ∀ κ, κ ≠ 0 → ‖κ‖ ≤ ρ → ‖F κ‖ ≤ B) :
    ∫ κ, ‖F κ‖ ^ 2 ≤ B ^ 2 * (ρ ^ 3 * volume.real (Metric.closedBall (0 : R3) 1)) +
      (∫ κ, ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5 := by
  have hind : Integrable ((Metric.closedBall (0 : R3) ρ).indicator fun _ => B ^ 2) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := integral_mono_ae hF2 (hind.add (hF5.div_const (ρ ^ 5))) (by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with κ hκ
    simp only [Pi.add_apply]
    have h0 : 0 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by positivity
    by_cases hk : ‖κ‖ ≤ ρ
    · rw [indicator_of_mem (by simpa using hk)]
      have := pow_le_pow_left₀ (norm_nonneg _) (hB κ hκ hk) 2
      linarith
    · rw [indicator_of_notMem (by simpa using hk), zero_add, le_div_iff₀ (by positivity), mul_comm]
      gcongr
      exact (not_le.1 hk).le)
  refine h.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hind (hF5.div_const _), integral_div,
    integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    Measure.addHaar_real_closedBall' volume _ hρ.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  ring

end Split

/-! ### The closing step -/

/-- **Local uniqueness in divergence-free coordinates.** For every `R` there is `ε > 0` such that a
continuous symmetric matrix field `H`, supported in the ball of radius `R`, with `div H = 0` and
`∑ ∫ (1 + |κ|⁵) |Ĥ(κ)|² ≤ ε`, vanishes as soon as every exponential `e^{ζ·x}`, `ζ·ζ = 0`, has a
solution of `div ((1 + H) ∇u) = 0` equal to it off the ball. -/
theorem eq_zero_of_hasExpSolutions {R : ℝ} (hR : 0 ≤ R) : ∃ ε : ℝ, 0 < ε ∧
    ∀ H : R3 → Matrix (Fin 3) (Fin 3) ℝ, Continuous H →
      (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, (H x).IsSymm) →
      (∀ j, IsWeakDivFree fun i x => (H x i j : ℂ)) → HasExpSolutions H R →
      (∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2) →
      ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 ≤ ε → H = 0 := by
  set C := constC R
  have hC : 0 < C := constC_pos hR
  set v := volume.real (Metric.closedBall (0 : R3) 1)
  have hv : 0 ≤ v := measureReal_nonneg
  set T : ℝ := (2 * Real.pi) ^ 3
  have hT : 3 ≤ T := by
    have : (6 : ℝ) ^ 3 ≤ T := by
      simp only [T]; gcongr; linarith [Real.pi_gt_three]
    linarith
  have hc0 := c0_nonneg
  set C3 := 9 * (66 * C) ^ 2 * v
  have hC3 : 0 ≤ C3 := by positivity
  set c1 := (T + 1 + c0) / 2
  have hc1 : 0 < c1 := by positivity
  set η := (1 + C3 + 12 * C * c1)⁻¹
  have hD : 0 < 1 + C3 + 12 * C * c1 := by positivity
  have hη : 0 < η := inv_pos.2 hD
  have hηD : η * (1 + C3 + 12 * C * c1) = 1 := inv_mul_cancel₀ hD.ne'
  have hη1 : η ≤ 1 := by nlinarith [mul_nonneg hη.le hC3, mul_pos hη (mul_pos hC hc1)]
  have hη3 : C3 * η ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hη.le hC3, mul_pos hη (mul_pos hC hc1)]
  have hηc : 12 * C * c1 * η ≤ 1 := by nlinarith [mul_nonneg hη.le hC3]
  refine ⟨η ^ 2, by positivity, fun H hH hHs hsym hdivH hsol hint hsmall => ?_⟩
  -- each entry
  set f : Fin 3 → Fin 3 → R3 → ℂ := fun i j x => (H x i j : ℂ)
  have hHe : ∀ i j, Continuous fun x => H x i j := fun i j => hH.matrix_elem i j
  have hfc : ∀ i j, Continuous (f i j) := fun i j => continuous_ofReal.comp (hHe i j)
  have hfs : ∀ i j, HasCompactSupport (f i j) := fun i j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [f, hHs x hx]
  have hf1 : ∀ i j, Integrable (f i j) := fun i j =>
    (hfc i j).integrable_of_hasCompactSupport (hfs i j)
  have hf2 : ∀ i j, MemLp (f i j) 2 := fun i j => (hfc i j).memLp_of_hasCompactSupport (hfs i j)
  have hhat : ∀ i j κ, hatH H κ i j = hat (f i j) κ := fun i j κ => rfl
  simp only [hhat] at hint hsmall
  have hFc : ∀ i j, Continuous (hat (f i j)) := fun i j => continuous_hat (hf1 i j)
  have hF2 : ∀ i j, Integrable fun κ => ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((hFc i j).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun κ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by linarith [pow_nonneg (norm_nonneg κ) 5]))
  have hF5 : ∀ i j, Integrable fun κ => ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((continuous_norm.pow 5).mul ((hFc i j).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr; linarith)
  set P : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖hat (f i j) κ‖ ^ 2
  set Q : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => integral_nonneg fun κ => by positivity
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => integral_nonneg fun κ => by positivity
  have hPQ : ∑ i, ∑ j, (P i j + Q i j) ≤ η ^ 2 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      hsmall
    simp only [P, Q, add_mul, one_mul]
    rw [integral_add (hF2 i j) (hF5 i j)]
  have hsingle : ∀ (a : Fin 3 → Fin 3 → ℝ), (∀ i j, 0 ≤ a i j) → ∀ i j, a i j ≤ ∑ i, ∑ j, a i j :=
    fun a ha i j => (Finset.single_le_sum (f := fun j => a i j) (fun _ _ => ha _ _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, a i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ha _ _) (Finset.mem_univ i))
  set Y := ∫ x, frobSq (H x)
  have hfrob : ∀ x, 0 ≤ frobSq (H x) := fun x => by unfold frobSq; positivity
  have hYe : Y = ∑ i, ∑ j, ∫ x, ‖f i j x‖ ^ 2 := by
    have h2 : ∀ i j, Integrable fun x => ‖f i j x‖ ^ 2 := fun i j =>
      (hf2 i j).norm.integrable_sq
    have h3 : ∀ x, frobSq (H x) = ∑ i, ∑ j, ‖f i j x‖ ^ 2 := fun x => by
      simp only [frobSq, f, norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Y, h3]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h2 i j
  have hPY : ∑ i, ∑ j, P i j = T * Y := by
    rw [hYe]
    simp only [P, integral_norm_sq_hat (hf1 _ _) (hf2 _ _), Finset.mul_sum, T]
  have hY0 : 0 ≤ Y := integral_nonneg hfrob
  simp only [Finset.sum_add_distrib, hPY] at hPQ
  have hQs : 0 ≤ ∑ i, ∑ j, Q i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hQ0 i j
  have hTY : 0 ≤ T * Y := by positivity
  rcases hY0.eq_or_lt with hY | hY
  · -- `Y = 0`
    have hcont : Continuous fun x => frobSq (H x) := by
      unfold frobSq
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hHe i j).pow 2
    have hcs : HasCompactSupport fun x => frobSq (H x) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        simp [frobSq, hHs x hx]
    funext x
    by_contra hx
    have hne : frobSq (H x) ≠ 0 := fun h => hx (by
      ext i j
      have h4 := hsingle (fun i j => H x i j ^ 2) (fun _ _ => sq_nonneg _) i j
      have h5 : H x i j ^ 2 ≤ 0 := h4.trans_eq h
      simpa using pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _)))
    exact absurd (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hfrob hne)
      (by rw [← show Y = ∫ x, frobSq (H x) from rfl, ← hY]; exact lt_irrefl 0)
  · exfalso
    set ρ := (η ^ 2 / Y) ^ ((1 : ℝ) / 5)
    have hρ5 : ρ ^ 5 = η ^ 2 / Y := by
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hρ : 0 < ρ := by positivity
    have hYη : Y ≤ η ^ 2 := by nlinarith
    have hρ1 : 1 ≤ ρ := by
      refine Real.one_le_rpow ((one_le_div hY).2 hYη) (by norm_num)
    have hρY : ρ ^ 5 * Y = η ^ 2 := by rw [hρ5]; field_simp
    have hhigh : (∑ i, ∑ j, Q i j) / ρ ^ 5 ≤ Y := by
      rw [div_le_iff₀ (by positivity), mul_comm, hρY]; linarith
    -- the sup bound
    set δ := 3 * c1 * η / ρ
    have hent : ∀ i j x, |H x i j| ≤ c1 * η / ρ := fun i j x => by
      set s := ρ ^ 4 / η
      have hs : 0 < s := by positivity
      obtain ⟨hi, hb⟩ := integral_norm_le (hFc i j) (hF2 i j) (hF5 i j) hρ hs
      have h1 := (norm_le_integral_hat (hfc i j) (hf1 i j) hi x).trans hb
      have h2 : P i j + Q i j / ρ ^ 5 ≤ (T + 1) * Y := by
        have a1 := hsingle P hP0 i j
        have a2 := div_le_div_of_nonneg_right (hsingle Q hQ0 i j) (pow_pos hρ 5).le
        linarith
      have h3 : ‖f i j x‖ = |H x i j| := by simp [f]
      rw [← h3]
      refine h1.trans ?_
      calc (s * (P i j + Q i j / ρ ^ 5) + s⁻¹ * (ρ ^ 3 * c0)) / 2
          ≤ (s * ((T + 1) * Y) + s⁻¹ * (ρ ^ 3 * c0)) / 2 := by gcongr
        _ = c1 * η / ρ := by
            have hYρ : Y = η ^ 2 / ρ ^ 5 := by rw [← hρY]; field_simp
            rw [hYρ]
            simp only [s, c1]
            field_simp
    have hδ : 0 ≤ δ := by positivity
    have hHb : ∀ x, frobSq (H x) ≤ δ ^ 2 := fun x => by
      calc frobSq (H x) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (c1 * η / ρ) ^ 2 := by
            unfold frobSq
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i j x) 2
        _ = δ ^ 2 := by simp [δ]; ring
    -- low frequencies
    have hlow : ∀ i j κ, κ ≠ 0 → ‖κ‖ ≤ ρ → ‖hat (f i j) κ‖ ≤ 66 * C * ρ * Y := by
      intro i j κ hκ hκρ
      have h1 : 1 + ‖κ‖ ≤ 2 * ρ := by linarith
      have h := fourier_quadratic (fun i j => (hHe i j).measurable) hHs hHb hδ hR hsym hdivH hsol
        hκ (by
          calc 2 * (C * (1 + ‖κ‖)) * δ ≤ 2 * (C * (2 * ρ)) * δ := by gcongr
            _ = 12 * C * c1 * η := by simp only [δ]; field_simp; ring
            _ ≤ 1 := hηc) i j
      refine h.trans ?_
      calc 33 * (C * (1 + ‖κ‖)) * Y ≤ 33 * (C * (2 * ρ)) * Y := by gcongr
        _ = _ := by ring
    have hsum : T * Y ≤ 2 * Y := by
      calc T * Y = ∑ i, ∑ j, P i j := hPY.symm
        _ ≤ ∑ i, ∑ j, ((66 * C * ρ * Y) ^ 2 * (ρ ^ 3 * v) + Q i j / ρ ^ 5) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              integral_norm_sq_split (hF2 i j) (hF5 i j) hρ (hlow i j)
        _ = C3 * (ρ ^ 5 * Y) * Y + (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, Finset.sum_div, C3]
            simp only [nsmul_eq_mul]
            push_cast; ring
        _ ≤ 1 * Y + Y := by rw [hρY]; gcongr
        _ = 2 * Y := by ring
    nlinarith

end MathlibExt.Analysis.Scattering.NearConstantVanishing3D
