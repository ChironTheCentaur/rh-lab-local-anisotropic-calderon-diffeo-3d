/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.NearConstantBootstrap3D

/-!
# Smooth representatives with small derivatives

A compactly supported function on `ℝ³` whose weak gradient has a transform that is integrable with
the weight `(1 + |κ|)ᵐ` agrees almost everywhere with a `C^{m+1}` function, whose derivatives of
order `1` to `m + 1` are bounded by that weighted integral. Together with `NearConstantBootstrap3D`
this bounds the harmonic coordinates near a constant background.

## Main results

* `ae_eq_fourier_hat`: Fourier inversion almost everywhere.
* `exists_smooth_rep`: the smooth representative and its bounds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem integrable_of_ball {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 2)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : Integrable f := by
  have h1 : Integrable f (volume.restrict (Metric.closedBall (0 : R3) R)) :=
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
      ⟨by simpa using (isCompact_closedBall (0 : R3) R).measure_lt_top (μ := volume)⟩
    (hf.restrict _).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra h; exact hx (hs x h)).1 h1

theorem hat_two_pi (w : R3 → ℂ) (ξ : R3) : hat w ((2 * Real.pi) • ξ) = 𝓕 w (-ξ) := by
  rw [hat_eq_fourier, smul_smul]
  have : (2 * Real.pi) ≠ 0 := by positivity
  rw [neg_mul, inv_mul_cancel₀ this, neg_one_smul]

/-- Fourier inversion, almost everywhere. -/
theorem ae_eq_fourier_hat {w : R3 → ℂ} (hw : Integrable w)
    (hf : Integrable fun ξ => hat w ((2 * Real.pi) • ξ))
    (hc : Continuous (𝓕 fun ξ => hat w ((2 * Real.pi) • ξ))) :
    (𝓕 fun ξ => hat w ((2 * Real.pi) • ξ)) =ᵐ[volume] w := by
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hw.locallyIntegrable
    fun ψ hψ hψc => ?_
  have hψ' : ContDiff ℝ ∞ fun x => (ψ x : ℂ) := ofRealCLM.contDiff.comp hψ
  have hψc' : HasCompactSupport fun x => (ψ x : ℂ) :=
    hψc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  set Ψ : 𝓢(R3, ℂ) := hψc'.toSchwartzMap hψ'
  have hΨ : ∀ x, Ψ x = (ψ x : ℂ) := fun x => rfl
  have h1 := integral_smul_fourier_eq hf Ψ
  have h2 := integral_smul_fourier_eq hw (𝓕⁻ Ψ)
  have h3 : ∫ ξ, 𝓕 (Ψ : R3 → ℂ) ξ • hat w ((2 * Real.pi) • ξ) =
      ∫ ξ, (𝓕⁻ Ψ) ξ • 𝓕 w ξ := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hat_two_pi, neg_neg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have h4 : 𝓕 ((𝓕⁻ Ψ : 𝓢(R3, ℂ)) : R3 → ℂ) = Ψ := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rw [h3, h2, h4] at h1
  simpa only [hΨ, Complex.real_smul, smul_eq_mul] using h1

/-- **Smooth representative.** If `w` and its weak gradient `g` are square integrable and zero off a
ball, and `Θ = ∫ (1 + |κ|)ᵐ ∑ |ĝ_i|` is finite, then `w` agrees almost everywhere with a `C^{m+1}`
function whose derivatives of order `1` to `m + 1` are bounded by `Θ`. -/
theorem exists_smooth_rep (m : ℕ) {R : ℝ} {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hw : MemLp w 2)
    (hg : ∀ i, MemLp (g i) 2) (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hfin : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ∑ i, ‖hat (g i) κ‖ₑ ≠ ⊤) :
    ∃ v : R3 → ℂ, ContDiff ℝ (m + 1 : ℕ) v ∧ v =ᵐ[volume] w ∧
      ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤
        (∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ∑ i, ‖hat (g i) κ‖ₑ).toReal := by
  set Θ := ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ∑ i, ‖hat (g i) κ‖ₑ
  have hw1 := integrable_of_ball hw hws
  have hg1 := fun i => integrable_of_ball (hg i) (hgs i)
  have hwc := continuous_hat hw1
  set G : R3 → ℝ := fun κ => (1 + ‖κ‖) ^ m * ∑ i, ‖hat (g i) κ‖
  have hGc : Continuous G := by
    have := fun i => continuous_hat (hg1 i)
    fun_prop
  have hG0 : ∀ κ, 0 ≤ G κ := fun κ => by positivity
  have hGe : ∫⁻ κ, ENNReal.ofReal (G κ) = Θ := by
    refine lintegral_congr fun κ => ?_
    simp only [G]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    simp only [ofReal_norm]
  have hGi : Integrable G := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0), hGe]
    exact lt_top_iff_ne_top.2 hfin
  have hGv : ∫ κ, G κ = Θ.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0) hGc.aestronglyMeasurable,
      hGe]
  -- pointwise bounds of `ŵ`
  have hle : ∀ κ k, 1 ≤ k → k ≤ m + 1 → ‖κ‖ ^ k * ‖hat w κ‖ ≤ G κ := by
    intro κ k h1 h2
    have e : ∀ i, ‖hat (g i) κ‖ = |κ i| * ‖hat w κ‖ := fun i => by
      have h := coeff_grad hgrad hws hgs (cvec 0 (-κ)) i
      rw [show hat (g i) κ = _ from h, norm_mul]
      simp [cvec, hat]
    have hk : ‖κ‖ ≤ ∑ i, |κ i| := by
      have : ‖κ‖ ^ 2 ≤ (∑ i, |κ i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      exact le_of_sq_le_sq this (by positivity)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    calc ‖κ‖ ^ (1 + j) * ‖hat w κ‖ = ‖κ‖ ^ j * (‖κ‖ * ‖hat w κ‖) := by ring
      _ ≤ (1 + ‖κ‖) ^ m * ((∑ i, |κ i|) * ‖hat w κ‖) := by
          gcongr
          calc ‖κ‖ ^ j ≤ (1 + ‖κ‖) ^ j := by gcongr; linarith
            _ ≤ (1 + ‖κ‖) ^ m :=
              pow_le_pow_right₀ (by linarith [norm_nonneg κ]) (by omega)
      _ = G κ := by simp only [G, e, Finset.sum_mul]
  have hint : ∀ k, k ≤ m + 1 → Integrable fun κ => ‖κ‖ ^ k * ‖hat w κ‖ := by
    intro k hk
    have hmeas : AEStronglyMeasurable (fun κ => ‖κ‖ ^ k * ‖hat w κ‖) volume :=
      (by fun_prop : Continuous fun κ => ‖κ‖ ^ k * ‖hat w κ‖).aestronglyMeasurable
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · set c := ∫ x, ‖w x‖
      have hb : ∀ κ, ‖hat w κ‖ ≤ c := fun κ => by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul, norm_ew_imag, mul_one, c]
      have hB : Integrable ((Metric.closedBall (0 : R3) 1).indicator fun _ => c) :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
      refine (hB.add hGi).mono' hmeas (Eventually.of_forall fun κ => ?_)
      rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul, Pi.add_apply]
      by_cases hκ : κ ∈ Metric.closedBall (0 : R3) 1
      · rw [indicator_of_mem hκ]; linarith [hb κ, hG0 κ]
      · rw [indicator_of_notMem hκ, zero_add]
        have h2 : 1 ≤ ‖κ‖ := by simpa using (not_le.1 (by simpa using hκ)).le
        refine le_trans ?_ (hle κ 1 le_rfl (by omega))
        rw [pow_one]; exact le_mul_of_one_le_left (norm_nonneg _) h2
    · exact hGi.mono' hmeas (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle κ k h1 hk)
  -- the rescaled transform
  set f : R3 → ℂ := fun ξ => hat w ((2 * Real.pi) • ξ)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfc : Continuous f := by fun_prop
  have hsc : ∀ k ξ, ‖(2 * Real.pi) • ξ‖ ^ k * ‖hat w ((2 * Real.pi) • ξ)‖ =
      (2 * Real.pi) ^ k * (‖ξ‖ ^ k * ‖f ξ‖) := fun k ξ => by
    rw [norm_smul, Real.norm_of_nonneg hp.le, mul_pow]; ring
  have hfi : ∀ k : ℕ, (k : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ k * ‖f ξ‖ := by
    intro k hk
    have h := (integrable_comp_smul_iff volume (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) hp.ne').2
      (hint k (by exact_mod_cast hk))
    simp only [hsc] at h
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1 h
  have hsm : ContDiff ℝ (m + 1 : ℕ) (𝓕 f) := Real.contDiff_fourier hfi
  have hf1 : Integrable f := by
    have h := hfi 0 (by simp)
    simp only [pow_zero, one_mul] at h
    exact (integrable_norm_iff hfc.aestronglyMeasurable).1 h
  refine ⟨𝓕 f, hsm, ae_eq_fourier_hat hw1 hf1 hsm.continuous, fun k h1 h2 x => ?_⟩
  have hk : (k : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast h2
  rw [Real.iteratedFDeriv_fourier hfi hfc.aestronglyMeasurable hk, Real.fourier_eq]
  have hI := (integrable_comp_smul_iff volume (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) hp.ne').2
    (hint k h2)
  calc _ ≤ ∫ ξ, ‖(2 * Real.pi) • ξ‖ ^ k * ‖hat w ((2 * Real.pi) • ξ)‖ := by
        refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun ξ => ?_)
        rw [Circle.norm_smul]
        refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
        rw [hsc, ← mul_assoc]
        have hL : 2 * Real.pi * ‖(innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)‖ ≤ 2 * Real.pi :=
          mul_le_of_le_one_right hp.le (norm_innerSL_le ℝ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hL k) (by positivity)) (norm_nonneg _)
    _ = |((2 * Real.pi) ^ 3)⁻¹| • ∫ κ, ‖κ‖ ^ k * ‖hat w κ‖ := by
        have h := Measure.integral_comp_smul volume
          (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) (2 * Real.pi)
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using h
    _ ≤ 1 * ∫ κ, ‖κ‖ ^ k * ‖hat w κ‖ := by
        rw [smul_eq_mul]
        gcongr
        rw [abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    _ ≤ ∫ κ, G κ := by
        rw [one_mul]
        exact integral_mono (hint k h2) hGi fun κ => hle κ k h1 h2
    _ = Θ.toReal := hGv

end MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
