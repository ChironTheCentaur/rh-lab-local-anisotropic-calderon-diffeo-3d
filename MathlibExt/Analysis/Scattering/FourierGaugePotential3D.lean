/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-!
# A Fourier-gauge field is an exact gauge direction (`AH79B` rung 4c-1, smooth core)

Let `s : R3 → M3` be smooth, compactly supported, zero off the closed cube `Q̄_a`
(`|xⱼ| ≤ a` for all `j`), and suppose its Fourier transform has the linearized
diffeomorphism-gauge form at every nonzero frequency:
`𝓕 sᵢⱼ(ξ) = ξᵢ wⱼ + ξⱼ wᵢ - δᵢⱼ ξ·w` for some `w = w(ξ) ∈ ℂ³` (`gaugeSym`, the written-out form
of AH62's `fourierAnisoGauge`). Then `s = Φ(DV) = DV + DVᵀ - (div V) I` for a `C²` field `V`
that vanishes off `Q̄_a` (`exists_potential_of_fourierGauge`). For `a < L/2`, `V` is an
`IsGaugeField L` and `s = gaugeDir V 1` pointwise (`isGaugeField_of_fourierGauge`).

## Route (all classical, no weak derivatives)

1. `w` is forced: `G_ξ w ξ = |ξ|² w`, so `w(ξ) = 𝓕 s(ξ) ξ / |ξ|²` (`wv`, `wv_eq`), and
   `|w(ξ)| ≤ |ξ|⁻¹ Σⱼ |𝓕 sₖⱼ(ξ)|` (`norm_wv_le`).
2. `𝓕 s` is Schwartz (`HasCompactSupport.toSchwartzMap`), and `|ξ|⁻¹` is integrable near `0` in
   `ℝ³` (`integrableOn_ball_of_norm_le_rpow`), so `|ξ|ⁿ |w(ξ)|` is integrable for every `n`
   (`integrable_pow_mul_of_le_inv`).
3. `V_k = 𝓕⁻(w_k / 2πi)` is `C²` (`Real.contDiff_fourier`), `∂ₘV_k = 𝓕⁻(ξₘ w_k)`
   (`Real.hasFDerivAt_fourier`), so `Φ(DV) = 𝓕⁻(G_ξ w) = 𝓕⁻(𝓕 s) = s` (Fourier inversion;
   `G_ξ w(ξ) = 𝓕 s(ξ)` off the null set `{0}`), and `V → 0` at infinity (Riemann–Lebesgue).
   `V` is the real part of this complex field.
4. Off `Q̄_a`, `Φ(DV) = 0`; its trace gives `div V = 0`, so `DV + DVᵀ = 0`: `V` is a classical
   Killing field there. Then `D²V = 0` (`fderiv_fderiv_eq_zero_of_killing`, the identity
   `∂ⱼ∂ₖVᵢ = ∂ⱼεᵢₖ + ∂ₖεᵢⱼ - ∂ᵢεⱼₖ`), so `V` is affine along every ray `x + t(±eⱼ)` that stays in
   the half-space `{±yⱼ > a}`, and it decays, so `V x = 0` (`eq_zero_off_box_of_killing`).

The weak Killing argument of `HANDOFF_R4.md` is replaced by this smooth one; the shrinking and
mollification that reduce the `L²` case to this one are rung 4c-2.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Complex
open scoped FourierTransform InnerProductSpace Real ContDiff

namespace MathlibExt.Analysis.Scattering.FourierGaugePotential3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)


/-- **Derivative of an inverse Fourier transform.** -/
theorem fderiv_fourierInv_apply {q : R3 → ℂ} (hq : Integrable q)
    (hq1 : Integrable fun ξ : R3 => ‖ξ‖ * ‖q ξ‖) (x u : R3) :
    HasFDerivAt (𝓕⁻ q) (fderiv ℝ (𝓕⁻ q) x) x ∧
    fderiv ℝ (𝓕⁻ q) x u =
      𝓕⁻ (fun ξ => (2 * π * I) * ((⟪ξ, u⟫_ℝ : ℝ) : ℂ) * q ξ) x := by
  set g : R3 → ℂ := fun ξ => q (-ξ) with hg
  have hgi : Integrable g := hq.comp_neg
  have hg1 : Integrable fun ξ : R3 => ‖ξ‖ * ‖g ξ‖ := by
    have := hq1.comp_neg; simpa [hg, norm_neg] using this
  have he : 𝓕⁻ q = 𝓕 g := Real.fourierInv_eq_fourier_comp_neg q
  have hD := Real.hasFDerivAt_fourier hgi hg1 x
  rw [he]
  refine ⟨hD.differentiableAt.hasFDerivAt, ?_⟩
  rw [hD.fderiv]
  have hint : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) := by
    refine Integrable.mono' (hg1.const_mul (2 * π * ‖innerSL ℝ (E := R3)‖))
      (hgi.1.fourierSMulRight) (Eventually.of_forall fun ξ => ?_)
    have := VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) g ξ
    linarith [show 2 * π * ‖innerSL ℝ (E := R3)‖ * ‖ξ‖ * ‖g ξ‖ =
      2 * π * ‖innerSL ℝ (E := R3)‖ * (‖ξ‖ * ‖g ξ‖) by ring]
  rw [Real.fourier_continuousLinearMap_apply hint, Real.fourierInv_eq_fourier_comp_neg]
  refine congrArg (fun F : R3 → ℂ => 𝓕 F x) (funext fun ξ => ?_)
  simp only [VectorFourier.fourierSMulRight_apply, hg, inner_neg_left,
    smul_eq_mul, Complex.real_smul]
  rw [innerSL_apply_apply]
  push_cast
  ring

/-- **Integrability of a `1/|ξ|`-singular symbol.** If `‖F ξ‖ ≤ ‖ξ‖⁻¹ B ξ` with `B` bounded and
`‖ξ‖ⁿ B` integrable for all `n`, then `‖ξ‖ⁿ ‖F ξ‖` is integrable on `ℝ³` for every `n`. -/
theorem integrable_pow_mul_of_le_inv {F : R3 → ℂ} {B : R3 → ℝ} {M : ℝ}
    (hFm : AEStronglyMeasurable F) (hF : ∀ ξ, ‖F ξ‖ ≤ ‖ξ‖⁻¹ * B ξ) (hB0 : ∀ ξ, 0 ≤ B ξ)
    (hBM : ∀ ξ, B ξ ≤ M)
    (hB : ∀ n : ℕ, Integrable fun ξ : R3 => ‖ξ‖ ^ n * B ξ) (n : ℕ) :
    Integrable fun ξ : R3 => ‖ξ‖ ^ n * ‖F ξ‖ := by
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => ‖ξ‖ ^ n * ‖F ξ‖) :=
    (continuous_norm.pow n).aestronglyMeasurable.mul hFm.norm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_mul]
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R3) 1)]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_ball_of_norm_le_rpow (μ := volume) (by simp) (C := M) (α := 1)
        (by simp) ?_ hFm).norm
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.rpow_neg_one]
      calc ‖F ξ‖ ≤ ‖ξ‖⁻¹ * B ξ := hF ξ
        _ ≤ ‖ξ‖⁻¹ * M := mul_le_mul_of_nonneg_left (hBM ξ) (inv_nonneg.2 (norm_nonneg _))
        _ = M * ‖ξ‖⁻¹ := mul_comm _ _
    · have hBi : Integrable B := by simpa using hB 0
      refine Integrable.mono' hBi.integrableOn hFm.norm.restrict ?_
      refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.compl)).2
        (Eventually.of_forall fun ξ hξ => ?_)
      have h1 : 1 ≤ ‖ξ‖ := by simpa using hξ
      rw [norm_norm]
      calc ‖F ξ‖ ≤ ‖ξ‖⁻¹ * B ξ := hF ξ
        _ ≤ 1 * B ξ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (hB0 ξ)
        _ = B ξ := one_mul _
  · refine Integrable.mono' (hB (n - 1)) hmeas (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases eq_or_ne ξ 0 with rfl | h0
    · simp only [norm_zero, zero_pow hn.ne', zero_mul]
      exact mul_nonneg (by positivity) (hB0 0)
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 h0
      have hn' : ‖ξ‖ ^ n = ‖ξ‖ ^ (n - 1) * ‖ξ‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      calc ‖ξ‖ ^ n * ‖F ξ‖ ≤ ‖ξ‖ ^ n * (‖ξ‖⁻¹ * B ξ) :=
            mul_le_mul_of_nonneg_left (hF ξ) (by positivity)
        _ = ‖ξ‖ ^ (n - 1) * B ξ := by rw [hn']; field_simp

/-- Fourier facts for a smooth compactly supported function: rapid decay of `𝓕 s`, a uniform
bound, and Fourier inversion. -/
theorem fourier_facts_of_compactSupport {s : R3 → ℂ} (hs : ContDiff ℝ ∞ s)
    (hc : HasCompactSupport s) :
    Continuous (𝓕 s) ∧ (∀ n : ℕ, Integrable fun ξ : R3 => ‖ξ‖ ^ n * ‖𝓕 s ξ‖) ∧
      (∀ ξ, ‖𝓕 s ξ‖ ≤ ∫ x, ‖s x‖) ∧ 𝓕⁻ (𝓕 s) = s := by
  set φ := hc.toSchwartzMap hs
  have hφ : (φ : R3 → ℂ) = s := rfl
  have hF : ((𝓕 φ : SchwartzMap R3 ℂ) : R3 → ℂ) = 𝓕 s := by
    rw [SchwartzMap.fourier_coe, hφ]
  refine ⟨hF ▸ (𝓕 φ).continuous, fun n => ?_, fun ξ => Real.norm_fourier_le_integral_norm s ξ,
    ?_⟩
  · have := (𝓕 φ).integrable_pow_mul volume n
    rwa [hF] at this
  · refine Continuous.fourierInv_fourier_eq hs.continuous ?_ ?_
    · rw [← hφ]; exact φ.integrable
    · rw [← hF]; exact (𝓕 φ).integrable

/-- Linearity of `𝓕⁻` on integrable functions. -/
theorem fourierInv_add_apply {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (x : R3) :
    𝓕⁻ (fun ξ => f ξ + g ξ) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  simp only [Real.fourierInv_eq, smul_add]
  refine integral_add ?_ ?_
  · exact (Real.fourierIntegral_convergent_iff (-x)).2 hf |>.congr (Eventually.of_forall
      fun ξ => by simp)
  · exact (Real.fourierIntegral_convergent_iff (-x)).2 hg |>.congr (Eventually.of_forall
      fun ξ => by simp)

theorem fourierInv_sub_apply {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (x : R3) :
    𝓕⁻ (fun ξ => f ξ - g ξ) x = 𝓕⁻ f x - 𝓕⁻ g x := by
  simp only [Real.fourierInv_eq, smul_sub]
  refine integral_sub ?_ ?_
  · exact (Real.fourierIntegral_convergent_iff (-x)).2 hf |>.congr (Eventually.of_forall
      fun ξ => by simp)
  · exact (Real.fourierIntegral_convergent_iff (-x)).2 hg |>.congr (Eventually.of_forall
      fun ξ => by simp)

theorem fourierInv_sum_apply {f : Fin 3 → R3 → ℂ} (hf : ∀ m, Integrable (f m)) (x : R3) :
    𝓕⁻ (fun ξ => ∑ m, f m ξ) x = ∑ m, 𝓕⁻ (f m) x := by
  simp only [Real.fourierInv_eq, Finset.smul_sum]
  refine integral_finsetSum _ fun m _ => ?_
  exact (Real.fourierIntegral_convergent_iff (-x)).2 (hf m) |>.congr (Eventually.of_forall
      fun ξ => by simp)

theorem fourierInv_congr_ae {f g : R3 → ℂ} (h : f =ᵐ[volume] g) (x : R3) :
    𝓕⁻ f x = 𝓕⁻ g x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae h _

/-- Fourier gauge symbol `(G_ξ w)ᵢⱼ = ξᵢ wⱼ + ξⱼ wᵢ - δᵢⱼ ξ·w` (as AH62's `fourierAnisoGauge`). -/
def gaugeSym (ξ : R3) (w : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  (ξ i : ℂ) * w j + (ξ j : ℂ) * w i - if i = j then ∑ m : Fin 3, (ξ m : ℂ) * w m else 0

theorem norm_sq_eq_sum (ξ : R3) : ‖ξ‖ ^ 2 = ∑ j : Fin 3, ξ j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp [sq_abs]

/-- `G_ξ w ξ = |ξ|² w`: the gauge symbol determines `w`. -/
theorem sum_gaugeSym_mul (ξ : R3) (w : Fin 3 → ℂ) (k : Fin 3) :
    ∑ j : Fin 3, gaugeSym ξ w k j * (ξ j : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * w k := by
  rw [norm_sq_eq_sum]
  push_cast
  fin_cases k <;> simp [gaugeSym, Fin.sum_univ_three] <;> ring

/-- The forced potential symbol `w(ξ) = Ŝ(ξ) ξ / |ξ|²`. -/
noncomputable def wv (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) (k : Fin 3) : ℂ :=
  (∑ j : Fin 3, 𝓕 (S k j) ξ * (ξ j : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)

theorem wv_eq {S : Fin 3 → Fin 3 → R3 → ℂ} {ξ : R3} (hξ : ξ ≠ 0) {w : Fin 3 → ℂ}
    (h : ∀ i j, 𝓕 (S i j) ξ = gaugeSym ξ w i j) : wv S ξ = w := by
  funext k
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  simp only [wv, h, sum_gaugeSym_mul]
  field_simp

theorem norm_wv_le (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) (k : Fin 3) :
    ‖wv S ξ k‖ ≤ ‖ξ‖⁻¹ * ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [wv]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hnum : ‖∑ j : Fin 3, 𝓕 (S k j) ξ * (ξ j : ℂ)‖ ≤ (∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) * ‖ξ‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le ξ j) (norm_nonneg _)
  rw [wv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  calc _ ≤ (∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) * ‖ξ‖ := hnum
    _ = ‖ξ‖⁻¹ * (∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) * ‖ξ‖ ^ 2 := by field_simp

/-- The potential symbol `q_k = w_k / (2πi)`. -/
noncomputable def qv (S : Fin 3 → Fin 3 → R3 → ℂ) (k : Fin 3) (ξ : R3) : ℂ :=
  wv S ξ k / (2 * π * I)

/-- The complex potential `V_k = 𝓕⁻ q_k`. -/
noncomputable def Vc (S : Fin 3 → Fin 3 → R3 → ℂ) (k : Fin 3) : R3 → ℂ := 𝓕⁻ (qv S k)

section Potential

variable {S : Fin 3 → Fin 3 → R3 → ℂ}

theorem aestronglyMeasurable_wv (hS : ∀ i j, Continuous (𝓕 (S i j))) (k : Fin 3) :
    AEStronglyMeasurable (fun ξ => wv S ξ k) := by
  have h1 : Measurable fun ξ : R3 => ∑ j : Fin 3, 𝓕 (S k j) ξ * (ξ j : ℂ) :=
    (continuous_finsetSum _ fun j _ => (hS k j).mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)).measurable
  have h2 : Measurable fun ξ : R3 => ((‖ξ‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  exact (h1.div h2).aestronglyMeasurable

theorem aestronglyMeasurable_qv (hS : ∀ i j, Continuous (𝓕 (S i j))) (k : Fin 3) :
    AEStronglyMeasurable (qv S k) := by
  have : qv S k = fun ξ => wv S ξ k * (2 * π * I)⁻¹ := funext fun ξ => div_eq_mul_inv _ _
  rw [this]
  exact (aestronglyMeasurable_wv hS k).mul_const _

/-- Bound `‖q_k(ξ)‖ ≤ ‖ξ‖⁻¹ B(ξ)`. -/
theorem norm_qv_le (k : Fin 3) (ξ : R3) :
    ‖qv S k ξ‖ ≤ ‖ξ‖⁻¹ * ((2 * π)⁻¹ * ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) := by
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; simp
  rw [qv, norm_div, h2, div_eq_mul_inv]
  calc ‖wv S ξ k‖ * (2 * π)⁻¹ ≤ (‖ξ‖⁻¹ * ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) * (2 * π)⁻¹ :=
        mul_le_mul_of_nonneg_right (norm_wv_le S ξ k) (by positivity)
    _ = _ := by ring

theorem tendsto_Vc (k : Fin 3) : Tendsto (Vc S k) (cocompact R3) (𝓝 0) := by
  rw [Vc, Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

variable (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) (hSc : ∀ i j, HasCompactSupport (S i j))
include hS hSc

theorem integrable_pow_mul_qv (k : Fin 3) (n : ℕ) :
    Integrable fun ξ : R3 => ‖ξ‖ ^ n * ‖qv S k ξ‖ := by
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  refine integrable_pow_mul_of_le_inv (M := (2 * π)⁻¹ * ∑ j : Fin 3, ∫ x, ‖S k j x‖)
    (B := fun ξ => (2 * π)⁻¹ * ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) ?_ (norm_qv_le k)
    (fun ξ => by positivity) (fun ξ => ?_) (fun m => ?_) n
  · exact aestronglyMeasurable_qv (fun i j => (hF i j).1) k
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hF k j).2.2.1 ξ)
      (by positivity)
  · simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun j _ => ?_
    have := ((hF k j).2.1 m).const_mul (2 * π)⁻¹
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only
    ring

theorem integrable_qv (k : Fin 3) : Integrable (qv S k) := by
  have := integrable_pow_mul_qv hS hSc k 0
  simp only [pow_zero, one_mul] at this
  exact (integrable_norm_iff (aestronglyMeasurable_qv (fun i j =>
    (fourier_facts_of_compactSupport (hS i j) (hSc i j)).1) k)).1 this

theorem contDiff_Vc (k : Fin 3) : ContDiff ℝ 2 (Vc S k) := by
  rw [Vc, Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier fun n _ => ?_
  have := (integrable_pow_mul_qv hS hSc k n).comp_neg
  simpa [norm_neg] using this


end Potential

section Gauge

variable {S : Fin 3 → Fin 3 → R3 → ℂ}
variable (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) (hSc : ∀ i j, HasCompactSupport (S i j))
include hS hSc

theorem integrable_coord_mul_wv (k m : Fin 3) :
    Integrable fun ξ : R3 => (ξ m : ℂ) * wv S ξ k := by
  have h1 := (integrable_pow_mul_qv hS hSc k 1).const_mul (2 * π)
  have hm : AEStronglyMeasurable (fun ξ : R3 => (ξ m : ℂ) * wv S ξ k) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous
      |>.aestronglyMeasurable).mul (aestronglyMeasurable_wv (fun i j =>
        (fourier_facts_of_compactSupport (hS i j) (hSc i j)).1) k)
  refine Integrable.mono' h1 hm (Eventually.of_forall fun ξ => ?_)
  have hq : wv S ξ k = (2 * π * I) * qv S k ξ := by
    rw [qv]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; simp
  rw [norm_mul, hq, norm_mul, h2, Complex.norm_real, pow_one]
  have : ‖ξ m‖ ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ m
  have hq0 := norm_nonneg (qv S k ξ)
  have hp := Real.pi_pos
  calc ‖ξ m‖ * (2 * π * ‖qv S k ξ‖) ≤ ‖ξ‖ * (2 * π * ‖qv S k ξ‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 * π * (‖ξ‖ * ‖qv S k ξ‖) := by ring

theorem fderiv_Vc_apply (k m : Fin 3) (x : R3) :
    fderiv ℝ (Vc S k) x (EuclideanSpace.single m 1) =
      𝓕⁻ (fun ξ : R3 => (ξ m : ℂ) * wv S ξ k) x := by
  have h1 := integrable_pow_mul_qv hS hSc k 1
  simp only [pow_one] at h1
  rw [Vc, (fderiv_fourierInv_apply (integrable_qv hS hSc k) h1 x _).2]
  refine congrArg (fun F : R3 → ℂ => 𝓕⁻ F x) (funext fun ξ => ?_)
  rw [qv]
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- **The potential solves `Φ(DV) = S`.** If `𝓕 S(ξ) = G_ξ w(ξ)` for every `ξ ≠ 0`, then
`∂ⱼVᵢ + ∂ᵢVⱼ - δᵢⱼ div V = Sᵢⱼ` everywhere. -/
theorem symTr_fderiv_Vc
    (hG : ∀ ξ : R3, ξ ≠ 0 → ∃ w : Fin 3 → ℂ, ∀ i j, 𝓕 (S i j) ξ = gaugeSym ξ w i j)
    (x : R3) (i j : Fin 3) :
    fderiv ℝ (Vc S i) x (EuclideanSpace.single j 1) +
      fderiv ℝ (Vc S j) x (EuclideanSpace.single i 1) -
      (if i = j then ∑ m : Fin 3, fderiv ℝ (Vc S m) x (EuclideanSpace.single m 1) else 0) =
      S i j x := by
  have hI := fun k m => integrable_coord_mul_wv hS hSc k m
  simp only [fderiv_Vc_apply hS hSc]
  have hae : (fun ξ : R3 => gaugeSym ξ (wv S ξ) i j) =ᵐ[volume] 𝓕 (S i j) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with ξ hξ
    obtain ⟨w, hw⟩ := hG ξ hξ
    rw [wv_eq hξ hw, hw]
  rw [← (fourier_facts_of_compactSupport (hS i j) (hSc i j)).2.2.2, ← fourierInv_congr_ae hae]
  unfold gaugeSym
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [fourierInv_sub_apply (f := fun ξ => (ξ i : ℂ) * wv S ξ i + (ξ i : ℂ) * wv S ξ i)
      ((hI i i).add (hI i i)) (integrable_finsetSum _ fun m _ => hI m m),
      fourierInv_add_apply (hI i i) (hI i i), fourierInv_sum_apply (fun m => hI m m)]
  · simp only [hij, ite_false, sub_zero]
    rw [fourierInv_add_apply (hI j i) (hI i j), add_comm]

end Gauge

/-- Basis vector. -/
noncomputable abbrev e3 (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- **Killing ⇒ second derivatives vanish (classical, `C²`).** If `∂ₖVᵢ + ∂ᵢVₖ = 0` on an open set
`U`, then `D²V = 0` on `U`. -/
theorem fderiv_fderiv_eq_zero_of_killing {V : R3 → R3} (hV : ContDiff ℝ 2 V) {U : Set R3}
    (hU : IsOpen U)
    (hK : ∀ x ∈ U, ∀ i k : Fin 3, fderiv ℝ V x (e3 k) i + fderiv ℝ V x (e3 i) k = 0)
    {x : R3} (hx : x ∈ U) : fderiv ℝ (fderiv ℝ V) x = 0 := by
  have hdiff : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ V x :=
    (hV.contDiffAt).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  -- a i j k = ∂ⱼ∂ₖ Vᵢ
  set a : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => fderiv ℝ (fderiv ℝ V) x (e3 j) (e3 k) i
    with ha
  have hS : ∀ i j k, a i j k = a i k j := fun i j k => by
    simp only [ha]; rw [hsymm (e3 j) (e3 k)]
  have hA : ∀ i j k, a i j k + a k j i = 0 := fun i j k => by
    -- derivative of the vanishing function y ↦ ∂ₖVᵢ y + ∂ᵢVₖ y at x in direction j
    have hloc : (fun y => fderiv ℝ V y (e3 k) i + fderiv ℝ V y (e3 i) k) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hK y hy i k
    have hd : HasFDerivAt (fun y => fderiv ℝ V y (e3 k) i + fderiv ℝ V y (e3 i) k)
        ((((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.apply ℝ R3 (e3 k)).comp (fderiv ℝ (fderiv ℝ V) x)))) +
         (((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.apply ℝ R3 (e3 i)).comp (fderiv ℝ (fderiv ℝ V) x))))) x := by
      have h0 := (hdiff x).hasFDerivAt
      have h1 := ((ContinuousLinearMap.apply ℝ R3 (e3 k)).hasFDerivAt.comp x h0)
      have h2 := ((ContinuousLinearMap.apply ℝ R3 (e3 i)).hasFDerivAt.comp x h0)
      have h1' := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x h1
      have h2' := (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp x h2
      exact h1'.add h2'
    have h0 : HasFDerivAt (fun y => fderiv ℝ V y (e3 k) i + fderiv ℝ V y (e3 i) k) 0 x :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hloc
    have := congrArg (fun T : R3 →L[ℝ] ℝ => T (e3 j)) (hd.unique h0)
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, FunLike.coe_zero, Pi.zero_apply] at this
    exact this
  have hz : ∀ i j k, a i j k = 0 := fun i j k => by
    have := hA i j k; have := hA k i j; have := hA j k i
    have := hS i j k; have := hS k j i; have := hS j i k; have := hS k i j; have := hS j k i
    have := hS i k j
    linarith
  have hz' : ∀ i j k, fderiv ℝ (fderiv ℝ V) x (e3 j) (e3 k) i = 0 := hz
  -- conclude by bilinearity
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  ext i
  have hu : u = ∑ j, u j • e3 j := by
    simpa [e3] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u).symm
  have hw : w = ∑ k, w k • e3 k := by
    simpa [e3] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  rw [hu, hw]
  simp [map_sum, map_smul, hz']

/-- **A Killing field decaying along a ray vanishes at its start.** If `D²V = 0` along the ray
`p + t e`, `t ≥ 0`, and `V(p + t e) → 0`, then `V p = 0`. -/
theorem eq_zero_of_fderiv_fderiv_eq_zero_ray {V : R3 → R3} (hV : ContDiff ℝ 2 V) {p e : R3}
    (h2 : ∀ t : ℝ, 0 ≤ t → fderiv ℝ (fderiv ℝ V) (p + t • e) = 0)
    (hlim : Tendsto (fun t : ℝ => V (p + t • e)) atTop (𝓝 0)) : V p = 0 := by
  have hdV : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  -- the velocity `c t = DV(p + t e) e` is constant on `[0, ∞)`
  set c : ℝ → R3 := fun t => fderiv ℝ V (p + t • e) e with hc
  have hcd : ∀ t : ℝ, 0 ≤ t → HasDerivAt c 0 t := fun t ht => by
    have h := ((hdiff (p + t • e)).hasFDerivAt.comp_hasDerivAt t (hline t))
    have h' := ((ContinuousLinearMap.apply ℝ R3 e).hasFDerivAt.comp_hasDerivAt t h)
    simpa [Function.comp_def, h2 t ht] using h'
  have hcconst : ∀ t : ℝ, 0 ≤ t → c t = c 0 := fun t ht => by
    have := constant_of_has_deriv_right_zero (f := c) (a := 0) (b := t)
      (fun s hs => (hcd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hcd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    exact this
  -- so `f t - t c 0` is constant
  set f : ℝ → R3 := fun t => V (p + t • e) with hf
  have hfd : ∀ t : ℝ, HasDerivAt f (c t) t := fun t =>
    (hdV (p + t • e)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hgconst : ∀ t : ℝ, 0 ≤ t → f t - t • c 0 = f 0 := fun t ht => by
    have hgd : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => f s - s • c 0) 0 s := fun s hs => by
      have := (hfd s).sub ((hasDerivAt_id s).smul_const (c 0))
      rw [hcconst s hs, one_smul, sub_self] at this
      exact this
    have := constant_of_has_deriv_right_zero (f := fun s => f s - s • c 0) (a := 0) (b := t)
      (fun s hs => (hgd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa using this
  -- `c 0 = f (t+1) - f t → 0`
  have hc0 : c 0 = 0 := by
    have hdiff1 : ∀ t : ℝ, 0 ≤ t → f (t + 1) - f t = c 0 := fun t ht => by
      have h1 := hgconst (t + 1) (by linarith)
      have h0 := hgconst t ht
      have : f (t + 1) - f t = (f (t + 1) - (t + 1) • c 0) - (f t - t • c 0) + c 0 := by
        rw [add_smul, one_smul]; abel
      rw [this, h1, h0, sub_self, zero_add]
    have hT : Tendsto (fun t : ℝ => f (t + 1) - f t) atTop (𝓝 (0 - 0)) :=
      (hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hlim
    rw [sub_zero] at hT
    have hT' : Tendsto (fun t : ℝ => f (t + 1) - f t) atTop (𝓝 (c 0)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ici_mem_atTop 0)
        fun t ht => (hdiff1 t ht).symm)
    exact tendsto_nhds_unique hT' hT
  -- then `f` is constant on `[0, ∞)` with limit `0`
  have hfc : Tendsto (fun t : ℝ => f t) atTop (𝓝 (f 0)) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht => by
      have := hgconst t ht; rw [hc0, smul_zero, sub_zero] at this; exact this.symm)
  have := tendsto_nhds_unique hfc hlim
  simpa [hf] using this

/-- **A Killing field decaying at infinity vanishes off a cube.** If `∂ₖVᵢ + ∂ᵢVₖ = 0` wherever
some coordinate satisfies `|x j| > a`, and `V → 0` at infinity, then `V = 0` there. -/
theorem eq_zero_off_box_of_killing {V : R3 → R3} (hV : ContDiff ℝ 2 V) (a : ℝ)
    (hK : ∀ x : R3, (∃ j, a < |x j|) → ∀ i k : Fin 3,
      fderiv ℝ V x (e3 k) i + fderiv ℝ V x (e3 i) k = 0)
    (hdec : Tendsto V (cocompact R3) (𝓝 0)) (x : R3) (hx : ∃ j, a < |x j|) : V x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have hcont : Continuous fun y : R3 => y j := (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous
  -- the side of the cube `x` lies on, and a ray along `±e_j` that stays on that side
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a < σ * x j := by
    rcases le_or_gt 0 (x j) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h] at hj; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h] at hj; linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set U : Set R3 := {y | a < σ * y j} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul hcont)
  have hUK : ∀ y ∈ U, ∀ i k : Fin 3, fderiv ℝ V y (e3 k) i + fderiv ℝ V y (e3 i) k = 0 :=
    fun y hy => hK y ⟨j, by
      have : a < σ * y j := hy
      rcases hσ with rfl | rfl
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
  set e : R3 := σ • e3 j
  have hray : ∀ t : ℝ, 0 ≤ t → x + t • e ∈ U := fun t ht => by
    change a < σ * (x + t • e) j
    have : (x + t • e) j = x j + t * σ := by simp [e, e3]
    rw [this, mul_add, ← mul_assoc, mul_comm σ t, mul_assoc, hσ2]; linarith
  refine eq_zero_of_fderiv_fderiv_eq_zero_ray hV
    (fun t ht => fderiv_fderiv_eq_zero_of_killing hV hU hUK (hray t ht)) ?_
  refine hdec.comp ?_
  have hne : e ≠ 0 := by
    intro h0
    have := congrArg (fun y : R3 => y j) h0
    simp [e, e3] at this
    rcases hσ with rfl | rfl <;> norm_num at this
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hn : Tendsto (fun t : ℝ => t * ‖e‖ - ‖x‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hne))
  refine tendsto_atTop_mono' _ (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht => ?_) hn
  have h1 : ‖t • e‖ ≤ ‖x + t • e‖ + ‖x‖ := by
    calc ‖t • e‖ = ‖(x + t • e) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • e‖ + ‖x‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h1
  linarith


theorem fderiv_apply_coord {V : R3 → R3} (hV : Differentiable ℝ V) (x u : R3) (i : Fin 3) :
    fderiv ℝ V x u i = fderiv ℝ (fun z => V z i) x u := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x (hV x).hasFDerivAt).fderiv
  have he : (fun z => V z i) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ V := by
    funext z; simp
  rw [he, h]
  simp

/-- **Smooth core (`AH79B` R4c-1).** A smooth, compactly supported real symmetric-index field
`s` supported in the cube `{|xⱼ| ≤ a}` whose Fourier transform has the gauge form
`𝓕 s(ξ) = G_ξ w(ξ)` at every `ξ ≠ 0` is `Φ(DV)` for a `C²` field `V` vanishing off that cube. -/
theorem exists_potential_of_fourierGauge {s : Fin 3 → Fin 3 → R3 → ℝ} {a : ℝ}
    (hs : ∀ i j, ContDiff ℝ ∞ (s i j))
    (hsupp : ∀ x : R3, (∃ j, a < |x j|) → ∀ i j, s i j x = 0)
    (hbdd : ∀ i j, HasCompactSupport (s i j))
    (hG : ∀ ξ : R3, ξ ≠ 0 → ∃ w : Fin 3 → ℂ,
      ∀ i j, 𝓕 (fun x => (s i j x : ℂ)) ξ = gaugeSym ξ w i j) :
    ∃ V : R3 → R3, ContDiff ℝ 2 V ∧ (∀ x, (∃ j, a < |x j|) → V x = 0) ∧
      ∀ x i j, fderiv ℝ (fun z => V z i) x (EuclideanSpace.single j 1) +
        fderiv ℝ (fun z => V z j) x (EuclideanSpace.single i 1) -
        (if i = j then ∑ m : Fin 3, fderiv ℝ (fun z => V z m) x (EuclideanSpace.single m 1)
          else 0) = s i j x := by
  set S : Fin 3 → Fin 3 → R3 → ℂ := fun i j x => (s i j x : ℂ) with hSdef
  have hS : ∀ i j, ContDiff ℝ ∞ (S i j) := fun i j => Complex.ofRealCLM.contDiff.comp (hs i j)
  have hSc : ∀ i j, HasCompactSupport (S i j) := fun i j =>
    (hbdd i j).comp_left Complex.ofReal_zero
  set V : R3 → R3 := fun z => WithLp.toLp 2 (fun k => (Vc S k z).re) with hVdef
  have hVk : ∀ k, (fun z => V z k) = fun z => (Vc S k z).re := fun k => rfl
  have hVkd : ∀ k, ContDiff ℝ 2 fun z => V z k := fun k => by
    rw [hVk]; exact Complex.reCLM.contDiff.comp (contDiff_Vc hS hSc k)
  have hVc2 : ContDiff ℝ 2 V := (contDiff_piLp 2).2 hVkd
  have hre : ∀ k x u, fderiv ℝ (fun z => V z k) x u = (fderiv ℝ (Vc S k) x u).re := by
    intro k x u
    rw [hVk]
    have hd := ((contDiff_Vc hS hSc k).differentiable (by norm_num) x).hasFDerivAt
    have := (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
    exact congrArg (fun T : R3 →L[ℝ] ℝ => T u) this
  have hPhi : ∀ x i j, fderiv ℝ (fun z => V z i) x (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z => V z j) x (EuclideanSpace.single i 1) -
      (if i = j then ∑ m : Fin 3, fderiv ℝ (fun z => V z m) x (EuclideanSpace.single m 1)
        else 0) = s i j x := by
    intro x i j
    have h := congrArg Complex.re (symTr_fderiv_Vc hS hSc hG x i j)
    simp only [hre]
    rw [show s i j x = (S i j x).re by simp [hSdef]]
    rw [← h]
    split_ifs <;> simp [Complex.re_sum]
  refine ⟨V, hVc2, fun x hx => ?_, hPhi⟩
  have hdV : Differentiable ℝ V := hVc2.differentiable (by norm_num)
  have hdec : Tendsto V (cocompact R3) (𝓝 0) := by
    have : Tendsto (fun z => fun k => (Vc S k z).re) (cocompact R3) (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun k => ?_
      have := (Complex.continuous_re.tendsto 0).comp (tendsto_Vc (S := S) k)
      rw [Complex.zero_re] at this
      exact this
    have hc := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto 0
    have := hc.comp this
    rw [WithLp.toLp_zero] at this
    exact this
  refine eq_zero_off_box_of_killing hVc2 a (fun y hy i k => ?_) hdec x hx
  -- off the cube `Φ(DV) = 0`; its trace gives `div V = 0`, hence `∂ₖVᵢ + ∂ᵢVₖ = 0`
  rw [fderiv_apply_coord hdV, fderiv_apply_coord hdV]
  have h0 : ∀ i j, fderiv ℝ (fun z => V z i) y (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z => V z j) y (EuclideanSpace.single i 1) -
      (if i = j then ∑ m : Fin 3, fderiv ℝ (fun z => V z m) y (EuclideanSpace.single m 1)
        else 0) = 0 := fun i j => by rw [hPhi, hsupp y hy]
  have hdiv : ∑ m : Fin 3, fderiv ℝ (fun z => V z m) y (EuclideanSpace.single m 1) = 0 := by
    have h00 := h0 0 0; have h11 := h0 1 1; have h22 := h0 2 2
    simp only [ite_true, Fin.sum_univ_three] at h00 h11 h22 ⊢
    linarith
  have := h0 i k
  by_cases hik : i = k
  · subst hik; simp only [ite_true, hdiv, sub_zero] at this; simpa [e3] using this
  · simp only [hik, ite_false, sub_zero] at this; simpa [e3, add_comm] using this


/-! ## Bridge to the repo's gauge directions -/

section Bridge

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-- **Smooth core, repo form.** A smooth matrix field `T`, zero off the closed cube `Q̄_s` with
`s < L`, whose entries have the Fourier gauge form at every `ξ ≠ 0`, is the gauge direction
`gaugeDir V 1` of an `IsGaugeField L V (Q̄_s)`. -/
theorem isGaugeField_of_fourierGauge {T : R3 → M3} {s L : ℝ} (hsL : s < L)
    (hT : ∀ i j, ContDiff ℝ ∞ fun x => T x i j)
    (hsupp : ∀ x, x ∉ closedBox3 s → T x = 0)
    (hG : ∀ ξ : R3, ξ ≠ 0 → ∃ w : Fin 3 → ℂ,
      ∀ i j, 𝓕 (fun x => (T x i j : ℂ)) ξ = gaugeSym ξ w i j) :
    ∃ V : R3 → R3, IsGaugeField L V (closedBox3 s) ∧
      ∀ x, gaugeDir V (fun _ => (1 : M3)) x = T x := by
  have hoff : ∀ x : R3, (∃ j, s / 2 < |x j|) → x ∉ closedBox3 s := by
    rintro x ⟨j, hj⟩ hx
    have := hx j
    rw [Set.mem_Icc] at this
    exact absurd (abs_le.2 ⟨by linarith [this.1], this.2⟩) (not_le.2 hj)
  have hcs : ∀ i j, HasCompactSupport fun x => T x i j := fun i j => by
    refine HasCompactSupport.intro (isCompact_closedBox3 s) fun x hx => ?_
    rw [hsupp x hx]; rfl
  obtain ⟨V, hV2, hVz, hPhi⟩ := exists_potential_of_fourierGauge (s := fun i j x => T x i j)
    (a := s / 2) hT (fun x hx i j => by rw [hsupp x (hoff x hx)]; rfl) hcs hG
  have hdV : Differentiable ℝ V := hV2.differentiable (by norm_num)
  refine ⟨V, ⟨hV2, isCompact_closedBox3 s, fun x hx i => ?_, fun x hx => hVz x ?_⟩, fun x => ?_⟩
  · have := hx i
    rw [Set.mem_Icc] at this
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [this.1], this.2⟩) (by linarith)
  · by_contra h
    push Not at h
    exact hx fun j => ⟨by linarith [neg_abs_le (x j), h j], le_trans (le_abs_self _) (h j)⟩
  · rw [gaugeDir_one]
    ext i j
    have h := hPhi x i j
    simp only [symTr, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, smul_eq_mul,
      gaugeJac_apply_eq hdV]
    rw [← h]
    split_ifs <;> simp

end Bridge

end MathlibExt.Analysis.Scattering.FourierGaugePotential3D
