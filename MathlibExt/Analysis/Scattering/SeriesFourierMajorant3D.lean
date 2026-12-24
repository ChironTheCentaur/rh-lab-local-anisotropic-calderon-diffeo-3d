/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Fourier integrals against products of lattice series (`AH79B` rung 5, data to defect)

Let `p, q` be given on a set `Ω` by lattice series `Σ_k a_k e^{iθ k·x}` with `|a_k| ≤ P k`, and let
`f` be integrable and zero off `Ω`. Then
`|∫ f(x) e^{-2πi x·ξ} p(x) q(x) dx| ≤ Σ_{k,l} P_k Q_l |𝓕 f (ξ - θ(k+l)/2π)|`
(`enorm_integral_mul_le_maj`): the bound depends on the coefficients through their majorants only.
A majorant of this type is bounded in `L²(dξ)` by `(ΣP)(ΣQ) ‖f‖_{L²}` (`eLpNorm_maj_le`), by
Cauchy–Schwarz, translation invariance and Plancherel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ENNReal FourierTransform

namespace MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-! ## Lattice series with a coefficient majorant -/

/-- On `Ω`, `p` is a lattice series with coefficients bounded by `P`. -/
def IsSer (θ : ℝ) (Ω : Set R3) (P : K3 → ℝ) (p : R3 → ℂ) : Prop :=
  ∃ a : K3 → ℂ, (∀ k, ‖a k‖ ≤ P k) ∧ ∀ x ∈ Ω, HasSum (fun k => a k * ex θ (lat k 0) x) (p x)

theorem IsSer.mono {θ : ℝ} {Ω : Set R3} {P P' : K3 → ℝ} {p : R3 → ℂ} (h : IsSer θ Ω P p)
    (hP : ∀ k, P k ≤ P' k) : IsSer θ Ω P' p := by
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨a, fun k => (ha k).trans (hP k), hs⟩

theorem IsSer.add {θ : ℝ} {Ω : Set R3} {P Q : K3 → ℝ} {p q : R3 → ℂ} (hp : IsSer θ Ω P p)
    (hq : IsSer θ Ω Q q) : IsSer θ Ω (fun k => P k + Q k) fun x => p x + q x := by
  obtain ⟨a, ha, hs⟩ := hp
  obtain ⟨b, hb, ht⟩ := hq
  refine ⟨fun k => a k + b k, fun k => (norm_add_le _ _).trans (add_le_add (ha k) (hb k)),
    fun x hx => ?_⟩
  simpa only [add_mul] using (hs x hx).add (ht x hx)

theorem IsSer.const_mul {θ : ℝ} {Ω : Set R3} {P : K3 → ℝ} {p : R3 → ℂ} (hp : IsSer θ Ω P p)
    (c : ℂ) : IsSer θ Ω (fun k => ‖c‖ * P k) fun x => c * p x := by
  obtain ⟨a, ha, hs⟩ := hp
  refine ⟨fun k => c * a k, fun k => ?_, fun x hx => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)
  · simpa only [mul_assoc] using (hs x hx).mul_left c

theorem isSer_one (θ : ℝ) (Ω : Set R3) : IsSer θ Ω (Pi.single 0 1) fun _ => 1 := by
  refine ⟨Pi.single 0 1, fun k => ?_, fun x _ => ?_⟩
  · by_cases h : k = 0
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · have h0 : lat (0 : K3) 0 = 0 := by ext i; simp
    have := hasSum_single (f := fun k : K3 => (Pi.single 0 1 : K3 → ℂ) k * ex θ (lat k 0) x) 0
      (fun k hk => by simp [Pi.single_eq_of_ne hk])
    simpa [h0, ex_zero] using this

/-! ## The majorant -/

/-- `Σ_{k,l} P_k Q_l |𝓕 f (ξ - θ(k+l)/2π)|`. -/
def maj (θ : ℝ) (P Q : K3 → ℝ) (f : R3 → ℂ) (ξ : R3) : ℝ≥0∞ :=
  ∑' m : K3 × K3, ENNReal.ofReal (P m.1 * Q m.2) *
    ‖𝓕 f (ξ - (θ / (2 * π)) • (lat m.1 0 + lat m.2 0))‖ₑ

theorem continuous_fourier' {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem measurable_maj {θ : ℝ} {P Q : K3 → ℝ} {f : R3 → ℂ} (hf : Integrable f) :
    Measurable (maj θ P Q f) := by
  refine Measurable.tsum fun m => Measurable.const_mul ?_ _
  exact ((continuous_fourier' hf).comp (continuous_id.sub continuous_const)).measurable.eNorm

/-- Modulation is a shift on the Fourier side. -/
theorem integral_mul_ex (θ : ℝ) (f : R3 → ℂ) (κ ξ : R3) :
    ∫ x, f x * Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * ex θ κ x =
      𝓕 f (ξ - (θ / (2 * π)) • κ) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ex]
  rw [mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  rw [inner_sub_right, inner_smul_right, real_inner_comm κ x]
  push_cast
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- **The Fourier integral against two lattice series is controlled by the majorant.** -/
theorem enorm_integral_mul_le_maj {θ : ℝ} {Ω : Set R3} {P Q : K3 → ℝ} {p q : R3 → ℂ}
    (hP : Summable P) (hQ : Summable Q) (hp : IsSer θ Ω P p) (hq : IsSer θ Ω Q q)
    {f : R3 → ℂ} (hf : Integrable f) (hf0 : ∀ x ∉ Ω, f x = 0) (ξ : R3) :
    ‖∫ x, f x * Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (p x * q x)‖ₑ ≤
      maj θ P Q f ξ := by
  obtain ⟨a, ha, hs⟩ := hp
  obtain ⟨b, hb, ht⟩ := hq
  have hP0 : ∀ k, 0 ≤ P k := fun k => (norm_nonneg _).trans (ha k)
  have hQ0 : ∀ k, 0 ≤ Q k := fun k => (norm_nonneg _).trans (hb k)
  set E : R3 → ℂ := fun x => Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) with hE
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hEc : Continuous E := by
    simp only [hE]; fun_prop
  have hexc : ∀ κ : R3, Continuous (ex θ κ) := fun κ => by unfold ex; fun_prop
  set F : K3 × K3 → R3 → ℂ := fun m x =>
    (a m.1 * b m.2) * (f x * E x * ex θ (lat m.1 0 + lat m.2 0) x) with hF
  have hFi : ∀ m, Integrable (F m) := fun m => by
    refine Integrable.const_mul ?_ _
    refine (hf.mul_bdd (c := 1) (hEc.mul (hexc (lat m.1 0 + lat m.2 0))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)).congr (Eventually.of_forall fun x => ?_)
    · rw [Pi.mul_apply, norm_mul, hEn, norm_ex, mul_one]
    · simp only [Pi.mul_apply, mul_assoc]
  have hFn : ∀ m, ∫ x, ‖F m x‖ = ‖a m.1‖ * ‖b m.2‖ * ∫ x, ‖f x‖ := fun m => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, norm_mul, hEn, norm_ex, mul_one]
  have hsum : Summable fun m => ∫ x, ‖F m x‖ := by
    simp only [hFn]
    refine Summable.mul_right _ ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun m => mul_le_mul (ha m.1) (hb m.2) (norm_nonneg _) (hP0 _)) ?_
    exact hP.mul_of_nonneg hQ hP0 hQ0
  have hpt : ∀ x, HasSum (fun m => F m x) (f x * E x * (p x * q x)) := fun x => by
    by_cases hx : x ∈ Ω
    · have hsn : Summable fun k => ‖a k * ex θ (lat k 0) x‖ := by
        simp only [norm_mul, norm_ex, mul_one]
        exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha hP
      have htn : Summable fun k => ‖b k * ex θ (lat k 0) x‖ := by
        simp only [norm_mul, norm_ex, mul_one]
        exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hQ
      have h := ((hs x hx).mul (ht x hx) (summable_mul_of_summable_norm hsn htn)).mul_left
        (f x * E x)
      refine h.congr_fun fun m => ?_
      simp only [hF, ex_add]; ring
    · simp only [hF, hf0 x hx, zero_mul, mul_zero]
      exact hasSum_zero
  have hI := hasSum_integral_of_summable_integral_norm hFi hsum
  have hlim : (fun x => ∑' m, F m x) = fun x => f x * E x * (p x * q x) :=
    funext fun x => (hpt x).tsum_eq
  rw [hlim] at hI
  rw [← hI.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m => ?_)
  have hint : ∫ x, F m x = (a m.1 * b m.2) *
      𝓕 f (ξ - (θ / (2 * π)) • (lat m.1 0 + lat m.2 0)) := by
    rw [← integral_mul_ex, ← integral_const_mul]
  rw [hint, eNorm_mul]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm, norm_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (ha m.1) (hb m.2) (norm_nonneg _) (hP0 _))

/-- Cauchy–Schwarz for a weighted sum. -/
theorem sq_tsum_mul_le {ι : Type*} (w a : ι → ℝ≥0∞) :
    (∑' i, w i * a i) ^ 2 ≤ (∑' i, w i) * ∑' i, w i * a i ^ 2 := by
  let _ : MeasurableSpace ι := ⊤
  have hhalf : ∀ t : ℝ≥0∞, t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hsq : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun i => w i ^ (1 / 2 : ℝ)) (g := fun i => w i ^ (1 / 2 : ℝ) * a i)
    (measurable_from_top).aemeasurable (measurable_from_top).aemeasurable
  simp only [Pi.mul_apply, lintegral_count, ← mul_assoc, hhalf, hsq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h
  refine (pow_le_pow_left₀ zero_le h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hsq, hsq]
  simp only [ENNReal.rpow_ofNat]

/-- **`L²` bound of the majorant.** -/
theorem eLpNorm_maj_le {θ : ℝ} {P Q : K3 → ℝ} (hP0 : ∀ k, 0 ≤ P k) (hQ0 : ∀ k, 0 ≤ Q k)
    (hP : Summable P) (hQ : Summable Q) {f : R3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    eLpNorm (maj θ P Q f) 2 volume ≤
      ENNReal.ofReal ((∑' k, P k) * ∑' k, Q k) * eLpNorm f 2 volume := by
  set w : K3 × K3 → ℝ≥0∞ := fun m => ENNReal.ofReal (P m.1 * Q m.2) with hw
  have hW : ∑' m, w m = ENNReal.ofReal ((∑' k, P k) * ∑' k, Q k) := by
    have hs := hP.mul_of_nonneg hQ hP0 hQ0
    rw [hP.tsum_mul_tsum hQ hs, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (hP0 _) (hQ0 _)) hs]
  set W := ENNReal.ofReal ((∑' k, P k) * ∑' k, Q k)
  have hc := continuous_fourier' h1
  have e2 : eLpNorm (maj θ P Q f) 2 volume = (∫⁻ ξ, maj θ P Q f ξ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_maj h1).aestronglyMeasurable]
    simp
  have hF : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := by
    rw [← eLpNorm_two_fourier h1 h2, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top hc.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have key : ∫⁻ ξ, maj θ P Q f ξ ^ 2 ≤ (W * eLpNorm f 2 volume) ^ 2 := by
    calc ∫⁻ ξ, maj θ P Q f ξ ^ 2
        ≤ ∫⁻ ξ, W * ∑' m : K3 × K3, w m *
            ‖𝓕 f (ξ - (θ / (2 * π)) • (lat m.1 0 + lat m.2 0))‖ₑ ^ 2 := by
          refine lintegral_mono fun ξ => ?_
          rw [← hW]; exact sq_tsum_mul_le _ _
      _ = W * ∑' m : K3 × K3, w m * ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 := by
          have hm : ∀ s : R3, Measurable fun ξ => ‖𝓕 f (ξ - s)‖ₑ ^ 2 := fun s =>
            ((hc.comp (continuous_id.sub continuous_const)).measurable.eNorm).pow_const 2
          rw [lintegral_const_mul _ (Measurable.tsum fun m => (hm _).const_mul _),
            lintegral_tsum fun m => ((hm _).const_mul _).aemeasurable]
          congr 1
          refine tsum_congr fun m => ?_
          rw [lintegral_const_mul _ (hm _),
            lintegral_sub_right_eq_self (fun ξ => ‖𝓕 f ξ‖ₑ ^ 2)]
      _ = (W * eLpNorm f 2 volume) ^ 2 := by
          rw [ENNReal.tsum_mul_right, hW, hF]; ring
  rw [e2]
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D
