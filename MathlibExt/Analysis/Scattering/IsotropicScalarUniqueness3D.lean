/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D

/-!
# A scalar field with zero linearized data at `γ² · 1` vanishes (`AH79B` rung 6)

Let `S = f · 1` have zero data, `g = f/γ²`, `h = ∇γ/γ`, `Q = Δγ/γ`.

* `scalar_symbol_eq_zero`: the high-frequency limit of the data of pairs of solutions gives
  `-2π²|ξ|² ĝ + 2πi Σ ξₐ (g hₐ)^ + (g(|h|² - Q))^ = 0` at every `ξ ≠ 0`.
* `integral_test_eq_zero`: hence `∫ g (½ΔΨ - h·∇Ψ + (|h|² - Q)Ψ) = 0` for `Ψ ∈ C²_c(ℝ³)`, by
  Plancherel.
* `integral_schrodinger_eq_zero`: `Ψ = γΦ` turns this into `∫ g γ (ΔΦ - QΦ) = 0` for `Φ ∈ C²`.
* `scalar_ae_eq_zero` (**capstone**): `Φ` can be an exponential times a lattice series with
  `ΔΦ - QΦ = e^{ζ·x} e^{iκ·x}` on the cube, for every `κ ∈ ℝ³` and one fixed `ζ`. So the Fourier
  transform of `g γ e^{ζ·x}` vanishes, and `f = 0`. No sign or smallness of `Q` is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicScalarUniqueness3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3 isCompact_closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D
open MathlibExt.Analysis.Scattering.DefectFromProbes3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
open MathlibExt.Analysis.Scattering.WienerCGOLarge3D
open MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-! ## The algebra of the product of two amplitudes -/

/-- With `ζ₁ + ζ₂ = ζ₀`, `ζₖ·ζₖ = 0` and `Δψₖ + 2ζₖ·∇ψₖ = Q(1+ψₖ)`, the product of the amplitudes
has no term of order `|ζₖ|`. -/
theorem sum_amp_mul_eq {h z₀ z₁ z₂ d₁ d₂ : Fin 3 → ℂ} {p₁ p₂ l₁ l₂ Q : ℂ}
    (hz : ∀ a, z₁ a + z₂ a = z₀ a) (n₁ : ∑ a, z₁ a ^ 2 = 0) (n₂ : ∑ a, z₂ a ^ 2 = 0)
    (e₁ : l₁ + 2 * ∑ a, z₁ a * d₁ a = Q * (1 + p₁))
    (e₂ : l₂ + 2 * ∑ a, z₂ a * d₂ a = Q * (1 + p₂)) :
    ∑ a, (z₁ a * (1 + p₁) + d₁ a - h a * (1 + p₁)) * (z₂ a * (1 + p₂) + d₂ a - h a * (1 + p₂)) =
      (1 / 2 * ∑ a, z₀ a ^ 2 - ∑ a, h a * z₀ a + (∑ a, h a ^ 2 - Q)) * (1 + (p₁ + p₂ + p₁ * p₂)) +
        (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a) +
          (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a)) := by
  simp only [← hz, Fin.sum_univ_three] at *
  linear_combination (-(1 + p₁) * (1 + p₂) / 2) * n₁ + (-(1 + p₁) * (1 + p₂) / 2) * n₂ -
    (1 + p₂) / 2 * e₁ - (1 + p₁) / 2 * e₂

/-- The size of the lower-order terms. -/
theorem norm_sum_amp_sub_le {h z₀ d₁ d₂ : Fin 3 → ℂ} {p₁ p₂ l₁ l₂ m : ℂ} {ε M Z : ℝ}
    (hε1 : ε ≤ 1) (hM : ‖m‖ ≤ M) (hZ : ∀ a, ‖z₀ a - h a‖ ≤ Z)
    (hp₁ : ‖p₁‖ ≤ ε) (hp₂ : ‖p₂‖ ≤ ε) (hd₁ : ∀ a, ‖d₁ a‖ ≤ ε) (hd₂ : ∀ a, ‖d₂ a‖ ≤ ε)
    (hl₁ : ‖l₁‖ ≤ 3 * ε) (hl₂ : ‖l₂‖ ≤ 3 * ε) :
    ‖m * (1 + (p₁ + p₂ + p₁ * p₂)) + (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a) +
      (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a)) - m‖ ≤
      (3 * M + 12 * Z + 9) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hp₁
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
  have q₁ : ‖1 + p₁‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have q₂ : ‖1 + p₂‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have b1 : ‖m * (p₁ + p₂ + p₁ * p₂)‖ ≤ M * (3 * ε) := by
    rw [norm_mul]
    refine mul_le_mul hM ((norm_add₃_le).trans ?_) (norm_nonneg _) hM0
    rw [norm_mul]
    nlinarith [mul_le_mul hp₁ hp₂ (norm_nonneg _) hε]
  have b2 : ‖∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a)‖ ≤ 12 * Z * ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Z * (4 * ε))
      fun a _ => ?_).trans (le_of_eq (by simp; ring)))
    rw [norm_mul]
    refine mul_le_mul (hZ a) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hZ0
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul q₁ (hd₂ a) (norm_nonneg _) zero_le_two,
      mul_le_mul q₂ (hd₁ a) (norm_nonneg _) zero_le_two]
  have b3 : ‖1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁)‖ ≤ 6 * ε := by
    rw [norm_mul]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 : ‖(1 + p₁) * l₂ + (1 + p₂) * l₁‖ ≤ 12 * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul q₁ hl₂ (norm_nonneg _) zero_le_two,
        mul_le_mul q₂ hl₁ (norm_nonneg _) zero_le_two]
    rw [h1]; linarith
  have b4 : ‖∑ a, d₁ a * d₂ a‖ ≤ 3 * ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ε)
      fun a _ => ?_).trans (le_of_eq (by simp)))
    rw [norm_mul]
    nlinarith [mul_le_mul (hd₁ a) (hd₂ a) (norm_nonneg _) hε]
  have e : m * (1 + (p₁ + p₂ + p₁ * p₂)) +
      (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a) +
      (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a)) - m =
      m * (p₁ + p₂ + p₁ * p₂) + (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a) +
      (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a)) := by ring
  rw [e]
  have t1 := norm_add_le (m * (p₁ + p₂ + p₁ * p₂))
    (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a) +
      (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a))
  have t2 := norm_add_le (∑ a, (z₀ a - h a) * ((1 + p₁) * d₂ a + (1 + p₂) * d₁ a))
    (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁) + ∑ a, d₁ a * d₂ a)
  have t3 := norm_add_le (1 / 2 * ((1 + p₁) * l₂ + (1 + p₂) * l₁)) (∑ a, d₁ a * d₂ a)
  linarith

/-! ## Weights bounded on the cube -/

/-- `Q = Δγ/γ`, as a complex function. -/
def potC (γ : R3 → ℝ) (x : R3) : ℂ :=
  ((((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i)) / γ x : ℝ)) : ℂ)

theorem continuous_potC {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    Continuous (potC γ) := by
  refine Complex.continuous_ofReal.comp (Continuous.div ?_ hγ.continuous fun x => (hpos x).ne')
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_one_pd hγ 𝐞(i)).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_lg {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (a : Fin 3) :
    Continuous (lg γ a) := Complex.continuous_ofReal.comp
  ((contDiff_one_pd hγ 𝐞(a)).continuous.div hγ.continuous fun x => (hpos x).ne')

/-- `g = γ⁻² S₀₀`. -/
def gS (L' : ℝ) (S : L2M L') (γ : R3 → ℝ) : R3 → ℂ := cast3 (wF L' S γ) 0 0

theorem gS_eq_zero {L' : ℝ} (S : L2M L') (γ : R3 → ℝ) {x : R3} (hx : x ∉ boxSetND b3 L') :
    gS L' S γ x = 0 := by simp [gS, cast3, wF, ent_eq_zero S _ _ hx]

theorem conj_gS {L' : ℝ} (S : L2M L') (γ : R3 → ℝ) (x : R3) :
    starRingEnd ℂ (gS L' S γ x) = gS L' S γ x := Complex.conj_ofReal _

/-- `g φ ∈ L¹ ∩ L²` for continuous `φ`. -/
theorem gS_mul {L' : ℝ} (S : L2M L') {γ : R3 → ℝ} (hγ : Continuous γ) (hpos : ∀ x, 0 < γ x)
    {φ : R3 → ℂ} (hφ : Continuous φ) : Integrable (fun x => gS L' S γ x * φ x) ∧
      MemLp (fun x => gS L' S γ x * φ x) 2 := by
  have hci : Continuous fun x => ((1 / γ x ^ 2 : ℝ) : ℂ) * φ x :=
    (Complex.continuous_ofReal.comp
      (continuous_const.div (hγ.pow 2) fun x => pow_ne_zero 2 (hpos x).ne')).mul hφ
  obtain ⟨B, hB0, hB⟩ := IsotropicGaugeScalar3D.exists_bound_cube L' hci.norm
  have e : ∀ x, gS L' S γ x * φ x = ((ent L' S 0 0 x : ℝ) : ℂ) * (((1 / γ x ^ 2 : ℝ) : ℂ) * φ x) :=
    fun x => by simp only [gS, cast3, wF]; push_cast; ring
  have h := dominated_facts S 0 0 (g := fun x => gS L' S γ x * φ x) hB0.le
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable (aesm_ent S 0 0)).mul
      hci.aestronglyMeasurable).congr (Eventually.of_forall fun x => (e x).symm)) fun x => by
      rw [e x, norm_mul, Complex.norm_real, mul_comm]
      by_cases hx : x ∈ boxSetND b3 L'
      · have := hB x (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L' hx)
        rw [norm_norm] at this
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [ent_eq_zero S 0 0 hx]; simp
  exact ⟨h.1, h.2.1⟩

theorem fourier_eq_integral_osc (f : R3 → ℂ) (ξ : R3) : 𝓕 f ξ = ∫ x, f x * osc ξ x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, osc]; rw [mul_comm]

theorem continuous_osc (ξ : R3) : Continuous (osc ξ) := by unfold osc; fun_prop

theorem norm_osc (ξ x : R3) : ‖osc ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-! ## The high-frequency limit -/

theorem exists_orthonormal_pair (ξ : R3) (hξ : ξ ≠ 0) : ∃ u v : R3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    ⟪u, v⟫_ℝ = 0 ∧ ⟪u, ξ⟫_ℝ = 0 ∧ ⟪v, ξ⟫_ℝ = 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  let v : Fin 3 → R3 := ![‖ξ‖⁻¹ • ξ, 0, 0]
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    have h0 : ‖v 0‖ = 1 := by simp [v, norm_smul, hn.ne']
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; exact h0
    · rintro ⟨i, rfl⟩ ⟨j, rfl⟩ hij; exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ‖ξ‖⁻¹ • ξ := hb 0 (by simp)
  have hξb : ξ = ‖ξ‖ • b 0 := by rw [hb0, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hbi : ∀ i, i ≠ 0 → ⟪b i, ξ⟫_ℝ = 0 := fun i h => by
    rw [hξb, inner_smul_right, b.orthonormal.2 h, mul_zero]
  exact ⟨b 1, b 2, b.orthonormal.1 1, b.orthonormal.1 2, b.orthonormal.2 (by decide),
    hbi 1 (by decide), hbi 2 (by decide)⟩

section Data

variable {L' L c C θ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c) (hθ : 0 < θ)
  (hθL : θ * (L / 2) < π) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
  (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
  (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
  (hγq : ∀ x ∈ bigBox L,
    ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
  {S : L2M L'} (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
  (hscal : ∀ᵐ x ∂(volume : Measure R3), ∀ a b,
    cast3 (wF L' S γ) a b x = if a = b then gS L' S γ x else 0)

include hpos hγq in
theorem potC_eq {x : R3} (hx : x ∈ bigBox L) : potC γ x = ser θ 0 q x := by
  have h0 : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
  rw [potC, Complex.ofReal_div, hγq x hx, mul_div_cancel_left₀ _ h0]

/-- The zeroth-order weight `|h|² - Q`. -/
def wt0 (γ : R3 → ℝ) (x : R3) : ℂ := ∑ a, lg γ a x ^ 2 - potC γ x

include hL'L hθ hθL hγ hpos hq hγq hdata hscal in
/-- **The limit of the data of a scalar field.** -/
theorem scalar_symbol_eq_zero {ξ : R3} (hξ : ξ ≠ 0) :
    ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (gS L' S γ) ξ +
      ∑ a, ((2 * π * ξ a : ℝ) : ℂ) * Complex.I * 𝓕 (fun x => gS L' S γ x * lg γ a x) ξ +
        𝓕 (fun x => gS L' S γ x * wt0 γ x) ξ = 0 := by
  obtain ⟨u, v, hu, hv, huv, hu0, hv0⟩ := exists_orthonormal_pair ξ hξ
  have hcγ := hγ.continuous
  set g := gS L' S γ with hg
  set z₀ : Fin 3 → ℂ := fun a => ((-2 * π * ξ a : ℝ) : ℂ) * Complex.I with hz₀
  have cl := continuous_lg hγ hpos
  have cw : Continuous (wt0 γ) :=
    (continuous_finsetSum _ fun a _ => (cl a).pow 2).sub (continuous_potC hγ hpos)
  set m : R3 → ℂ := fun x => 1 / 2 * ∑ a, z₀ a ^ 2 - ∑ a, lg γ a x * z₀ a + wt0 γ x with hm
  have cm : Continuous m :=
    (continuous_const.sub (continuous_finsetSum _ fun a _ => (cl a).mul continuous_const)).add cw
  have hsq : 1 / 2 * ∑ a, z₀ a ^ 2 = ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hz₀, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, mul_pow, Complex.I_sq]
    push_cast; ring
  -- the left side is `∫ g m osc`
  have hint : ∀ {φ : R3 → ℂ}, Continuous φ → Integrable fun x => g x * φ x * osc ξ x :=
    fun {φ} hφ => by
      have := (gS_mul S hcγ hpos (φ := fun x => φ x * osc ξ x)
        (hφ.mul (continuous_osc ξ))).1
      simpa only [mul_assoc] using this
  have hgi : Integrable g := by simpa using (gS_mul S hcγ hpos (φ := fun _ => 1) continuous_const).1
  have hlhs : ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 g ξ +
      ∑ a, ((2 * π * ξ a : ℝ) : ℂ) * Complex.I * 𝓕 (fun x => g x * lg γ a x) ξ +
        𝓕 (fun x => g x * wt0 γ x) ξ = ∫ x, g x * m x * osc ξ x := by
    have i0 : Integrable fun x => ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (g x * osc ξ x) := by
      have := hint (φ := fun _ => 1) continuous_const
      simp only [mul_one] at this
      exact this.const_mul _
    have i1 : ∀ a ∈ Finset.univ, Integrable fun x =>
        ((2 * π * ξ a : ℝ) : ℂ) * Complex.I * (g x * lg γ a x * osc ξ x) := fun a _ =>
      (hint (cl a)).const_mul _
    have i2 := integrable_finsetSum _ i1
    have i3 : Integrable fun x => ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (g x * osc ξ x) +
        ∑ a, ((2 * π * ξ a : ℝ) : ℂ) * Complex.I * (g x * lg γ a x * osc ξ x) := i0.add i2
    simp only [fourier_eq_integral_osc]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ i1, ← integral_add i0 i2, ← integral_add i3 (hint cw)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmx : m x = ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - ∑ a, lg γ a x * z₀ a + wt0 γ x := by
      rw [← hsq]
    beta_reduce
    rw [hmx]
    simp only [hz₀, Fin.sum_univ_three]
    push_cast; ring
  rw [hlhs]
  -- bounds
  obtain ⟨M, hM0, hM⟩ := IsotropicGaugeScalar3D.exists_bound_cube L' cm.norm
  choose Z hZ0 hZ using fun a => IsotropicGaugeScalar3D.exists_bound_cube L'
    (continuous_const.sub (cl a) : Continuous fun x => z₀ a - lg γ a x).norm
  have hbox := InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L'
  have hZs : ∀ a, Z a ≤ ∑ a, Z a := fun a =>
    Finset.single_le_sum (f := Z) (fun b _ => (hZ0 b).le) (Finset.mem_univ a)
  set K : ℝ := 3 * M + 12 * (∑ a, Z a) + 9 with hK
  have hK0 : 0 ≤ K := by
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => (hZ0 a).le
    positivity
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖∫ x, g x * m x * osc ξ x‖ ≤ K * ε * ∫ x, ‖g x‖ := by
    intro ε hε hε1
    obtain ⟨ρ, ζ₁, ζ₂, ψ₁, ψ₂, -, -, b₁, b₂, s₁, s₂, hζ, hζs, -, -⟩ :=
      exists_pair hθ hθL hγ hpos hq hγq hu hv huv hu0 hv0 hε
    have hzero := integral_pair_eq_zero hL hL'L hc hγ hpos hA hE hdata s₁ s₂ hζ
    set w : R3 → ℂ := fun x => ∑ a, amp γ ζ₁ ψ₁ a x * amp γ ζ₂ ψ₂ a x with hw
    have cw' : Continuous w := continuous_finsetSum _ fun a _ =>
      (continuous_amp hγ hpos ζ₁ s₁.smooth a).mul (continuous_amp hγ hpos ζ₂ s₂.smooth a)
    have h1 : ∫ x, g x * w x * osc ξ x = 0 := by
      rw [← hzero]
      refine integral_congr_ae ?_
      filter_upwards [hscal] with x hx
      simp only [hx, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hlap : ∀ {ψ : R3 → ℂ}, C2Small ε ψ → ∀ x,
        ‖∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i)‖ ≤ 3 * ε := fun {ψ} h x => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ε)
        fun i _ => (h x).2.2 i i).trans (le_of_eq (by simp)))
    have hwm : ∀ x ∈ boxSetND b3 L', ‖w x - m x‖ ≤ K * ε := fun x hx => by
      have hxL := mem_bigBox hL'L.le hx
      have e := sum_amp_mul_eq (h := fun a => lg γ a x) (z₀ := z₀) hζs s₁.null s₂.null
        (s₁.eq x hxL) (s₂.eq x hxL)
      have e' : w x = _ := e
      rw [e', ← potC_eq hpos hγq hxL]
      refine norm_sum_amp_sub_le hε1 (m := m x) ?_ (fun a => ?_) (b₁ x).1 (b₂ x).1 (b₁ x).2.1
        (b₂ x).2.1 (hlap b₁ x) (hlap b₂ x)
      · have := hM x (hbox hx); rwa [norm_norm] at this
      · have := hZ a x (hbox hx)
        rw [norm_norm] at this
        exact this.trans (hZs a)
    have h2 : ∫ x, g x * m x * osc ξ x = -∫ x, (g x * w x * osc ξ x - g x * m x * osc ξ x) := by
      rw [integral_sub (hint cw') (hint cm), h1, zero_sub, neg_neg]
    rw [h2, norm_neg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.norm.const_mul _) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L'
    · have e : g x * w x * osc ξ x - g x * m x * osc ξ x = (w x - m x) * g x * osc ξ x := by ring
      rw [e, norm_mul, norm_mul, norm_osc, mul_one]
      exact mul_le_mul_of_nonneg_right (hwm x hx) (norm_nonneg _)
    · rw [hg, gS_eq_zero S γ hx]; simp
  have hlim : Tendsto (fun ε : ℝ => K * ε * ∫ x, ‖g x‖) (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun ε : ℝ => K * ε * ∫ x, ‖g x‖ := by fun_prop
    have := hcn.tendsto 0
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using key ε hε.1 hε.2

end Data

/-! ## Test functions of class `C²_c` -/

theorem fourier_neg_eq_conj {f : R3 → ℂ} (ξ : R3) :
    starRingEnd ℂ (𝓕 (fun x => starRingEnd ℂ (f x)) ξ) = 𝓕 f (-ξ) := by
  rw [fourier_eq_integral_osc, fourier_eq_integral_osc, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj, osc, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  congr 2; push_cast; ring

/-- `∫ f Ψ = ∫ f̂(-ξ) Ψ̂(ξ) dξ` on `L¹ ∩ L²`. -/
theorem integral_mul_eq_fourier {f Ψ : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hΨ1 : Integrable Ψ) (hΨ2 : MemLp Ψ 2) :
    ∫ x, f x * Ψ x = ∫ ξ, 𝓕 f (-ξ) * 𝓕 Ψ ξ ∧ Integrable fun ξ => 𝓕 f (-ξ) * 𝓕 Ψ ξ := by
  have hs1 : Integrable fun x => starRingEnd ℂ (f x) := hf1.norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable hf1.1)
    (Eventually.of_forall fun x => (RCLike.norm_conj (f x)).le)
  have hs2 : MemLp (fun x => starRingEnd ℂ (f x)) 2 := hf2.star
  have h := integral_conj_mul_fourier_eq hs1 hs2 hΨ1 hΨ2
  simp only [fourier_neg_eq_conj, Complex.conj_conj] at h
  refine ⟨h.symm, ?_⟩
  have h3 := (memLp_two_fourier hs1 hs2).star.integrable_mul (memLp_two_fourier hΨ1 hΨ2)
  refine h3.congr (Eventually.of_forall fun ξ => ?_)
  exact congrArg (· * 𝓕 Ψ ξ) (fourier_neg_eq_conj ξ)

theorem fourier_pd {Ψ : R3 → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hs : HasCompactSupport Ψ) (i : Fin 3)
    (ξ : R3) : 𝓕 (fun x => fderiv ℝ Ψ x 𝐞(i)) ξ = ((2 * π * ξ i : ℝ) : ℂ) * Complex.I * 𝓕 Ψ ξ := by
  have hi : Integrable Ψ := hΨ.continuous.integrable_of_hasCompactSupport hs
  have hi' : Integrable (fderiv ℝ Ψ) :=
    (hΨ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hs.fderiv ℝ)
  have h := congrFun (Real.fourier_fderiv hi (hΨ.differentiable one_ne_zero) hi') ξ
  have h1 := Real.fourier_continuousLinearMap_apply (v := ξ) (a := 𝐞(i)) hi'
  rw [← h1, h]
  simp [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ,
    EuclideanSpace.inner_single_right]
  ring

/-- **From the symbol to test functions.** -/
theorem integral_test_eq_zero {A₀ A₂ : R3 → ℂ} {A₁ : Fin 3 → R3 → ℂ}
    (h0 : Integrable A₀ ∧ MemLp A₀ 2) (h1 : ∀ a, Integrable (A₁ a) ∧ MemLp (A₁ a) 2)
    (h2 : Integrable A₂ ∧ MemLp A₂ 2)
    (hsym : ∀ ξ : R3, ξ ≠ 0 → ((-2 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 A₀ ξ +
      ∑ a, ((2 * π * ξ a : ℝ) : ℂ) * Complex.I * 𝓕 (A₁ a) ξ + 𝓕 A₂ ξ = 0)
    {Ψ : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (hs : HasCompactSupport Ψ) :
    ∫ x, (A₀ x * (1 / 2 * ∑ i, fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i)) -
      ∑ a, A₁ a x * fderiv ℝ Ψ x 𝐞(a) + A₂ x * Ψ x) = 0 := by
  have c1 := fun i => contDiff_one_pd hΨ 𝐞(i)
  have s1 : ∀ i, HasCompactSupport fun y => fderiv ℝ Ψ y 𝐞(i) := fun i =>
    hs.fderiv_apply (𝕜 := ℝ) 𝐞(i)
  have s2 : ∀ i, HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i) :=
    fun i => (s1 i).fderiv_apply (𝕜 := ℝ) 𝐞(i)
  have c2 : ∀ i, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i) := fun i =>
    ((c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have good : ∀ {F : R3 → ℂ}, Continuous F → HasCompactSupport F → Integrable F ∧ MemLp F 2 :=
    fun hF hsF => ⟨hF.integrable_of_hasCompactSupport hsF, hF.memLp_of_hasCompactSupport hsF⟩
  have p0 := fun i => integral_mul_eq_fourier h0.1 h0.2 (good (c2 i) (s2 i)).1
    (good (c2 i) (s2 i)).2
  have p1 := fun i => integral_mul_eq_fourier (h1 i).1 (h1 i).2 (good (c1 i).continuous (s1 i)).1
    (good (c1 i).continuous (s1 i)).2
  have p2 := integral_mul_eq_fourier h2.1 h2.2 (good hΨ.continuous hs).1 (good hΨ.continuous hs).2
  have im : ∀ {F G : R3 → ℂ}, (Integrable F ∧ MemLp F 2) → (Integrable G ∧ MemLp G 2) →
      Integrable fun x => F x * G x := fun hF hG => hF.2.integrable_mul hG.2
  have i0 := fun i => (im h0 (good (c2 i) (s2 i))).const_mul (1 / 2)
  have i1 := fun i => im (h1 i) (good (c1 i).continuous (s1 i))
  have i2 := im h2 (good hΨ.continuous hs)
  have e : ∀ x, A₀ x * (1 / 2 * ∑ i, fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i)) -
      ∑ a, A₁ a x * fderiv ℝ Ψ x 𝐞(a) + A₂ x * Ψ x =
      ∑ i, 1 / 2 * (A₀ x * fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i)) -
      ∑ a, A₁ a x * fderiv ℝ Ψ x 𝐞(a) + A₂ x * Ψ x := fun x => by
    simp only [Fin.sum_univ_three]; ring
  have j0 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => i0 i
  have j1 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => i1 i
  have k0 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (p0 i).2.const_mul (1 / 2)
  have k1 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => (p1 i).2
  have j2 : Integrable fun x =>
      ∑ i, 1 / 2 * (A₀ x * fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i)) -
        ∑ a, A₁ a x * fderiv ℝ Ψ x 𝐞(a) := j0.sub j1
  have k2 : Integrable fun ξ =>
      ∑ i, 1 / 2 * (𝓕 A₀ (-ξ) * 𝓕 (fun x => fderiv ℝ (fun y => fderiv ℝ Ψ y 𝐞(i)) x 𝐞(i)) ξ) -
        ∑ i, 𝓕 (A₁ i) (-ξ) * 𝓕 (fun x => fderiv ℝ Ψ x 𝐞(i)) ξ := k0.sub k1
  rw [integral_congr_ae (Eventually.of_forall e), integral_add j2 i2, integral_sub j0 j1,
    integral_finsetSum _ fun i _ => i0 i, integral_finsetSum _ fun i _ => i1 i]
  simp_rw [integral_const_mul, (p0 _).1, (p1 _).1, p2.1, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (p0 i).2.const_mul (1 / 2),
    ← integral_finsetSum _ fun i _ => (p1 i).2, ← integral_sub k0 k1, ← integral_add k2 p2.2]
  refine integral_eq_zero_of_ae ?_
  have hne : ∀ᵐ ξ ∂(volume : Measure R3), ξ ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with ξ hξ
  have h := hsym (-ξ) (neg_ne_zero.2 hξ)
  have hN : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; push_cast; ring
  simp only [norm_neg, PiLp.neg_apply, Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three, fourier_pd (c1 _) (s1 _), fourier_pd (hΨ.of_le one_le_two) hs,
    Pi.zero_apply]
  push_cast at h hN ⊢
  rw [hN] at h
  linear_combination 𝓕 Ψ ξ * h +
    (2 * (π : ℂ) ^ 2 * 𝓕 A₀ (-ξ) * 𝓕 Ψ ξ * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2)) *
      Complex.I_sq

/-! ## Product rules -/

theorem pd_mul {f k : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x)
    (v : R3) : fderiv ℝ (fun y => f y * k y) x v = f x * fderiv ℝ k x v + fderiv ℝ f x v * k x := by
  have h : HasFDerivAt (fun y => f y * k y) (f x • fderiv ℝ k x + k x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hk.hasFDerivAt
  rw [h.fderiv]
  simp [mul_comm]

theorem laplace_mul {f k : R3 → ℂ} (hf : ContDiff ℝ 2 f) (hk : ContDiff ℝ 2 k) (x : R3) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => f z * k z) y 𝐞(i)) x 𝐞(i) =
      f x * ∑ i, fderiv ℝ (fun y => fderiv ℝ k y 𝐞(i)) x 𝐞(i) +
        2 * ∑ i, fderiv ℝ f x 𝐞(i) * fderiv ℝ k x 𝐞(i) +
          (∑ i, fderiv ℝ (fun y => fderiv ℝ f y 𝐞(i)) x 𝐞(i)) * k x := by
  have df := hf.differentiable two_ne_zero
  have dk := hk.differentiable two_ne_zero
  have d2f := fun i => (contDiff_one_pd hf 𝐞(i)).differentiable one_ne_zero
  have d2k := fun i => (contDiff_one_pd hk 𝐞(i)).differentiable one_ne_zero
  have h : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun z => f z * k z) y 𝐞(i)) x 𝐞(i) =
      f x * fderiv ℝ (fun y => fderiv ℝ k y 𝐞(i)) x 𝐞(i) +
        2 * (fderiv ℝ f x 𝐞(i) * fderiv ℝ k x 𝐞(i)) +
          fderiv ℝ (fun y => fderiv ℝ f y 𝐞(i)) x 𝐞(i) * k x := fun i => by
    have e : (fun y => fderiv ℝ (fun z => f z * k z) y 𝐞(i)) =
        fun y => f y * fderiv ℝ k y 𝐞(i) + fderiv ℝ f y 𝐞(i) * k y :=
      funext fun y => pd_mul (df y) (dk y) _
    have a1 : DifferentiableAt ℝ (fun y => f y * fderiv ℝ k y 𝐞(i)) x := (df x).mul (d2k i x)
    have a2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y 𝐞(i) * k y) x := (d2f i x).mul (dk x)
    rw [e, fderiv_fun_add a1 a2, add_apply, pd_mul (df x) (d2k i x),
      pd_mul (d2f i x) (dk x)]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

theorem laplace_ez {ζ : Fin 3 → ℂ} (hζ : ∑ i, ζ i ^ 2 = 0) (x : R3) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (ez ζ) y 𝐞(i)) x 𝐞(i) = 0 := by
  have h := laplace_ez_mul (x := x) (Q := 0) hζ (ψ := fun _ => 0) contDiff_const (by simp)
  simpa using h

theorem fderiv_ez (ζ : Fin 3 → ℂ) (x : R3) (i : Fin 3) :
    fderiv ℝ (ez ζ) x 𝐞(i) = ez ζ x * ζ i := by
  have h := fderiv_ez_mul ζ (f := fun _ => 1) (x := x) (differentiableAt_const _) i
  simpa using h

/-- `Δ(e^{ζ·x} w) = e^{ζ·x}(Δw + 2ζ·∇w)` for `ζ·ζ = 0`. -/
theorem laplace_ez_mul' {ζ : Fin 3 → ℂ} (hζ : ∑ i, ζ i ^ 2 = 0) {w : R3 → ℂ} (hw : ContDiff ℝ 2 w)
    (x : R3) : ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => ez ζ z * w z) y 𝐞(i)) x 𝐞(i) =
      ez ζ x * (∑ i, fderiv ℝ (fun y => fderiv ℝ w y 𝐞(i)) x 𝐞(i) +
        2 * ∑ i, ζ i * fderiv ℝ w x 𝐞(i)) := by
  rw [laplace_mul (contDiff_ez ζ) hw, laplace_ez hζ]
  simp only [fderiv_ez, Fin.sum_univ_three]; ring

theorem pd_ofReal {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (x v : R3) :
    fderiv ℝ (fun y => (γ y : ℂ)) x v = ((fderiv ℝ γ x v : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x ((hγ.differentiable one_ne_zero) x).hasFDerivAt)
  have h' : HasFDerivAt (fun y => (γ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ γ x)) x := h
  rw [h'.fderiv]; rfl

theorem laplace_ofReal {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (x : R3) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => (γ z : ℂ)) y 𝐞(i)) x 𝐞(i) =
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) := by
  simp only [pd_ofReal (hγ.of_le one_le_two), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => pd_ofReal (contDiff_one_pd hγ 𝐞(i)) x 𝐞(i)

/-- A smooth cutoff that is `1` near the closed ball of radius `R`. -/
theorem exists_cutoff (R : ℝ) : ∃ χ : R3 → ℂ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
    ∀ x, ‖x‖ < R → χ =ᶠ[𝓝 x] fun _ => 1 := by
  let φ : ContDiffBump (0 : R3) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨fun x => (φ x : ℂ), Complex.ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp), fun x hx => ?_⟩
  have hx' : x ∈ Metric.ball (0 : R3) (max R 1) :=
    mem_ball_zero_iff.2 (hx.trans_le (le_max_left _ _))
  refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx') fun y hy => ?_
  have : φ y = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  simp [this]

/-- A modulated shifted unit: every exponential is a `t`-shifted lattice series on the box. -/
theorem exists_exp_series {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) (t : Fin 3 → ℝ) (κ : R3) :
    ∃ b : K3 → ℂ, wn b ≠ ⊤ ∧ ∀ x : R3, (∀ i, |x i| ≤ ℓ) → ser θ t b x = ex θ κ x := by
  obtain ⟨B, -, hB⟩ := exists_shifted_unit_wn hθ h
  let k₀ : K3 := fun i => ⌊κ i - t i⌋
  obtain ⟨c, hc, hc1⟩ := hB (fun i => t i - κ i + k₀ i) fun i => by
    have h1 := Int.floor_le (κ i - t i)
    have h2 := Int.lt_floor_add_one (κ i - t i)
    simp only [k₀]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun k => c (k - k₀), ?_, fun x hx => ?_⟩
  · have h1 : wn (fun k => c (k - k₀)) ≤ ENNReal.ofReal (wt k₀) * wn c := by
      rw [wn, ← (Equiv.addRight k₀).tsum_eq, wn, ← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun k => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (wt_pos k₀).le, mul_comm (wt k₀)]
      gcongr
      exact wt_add_le k k₀
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc)) h1
  · rw [ser, ← (Equiv.addRight k₀).tsum_eq]
    have e : ∀ k : K3, c (Equiv.addRight k₀ k - k₀) * ex θ (lat (Equiv.addRight k₀ k) t) x =
        ex θ κ x * (c k * ex θ (lat k fun i => t i - κ i + k₀ i) x) := fun k => by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      have e1 : ex θ (lat (k + k₀) t) x =
          ex θ κ x * ex θ (lat k fun i => t i - κ i + k₀ i) x := by
        rw [ex, ex, ex, ← Complex.exp_add]
        congr 1
        simp only [PiLp.inner_apply, Fin.sum_univ_three, lat_apply, Pi.add_apply, Int.cast_add,
          RCLike.inner_apply, conj_trivial]
        push_cast; ring
      rw [e1]; ring
    simp_rw [e]
    rw [tsum_mul_left]
    have := hc1 x hx
    rw [ser] at this
    rw [this, mul_one]

section Data

variable {L' L c C θ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c) (hθ : 0 < θ)
  (hθL : θ * (L / 2) < π) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
  (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
  (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
  (hγq : ∀ x ∈ bigBox L,
    ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
  {S : L2M L'} (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
  (hscal : ∀ᵐ x ∂(volume : Measure R3), ∀ a b,
    cast3 (wF L' S γ) a b x = if a = b then gS L' S γ x else 0)

include hL'L hθ hθL hγ hpos hq hγq hdata hscal in
/-- `∫ g γ (ΔΦ - QΦ) = 0` for every `Φ ∈ C²(ℝ³)`. -/
theorem integral_schrodinger_eq_zero {Φ : R3 → ℂ} (hΦ : ContDiff ℝ 2 Φ) :
    ∫ x, gS L' S γ x * (γ x * (∑ i, fderiv ℝ (fun y => fderiv ℝ Φ y 𝐞(i)) x 𝐞(i) -
      potC γ x * Φ x)) = 0 := by
  have hcγ := hγ.continuous
  have cl := continuous_lg hγ hpos
  have cw : Continuous (wt0 γ) :=
    (continuous_finsetSum _ fun a _ => (cl a).pow 2).sub (continuous_potC hγ hpos)
  have hγc : ContDiff ℝ 2 fun y => (γ y : ℂ) := Complex.ofRealCLM.contDiff.comp hγ
  obtain ⟨R, hR⟩ := (isCompact_closedCube3 L').isBounded.exists_norm_le
  obtain ⟨χ, cχ, sχ, hχ⟩ := exists_cutoff (R + 1)
  set P : R3 → ℂ := fun y => (γ y : ℂ) * Φ y with hP
  have cP : ContDiff ℝ 2 P := hγc.mul hΦ
  have h := integral_test_eq_zero (A₀ := gS L' S γ) (A₂ := fun x => gS L' S γ x * wt0 γ x)
    (A₁ := fun a x => gS L' S γ x * lg γ a x)
    (by simpa using gS_mul S hcγ hpos (φ := fun _ => 1) continuous_const)
    (fun a => gS_mul S hcγ hpos (cl a)) (gS_mul S hcγ hpos cw)
    (fun ξ hξ => scalar_symbol_eq_zero hL hL'L hc hθ hθL hγ hpos hA hE hq hγq hdata hscal hξ)
    (cχ.mul cP) sχ.mul_right
  have e : ∀ x, gS L' S γ x * (1 / 2 * ∑ i, fderiv ℝ (fun y =>
      fderiv ℝ (fun z => χ z * P z) y 𝐞(i)) x 𝐞(i)) -
      ∑ a, gS L' S γ x * lg γ a x * fderiv ℝ (fun z => χ z * P z) x 𝐞(a) +
        gS L' S γ x * wt0 γ x * (χ x * P x) =
      1 / 2 * (gS L' S γ x * (γ x * (∑ i, fderiv ℝ (fun y => fderiv ℝ Φ y 𝐞(i)) x 𝐞(i) -
        potC γ x * Φ x))) := fun x => by
    by_cases hx : x ∈ boxSetND b3 L'
    · have hxR : ‖x‖ < R + 1 := by
        have := hR x (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L' hx)
        linarith
      have ev : (fun z => χ z * P z) =ᶠ[𝓝 x] P := by
        filter_upwards [hχ x hxR] with y hy
        rw [hy, one_mul]
      have ev1 : ∀ i, (fun y => fderiv ℝ (fun z => χ z * P z) y 𝐞(i)) =ᶠ[𝓝 x]
          fun y => fderiv ℝ P y 𝐞(i) := fun i => by
        filter_upwards [ev.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]
      have ev2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun z => χ z * P z) y 𝐞(i)) x 𝐞(i) =
          fderiv ℝ (fun y => fderiv ℝ P y 𝐞(i)) x 𝐞(i) := fun i => by rw [(ev1 i).fderiv_eq]
      have h0 : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
      have hl := laplace_mul hγc hΦ x
      rw [laplace_ofReal hγ x] at hl
      have hd : ∀ i, fderiv ℝ P x 𝐞(i) = γ x * fderiv ℝ Φ x 𝐞(i) +
          ((fderiv ℝ γ x 𝐞(i) : ℝ) : ℂ) * Φ x := fun i => by
        rw [hP, pd_mul ((hγc.differentiable two_ne_zero) x) ((hΦ.differentiable two_ne_zero) x),
          pd_ofReal (hγ.of_le one_le_two)]
      have hQ : ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
          potC γ x * γ x := by rw [potC, Complex.ofReal_div, div_mul_cancel₀ _ h0]
      have hh : ∀ i, ((fderiv ℝ γ x 𝐞(i) : ℝ) : ℂ) = lg γ i x * γ x := fun i => by
        rw [lg, Complex.ofReal_div, div_mul_cancel₀ _ h0]
      have hPx : χ x * P x = γ x * Φ x := ev.self_of_nhds
      have hd1 : ∀ i, fderiv ℝ (fun z => χ z * P z) x 𝐞(i) = fderiv ℝ P x 𝐞(i) := fun i => by
        rw [ev.fderiv_eq]
      rw [hPx]
      simp only [ev2, hd1, hd]
      rw [hP, hl, hQ]
      simp only [pd_ofReal (hγ.of_le one_le_two), hh, wt0, Fin.sum_univ_three]
      ring
    · simp [gS_eq_zero S γ hx]
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by norm_num)

include hL'L hθ hθL hγ hpos hq hγq hdata hscal in
/-- **A scalar field with zero data vanishes.** -/
theorem scalar_ae_eq_zero : gS L' S γ =ᵐ[volume] 0 := by
  have hcγ := hγ.continuous
  obtain ⟨K, -, hK⟩ := exists_large_solver hθ
  obtain ⟨N, hN, h⟩ := hK q hq
  obtain ⟨u, v, hu, hv, huv, -, -⟩ := exists_orthonormal_pair 𝐞(0) (by
    intro h0
    have := congrArg (fun y : R3 => ‖y‖) h0
    simp at this)
  set σ : R3 := N • u with hσ
  set τ : R3 := N • v with hτ
  have hσn : ‖σ‖ = N := by rw [hσ, norm_smul, hu, mul_one, Real.norm_of_nonneg hN.le]
  have hτn : ‖τ‖ = N := by rw [hτ, norm_smul, hv, mul_one, Real.norm_of_nonneg hN.le]
  have hστ : ⟪σ, τ⟫_ℝ = 0 := by
    rw [hσ, hτ, inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero]
  obtain ⟨t, -, hsolve⟩ := h σ τ (hσn.trans hτn.symm) hσn.ge hστ
  set ζ : Fin 3 → ℂ := fun a => (σ a : ℂ) + (τ a : ℂ) * Complex.I with hζ
  have hnull : ∑ i, ζ i ^ 2 = 0 := null_of_orth (hσn.trans hτn.symm) hστ
  set F : R3 → ℂ := fun x => gS L' S γ x * ((γ x : ℂ) * ez ζ x) with hF
  have hFf : Integrable F ∧ MemLp F 2 := gS_mul (γ := γ) (φ := fun x => (γ x : ℂ) * ez ζ x) S hcγ
    hpos
    ((Complex.continuous_ofReal.comp hcγ).mul (contDiff_ez ζ).continuous)
  have hFz : 𝓕 F = 0 := funext fun ξ => by
    obtain ⟨b, hb, hbx⟩ := exists_exp_series hθ hθL t ((-(2 * π) / θ) • ξ)
    obtain ⟨a, -, ca, ea⟩ := hsolve b hb
    have h0 := integral_schrodinger_eq_zero hL hL'L hc hθ hθL hγ hpos hA hE hq hγq hdata hscal
      ((contDiff_ez ζ).mul ca)
    rw [fourier_eq_integral_osc, Pi.zero_apply, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L'
    · have hxL := mem_bigBox hL'L.le hx
      have hex : ex θ ((-(2 * π) / θ) • ξ) x = osc ξ x := by
        rw [ex, osc, inner_smul_left, real_inner_comm]
        congr 3
        simp only [conj_trivial]
        field_simp
      simp only [hF]
      rw [laplace_ez_mul' hnull ca, ea x, hbx x hxL, potC_eq hpos hγq hxL, hex]
      ring
    · simp [hF, gS_eq_zero S γ hx]
  have h2 := eLpNorm_two_fourier hFf.1 hFf.2
  have h3 : eLpNorm F 2 volume = 0 := by rw [← h2, hFz]; simp
  have h4 := (eLpNorm_eq_zero_iff two_ne_zero).1 h3
  filter_upwards [h4] with x hx
  have h0 : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
  exact (mul_eq_zero.1 hx).resolve_right (mul_ne_zero h0 (ez_ne_zero ζ x))

end Data

end MathlibExt.Analysis.Scattering.IsotropicScalarUniqueness3D
