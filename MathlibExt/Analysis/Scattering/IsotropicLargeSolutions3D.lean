/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WienerCGOLarge3D
public import MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D

/-!
# The high-frequency limit of the linearized data at `γ² · 1` (`AH79B` rung 6)

* `exists_pair`: for `ξ` fixed and `u, v` orthonormal and orthogonal to `ξ` there are pairs of
  exact solutions `e^{ζ₁·x}(1+ψ₁)/γ`, `e^{ζ₂·x}(1+ψ₂)/γ` with `ζ₁ + ζ₂ = -2πiξ`, `|ζₖ|` as large as
  wanted, `ζ₁ ≈ ρ(u+iv) ≈ -ζ₂`, and `ψₖ` as small as wanted in `C²`. No smallness of the potential.
* `scalarGaugeSym_of_data` (**capstone**): if `S` has zero linearized data at `γ² · 1`, then the
  Fourier transform of `γ⁻² S` has the form `δᵢⱼ a + ξᵢ wⱼ + ξⱼ wᵢ` at every `ξ ≠ 0`. Only the
  leading order `|ζ|²` of the data is used, so the terms with `∇γ/γ` drop out in the limit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D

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

/-! ## Pairs of large solutions -/

/-- `e^{ζ·x}(1+ψ)/γ` is a `C²` solution on `Q_L`, with `ζ·ζ = 0` and `Δψ + 2ζ·∇ψ = Q(1+ψ)`. -/
structure IsIsoSol (L θ : ℝ) (γ : R3 → ℝ) (q : K3 → ℂ) (ζ : Fin 3 → ℂ) (ψ : R3 → ℂ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  re : ∀ x ∈ boxSetND b3 L, divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3))
    (fun y => (ez ζ y * (1 + ψ y) / (γ y : ℂ)).re) x = 0
  im : ∀ x ∈ boxSetND b3 L, divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3))
    (fun y => (ez ζ y * (1 + ψ y) / (γ y : ℂ)).im) x = 0
  null : ∑ i, ζ i ^ 2 = 0
  eq : ∀ x ∈ bigBox L, ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) +
    2 * ∑ i, ζ i * fderiv ℝ ψ x 𝐞(i) = ser θ 0 q x * (1 + ψ x)

theorem null_of_orth {σ τ : R3} (h1 : ‖σ‖ = ‖τ‖) (h2 : ⟪σ, τ⟫_ℝ = 0) :
    ∑ i, ((σ i : ℂ) + (τ i : ℂ) * Complex.I) ^ 2 = 0 := by
  have e1 : σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 := by
    have := congrArg (· ^ 2) h1
    simpa [norm_sq_eq_sum, Fin.sum_univ_three] using this
  have e2 : σ 0 * τ 0 + σ 1 * τ 1 + σ 2 * τ 2 = 0 := by
    rw [← h2, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have e1' : (σ 0 : ℂ) ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 := by exact_mod_cast e1
  have e2' : (σ 0 : ℂ) * τ 0 + σ 1 * τ 1 + σ 2 * τ 2 = 0 := by exact_mod_cast e2
  rw [Fin.sum_univ_three]
  linear_combination e1' + 2 * Complex.I * e2' +
    ((τ 0 : ℂ) ^ 2 + τ 1 ^ 2 + τ 2 ^ 2) * Complex.I_sq

/-- The size statement `|ψ|, |∂ᵢψ|, |∂ⱼ∂ᵢψ| ≤ ε` everywhere. -/
def C2Small (ε : ℝ) (ψ : R3 → ℂ) : Prop :=
  ∀ x, ‖ψ x‖ ≤ ε ∧ (∀ i, ‖fderiv ℝ ψ x 𝐞(i)‖ ≤ ε) ∧
    ∀ i j, ‖fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(j)‖ ≤ ε

/-- Large solutions of the isotropic equation for a potential of any size. -/
theorem exists_isoSol {L θ : ℝ} (hθ : 0 < θ) (hθL : θ * (L / 2) < π) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x ∈ bigBox L,
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℝ, 0 < N ∧ ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → N ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ ψ : R3 → ℂ, C2Small ε ψ ∧
        IsIsoSol L θ γ q (fun a => (σ a : ℂ) + (τ a : ℂ) * Complex.I) ψ := by
  obtain ⟨N, hN, h⟩ := exists_cgo_large hθ hθL hq hε
  refine ⟨N, hN, fun σ τ h1 h2 h3 => ?_⟩
  obtain ⟨ψ, cψ, eψ, bψ⟩ := h σ τ h1 h2 h3
  have hn := null_of_orth h1 h3
  have hv : ContDiff ℝ 2 fun y => ez (fun a => (σ a : ℂ) + (τ a : ℂ) * Complex.I) y * (1 + ψ y) :=
    (contDiff_ez _).mul (contDiff_const.add cψ)
  have hsch := fun x (hx : x ∈ bigBox L) => laplace_ez_mul hn cψ (eψ x hx)
  exact ⟨ψ, bψ, cψ,
    fun x hx => (divAnisoOpR_iso_complex hγ hpos hv (hγq x (mem_bigBox le_rfl hx))
      (hsch x (mem_bigBox le_rfl hx))).1,
    fun x hx => (divAnisoOpR_iso_complex hγ hpos hv (hγq x (mem_bigBox le_rfl hx))
      (hsch x (mem_bigBox le_rfl hx))).2, hn, eψ⟩

/-- `|√(ρ² + m²)/ρ - 1| ≤ m/ρ`. -/
theorem abs_sqrt_div_sub_one_le {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m) :
    |√(ρ ^ 2 + m ^ 2) / ρ - 1| ≤ m / ρ := by
  have h1 : ρ ≤ √(ρ ^ 2 + m ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : √(ρ ^ 2 + m ^ 2) ≤ ρ + m := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have e : √(ρ ^ 2 + m ^ 2) / ρ - 1 = (√(ρ ^ 2 + m ^ 2) - ρ) / ρ := by field_simp
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hρ.le)]
  gcongr; linarith

/-- **Pairs of large solutions with fixed total frequency.** -/
theorem exists_pair {L θ : ℝ} (hθ : 0 < θ) (hθL : θ * (L / 2) < π) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x ∈ bigBox L,
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
    {ξ u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hu0 : ⟪u, ξ⟫_ℝ = 0)
    (hv0 : ⟪v, ξ⟫_ℝ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ) (ζ₁ ζ₂ : Fin 3 → ℂ) (ψ₁ ψ₂ : R3 → ℂ), 0 < ρ ∧ ρ⁻¹ ≤ ε ∧
      C2Small ε ψ₁ ∧ C2Small ε ψ₂ ∧ IsIsoSol L θ γ q ζ₁ ψ₁ ∧ IsIsoSol L θ γ q ζ₂ ψ₂ ∧
      (∀ x, ez ζ₁ x * ez ζ₂ x = osc ξ x) ∧
      (∀ a, ζ₁ a + ζ₂ a = ((-2 * π * ξ a : ℝ) : ℂ) * Complex.I) ∧
      (∀ a, ‖ζ₁ a / ρ - ((u a : ℂ) + v a * Complex.I)‖ ≤ ε) ∧
      ∀ a, ‖ζ₂ a / ρ + ((u a : ℂ) + v a * Complex.I)‖ ≤ ε := by
  obtain ⟨N, hN, h⟩ := exists_isoSol hθ hθL hγ hpos hq hγq hε
  have hpi := Real.pi_pos
  set m : ℝ := π * ‖ξ‖ with hm
  have hm0 : 0 ≤ m := by positivity
  set ρ : ℝ := max N ((2 * m + 1) / ε) with hρdef
  have hρ : 0 < ρ := lt_max_of_lt_left hN
  have hρε : (2 * m + 1) / ρ ≤ ε := by
    rw [div_le_iff₀ hρ, ← div_le_iff₀' hε]; exact le_max_right _ _
  set s : ℝ := √(ρ ^ 2 + m ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsρ : ρ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hτ : ∀ e : ℝ, e ^ 2 = 1 → ‖(-π) • ξ + (e * ρ) • v‖ = s := fun e he => by
    rw [hs, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _),
      norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, real_inner_comm,
      hv0, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, hm]
    simp only [mul_pow, sq_abs, mul_zero, neg_sq, he]
    ring
  have hσ : ∀ e : ℝ, e ^ 2 = 1 → ‖(e * s) • u‖ = s := fun e he => by
    have h1 : |e| = 1 := by rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_one]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, h1, one_mul, abs_of_nonneg hs0]
  have ho : ∀ e : ℝ, ⟪(e * s) • u, (-π) • ξ + (e * ρ) • v⟫_ℝ = 0 := fun e => by
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, hu0, huv]; simp
  have hsol : ∀ e : ℝ, e ^ 2 = 1 → ∃ ψ : R3 → ℂ, C2Small ε ψ ∧ IsIsoSol L θ γ q
      (fun a => ((((e * s) • u : R3) a : ℝ) : ℂ) +
        ((((-π) • ξ + (e * ρ) • v : R3) a : ℝ) : ℂ) * Complex.I) ψ := fun e he =>
    h _ _ ((hσ e he).trans (hτ e he).symm)
      (by rw [hσ e he]; exact (le_max_left _ _).trans hsρ) (ho e)
  obtain ⟨ψ₁, b₁, s₁⟩ := hsol 1 (by norm_num)
  obtain ⟨ψ₂, b₂, s₂⟩ := hsol (-1) (by norm_num)
  have hest : ∀ e : ℝ, e ^ 2 = 1 → ∀ a,
      ‖((((e * s) • u : R3) a : ℝ) + (((-π) • ξ + (e * ρ) • v : R3) a : ℝ) * Complex.I) / ρ -
        e * ((u a : ℂ) + v a * Complex.I)‖ ≤ ε := fun e he a => by
    have h1 : |e| = 1 := by rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_one]
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have e1 : ((((e * s) • u : R3) a : ℝ) + (((-π) • ξ + (e * ρ) • v : R3) a : ℝ) * Complex.I) / ρ -
        e * ((u a : ℂ) + v a * Complex.I) =
        ((e * (s / ρ - 1) * u a : ℝ) : ℂ) + ((-π * ξ a / ρ : ℝ) : ℂ) * Complex.I := by
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e1]
    have h2 : |u a| ≤ 1 := by rw [← hu]; exact PiLp.norm_apply_le u a
    have h3 : |ξ a| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ a
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, h1, one_mul, abs_div, abs_mul, abs_neg, abs_of_pos hpi,
      abs_of_pos hρ]
    have h4 : |s / ρ - 1| * |u a| ≤ m / ρ * 1 :=
      mul_le_mul (abs_sqrt_div_sub_one_le hρ hm0) h2 (abs_nonneg _) (by positivity)
    have h5 : π * |ξ a| / ρ ≤ m / ρ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hpi.le) hρ.le
    have h6 : m / ρ + m / ρ ≤ (2 * m + 1) / ρ := by 
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hρ.le
    linarith
  refine ⟨ρ, _, _, ψ₁, ψ₂, hρ, ?_, b₁, b₂, s₁, s₂, fun x => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · refine le_trans ?_ hρε
    rw [inv_eq_one_div]; gcongr; linarith
  · rw [ez, ez, osc, ← Complex.exp_add]
    congr 1
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    push_cast
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  · have := hest 1 (by norm_num) a
    simpa using this
  · have := hest (-1) (by norm_num) a
    simpa [sub_eq_add_neg] using this

/-! ## The leading order of the data -/

section Data

variable {L' L c C θ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c) (hθ : 0 < θ)
  (hθL : θ * (L / 2) < π) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
  (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
  (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
  (hγq : ∀ x ∈ bigBox L,
    ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
  {S : L2M L'} (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)

theorem contDiff_isoSol {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (ζ : Fin 3 → ℂ)
    {ψ : R3 → ℂ} (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 fun y => ez ζ y * (1 + ψ y) / (γ y : ℂ) := by
  have hγc : ContDiff ℝ 2 fun y => (γ y : ℂ) := Complex.ofRealCLM.contDiff.comp hγ
  have hγ0 : ∀ y, (γ y : ℂ) ≠ 0 := fun y => by exact_mod_cast (hpos y).ne'
  simp only [div_eq_mul_inv]
  exact ((contDiff_ez ζ).mul (contDiff_const.add h)).mul (hγc.inv hγ0)

/-- The amplitude of `∂ₐ` of an exponential solution. -/
def amp (γ : R3 → ℝ) (ζ : Fin 3 → ℂ) (ψ : R3 → ℂ) (a : Fin 3) (x : R3) : ℂ :=
  ζ a * (1 + ψ x) + fderiv ℝ ψ x 𝐞(a) - lg γ a x * (1 + ψ x)

theorem fderiv_isoSol {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (ζ : Fin 3 → ℂ)
    {ψ : R3 → ℂ} (h : ContDiff ℝ 2 ψ) (x : R3) (a : Fin 3) :
    fderiv ℝ (fun y => ez ζ y * (1 + ψ y) / (γ y : ℂ)) x 𝐞(a) =
      ez ζ x * amp γ ζ ψ a x / (γ x : ℂ) := by
  rw [fderiv_ez_mul_div ζ (((h.differentiable (by norm_num)) x).const_add 1)
    ((hγ.differentiable (by norm_num)) x) (hpos x).ne', fderiv_const_add, amp, lg]

theorem continuous_amp {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (ζ : Fin 3 → ℂ)
    {ψ : R3 → ℂ} (h : ContDiff ℝ 2 ψ) (a : Fin 3) : Continuous (amp γ ζ ψ a) := by
  have h1 : Continuous (lg γ a) := Complex.continuous_ofReal.comp
    ((contDiff_one_pd hγ 𝐞(a)).continuous.div hγ.continuous fun x => (hpos x).ne')
  have h2 := h.continuous
  exact ((continuous_const.mul (continuous_const.add h2)).add
    (contDiff_one_pd h 𝐞(a)).continuous).sub (h1.mul (continuous_const.add h2))

include hL'L hγ hpos hdata in
/-- The data of a pair of solutions as an integral over `ℝ³`. -/
theorem integral_pair_eq_zero {ζ₁ ζ₂ : Fin 3 → ℂ} {ψ₁ ψ₂ : R3 → ℂ} (h₁ : IsIsoSol L θ γ q ζ₁ ψ₁)
    (h₂ : IsIsoSol L θ γ q ζ₂ ψ₂) {ξ : R3} (hζ : ∀ x, ez ζ₁ x * ez ζ₂ x = osc ξ x) :
    ∫ x, ∑ a, ∑ b, cast3 (wF L' S γ) a b x * osc ξ x *
      (amp γ ζ₁ ψ₁ a x * amp γ ζ₂ ψ₂ b x) = 0 := by
  have hγ0 : ∀ y, (γ y : ℂ) ≠ 0 := fun y => by exact_mod_cast (hpos y).ne'
  have hA2 : ∀ i j, ContDiff ℝ 2 fun x => ((γ x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hγ.pow 2).mul contDiff_const
  have hzero := integral_symEntry_complex_eq_zero hL hL'L hc hA hA2 hE S hdata
    (contDiff_isoSol hγ hpos ζ₁ h₁.smooth) (contDiff_isoSol hγ hpos ζ₂ h₂.smooth)
    h₁.re h₁.im h₂.re h₂.im
  rw [← hzero, ← integral_indicator (measurableSet_boxSetND b3 L')]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L'
  · simp only [Set.indicator_of_mem hx, fderiv_isoSol hγ hpos _ h₁.smooth,
      fderiv_isoSol hγ hpos _ h₂.smooth]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have he : ent L' S a b x = symEntry S x a b := by
      simp [ent, symMat, Set.indicator_of_mem hx]
    have hz := hγ0 x
    simp only [cast3, wF, he]
    push_cast
    rw [← hζ x]
    field_simp
  · simp only [Set.indicator_of_notMem hx, cast3, wF, ent_eq_zero S _ _ hx]
    simp

/-- The amplitude divided by `ρ` is close to the limit direction. -/
theorem norm_amp_div_sub_le {ζ : Fin 3 → ℂ} {ψ : R3 → ℂ} {a : Fin 3} {x : R3} {z : ℂ}
    {ρ ε H : ℝ} (hρ : 0 < ρ) (hρε : ρ⁻¹ ≤ ε) (hε1 : ε ≤ 1) (hH0 : 0 ≤ H)
    (hz : ‖z‖ ≤ 2) (hζ : ‖ζ a / ρ - z‖ ≤ ε) (hψ : C2Small ε ψ) (hH : ‖lg γ a x‖ ≤ H) :
    ‖amp γ ζ ψ a x / ρ - z‖ ≤ (5 + 2 * H) * ε := by
  have hε : 0 < ε := lt_of_lt_of_le (inv_pos.2 hρ) hρε
  obtain ⟨b0, b1, -⟩ := hψ x
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have e : amp γ ζ ψ a x / ρ - z = (ζ a / ρ - z) * (1 + ψ x) + z * ψ x +
      ((ρ⁻¹ : ℝ) : ℂ) * (fderiv ℝ ψ x 𝐞(a) - lg γ a x * (1 + ψ x)) := by
    rw [amp]; push_cast; field_simp; ring
  have h1 : ‖1 + ψ x‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : ‖fderiv ℝ ψ x 𝐞(a) - lg γ a x * (1 + ψ x)‖ ≤ 1 + 2 * H := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hH h1 (norm_nonneg _) hH0
    linarith [b1 a]
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le]
  have t1 := mul_le_mul hζ h1 (norm_nonneg _) hε.le
  have t2 := mul_le_mul hz b0 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have t3 := mul_le_mul hρε h2 (norm_nonneg _) hε.le
  nlinarith

include hL'L hθ hθL hγ hpos hq hγq hdata in
/-- **The leading order of the data.** `(u+iv)ᵀ F̂(ξ) (u+iv) = 0` for `F = γ⁻² S` and `u, v`
orthonormal and orthogonal to `ξ`. -/
theorem sum_leading_eq_zero {ξ u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hu0 : ⟪u, ξ⟫_ℝ = 0) (hv0 : ⟪v, ξ⟫_ℝ = 0) :
    ∑ a, ∑ b, 𝓕 (cast3 (wF L' S γ) a b) ξ *
      (((u a : ℂ) + v a * Complex.I) * ((u b : ℂ) + v b * Complex.I)) = 0 := by
  set f : Fin 3 → Fin 3 → R3 → ℂ := cast3 (wF L' S γ) with hf
  set z : Fin 3 → ℂ := fun a => (u a : ℂ) + v a * Complex.I with hz
  have hzn : ∀ a, ‖z a‖ ≤ 2 := fun a => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    have h1 : ‖u a‖ ≤ 1 := by rw [← hu]; exact PiLp.norm_apply_le u a
    have h2 : ‖v a‖ ≤ 1 := by rw [← hv]; exact PiLp.norm_apply_le v a
    linarith
  -- integrability of `F`
  have hci : Continuous fun x => 1 / γ x ^ 2 :=
    continuous_const.div (hγ.continuous.pow 2) fun x => pow_ne_zero 2 (hpos x).ne'
  obtain ⟨B, hB0, hB⟩ := IsotropicGaugeScalar3D.exists_bound_cube L' hci
  have hbox : boxSetND b3 L' ⊆ closedCube3 L' :=
    InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L'
  have hfz : ∀ a b, ∀ x ∉ boxSetND b3 L', f a b x = 0 := fun a b x hx => by
    simp [hf, cast3, wF, ent_eq_zero S a b hx]
  have hfm : ∀ a b, AEStronglyMeasurable (f a b) volume := fun a b => by
    refine Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((aesm_ent S a b).mul hci.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_))
    simp only [Pi.mul_apply, wF]; ring
  have hfi : ∀ a b, Integrable (f a b) := fun a b =>
    (dominated_facts S a b hB0.le (hfm a b) fun x => by
      by_cases hx : x ∈ boxSetND b3 L'
      · have e : f a b x = (((1 / γ x ^ 2) * ent L' S a b x : ℝ) : ℂ) := by
          simp only [hf, cast3, wF]; congr 1; ring
        rw [e, Complex.norm_real, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x (hbox hx)) (norm_nonneg _)
      · rw [hfz a b x hx, norm_zero]; positivity).1
  -- a bound of `∇γ/γ`
  choose H₀ hH₀ hH₀' using fun a => IsotropicGaugeScalar3D.exists_bound_cube L'
    ((contDiff_one_pd hγ 𝐞(a)).continuous.div hγ.continuous fun x => (hpos x).ne')
  set H := ∑ a, H₀ a with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun a _ => (hH₀ a).le
  have hHb : ∀ a, ∀ x ∈ boxSetND b3 L', ‖lg γ a x‖ ≤ H := fun a x hx => by
    rw [lg, Complex.norm_real]
    exact (hH₀' a x (hbox hx)).trans
      (Finset.single_le_sum (f := H₀) (fun b _ => (hH₀ b).le) (Finset.mem_univ a))
  set P := ∑ a, ∑ b, ∫ x, ‖f a b x‖ with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _
  have hosc : Continuous (osc ξ) := by unfold osc; fun_prop
  have hoscn : ∀ x, ‖osc ξ x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hFT : ∀ a b, 𝓕 (f a b) ξ = ∫ x, f a b x * osc ξ x := fun a b => by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, osc]; rw [mul_comm]
  -- the bound for every `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖∑ a, ∑ b, 𝓕 (f a b) ξ * (z a * z b)‖ ≤
      P * ((5 + 2 * H) * ε * (4 + (5 + 2 * H) * ε)) := by
    intro ε hε hε1
    obtain ⟨ρ, ζ₁, ζ₂, ψ₁, ψ₂, hρ, hρε, b₁, b₂, s₁, s₂, hζ, -, e₁, e₂⟩ :=
      exists_pair hθ hθL hγ hpos hq hγq hu hv huv hu0 hv0 hε
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    set η := (5 + 2 * H) * ε with hη
    have hη0 : 0 ≤ η := by positivity
    set w₁ : Fin 3 → R3 → ℂ := fun a x => amp γ ζ₁ ψ₁ a x / ρ with hw₁
    set w₂ : Fin 3 → R3 → ℂ := fun a x => amp γ ζ₂ ψ₂ a x / ρ with hw₂
    have hw₁b : ∀ a, ∀ x ∈ boxSetND b3 L', ‖w₁ a x - z a‖ ≤ η := fun a x hx =>
      norm_amp_div_sub_le hρ hρε hε1 hH0 (hzn a) (e₁ a) b₁ (hHb a x hx)
    have hw₂b : ∀ a, ∀ x ∈ boxSetND b3 L', ‖w₂ a x + z a‖ ≤ η := fun a x hx => by
      have := norm_amp_div_sub_le (z := -z a) hρ hρε hε1 hH0 (by rw [norm_neg]; exact hzn a)
        (by simpa [sub_neg_eq_add] using e₂ a) b₂ (hHb a x hx)
      simpa [sub_neg_eq_add] using this
    set E : Fin 3 → Fin 3 → R3 → ℂ := fun a b x =>
      f a b x * osc ξ x * (w₁ a x * w₂ b x + z a * z b) with hEd
    have hEb : ∀ a b x, ‖E a b x‖ ≤ (η * (4 + η)) * ‖f a b x‖ := fun a b x => by
      by_cases hx : x ∈ boxSetND b3 L'
      · have h1 := hw₁b a x hx
        have h2 := hw₂b b x hx
        have e : w₁ a x * w₂ b x + z a * z b =
            (w₁ a x - z a) * (w₂ b x + z b) - (w₁ a x - z a) * z b + z a * (w₂ b x + z b) := by
          ring
        have h3 : ‖w₁ a x * w₂ b x + z a * z b‖ ≤ η * (4 + η) := by
          rw [e]
          refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
          rw [norm_mul, norm_mul, norm_mul]
          have t1 := mul_le_mul h1 h2 (norm_nonneg _) hη0
          have t2 := mul_le_mul h1 (hzn b) (norm_nonneg _) hη0
          have t3 := mul_le_mul (hzn a) h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith
        simp only [hEd]
        rw [norm_mul, norm_mul, hoscn, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      · simp [hEd, hfz a b x hx]
    have hw₁c : ∀ a, Continuous (w₁ a) := fun a =>
      (continuous_amp hγ hpos ζ₁ s₁.smooth a).div_const _
    have hw₂c : ∀ a, Continuous (w₂ a) := fun a =>
      (continuous_amp hγ hpos ζ₂ s₂.smooth a).div_const _
    have hEi : ∀ a b, Integrable (E a b) := fun a b =>
      ((hfi a b).norm.const_mul (η * (4 + η))).mono'
        (((hfm a b).mul hosc.aestronglyMeasurable).mul
          (((hw₁c a).mul (hw₂c b)).add continuous_const).aestronglyMeasurable)
        (Eventually.of_forall (hEb a b))
    have hosci : ∀ a b, Integrable fun x => f a b x * osc ξ x := fun a b =>
      (hfi a b).norm.mono' ((hfm a b).mul hosc.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, hoscn, mul_one])
    have hzero := integral_pair_eq_zero hL hL'L hc hγ hpos hA hE hdata s₁ s₂ hζ
    have hsum : ∑ a, ∑ b, 𝓕 (f a b) ξ * (z a * z b) = ∑ a, ∑ b, ∫ x, E a b x := by
      have e1 : ∫ x, ∑ a, ∑ b, E a b x = ∑ a, ∑ b, ∫ x, E a b x := by
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hEi a b]
        exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hEi a b
      have e2 : ∀ x, ∑ a, ∑ b, E a b x =
          ((ρ : ℂ) ^ 2)⁻¹ * (∑ a, ∑ b, f a b x * osc ξ x * (amp γ ζ₁ ψ₁ a x * amp γ ζ₂ ψ₂ b x)) +
            ∑ a, ∑ b, f a b x * osc ξ x * (z a * z b) := fun x => by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [hEd, hw₁, hw₂]
        field_simp
      have i2 : Integrable fun x => ∑ a, ∑ b, f a b x * osc ξ x * (z a * z b) :=
        integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hosci a b).mul_const _
      have i1 : Integrable fun x => ((ρ : ℂ) ^ 2)⁻¹ *
          (∑ a, ∑ b, f a b x * osc ξ x * (amp γ ζ₁ ψ₁ a x * amp γ ζ₂ ψ₂ b x)) := by
        have := (integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hEi a b).sub i2
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, e2 x, add_sub_cancel_right]
      rw [← e1, integral_congr_ae (Eventually.of_forall e2), integral_add i1 i2,
        integral_const_mul, hzero, mul_zero, zero_add,
        integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hosci a b).mul_const _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hosci a b).mul_const _]
      exact Finset.sum_congr rfl fun b _ => by rw [integral_mul_const, hFT]
    rw [hsum, hP, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [mul_comm, ← integral_const_mul]
    exact integral_mono (hEi a b).norm ((hfi a b).norm.const_mul _) (hEb a b)
  -- let `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => P * ((5 + 2 * H) * ε * (4 + (5 + 2 * H) * ε))) (𝓝[>] 0)
      (𝓝 0) := by
    have hcn : Continuous fun ε : ℝ => P * ((5 + 2 * H) * ε * (4 + (5 + 2 * H) * ε)) := by fun_prop
    have := hcn.tendsto 0
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using key ε hε.1 hε.2

end Data

/-! ## The algebra: from the leading order to the scalar plus gauge form -/

/-- A symmetric matrix with `(u ± iv)ᵀT(u ± iv) = 0` on an orthonormal basis `n, u, v` is
`a·1 + n⊗w + w⊗n`. -/
theorem exists_scalar_gauge_form {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i)
    (b : OrthonormalBasis (Fin 3) ℝ R3)
    (h : ∀ e : ℝ, e ^ 2 = 1 → ∑ i, ∑ j, T i j *
      (((b 1 i : ℂ) + (e * b 2 i : ℝ) * Complex.I) *
        ((b 1 j : ℂ) + (e * b 2 j : ℝ) * Complex.I)) = 0) :
    ∃ (a : ℂ) (w : Fin 3 → ℂ), ∀ i j,
      T i j = (if i = j then a else 0) + (b 0 i : ℂ) * w j + (b 0 j : ℂ) * w i := by
  set B : Fin 3 → Fin 3 → ℂ := fun p q => ∑ i, ∑ j, T i j * ((b p i : ℂ) * b q j) with hB
  have hδ : ∀ i j : Fin 3, ((b 0 i : ℂ) * b 0 j + b 1 i * b 1 j + b 2 i * b 2 j) =
      if i = j then 1 else 0 := fun i j => by
    have h1 := b.sum_inner_mul_inner 𝐞(i) 𝐞(j)
    simp only [Fin.sum_univ_three, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      EuclideanSpace.inner_single_left] at h1
    have h2 : (𝐞(i) : R3) j = if i = j then 1 else 0 := by simp [eq_comm]
    rw [h2] at h1
    have := congrArg (fun r : ℝ => (r : ℂ)) h1
    push_cast at this
    rw [this]; split_ifs <;> simp
  have hBs : ∀ p q, B p q = B q p := fun p q => by
    simp only [hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT j i]; ring
  have h1 := h 1 (by norm_num)
  have h2 := h (-1) (by norm_num)
  have e1 : ∀ e : ℝ, ∑ i, ∑ j, T i j * (((b 1 i : ℂ) + (e * b 2 i : ℝ) * Complex.I) *
      ((b 1 j : ℂ) + (e * b 2 j : ℝ) * Complex.I)) =
      B 1 1 + e * Complex.I * (B 1 2 + B 2 1) + e ^ 2 * Complex.I ^ 2 * B 2 2 := fun e => by
    simp only [hB, Fin.sum_univ_three]
    push_cast
    ring
  rw [e1] at h1 h2
  rw [hBs 2 1, Complex.I_sq] at h1 h2
  push_cast at h1 h2
  have h12 : B 1 2 = 0 := by
    have : (4 * Complex.I) * B 1 2 = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (by simp [Complex.I_ne_zero])
  have h22 : B 2 2 = B 1 1 := by linear_combination -(h1 + h2) / 2
  have hexp : ∀ i j, T i j = ∑ p, ∑ q, B p q * ((b p i : ℂ) * b q j) := fun i j => by
    have e2 : ∑ p, ∑ q, B p q * ((b p i : ℂ) * b q j) =
        ∑ k, ∑ l, T k l * (((b 0 k : ℂ) * b 0 i + b 1 k * b 1 i + b 2 k * b 2 i) *
          ((b 0 l : ℂ) * b 0 j + b 1 l * b 1 j + b 2 l * b 2 j)) := by
      simp only [hB, Fin.sum_univ_three]; ring
    rw [e2]
    simp only [hδ]
    simp
  refine ⟨B 1 1, fun j => (B 0 0 - B 1 1) / 2 * b 0 j + B 0 1 * b 1 j + B 0 2 * b 2 j,
    fun i j => ?_⟩
  have e3 : (if i = j then B 1 1 else 0) =
      B 1 1 * ((b 0 i : ℂ) * b 0 j + b 1 i * b 1 j + b 2 i * b 2 j) := by
    rw [hδ]; split_ifs <;> simp
  rw [hexp, e3]
  simp only [Fin.sum_univ_three]
  rw [hBs 1 0, hBs 2 0, hBs 2 1, h12, h22]
  ring

/-- **Zero data leave only a scalar plus a gauge symbol.** -/
theorem scalarGaugeSym_of_data {L' L c C θ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hθ : 0 < θ) (hθL : θ * (L / 2) < π) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x ∈ bigBox L,
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
    {S : L2M L'} (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) :
    ScalarGaugeSym (cast3 (wF L' S γ)) := by
  intro ξ hξ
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
  have hbo : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j h => b.orthonormal.2 h
  have hbi : ∀ i, i ≠ 0 → ⟪b i, ξ⟫_ℝ = 0 := fun i h => by
    rw [hξb, inner_smul_right, hbo i 0 h, mul_zero]
  have hT : ∀ i j, 𝓕 (cast3 (wF L' S γ) i j) ξ = 𝓕 (cast3 (wF L' S γ) j i) ξ := fun i j => by
    refine congrArg (fun g : R3 → ℂ => 𝓕 g ξ) (funext fun x => ?_)
    simp only [cast3, wF, ent_symm S i j]
  obtain ⟨a, w, h⟩ := exists_scalar_gauge_form hT b fun e he => by
    have hen : ‖e • b 2‖ = 1 := by
      rw [norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, he,
        Real.sqrt_one]
    have := sum_leading_eq_zero hL hL'L hc hθ hθL hγ hpos hA hE hq hγq hdata (ξ := ξ) (u := b 1)
      (v := e • b 2) (b.orthonormal.1 1) hen
      (by rw [inner_smul_right, hbo 1 2 (by decide), mul_zero]) (hbi 1 (by decide))
      (by rw [inner_smul_left, hbi 2 (by decide), mul_zero])
    simpa using this
  refine ⟨a, fun j => ((‖ξ‖⁻¹ : ℝ) : ℂ) * w j, fun i j => ?_⟩
  rw [h i j, hb0]
  simp only [PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

end MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
