/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D
public import MathlibExt.Analysis.Scattering.IsotropicScalarUniqueness3D
public import MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D

/-!
# Injectivity and the gauge kernel at every regular isotropic background (`AH79B` rung 6)

For `A₀ = γ² · 1` with `γ > 0` the linearized boundary data determine a symmetric perturbation on
the inner cube `Q_{L'}` up to weak gauge directions. There is **no closeness condition on `γ`**.

* `mem_gaugeClosure_of_data_general`: `γ ∈ C²`, `Δγ/γ` a lattice series of finite weighted norm on
  the cube `Q_L`, `γ² · 1` elliptic with globally Lipschitz entries. A symmetric `S ∈ L²(Q_{L'})`
  with zero data is a weak gauge direction.
* `subCubeSymSolenoidalInjective_general` (**capstone**) and `subCube_kernel_general`: injectivity
  on the solenoidal fields, and zero data iff `Z ∈ gaugeClosure`.
* `subCubeSymSolenoidalInjective_smooth`, `subCube_kernel_smooth`: the series hypothesis holds for
  every `C^∞` function `γ > 0`.
* `exists_far_background`: for every `M` there is such a `γ` with `γ(y) ≥ M γ(x)` for two points of
  the inner cube, so the result is not a perturbation of the constant background.

The proof: data of pairs of exponential solutions of high frequency show that `S` is a weak gauge
direction plus `f · 1`; the next order in the frequency gives a Schrödinger-type identity for `f`
that forces `f = 0`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D
open MathlibExt.Analysis.Scattering.IsotropicScalarUniqueness3D
open MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D

/-- **Zero data force a weak gauge direction**, with no closeness condition on `γ`. -/
theorem mem_gaugeClosure_of_data_general {L' L θ c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hθ : 0 < θ) (hθL : θ * (L / 2) < π) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
    {S : L2M L'} (hsym : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x))
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) :
    S ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3) := by
  have hG := scalarGaugeSym_of_data hL hL'L hc hθ hθL hγ hpos hA hE hq hγq hdata
  obtain ⟨f, -, -, Y, hY, hSY⟩ := exists_scalar_mod_gauge hL' hγ hpos hsym hG
  have hdata' : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S - Y, liftData L' hL hc hA hE hg hh⟫_ℝ = 0 := fun g h hg hh => by
    rw [inner_sub_left, hdata g h hg hh,
      inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L hc hA hAL hE hg hh hY, sub_zero]
  have hm : MeasurableSet (boxSetND b3 L') := measurableSet_boxSetND b3 L'
  have hSY' : ∀ᵐ x ∂(volume : Measure R3), x ∈ boxSetND b3 L' →
      ((S - Y : L2M L') : R3 → E9) x = toE9 (f x • (1 : M3)) := (ae_restrict_iff' hm).1 hSY
  have hent : ∀ᵐ x ∂(volume : Measure R3), x ∈ boxSetND b3 L' → ∀ a b,
      ent L' (S - Y) a b x = if a = b then f x else 0 := by
    filter_upwards [hSY'] with x hx hxb a b
    have h1 : ent L' (S - Y) a b x = symEntry (S - Y) x a b := by
      simp [ent, symMat, Set.indicator_of_mem hxb]
    rw [h1, symEntry, hx hxb, ofE9_toE9]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hscal : ∀ᵐ x ∂(volume : Measure R3), ∀ a b,
      cast3 (wF L' (S - Y) γ) a b x = if a = b then gS L' (S - Y) γ x else 0 := by
    filter_upwards [hent] with x hx a b
    by_cases hxb : x ∈ boxSetND b3 L'
    · simp only [gS, cast3, wF, hx hxb]
      by_cases hab : a = b <;> simp [hab]
    · simp only [gS, cast3, wF, ent_eq_zero _ _ _ hxb]
      simp
  have hzero := scalar_ae_eq_zero hL hL'L hc hθ hθL hγ hpos hA hE hq hγq hdata' hscal
  have hS0 : S - Y = 0 := by
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ((ae_restrict_iff' hm).2 ?_)
    filter_upwards [hSY', hent, hzero] with x h1 h2 h3 hxb
    have h4 : f x = 0 := by
      simp only [gS, cast3, wF, h2 hxb, Pi.zero_apply] at h3
      have h5 : f x / γ x ^ 2 = 0 := by exact_mod_cast h3
      exact (div_eq_zero_iff.1 h5).resolve_right (pow_ne_zero 2 (hpos x).ne')
    rw [h1 hxb, h4, zero_smul]
    rfl
  rw [sub_eq_zero.1 hS0]
  exact hY

/-- **Symmetric solenoidal injectivity at every regular isotropic background.** -/
theorem subCubeSymSolenoidalInjective_general {L' L θ c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hθ : 0 < θ) (hθL : θ * (L / 2) < π) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
        γ x * ser θ 0 q x) :
    SubCubeSymSolenoidalInjective L' hL hc hA hE := fun _ hS hsym hdata =>
  inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal
    (mem_gaugeClosure_of_data_general hL hL' hL'L hθ hθL hc hγ hpos hA hE hAL hq hγq hsym hdata) hS)

/-- **The kernel for symmetric perturbations at every regular isotropic background**: zero
linearized data iff a weak gauge direction. -/
theorem subCube_kernel_general {L' L θ c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hθ : 0 < θ) (hθL : θ * (L / 2) < π) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    (hγq : ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * ser θ 0 q x)
    (Z : L2M L') (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ↔
      Z ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3) :=
  subCube_kernel_eq_gaugeClosure hL hL'L hc hA hAL hE
    (subCubeSymSolenoidalInjective_general hL hL' hL'L hθ hθL hc hγ hpos hA hE hAL hq hγq) Z hZ

/-! ## Smooth backgrounds -/

/-- For smooth `γ > 0` the potential `Δγ/γ` is a weighted lattice series on the cube. -/
theorem exists_potential_series {L θ : ℝ} (hθ : 0 < θ) (hθL : θ * (L / 2) < π) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ q : K3 → ℂ, wn q ≠ ⊤ ∧ ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
      ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
        γ x * ser θ 0 q x := by
  have c1 : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ γ y 𝐞(i) := fun i =>
    (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have c2 : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) := fun i =>
    ((c1 i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have cQ : ContDiff ℝ ∞ fun x : R3 =>
      (((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i)) / γ x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((ContDiff.sum fun i _ => c2 i).div hγ fun x => (hpos x).ne')
  obtain ⟨q, hq, h⟩ := exists_smooth_series hθ hθL cQ
  refine ⟨q, hq, fun x hx => ?_⟩
  have h0 : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
  rw [h x hx, Complex.ofReal_div, mul_div_cancel₀ _ h0]

/-- **Symmetric solenoidal injectivity at every smooth isotropic background.** -/
theorem subCubeSymSolenoidalInjective_smooth {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j) :
    SubCubeSymSolenoidalInjective L' hL hc hA hE := by
  have hθ : 0 < 1 / L := by positivity
  have hθL : 1 / L * (L / 2) < π := by
    have : 1 / L * (L / 2) = 1 / 2 := by field_simp
    rw [this]; linarith [Real.pi_gt_three]
  obtain ⟨q, hq, hγq⟩ := exists_potential_series hθ hθL hγ hpos
  exact subCubeSymSolenoidalInjective_general hL hL' hL'L hθ hθL hc
    (hγ.of_le (WithTop.coe_le_coe.2 le_top)) hpos hA hE hAL hq hγq

/-- **The kernel at every smooth isotropic background.** -/
theorem subCube_kernel_smooth {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (Z : L2M L') (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ↔
      Z ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3) :=
  subCube_kernel_eq_gaugeClosure hL hL'L hc hA hAL hE
    (subCubeSymSolenoidalInjective_smooth hL hL' hL'L hc hγ hpos hA hE hAL) Z hZ

/-! ## A background far from constant -/

/-- **Injectivity and the kernel at backgrounds of arbitrarily large contrast.** -/
theorem exists_far_background {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) (M : ℝ) :
    ∃ (γ : R3 → ℝ) (C : ℝ) (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
      (hE : IsAnisoElliptic 1 C fun x => (γ x) ^ 2 • (1 : M3)),
      (∃ x ∈ closedCube3 L', ∃ y ∈ closedCube3 L', 0 < γ x ∧ M * γ x ≤ γ y) ∧
      SubCubeSymSolenoidalInjective L' hL one_pos hA hE ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
        ((∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          ⟪Z, liftData L' hL one_pos hA hE hg hh⟫_ℝ = 0) ↔
          Z ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3)) := by
  let φ : ContDiffBump (0 : R3) := ⟨L, 2 * L, hL, by linarith⟩
  set a : ℝ := 2 * |M| / L' with ha
  have ha0 : 0 ≤ a := by positivity
  have cp : ContDiff ℝ ∞ (prof a) := Real.contDiff_cosh.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
  set u : R3 → ℝ := fun x => φ x * (prof a x - 1) with hu
  have cu : ContDiff ℝ ∞ u := φ.contDiff.mul (cp.sub contDiff_const)
  have cγ : ContDiff ℝ ∞ fun x => 1 + u x := contDiff_const.add cu
  have hu0 : ∀ x, 0 ≤ u x := fun x =>
    mul_nonneg φ.nonneg (sub_nonneg.2 (Real.one_le_cosh (a * x 0)))
  have hus : HasCompactSupport u := φ.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := hus.exists_bound_of_continuous cu.continuous
  have hE := isAnisoElliptic_sq (γ := fun x => 1 + u x) (M := 1 + B)
    (fun x => by linarith [hu0 x])
    fun x => by linarith [(Real.le_norm_self _).trans (hB x)]
  obtain ⟨K, hK⟩ := exists_lipschitz_sq (cu.of_le (by exact_mod_cast le_top)) hus
  have hpos : ∀ x, 0 < 1 + u x := fun x => by linarith [hu0 x]
  have hA : ∀ i j, ContDiff ℝ 1 fun x => ((1 + u x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((cγ.of_le (by exact_mod_cast le_top)).pow 2).mul contDiff_const
  refine ⟨fun x => 1 + u x, (1 + B) ^ 2, hA, hE, ⟨0, ?_, (L' / 2) • 𝐞(0), ?_, hpos 0, ?_⟩,
    subCubeSymSolenoidalInjective_smooth hL hL' hL'L one_pos cγ hpos hA hE hK,
    fun Z hZ => subCube_kernel_smooth hL hL' hL'L one_pos cγ hpos hA hE hK Z hZ⟩
  · intro i
    simp only [PiLp.zero_apply]
    constructor <;> linarith
  · intro i
    have h1 : ((L' / 2) • 𝐞(0) : R3) i = if i = 0 then L' / 2 else 0 := by
      fin_cases i <;> simp
    rw [h1]
    split_ifs <;> constructor <;> linarith
  · have h0 : u 0 = 0 := by simp [hu, prof]
    have hy : φ ((L' / 2) • 𝐞(0)) = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(𝐞(0) : R3)‖ = 1 := by simp
      rw [h1, mul_one]
      change L' / 2 ≤ L
      linarith)
    have hv : prof a ((L' / 2) • 𝐞(0)) = Real.cosh |M| := by
      simp only [prof, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one, ha]
      congr 1; field_simp
    have hcosh : |M| ≤ Real.cosh |M| :=
      (Real.self_le_sinh_iff.2 (abs_nonneg M)).trans (Real.sinh_lt_cosh _).le
    have h1 : u ((L' / 2) • 𝐞(0)) = Real.cosh |M| - 1 := by simp only [hu, hy, hv, one_mul]
    beta_reduce
    rw [h0, h1]
    linarith [le_abs_self M]

end MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D
