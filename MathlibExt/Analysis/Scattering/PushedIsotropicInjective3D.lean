/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeDiffeoTransfer3D
public import MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D

/-!
# Injectivity and the gauge kernel at push-forwards of isotropic backgrounds (`AH79B` rung 7)

For `A₀ = F_*(γ² · 1)`, with `γ > 0` smooth and `F` a `C³` diffeomorphism that is the identity off
a compact subset of the open inner cube:

* `subCube_kernel_push` (**capstone**): zero data iff `Z` is a weak gauge direction.
* `subCubeSymSolenoidalInjective_push`: injectivity on the solenoidal fields.
* `exists_nonscalar_push`: for every such `γ` there is an `F` for which `A₀` is not a scalar
  multiple of the identity at the origin, and both results hold.
* `exists_nonscalar_background`: a closed example, with `γ = 1`.

**Scope.** These backgrounds are coordinate changes of isotropic ones, so they are conformally
flat. Nothing here covers a background with a non-zero Cotton–York tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D

/-! ## The capstone -/

section Capstone

variable {L' L c C c' C' : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) (hc : 0 < c)
  (hc' : 0 < c') (D : CubeDiffeo L') {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
  (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
  (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
  (hA' : ∀ i j, ContDiff ℝ 1 fun x => D.push (fun x => (γ x) ^ 2 • (1 : M3)) x i j)
  (hE' : IsAnisoElliptic c' C' (D.push fun x => (γ x) ^ 2 • (1 : M3)))

theorem contDiff_sq_smul_one {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (i j : Fin 3) :
    ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact ((hγ.of_le (by exact_mod_cast le_top)).pow 2).mul contDiff_const

include hL' hL'L hc hγ hpos hE hAL in
/-- **The kernel at `A₀ = F_*(γ² · 1)`.** An a.e. symmetric `Z ∈ L²(Q_{L'})` has zero linearized
data iff it is a weak gauge direction of `A₀`. -/
theorem subCube_kernel_push (Z : L2M L') (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc' hA' hE' hg hh⟫_ℝ = 0) ↔
      Z ∈ gaugeClosure L' (D.push fun x => (γ x) ^ 2 • (1 : M3)) := by
  have hA := contDiff_sq_smul_one hγ
  constructor
  · exact fun h => D.mem_gaugeClosure_push hL hL'L hc hc' hA hE hAL
      (fun Z hZ => (subCube_kernel_smooth hL hL' hL'L hc hγ hpos hA hE hAL Z hZ).1) hA' hE' hZ h
  · intro h g k hg hk
    obtain ⟨K', hAL'⟩ := D.exists_lipschitz_push hA hAL
    exact inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L hc' hA' hAL' hE' hg hk h

include hL' hL'L hc hγ hpos hE hAL in
/-- **Symmetric solenoidal injectivity at `A₀ = F_*(γ² · 1)`.** -/
theorem subCubeSymSolenoidalInjective_push :
    SubCubeSymSolenoidalInjective L' hL hc' hA' hE' := by
  intro S hS hsym hdata
  have h := (subCube_kernel_push hL hL' hL'L hc hc' D hγ hpos hE hAL hA' hE' S hsym).1 hdata
  exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h hS)

end Capstone

/-! ## A diffeomorphism from a small vector field -/

/-- `x ↦ x + t V(x)` as a `CubeDiffeo`, for a `C³` field with compact support in the open cube and
small `t`. -/
def flowDiffeo {L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K)
    (hV : ContDiff ℝ 3 V) {t : ℝ} (ht : FlowSmall V t) : CubeDiffeo L where
  F := flowMap V t
  G := flowInv ht
  K := K
  smooth_F := contDiff_id.add (hV.const_smul t)
  smooth_G := by
    refine (flowHomeo ht).contDiff_symm
      (f₀' := fun y => ContinuousLinearEquiv.unitsEquiv ℝ R3 (flowJacUnit ht y)) (fun y => ?_)
      (contDiff_id.add (hV.const_smul t))
    have hcoe : ((ContinuousLinearEquiv.unitsEquiv ℝ R3 (flowJacUnit ht y) : R3 ≃L[ℝ] R3) :
        R3 →L[ℝ] R3) = ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V y := by
      ext1 x
      rw [← flowJacUnit_val ht y]
      rfl
    rw [hcoe]
    exact hasFDerivAt_flowMap (hV.differentiable (by norm_num)) t y
  left_inv := flowInv_flowMap ht
  right_inv := flowMap_flowInv ht
  compact := hF.compact
  inside := hF.inside
  fix _ hx := hF.flowMap_of_not_mem t hx

theorem jac_flowDiffeo {L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K)
    (hV : ContDiff ℝ 3 V) {t : ℝ} (ht : FlowSmall V t) (x : R3) :
    (flowDiffeo hF hV ht).jac x = 1 + t • gaugeJac V x := by
  have h := (hasFDerivAt_flowMap (hV.differentiable (by norm_num)) t x).fderiv
  change clmToMat (fderiv ℝ (flowMap V t) x) = _
  rw [h, clmToMat_id_add_smul]
  rfl

/-- A sheared field `φ(x) x₁ e₀` cut off inside the cube, with Jacobian `E₀₁` at the origin. -/
theorem exists_shear_field {L : ℝ} (hL : 0 < L) :
    ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧ ContDiff ℝ 3 V ∧ V 0 = 0 ∧
      gaugeJac V 0 = Matrix.single 0 1 1 := by
  let φ : ContDiffBump (0 : R3) := ⟨L / 8, L / 4, by linarith, by linarith⟩
  let S : R3 →L[ℝ] R3 := (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).smulRight 𝐞(0)
  have hS : ContDiff ℝ 3 fun x => φ x • S x := φ.contDiff.smul S.contDiff
  refine ⟨fun x => φ x • S x, Metric.closedBall 0 (L / 4),
    ⟨hS.of_le (by norm_num), isCompact_closedBall _ _, fun x hx i => ?_, fun x hx => ?_⟩, hS,
    by simp, ?_⟩
  · have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [mem_closedBall_zero_iff] at hx
    rw [Real.norm_eq_abs] at h1
    linarith
  · have : φ x = 0 := φ.zero_of_le_dist (by
      rw [Metric.mem_closedBall, not_le] at hx
      exact hx.le)
    simp [this]
  · have he : (fun x => φ x • S x) =ᶠ[𝓝 0] S := by
      filter_upwards [φ.eventuallyEq_one] with x hx
      rw [hx, Pi.one_apply, one_smul]
    rw [gaugeJac, he.fderiv_eq, S.fderiv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [clmToMat, S, Matrix.single]

/-! ## Backgrounds that are not scalar -/

theorem pushforwardMatAt_shear (a t : ℝ) :
    pushforwardMatAt !![1, t, 0; 0, 1, 0; 0, 0, 1] (a • (1 : M3)) 0 1 = a * t := by
  have hd : (!![1, t, 0; 0, 1, 0; 0, 0, 1] : M3).det = 1 := by simp [Matrix.det_fin_three]
  rw [pushforwardMatAt, hd, abs_one, inv_one, one_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  simp

/-- **For every smooth isotropic background there is a push-forward that is not a scalar multiple
of the identity at the origin**, and at which the kernel is exactly the weak gauge directions. -/
theorem exists_nonscalar_push {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L)
    (hc : 0 < c) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j) :
    ∃ (D : CubeDiffeo L') (c' C' : ℝ) (hc' : 0 < c')
      (hA' : ∀ i j, ContDiff ℝ 1 fun x => D.push (fun x => (γ x) ^ 2 • (1 : M3)) x i j)
      (hE' : IsAnisoElliptic c' C' (D.push fun x => (γ x) ^ 2 • (1 : M3))),
      (∀ s : ℝ, D.push (fun x => (γ x) ^ 2 • (1 : M3)) 0 ≠ s • (1 : M3)) ∧
      SubCubeSymSolenoidalInjective L' hL hc' hA' hE' ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
        ((∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          ⟪Z, liftData L' hL hc' hA' hE' hg hh⟫_ℝ = 0) ↔
          Z ∈ gaugeClosure L' (D.push fun x => (γ x) ^ 2 • (1 : M3))) := by
  obtain ⟨V, K, hF, hV, hV0, hJ⟩ := exists_shear_field hL'
  obtain ⟨t, ht, ht0⟩ := ((hF.eventually_flowSmall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have ht0' : t ≠ 0 := ht0
  set D := flowDiffeo hF hV ht with hD
  have hA' := D.contDiff_push (contDiff_sq_smul_one hγ)
  obtain ⟨c', C', hc', hE'⟩ := D.exists_elliptic_push hc hE
  refine ⟨D, c', C', hc', hA', hE', fun s hs => ?_,
    subCubeSymSolenoidalInjective_push hL hL' hL'L hc hc' D hγ hpos hE hAL hA' hE',
    subCube_kernel_push hL hL' hL'L hc hc' D hγ hpos hE hAL hA' hE'⟩
  have hF0 : D.F 0 = 0 := by
    change (0 : R3) + t • V 0 = 0
    rw [hV0, smul_zero, add_zero]
  have hjac : D.jac 0 = !![1, t, 0; 0, 1, 0; 0, 0, 1] := by
    rw [hD, jac_flowDiffeo, hJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 := D.push_F (fun x => (γ x) ^ 2 • (1 : M3)) 0
  rw [hF0, hs] at h1
  have h2 := congrFun (congrFun h1 0) 1
  rw [hjac, pushforwardMatAt_shear] at h2
  have h3 : γ 0 ^ 2 * t = 0 := by simpa using h2.symm
  exact mul_ne_zero (pow_ne_zero 2 (hpos 0).ne') ht0' h3

/-- **A closed example**: the push-forward of the Euclidean background by a compactly supported
diffeomorphism, not a scalar multiple of the identity at the origin. -/
theorem exists_nonscalar_background {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) :
    ∃ (A₀ : AnisoMatR 3) (c C : ℝ) (hc : 0 < c) (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
      (hE : IsAnisoElliptic c C A₀), (∀ s : ℝ, A₀ 0 ≠ s • (1 : M3)) ∧
      SubCubeSymSolenoidalInjective L' hL hc hA hE ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
        ((∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ↔ Z ∈ gaugeClosure L' A₀) := by
  obtain ⟨D, c', C', hc', hA', hE', h⟩ := exists_nonscalar_push (γ := fun _ => 1) (c := 1) (C := 1)
    (KA := 0) hL hL' hL'L one_pos contDiff_const (fun _ => one_pos)
    (by simpa using isAnisoElliptic_one') fun _ _ => LipschitzWith.const _
  exact ⟨_, c', C', hc', hA', hE', h⟩

end MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D
