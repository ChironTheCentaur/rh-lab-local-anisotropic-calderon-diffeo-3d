/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
public import MathlibExt.Analysis.Scattering.FourierGaugePotential3D
public import MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-!
# Symmetric solenoidal injectivity on the sub-cube at `A₀ = 1` (`AH79B` rung 4d)

## The symmetry hypothesis

Solenoidal injectivity without a symmetry hypothesis fails for every background: for `φ` smooth
with compact support in the open sub-cube, `Aᵢⱼ = εᵢⱼₖ ∂ₖφ` is orthogonal to every (symmetric)
gauge direction and has vanishing data (`SubCubeSolenoidalCounterexample3D`). This file works with
`SubCubeSymSolenoidalInjective`, which asks for a.e. symmetric `S`, and proves it at `A₀ = 1` from
the smoothing step. Rung 4a's `SubCubeSolenoidalInjective` now carries the same hypothesis; the two
Props agree by definition (`subCubeSymSolenoidalInjective_iff`).

## Route
`S ⊥ gaugeClosure`, symmetric, zero data ⇒ (rung 4b) the zero extension `F` of `S` has the Fourier
gauge form ⇒ (rung 4c-2, `exists_smooth_shrink_approx`) `F` is an `L²` limit of smooth Fourier-gauge
fields `T` supported in smaller closed cubes ⇒ (rung 4c-1) each `T` is a gauge direction
`gaugeDir V 1` of an `IsGaugeField L'` ⇒ `S ∈ gaugeClosure L' 1`, and `S ⊥ S`, so `S = 0`.

## Main results

* `SubCubeSymSolenoidalInjective`: the hypothesis for symmetric fields (any `C¹` background).
* `subCubeSymSolenoidalInjective_one` (**capstone**): it holds at `A₀ = 1` for every
  `0 < L' < L`.
* `subCube_sym_kernel_eq_gaugeClosure_one`, `subCube_sym_kernel_eq_symTr_h10Jac`: for an a.e.
  symmetric `Z ∈ L²(Q_{L'})^{3×3}`, the linearized data vanish iff `Z` is a weak gauge direction,
  iff `Z = Φ D` with `D ∈ H¹₀`-Jacobians (`Φ D = D + Dᵀ - tr D`). Unconditional.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Matrix

namespace MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-! ## The hypothesis -/

/-- **Symmetric solenoidal injectivity on the sub-cube**: an a.e. symmetric `L²(Q_{L'})`
perturbation orthogonal to all weak gauge directions whose linearized data vanish for all `C²`
boundary data is `0`. The antisymmetric counterexample `εᵢⱼₖ ∂ₖφ` shows that the symmetry
hypothesis is necessary. -/
def SubCubeSymSolenoidalInjective (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) : Prop :=
  ∀ S ∈ (gaugeClosure L' A₀)ᗮ, (∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x)) →
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) → S = 0

/-- The Prop here and rung 4a's (corrected) `SubCubeSolenoidalInjective` are the same. -/
theorem subCubeSymSolenoidalInjective_iff {L' L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) :
    SubCubeSymSolenoidalInjective L' hL hc hA hE ↔ SubCubeSolenoidalInjective L' hL hc hA hE :=
  Iff.rfl

/-! ## The zero extension of the symmetric part as a matrix field -/

/-- The symmetric part of `Z`, extended by `0` off `Q_{L'}`, as a real matrix field. -/
def symMat (L' : ℝ) (Z : L2M L') (x : R3) : M3 :=
  Matrix.of fun i j => (boxSetND b3 L').indicator (fun y => symEntry Z y i j) x

theorem memLp_symMat {L' : ℝ} (Z : L2M L') (i j : Fin 3) :
    MemLp (fun x => symMat L' Z x i j) 2 volume := by
  simp only [symMat, Matrix.of_apply]
  rw [memLp_indicator_iff_restrict (measurableSet_boxSetND _ _).nullMeasurableSet]
  have h := MemLp.const_mul (MemLp.add (memLp_entry Z i j) (memLp_entry Z j i)) (1 / 2 : ℝ)
  have he : (fun y => symEntry Z y i j) =
      fun y => (1 / 2 : ℝ) * ((fun x => ofE9 (Z x) i j) + fun x => ofE9 (Z x) j i) y :=
    funext fun y => by simp only [symEntry, Pi.add_apply]; ring
  rw [he]
  exact h

theorem symMat_transpose {L' : ℝ} (Z : L2M L') (x : R3) : (symMat L' Z x)ᵀ = symMat L' Z x := by
  ext i j
  by_cases hx : x ∈ boxSetND b3 L'
  · simp [symMat, Set.indicator_of_mem hx, symEntry, add_comm]
  · simp [symMat, Set.indicator_of_notMem hx]

theorem symMat_eq_zero {L' : ℝ} (Z : L2M L') {x : R3} (hx : x ∉ closedCube3 L') :
    symMat L' Z x = 0 := by
  have hb : x ∉ boxSetND b3 L' := fun h => hx (boxSetND_subset_closedBox3 L' h)
  ext i j
  simp [symMat, Set.indicator_of_notMem hb]

theorem fourierGaugeSym_symMat {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L) (Z : L2M L')
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData1 L' hL hg hh⟫_ℝ = 0) :
    FourierGaugeSym fun i j x => symMat L' Z x i j := by
  intro ξ hξ
  obtain ⟨w, hw⟩ := exists_fourierAnisoGauge_symExt hL hL'L Z hdata ξ hξ
  refine ⟨w, fun i j => ?_⟩
  have h := congrFun hw ![i, j]
  simp only [LinearizedAnisotropicCalderonTensorTomography3D.fourierAnisoGauge,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  refine congrArg (fun F : R3 → ℂ => 𝓕 F ξ) (funext fun x => ?_)
  change ((symMat L' Z x i j : ℝ) : ℂ) = symExt L' Z x ![i, j]
  by_cases hx : x ∈ boxSetND b3 L'
  · simp [symMat, symExt, Set.indicator_of_mem hx]
  · simp [symMat, symExt, Set.indicator_of_notMem hx]

/-- On `Q_{L'}`, an a.e. symmetric `Z` agrees with `symMat`. -/
theorem coeFn_ae_eq_symMat {L' : ℝ} {Z : L2M L'}
    (hsym : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (Z : R3 → E9) =ᵐ[μBox3 L'] fun x => toE9 (symMat L' Z x) := by
  filter_upwards [hsym, ae_restrict_mem (measurableSet_boxSetND b3 L')] with x hx hxb
  ext ⟨i, j⟩
  have h := congrFun (congrFun hx i) j
  simp only [Matrix.transpose_apply, ofE9, Matrix.of_apply] at h
  simp only [toE9_apply, symMat, Matrix.of_apply, Set.indicator_of_mem hxb, symEntry, ofE9]
  rw [h]
  ring

/-! ## `L²` bound through the entries -/

theorem norm_toE9_le_sum (A : M3) : ‖toE9 A‖ ≤ ∑ p : Fin 3 × Fin 3, ‖A p.1 p.2‖ := by
  rw [toE9_eq_sum]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

theorem eLpNorm_toE9_le {D : R3 → M3} (hD : ∀ i j, AEStronglyMeasurable (fun x => D x i j) volume)
    {δ : ℝ} (hδ : ∀ i j, eLpNorm (fun x => D x i j) 2 volume ≤ ENNReal.ofReal δ) (μ : Measure R3)
    (hμ : μ ≤ volume) :
    eLpNorm (fun x => toE9 (D x)) 2 μ ≤ 9 * ENNReal.ofReal δ := by
  refine (eLpNorm_mono_measure _ hμ).trans ?_
  have hm : AEStronglyMeasurable (fun x => toE9 (D x)) volume := by
    simp_rw [toE9_eq_sum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun (p : Fin 3 × Fin 3) _ =>
      (hD p.1 p.2).smul_const _
  refine (eLpNorm_mono_real (g := fun x => ∑ p : Fin 3 × Fin 3, ‖D x p.1 p.2‖) hm
    fun x => norm_toE9_le_sum (D x)).trans ?_
  rw [← Finset.sum_fn]
  refine (eLpNorm_sum_le (p := 2) (by norm_num)).trans ?_
  calc ∑ p : Fin 3 × Fin 3, eLpNorm (fun x => ‖D x p.1 p.2‖) 2 volume
      ≤ ∑ _p : Fin 3 × Fin 3, ENNReal.ofReal δ :=
        Finset.sum_le_sum fun p _ => by
          rw [eLpNorm_norm (fun x => D x p.1 p.2) (hD p.1 p.2)]; exact hδ p.1 p.2
    _ = 9 * ENNReal.ofReal δ := by simp

/-! ## The capstone -/

/-- An a.e. symmetric `L²(Q_{L'})` field with zero data at `A₀ = 1` is a weak gauge direction. -/
theorem mem_gaugeClosure_of_sym_data {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L)
    {S : L2M L'} (hsym : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x))
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData1 L' hL hg hh⟫_ℝ = 0) :
    S ∈ gaugeClosure L' (fun _ => (1 : M3)) := by
  have hae := coeFn_ae_eq_symMat hsym
  change S ∈ ((Submodule.span ℝ (gaugeL2Set L' fun _ => (1 : M3))).topologicalClosure :
    Set (L2M L'))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < ε / 18 := by positivity
  obtain ⟨s, -, hsL, T, hTs, -, -, hTsupp, hTF, hTclose⟩ :=
    exists_smooth_shrink_approx hL' (S := symMat L' S)
      (memLp_symMat S)
      (symMat_transpose S) (fun x hx => symMat_eq_zero S hx)
      (fourierGaugeSym_symMat hL hL'L S hdata) hδ
  obtain ⟨V, hV, hVT⟩ := isGaugeField_of_fourierGauge hsL hTs (fun x hx => hTsupp x hx)
    (fun ξ hξ => hTF ξ hξ)
  have hmemT : MemLp (fun x => toE9 (gaugeDir V (fun _ => (1 : M3)) x)) 2 (μBox3 L') :=
    memLp_toE9_gaugeDir hV fun _ _ => contDiff_const
  refine ⟨hmemT.toLp _, Submodule.subset_span ⟨V, _, hV, hmemT.coeFn_toLp⟩, ?_⟩
  have hcoe : ((S - hmemT.toLp _ : L2M L') : R3 → E9) =ᵐ[μBox3 L']
      fun x => toE9 (symMat L' S x - T x) := by
    filter_upwards [Lp.coeFn_sub S (hmemT.toLp _), hmemT.coeFn_toLp, hae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, hVT x]
    ext p
    simp
  have hbd : eLpNorm (fun x => toE9 (symMat L' S x - T x)) 2 (μBox3 L') ≤
      9 * ENNReal.ofReal (ε / 18) :=
    eLpNorm_toE9_le (D := fun x => symMat L' S x - T x)
      (fun i j => (memLp_symMat S i j).aestronglyMeasurable.sub
        (hTs i j).continuous.aestronglyMeasurable)
      (fun i j => hTclose i j) _ Measure.restrict_le_self
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hcoe]
  have hne : 9 * ENNReal.ofReal (ε / 18) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  calc (eLpNorm (fun x => toE9 (symMat L' S x - T x)) 2 (μBox3 L')).toReal
      ≤ (9 * ENNReal.ofReal (ε / 18)).toReal := ENNReal.toReal_mono hne hbd
    _ = ε / 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
        norm_num
        ring
    _ < ε := by linarith

/-- **Symmetric solenoidal injectivity at `A₀ = 1`** (rung 4d capstone). -/
theorem subCubeSymSolenoidalInjective_one {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) :
    SubCubeSymSolenoidalInjective L' hL one_pos (A₀ := fun _ => (1 : M3))
      (fun _ _ => contDiff_const) isAnisoElliptic_one' := by
  intro S hS hsym hdata
  have hmem := mem_gaugeClosure_of_sym_data hL hL' hL'L hsym hdata
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem hS)

/-! ## The kernel for symmetric perturbations -/

theorem symTr_transpose (D : M3) : (symTr D)ᵀ = symTr D := by
  ext i j
  simp only [symTr, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; ring
  · simp [h, Ne.symm h, add_comm]

theorem ae_symm_of_mem_gaugeClosure_one {L' : ℝ} {Y : L2M L'}
    (hY : Y ∈ gaugeClosure L' (fun _ => (1 : M3))) :
    ∀ᵐ x ∂(μBox3 L'), (ofE9 (Y x))ᵀ = ofE9 (Y x) := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := gaugeClosure_one_le_map_h10Jac L' hY
  filter_upwards [coeFn_symTrL2 D] with x hx
  change (ofE9 (symTrL2 L' D x))ᵀ = ofE9 (symTrL2 L' D x)
  rw [hx, ofE9_toE9, symTr_transpose]

/-- **Kernel for symmetric perturbations at `A₀ = 1`** (unconditional): an a.e. symmetric
`Z ∈ L²(Q_{L'})^{3×3}` has vanishing linearized data iff it is a weak gauge direction. -/
theorem subCube_sym_kernel_eq_gaugeClosure_one {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (Z : L2M L') (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData1 L' hL hg hh⟫_ℝ = 0) ↔ Z ∈ gaugeClosure L' (fun _ => (1 : M3)) := by
  have hzero : ∀ {Y : L2M L'}, Y ∈ gaugeClosure L' (fun _ => (1 : M3)) →
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        ⟪Y, liftData1 L' hL hg hh⟫_ℝ = 0 := fun hY g h hg hh =>
    inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L one_pos (A₀ := fun _ => (1 : M3))
      (fun _ _ => contDiff_const) (KA := 0) (fun _ _ => LipschitzWith.const _)
      isAnisoElliptic_one' hg hh hY
  refine ⟨fun hdata => ?_, fun hZc => hzero hZc⟩
  obtain ⟨Y, hY, S, hS, rfl⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := gaugeClosure L' (fun _ => (1 : M3))) Z
  have hYs := ae_symm_of_mem_gaugeClosure_one hY
  have hSs : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x) := by
    have hSeq : S = (Y + S) - Y := by abel
    filter_upwards [hZ, hYs, Lp.coeFn_sub (Y + S) Y] with x h1 h2 h3
    rw [hSeq, h3, Pi.sub_apply]
    ext i j
    have e1 := congrFun (congrFun h1 i) j
    have e2 := congrFun (congrFun h2 i) j
    simp only [Matrix.transpose_apply, ofE9, Matrix.of_apply] at e1 e2 ⊢
    simp only [PiLp.sub_apply, Pi.sub_apply] at *
    rw [e1, e2]
  have hS0 : S = 0 := subCubeSymSolenoidalInjective_one hL hL' hL'L S hS hSs fun g h hg hh => by
    have h1 := hdata g h hg hh
    rw [inner_add_left, hzero hY g h hg hh, zero_add] at h1
    exact h1
  rw [hS0, add_zero]
  exact hY

/-- **Kernel for symmetric perturbations at `A₀ = 1`, potential form** (unconditional): an a.e.
symmetric `Z` has vanishing linearized data iff `Z = Φ D = D + Dᵀ - tr D` for a weak Jacobian
`D` of an `H¹₀(Q_{L'})` vector field. -/
theorem subCube_sym_kernel_eq_symTr_h10Jac {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (Z : L2M L') (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData1 L' hL hg hh⟫_ℝ = 0) ↔ ∃ D ∈ h10Jac L', Z = symTrL2 L' D := by
  rw [subCube_sym_kernel_eq_gaugeClosure_one hL hL' hL'L Z hZ]
  constructor
  · intro hZc
    obtain ⟨⟨D, hD⟩, hDZ⟩ := gaugeClosure_one_le_map_h10Jac L' hZc
    exact ⟨D, hD, hDZ.symm⟩
  · rintro ⟨D, hD, rfl⟩
    exact map_h10Jac_le_gaugeClosure_one L' ⟨⟨D, hD⟩, rfl⟩

end MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
