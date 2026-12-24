/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D

/-!
# Fixing the gauge with solutions of the background equation

For an isotropic background `a · 1` on the cube `Q_L ⊂ ℝ³` take solutions `y_l` of
`div (a ∇y_l) = 0` whose gradients span `ℝ³` at every point. A perturbation `b` is in the *slice*
if `div (b ∇y_l) = 0` for every `l`. This is the linearization of the condition that the `y_l` stay
solutions, and it can be reached by a change of coordinates when the `y_l` are coordinates.

## Route

For a gauge direction `b = gaugeDir V (a · 1)` one has
`b ∇y = a ∇(V · ∇y) + (divergence free)`. Testing with `φ_l = V · ∇y_l` shows that
`∫ a |∇φ_l|²` is at most a multiple of the squared distance of `b` to the slice. The `φ_l` control
`V`, so a limit of gauge directions that is in the slice is a limit with `V → 0` in `L²`, and is
zero. Nothing has to be solved, so no condition on `a` enters.

## Main results

* `integral_gaugeDir_grad`: the identity above, in weak form.
* `eq_zero_of_mem_gaugeClosure`: the slice meets the closure of the gauge directions only in `0`.
* `prodCoord`: for `a(x) = a₁(x₁) a₂(x₂) a₃(x₃)` the functions `y_l(x) = ∫₀^{x_l} 1 / a_l` are such
  solutions, so the hypotheses hold for many non-constant backgrounds.
* `slice_injective`: with the kernel theorem, the linearized Dirichlet-to-Neumann map at `γ² · 1`
  is injective on symmetric fields in the slice.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Calculus -/

theorem contDiff_gradVec {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin 3) :
    ContDiff ℝ n fun x => gradVec f x i :=
  (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

theorem gradVec_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    gradVec (fun z => f z * g z) x i = gradVec f x i * g x + f x * gradVec g x i := by
  simp only [gradVec]
  rw [fderiv_fun_mul hf hg]
  simp; ring

theorem gradVec_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    gradVec (fun z => f z - g z) x i = gradVec f x i - gradVec g x i := by
  simp only [gradVec]
  rw [fderiv_fun_sub hf hg]
  simp

theorem gradVec_sum {f : Fin 3 → R3 → ℝ} {x : R3} (hf : ∀ k, DifferentiableAt ℝ (f k) x)
    (i : Fin 3) : gradVec (fun z => ∑ k, f k z) x i = ∑ k, gradVec (f k) x i := by
  simp only [gradVec]
  rw [fderiv_fun_sum fun k _ => hf k]
  simp

theorem gradVec_comm {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) (i j : Fin 3) :
    gradVec (fun z => gradVec f z i) x j = gradVec (fun z => gradVec f z j) x i := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h : ∀ k l : Fin 3, gradVec (fun z => gradVec f z k) x l =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single l 1) (EuclideanSpace.single k 1) :=
    fun k l => by
      simp only [gradVec]
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Integration by parts, one factor with compact support. -/
theorem integral_mul_gradVec {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (i : Fin 3) :
    ∫ x, f x * gradVec g x i = -∫ x, gradVec f x i * g x := by
  have h1 := continuous_gradVec_coord_h1 hf i
  have h2 := continuous_gradVec_coord_h1 hg i
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
    ((h1.mul hg.continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) _).mul_right)
    ((hf.continuous.mul h2).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hg.differentiable (by norm_num) x)

/-- The divergence of an antisymmetric field is divergence free. -/
theorem integral_div_antisymm {T : Fin 3 → Fin 3 → R3 → ℝ} (hT : ∀ i j, ContDiff ℝ 1 (T i j))
    (hTc : ∀ i j, HasCompactSupport (T i j)) (hanti : ∀ i j x, T i j x = -T j i x)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∫ x, ∑ i, ∑ j, gradVec (T i j) x j * gradVec ψ x i = 0 := by
  have hψ1 : ∀ i, ContDiff ℝ 1 fun x => gradVec ψ x i := contDiff_gradVec (n := 1) hψ
  have hψ2 : ∀ i j, Continuous fun x => gradVec (fun z => gradVec ψ z i) x j := fun i j =>
    continuous_gradVec_coord_h1 (hψ1 i) j
  have i1 : ∀ i j, Integrable fun x => gradVec (T i j) x j * gradVec ψ x i := fun i j =>
    ((continuous_gradVec_coord_h1 (hT i j) j).mul
      (hψ1 i).continuous).integrable_of_hasCompactSupport
      ((hTc i j).fderiv_apply (𝕜 := ℝ) _).mul_right
  have i2 : ∀ i j, Integrable fun x => T i j x * gradVec (fun z => gradVec ψ z i) x j :=
    fun i j => ((hT i j).continuous.mul (hψ2 i j)).integrable_of_hasCompactSupport
      (hTc i j).mul_right
  have h : ∀ i j, ∫ x, gradVec (T i j) x j * gradVec ψ x i =
      -∫ x, T i j x * gradVec (fun z => gradVec ψ z i) x j := fun i j => by
    rw [integral_mul_gradVec (hT i j) (hψ1 i) (hTc i j), neg_neg]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
  simp_rw [integral_finsetSum _ fun j _ => i1 _ j, h, Finset.sum_neg_distrib]
  simp_rw [← integral_finsetSum _ fun j _ => i2 _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have hd : ∀ i, T i i x = 0 := fun i => by linarith [hanti i i x]
  simp only [Fin.sum_univ_three, hd, hanti 1 0 x, hanti 2 0 x, hanti 2 1 x, Pi.zero_apply,
    gradVec_comm hψ x 1 0, gradVec_comm hψ x 2 0, gradVec_comm hψ x 2 1]
  ring

/-! ### Gauge directions tested with a solution -/

/-- `gaugeDir V (a · 1) = a (DV + DVᵀ) - div (a V) · 1`. -/
theorem gaugeDir_smul_one {a : R3 → ℝ} (ha : ContDiff ℝ 1 a) {V : R3 → R3} (hV : ContDiff ℝ 1 V)
    (x : R3) (i j : Fin 3) :
    gaugeDir V (fun z => a z • (1 : M3)) x i j =
      a x * (gradVec (fun z => V z i) x j + gradVec (fun z => V z j) x i) -
        if i = j then ∑ k, gradVec (fun z => a z * V z k) x k else 0 := by
  have hda := ha.differentiable (by norm_num) x
  have hVk : ∀ k : Fin 3, ContDiff ℝ 1 fun z => V z k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp hV
  have hJ : ∀ k l, gaugeJac V x k l = gradVec (fun z => V z k) x l := fun k l => by
    have h := (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (hV.differentiable (by norm_num) x).hasFDerivAt
    rw [gradVec, show (fun z => V z k) = (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) ∘ V from rfl,
      h.fderiv]
    rfl
  have hVs : V x = ∑ k, V x k • EuclideanSpace.single k (1 : ℝ) := by
    ext l; fin_cases l <;> simp [Fin.sum_univ_three]
  have hdir : fderiv ℝ (fun z => (a z • (1 : M3)) i j) x (V x) =
      (1 : M3) i j * ∑ k, V x k * gradVec a x k := by
    have h : HasFDerivAt (fun z => (a z • (1 : M3)) i j) ((1 : M3) i j • fderiv ℝ a x) x := by
      simpa [Matrix.smul_apply, mul_comm] using hda.hasFDerivAt.mul_const ((1 : M3) i j)
    rw [h.fderiv, _root_.smul_apply, smul_eq_mul]
    conv_lhs => rw [hVs, map_sum]
    simp [gradVec]
  have hdiv : ∑ k, gradVec (fun z => a z * V z k) x k =
      (∑ k, V x k * gradVec a x k) + a x * ∑ k, gradVec (fun z => V z k) x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [gradVec_mul hda ((hVk k).differentiable (by norm_num) x)]; ring
  have htr : (gaugeJac V x).trace = ∑ k, gradVec (fun z => V z k) x k := by
    simp [Matrix.trace, hJ]
  simp only [gaugeDir, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  rw [hdir]
  simp only [htr, hdiv, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_apply,
    Matrix.transpose_apply, hJ, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]; ring

/-- `(gaugeDir V (a · 1)) ∇y` and `a ∇(V · ∇y)` have the same weak divergence if
`div (a ∇y) = 0` where `V ≠ 0`. -/
theorem integral_gaugeDir_grad {a : R3 → ℝ} (ha : ContDiff ℝ 1 a) {V : R3 → R3}
    (hV : ContDiff ℝ 2 V) (hVc : HasCompactSupport V) {y : R3 → ℝ} (hy : ContDiff ℝ 3 y)
    (hsol : ∀ x, V x ≠ 0 → ∑ j, gradVec (fun z => a z * gradVec y z j) x j = 0)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∫ x, ∑ i, ∑ j, gaugeDir V (fun z => a z • (1 : M3)) x i j * gradVec y x j * gradVec ψ x i =
      ∫ x, a x * ∑ i, gradVec (fun z => ∑ k, V z k * gradVec y z k) x i * gradVec ψ x i := by
  have hVk : ∀ k : Fin 3, ContDiff ℝ 2 fun z => V z k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp hV
  have hVk1 : ∀ k : Fin 3, ContDiff ℝ 1 fun z => V z k := fun k => (hVk k).of_le (by norm_num)
  have hVkc : ∀ k : Fin 3, HasCompactSupport fun z => V z k := fun k =>
    hVc.comp_left (g := fun v : R3 => v k) rfl
  have hy2 : ∀ k, ContDiff ℝ 2 fun z => gradVec y z k := contDiff_gradVec (n := 2) hy
  have hy1 : ∀ k, ContDiff ℝ 1 fun z => gradVec y z k := fun k => (hy2 k).of_le (by norm_num)
  have hψ1 : ∀ i, ContDiff ℝ 1 fun x => gradVec ψ x i := contDiff_gradVec (n := 1) hψ
  set T : Fin 3 → Fin 3 → R3 → ℝ := fun i j x =>
    a x * V x i * gradVec y x j - a x * V x j * gradVec y x i
  have hT : ∀ i j, ContDiff ℝ 1 (T i j) := fun i j =>
    ((ha.mul (hVk1 i)).mul (hy1 j)).sub ((ha.mul (hVk1 j)).mul (hy1 i))
  have hTc : ∀ i j, HasCompactSupport (T i j) := fun i j =>
    HasCompactSupport.intro hVc fun x hx => by
      have : V x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [T, this]
  have hφ : ContDiff ℝ 1 fun z => ∑ k, V z k * gradVec y z k :=
    ContDiff.sum fun k _ => (hVk1 k).mul (hy1 k)
  have hφc : HasCompactSupport fun z => ∑ k, V z k * gradVec y z k :=
    HasCompactSupport.intro hVc fun x hx => by
      have : V x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  have key : ∀ x, ∑ i, ∑ j, gaugeDir V (fun z => a z • (1 : M3)) x i j * gradVec y x j *
      gradVec ψ x i = (a x * ∑ i, gradVec (fun z => ∑ k, V z k * gradVec y z k) x i *
        gradVec ψ x i) + ∑ i, ∑ j, gradVec (T i j) x j * gradVec ψ x i := by
    intro x
    have da := ha.differentiable (by norm_num) x
    have dV := fun k => (hVk1 k).differentiable (by norm_num) x
    have dy := fun k => (hy1 k).differentiable (by norm_num) x
    have hs : ∀ i, V x i * ∑ j, gradVec (fun z => a z * gradVec y z j) x j = 0 := fun i => by
      by_cases h : V x = 0
      · simp [h]
      · rw [hsol x h, mul_zero]
    have hT' : ∀ i j, gradVec (T i j) x j =
        (gradVec a x j * V x i + a x * gradVec (fun z => V z i) x j) * gradVec y x j +
          a x * V x i * gradVec (fun z => gradVec y z j) x j -
        ((gradVec a x j * V x j + a x * gradVec (fun z => V z j) x j) * gradVec y x i +
          a x * V x j * gradVec (fun z => gradVec y z i) x j) := fun i j => by
      have e1 : DifferentiableAt ℝ (fun z => a z * V z i) x := da.mul (dV i)
      have e2 : DifferentiableAt ℝ (fun z => a z * V z j) x := da.mul (dV j)
      have e3 : DifferentiableAt ℝ (fun z => a z * V z i * gradVec y z j) x := e1.mul (dy j)
      have e4 : DifferentiableAt ℝ (fun z => a z * V z j * gradVec y z i) x := e2.mul (dy i)
      simp only [T]
      rw [gradVec_sub e3 e4, gradVec_mul e1 (dy j), gradVec_mul e2 (dy i),
        gradVec_mul da (dV i), gradVec_mul da (dV j)]
    have hφ' : ∀ i, gradVec (fun z => ∑ k, V z k * gradVec y z k) x i =
        ∑ k, (gradVec (fun z => V z k) x i * gradVec y x k +
          V x k * gradVec (fun z => gradVec y z k) x i) := fun i => by
      have e : ∀ k, DifferentiableAt ℝ (fun z => V z k * gradVec y z k) x := fun k =>
        (dV k).mul (dy k)
      rw [gradVec_sum e]
      exact Finset.sum_congr rfl fun k _ => gradVec_mul (dV k) (dy k) i
    have haV : ∀ k, gradVec (fun z => a z * V z k) x k =
        gradVec a x k * V x k + a x * gradVec (fun z => V z k) x k := fun k =>
      gradVec_mul da (dV k) k
    have hay : ∀ k, gradVec (fun z => a z * gradVec y z k) x k =
        gradVec a x k * gradVec y x k + a x * gradVec (fun z => gradVec y z k) x k := fun k =>
      gradVec_mul da (dy k) k
    have c10 := gradVec_comm (hy.of_le (by norm_num)) x 1 0
    have c20 := gradVec_comm (hy.of_le (by norm_num)) x 2 0
    have c21 := gradVec_comm (hy.of_le (by norm_num)) x 2 1
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    simp only [hay, Fin.sum_univ_three] at s0 s1 s2
    simp only [gaugeDir_smul_one ha (hV.of_le (by norm_num)), hT', hφ', haV]
    simp only [Fin.sum_univ_three, c10, c20, c21]
    norm_num
    linear_combination -(gradVec ψ x 0) * s0 - gradVec ψ x 1 * s1 - gradVec ψ x 2 * s2
  have i1 : Integrable fun x => a x * ∑ i, gradVec (fun z => ∑ k, V z k * gradVec y z k) x i *
      gradVec ψ x i := by
    refine (ha.continuous.mul (continuous_finsetSum _ fun i _ =>
      (continuous_gradVec_coord_h1 hφ i).mul (hψ1 i).continuous)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hφc fun x hx => ?_
    have : ∀ i, gradVec (fun z => ∑ k, V z k * gradVec y z k) x i = 0 := fun i => by
      rw [gradVec, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]; rfl
    simp [this]
  have i2 : Integrable fun x => ∑ i, ∑ j, gradVec (T i j) x j * gradVec ψ x i :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((continuous_gradVec_coord_h1 (hT i j) j).mul
        (hψ1 i).continuous).integrable_of_hasCompactSupport
        ((hTc i j).fderiv_apply (𝕜 := ℝ) _).mul_right
  simp only [key]
  rw [integral_add i1 i2, integral_div_antisymm hT hTc (fun i j x => by simp only [T]; ring) hψ,
    add_zero]

/-! ### Estimates on the cube -/

theorem integral_mul_sq_le {μ : Measure R3} {f g : R3 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := fun t => by
    have h0 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (t * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (t * t) +
        2 * (∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      have e1 : ∀ x, (t * f x + g x) ^ 2 =
          (t * t * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := fun x => by ring
      simp only [e1]
      have j1 : Integrable (fun x => t * t * f x ^ 2) μ := i1.const_mul _
      have j3 : Integrable (fun x => 2 * t * (f x * g x)) μ := i3.const_mul _
      have j4 : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := j1.add j3
      rw [integral_add j4 i2, integral_add j1 j3, integral_const_mul, integral_const_mul]
      ring
    rwa [e] at h0
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

theorem boxSetND_subset_closedBox3 (L : ℝ) : boxSetND b3 L ⊆ closedBox3 L := fun x hx j => by
  have := hx j
  rw [InteriorGradientL4DtN3D.inner_b3] at this
  exact ⟨this.1.le, this.2⟩

theorem memLp_box {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) : MemLp f 2 (μBox3 L) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  exact ae_restrict_of_forall_mem (measurableSet_boxSetND b3 L) fun x hx =>
    hM x (boxSetND_subset_closedBox3 L hx)

/-- The gradients of the `y_l` span `ℝ³` at every point of the closed cube. -/
def Spanning {ι : Type*} (L : ℝ) (y : ι → R3 → ℝ) : Prop :=
  ∀ x ∈ closedBox3 L, ∀ w : R3, (∀ l, ∑ j, w j * gradVec (y l) x j = 0) → w = 0

theorem Spanning.exists_lower {ι : Type*} [Fintype ι] {L : ℝ} {y : ι → R3 → ℝ}
    (h : Spanning L y) (hy : ∀ l, ContDiff ℝ 1 (y l)) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closedBox3 L, ∀ w : R3,
      m * ‖w‖ ^ 2 ≤ ∑ l, (∑ j, w j * gradVec (y l) x j) ^ 2 := by
  set q : R3 × R3 → ℝ := fun p => ∑ l, (∑ j, p.2 j * gradVec (y l) p.1 j) ^ 2
  have hq : Continuous q := by
    refine continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun j _ => ?_).pow 2
    exact ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp continuous_snd).mul
      ((continuous_gradVec_coord_h1 (hy l) j).comp continuous_fst)
  have hK : IsCompact (closedBox3 L ×ˢ Metric.sphere (0 : R3) 1) :=
    (isCompact_closedBox3 L).prod (isCompact_sphere _ _)
  have hpos : ∀ p ∈ closedBox3 L ×ˢ Metric.sphere (0 : R3) 1, 0 < q p := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have h0 : 0 ≤ q (x, w) := Finset.sum_nonneg fun l _ => sq_nonneg _
    refine h0.lt_of_ne' fun hz => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 hz
    have h2 := h x hx w fun l => pow_eq_zero_iff two_ne_zero |>.1 (h1 l (Finset.mem_univ l))
    rw [h2] at hw
    simp at hw
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' hq.continuousOn hpos
  refine ⟨m, hm, fun x hx w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := hm' (x, ‖w‖⁻¹ • w) ⟨hx, by simp [norm_smul, hn.ne']⟩
  have h2 : q (x, ‖w‖⁻¹ • w) = (‖w‖ ^ 2)⁻¹ * ∑ l, (∑ j, w j * gradVec (y l) x j) ^ 2 := by
    simp only [q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← inv_pow, ← mul_pow, Finset.mul_sum]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- `div (b ∇y_l) = 0` on the cube for every `l`, weakly, up to the boundary. -/
def InSlice {ι : Type*} (L : ℝ) (y : ι → R3 → ℝ) (b : L2M L) : Prop :=
  ∀ (l : ι) (ψ : R3 → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    ∫ x, ∑ i, ∑ j, ofE9 (b x) i j * gradVec (y l) x j * gradVec ψ x i ∂(μBox3 L) = 0

/-- `div (b ∇y_l) = -div (a ∇σ_l)` on the cube up to an error `δ`, where the functions `σ_l` have
compact support in the cube and, for every vector `w`, the numbers `w · ∇y_l + σ_l` control `w`. -/
def IsNearSlice {ι : Type*} [Fintype ι] (L : ℝ) (y : ι → R3 → ℝ) (a : R3 → ℝ) (m δ : ℝ)
    (b : L2M L) : Prop :=
  ∃ (σ : ι → R3 → ℝ) (K : Set R3), IsCompact K ∧ (∀ x ∈ K, ∀ j, |x j| < L / 2) ∧
    (∀ l, ContDiff ℝ 2 (σ l)) ∧
    (∀ l x, x ∉ K → σ l x = 0) ∧ (∀ x ∈ boxSetND b3 L, ∀ w : R3,
      m * ‖w‖ ^ 2 ≤ ∑ l, (∑ j, w j * gradVec (y l) x j + σ l x) ^ 2) ∧
    ∀ (l : ι) (ψ : R3 → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      |(∫ x, ∑ i, ∑ j, ofE9 (b x) i j * gradVec (y l) x j * gradVec ψ x i ∂(μBox3 L)) +
          ∫ x, a x * ∑ i, gradVec (σ l) x i * gradVec ψ x i ∂(μBox3 L)| ≤
        δ * √(∫ x, ∑ i, gradVec ψ x i ^ 2 ∂(μBox3 L))

theorem integral_norm_sq (L : ℝ) (D : L2M L) : ∫ x, ‖D x‖ ^ 2 ∂(μBox3 L) = ‖D‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem integrable_norm_sq (L : ℝ) (D : L2M L) : Integrable (fun x => ‖D x‖ ^ 2) (μBox3 L) :=
  (Lp.memLp D).norm.integrable_sq

theorem sq_sum_le_norm (d : E9) (p : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, d (i, j) * p j) ^ 2 ≤ (∑ j, d (i, j) ^ 2) * ∑ j, p j ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sq_E9 (d : E9) : ‖d‖ ^ 2 = ∑ i, ∑ j, d (i, j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp

/-- **The field is controlled by the distance to the slice.** -/
theorem exists_field_bound {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) {a : R3 → ℝ}
    (ha : ContDiff ℝ 1 a) (hpos : ∀ x, 0 < a x) {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ 3 (y l))
    (hsol : ∀ l, ∀ x ∈ boxSetND b3 L, ∑ j, gradVec (fun z => a z * gradVec (y l) z j) x j = 0)
    {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b g : L2M L) (δ : ℝ), 0 ≤ δ → IsNearSlice L y a m δ b →
      ∀ (V : R3 → R3) (K : Set R3), IsGaugeField L V K →
      (g : R3 → E9) =ᵐ[μBox3 L] (fun x => toE9 (gaugeDir V (fun z => a z • (1 : M3)) x)) →
      ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) ≤ C * (‖g - b‖ ^ 2 + δ ^ 2) := by
  have hy1 : ∀ l, ContDiff ℝ 1 (y l) := fun l => (hy l).of_le (by norm_num)
  obtain ⟨c₀, hc₀, hac⟩ := (isCompact_closedBox3 L).exists_forall_le' ha.continuous.continuousOn
    fun x _ => hpos x
  have hM : ∀ l, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBox3 L, ∑ j, gradVec (y l) x j ^ 2 ≤ M := fun l => by
    have hc : Continuous fun x => ∑ j, gradVec (y l) x j ^ 2 :=
      continuous_finsetSum _ fun j _ => (continuous_gradVec_coord_h1 (hy1 l) j).pow 2
    obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx =>
      ((le_abs_self _).trans (hM x hx)).trans (le_max_left _ _)⟩
  choose M hM0 hM using hM
  refine ⟨m⁻¹ * ∑ l, L ^ 2 / 12 * ((2 * M l + 4) / c₀ ^ 2), mul_nonneg (inv_nonneg.2 hm.le)
    (Finset.sum_nonneg fun l _ => by have := hM0 l; positivity),
    fun b g δ hδ hb V K hF hg => ?_⟩
  obtain ⟨σ, K', hK', hK'i, hσ, hσ0, hlow, hbσ⟩ := hb
  have hbox := boxSetND_subset_closedBox3 L
  have hVK : ∀ x, x ∉ K → V x = 0 := hF.vanish
  have hKbox : K ⊆ boxSetND b3 L := fun x hx => hF.subset_box hx
  have hVc : HasCompactSupport V := HasCompactSupport.intro hF.compact hVK
  have hVk : ∀ k : Fin 3, ContDiff ℝ 2 fun z => V z k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp hF.smooth
  set φ₀ : ι → R3 → ℝ := fun l z => ∑ k, V z k * gradVec (y l) z k
  set φ : ι → R3 → ℝ := fun l z => φ₀ l z + σ l z
  have hφ₀ : ∀ l, ContDiff ℝ 2 (φ₀ l) := fun l =>
    ContDiff.sum fun k _ => (hVk k).mul (contDiff_gradVec (n := 2) (hy l) k)
  have hφ : ∀ l, ContDiff ℝ 2 (φ l) := fun l => (hφ₀ l).add (hσ l)
  have hφ1 : ∀ l, ContDiff ℝ 1 (φ l) := fun l => (hφ l).of_le (by norm_num)
  have hφ₀1 : ∀ l, ContDiff ℝ 1 (φ₀ l) := fun l => (hφ₀ l).of_le (by norm_num)
  have hσ1 : ∀ l, ContDiff ℝ 1 (σ l) := fun l => (hσ l).of_le (by norm_num)
  have hK'L : K' ⊆ boxSetND b3 L := fun x hx j => by
    have := abs_lt.1 (hK'i x hx j)
    rw [InteriorGradientL4DtN3D.inner_b3]
    exact ⟨by linarith [this.1], this.2.le⟩
  have hKK : IsCompact (K ∪ K') := hF.compact.union hK'
  have hKKbox : K ∪ K' ⊆ boxSetND b3 L := union_subset hKbox hK'L
  have hφ0 : ∀ l x, x ∉ K ∪ K' → φ l x = 0 := fun l x hx => by
    simp [φ, φ₀, hVK x fun h => hx (Or.inl h), hσ0 l x fun h => hx (Or.inr h)]
  have hφc : ∀ l, HasCompactSupport (φ l) := fun l => HasCompactSupport.intro hKK (hφ0 l)
  have hφK : ∀ l x, x ∉ boxSetND b3 L → ∀ i, gradVec (φ l) x i = 0 := fun l x hx i => by
    have hts : tsupport (φ l) ⊆ K ∪ K' :=
      closure_minimal (fun z hz => by_contra fun h => hz (hφ0 l z h)) hKK.isClosed
    rw [gradVec, fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hKKbox (hts h))]; rfl
  have hdφ : ∀ l i, Continuous fun x => gradVec (φ l) x i := fun l =>
    continuous_gradVec_coord_h1 (hφ1 l)
  -- the gradient of `φ_l` is controlled by the distance to the slice
  have hgrad : ∀ l, ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L) ≤
      (2 * M l + 4) / c₀ ^ 2 * (‖g - b‖ ^ 2 + δ ^ 2) := by
    intro l
    have hid := integral_gaugeDir_grad ha hF.smooth hVc (hy l)
      (fun x hx => hsol l x (hKbox (by_contra fun h => hx (hVK x h)))) (hφ l)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
        (fun x hx => by simp [hφK l x hx]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
        (f := fun x => a x * _) (fun x hx => by simp [hφK l x hx])] at hid
    have hsl := hbσ l (φ l) (hφ1 l) (hφc l)
    have hpair : ∀ D : L2M L, Integrable (fun x => ∑ i, ∑ j, ofE9 (D x) i j * gradVec (y l) x j *
        gradVec (φ l) x i) (μBox3 L) := fun D => by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have h1 : MemLp (fun x => ofE9 (D x) i j) 2 (μBox3 L) :=
        (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp D)
      have h2 : MemLp (fun x => gradVec (y l) x j * gradVec (φ l) x i) 2 (μBox3 L) :=
        memLp_box ((continuous_gradVec_coord_h1 (hy1 l) j).mul (hdφ l i))
      exact (h1.integrable_mul h2).congr (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]; ring)
    have hD : ∫ x, ∑ i, ∑ j, ofE9 ((g - b) x) i j * gradVec (y l) x j * gradVec (φ l) x i
        ∂(μBox3 L) = (∫ x, a x * ∑ i, gradVec (φ₀ l) x i * gradVec (φ l) x i ∂(μBox3 L)) -
          ∫ x, ∑ i, ∑ j, ofE9 (b x) i j * gradVec (y l) x j * gradVec (φ l) x i ∂(μBox3 L) := by
      rw [← hid]
      have e : ∫ x, ∑ i, ∑ j, ofE9 (g x) i j * gradVec (y l) x j * gradVec (φ l) x i ∂(μBox3 L) =
          ∫ x in boxSetND b3 L, ∑ i, ∑ j, gaugeDir V (fun z => a z • (1 : M3)) x i j *
            gradVec (y l) x j * gradVec (φ l) x i := by
        refine integral_congr_ae ?_
        filter_upwards [hg] with x hx
        rw [hx]; rfl
      rw [← e]
      refine Eq.trans ?_ (integral_sub (hpair g) (hpair b))
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g b] with x hx
      rw [hx, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ofE9_apply, Pi.sub_apply, PiLp.sub_apply]
      ring
    have i1 : Integrable (fun x => ∑ i, gradVec (φ l) x i ^ 2) (μBox3 L) :=
      integrable_finsetSum _ fun i _ => (memLp_box (hdφ l i)).integrable_sq
    have i2 := integrable_norm_sq L (g - b)
    have i3 : Integrable (fun x => a x * ∑ i, gradVec (φ l) x i * gradVec (φ l) x i) (μBox3 L) := by
      have h1 : Continuous fun x => ∑ i, gradVec (φ l) x i * gradVec (φ l) x i :=
        continuous_finsetSum _ fun i _ => (hdφ l i).mul (hdφ l i)
      exact (memLp_box ha.continuous).integrable_mul (memLp_box h1)
    have i4 : ∀ {f : R3 → ℝ}, ContDiff ℝ 1 f →
        Integrable (fun x => a x * ∑ i, gradVec f x i * gradVec (φ l) x i) (μBox3 L) := fun hf =>
      (memLp_box ha.continuous).integrable_mul (memLp_box (continuous_finsetSum _ fun i _ =>
        (continuous_gradVec_coord_h1 hf i).mul (hdφ l i)))
    have hsplit : ∫ x, a x * ∑ i, gradVec (φ l) x i * gradVec (φ l) x i ∂(μBox3 L) =
        (∫ x, a x * ∑ i, gradVec (φ₀ l) x i * gradVec (φ l) x i ∂(μBox3 L)) +
          ∫ x, a x * ∑ i, gradVec (σ l) x i * gradVec (φ l) x i ∂(μBox3 L) := by
      rw [← integral_add (i4 (hφ₀1 l)) (i4 (hσ1 l))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h1 : ∀ i, gradVec (φ l) x i = gradVec (φ₀ l) x i + gradVec (σ l) x i := fun i => by
        simp only [φ, gradVec]
        rw [fderiv_fun_add ((hφ₀1 l).differentiable (by norm_num) x)
          ((hσ1 l).differentiable (by norm_num) x)]; rfl
      simp only
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← add_mul, ← h1])
    have hpt : ∀ x ∈ boxSetND b3 L,
        ∑ i, ∑ j, ofE9 ((g - b) x) i j * gradVec (y l) x j * gradVec (φ l) x i ≤
          M l / (2 * c₀) * ‖(g - b) x‖ ^ 2 + c₀ / 2 * ∑ i, gradVec (φ l) x i ^ 2 := by
      intro x hx
      have h1 : ∀ i, ∑ j, ofE9 ((g - b) x) i j * gradVec (y l) x j * gradVec (φ l) x i ≤
          M l / (2 * c₀) * (∑ j, (g - b) x (i, j) ^ 2) + c₀ / 2 * gradVec (φ l) x i ^ 2 := by
        intro i
        rw [← Finset.sum_mul]
        have h2 := (sq_sum_le_norm ((g - b) x) (gradVec (y l) x) i).trans
          (mul_le_mul_of_nonneg_left (hM l x (hbox hx))
            (Finset.sum_nonneg fun j _ => sq_nonneg _))
        simp only [ofE9_apply]
        generalize (∑ j, (g - b) x (i, j) * gradVec (y l) x j) = s at h2 ⊢
        generalize gradVec (φ l) x i = p
        have h3 : s * p ≤ s ^ 2 / (2 * c₀) + c₀ / 2 * p ^ 2 := by
          rw [← sub_nonneg]
          have : s ^ 2 / (2 * c₀) + c₀ / 2 * p ^ 2 - s * p = (s - c₀ * p) ^ 2 / (2 * c₀) := by
            field_simp; ring
          rw [this]; positivity
        refine h3.trans (add_le_add_left ?_ _)
        rw [div_mul_eq_mul_div, mul_comm (M l)]
        gcongr
      calc _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, norm_sq_E9]
    have hlowa : c₀ * ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L) ≤
        ∫ x, a x * ∑ i, gradVec (φ l) x i * gradVec (φ l) x i ∂(μBox3 L) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (i1.const_mul _) i3 (measurableSet_boxSetND b3 L) fun x hx => ?_
      simp only [← sq]
      exact mul_le_mul_of_nonneg_right (hac x (hbox hx)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hup : ∫ x, ∑ i, ∑ j, ofE9 ((g - b) x) i j * gradVec (y l) x j * gradVec (φ l) x i
        ∂(μBox3 L) ≤ M l / (2 * c₀) * ‖g - b‖ ^ 2 +
          c₀ / 2 * ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L) := by
      rw [← integral_norm_sq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i2.const_mul _) (i1.const_mul _)]
      exact setIntegral_mono_on (hpair _) ((i2.const_mul _).add (i1.const_mul _))
        (measurableSet_boxSetND b3 L) hpt
    have h4 : c₀ * ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L) ≤ (M l / (2 * c₀) * ‖g - b‖ ^ 2 +
        c₀ / 2 * ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L)) +
          δ * √(∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L)) := by
      have h5 := (abs_le.1 hsl).2
      linarith
    have hI0 : 0 ≤ ∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L) := integral_nonneg fun x => by
      positivity
    generalize (∫ x, ∑ i, gradVec (φ l) x i ^ 2 ∂(μBox3 L)) = I at h4 hI0 ⊢
    have h5 : δ * √I ≤ δ ^ 2 / c₀ + c₀ / 4 * I := by
      have h6 := Real.sq_sqrt hI0
      have h7 : δ ^ 2 / c₀ + c₀ / 4 * √I ^ 2 - δ * √I = (δ - c₀ / 2 * √I) ^ 2 / c₀ := by
        field_simp; ring
      rw [h6] at h7
      have : 0 ≤ (δ - c₀ / 2 * √I) ^ 2 / c₀ := by positivity
      linarith
    have hX : 0 ≤ ‖g - b‖ ^ 2 := by positivity
    have hMl := hM0 l
    have h8 : I * c₀ ^ 2 ≤ 2 * M l * ‖g - b‖ ^ 2 + 4 * δ ^ 2 := by
      have h9 : c₀ / 4 * I ≤ M l / (2 * c₀) * ‖g - b‖ ^ 2 + δ ^ 2 / c₀ := by linarith
      calc I * c₀ ^ 2 = 4 * c₀ * (c₀ / 4 * I) := by ring
        _ ≤ 4 * c₀ * (M l / (2 * c₀) * ‖g - b‖ ^ 2 + δ ^ 2 / c₀) := by gcongr
        _ = _ := by field_simp; ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine h8.trans ?_
    nlinarith [mul_nonneg hMl (sq_nonneg δ)]
  -- Poincaré
  have hval : ∀ l, ∫ x, φ l x ^ 2 ∂(μBox3 L) ≤
      L ^ 2 / 12 * ((2 * M l + 4) / c₀ ^ 2) * (‖g - b‖ ^ 2 + δ ^ 2) := fun l => by
    have hzero : ∀ (j : Fin 3) (t : ℝ) (z : Fin 2 → ℝ), L / 2 ≤ |t| →
        φ l (BoxGreensAlessandriniDtN.boxPoint b3 j t z) = 0 := fun j t z ht => by
      refine hφ0 l _ fun h => ?_
      have := h.elim (fun h => hF.inside _ h j) fun h => hK'i _ h j
      rw [← InteriorGradientL4DtN3D.inner_b3, BoxGreensAlessandriniDtN.boxPoint_inner_same] at this
      linarith
    have h := CalderonLiouvilleEIT.box_poincare_ineq_ND b3 hL (hφ l) fun j z _ =>
      ⟨hzero j _ z (le_abs_self _), hzero j _ z (by rw [neg_div, abs_neg]; exact le_abs_self _)⟩
    have e : ∀ x (j : Fin 3), fderiv ℝ (φ l) x (b3 j) = gradVec (φ l) x j := fun x j => by
      simp [gradVec, b3]
    simp only [e] at h
    refine h.trans ?_
    rw [mul_assoc]
    norm_num
    exact mul_le_mul_of_nonneg_left (hgrad l) (by positivity)
  have hVcont : Continuous fun x => ‖V x‖ := hF.smooth.continuous.norm
  have hle : m * ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) ≤ ∑ l, ∫ x, φ l x ^ 2 ∂(μBox3 L) := by
    have iφ : ∀ l, Integrable (fun x => φ l x ^ 2) (μBox3 L) := fun l =>
      (memLp_box (hφ l).continuous).integrable_sq
    rw [← integral_const_mul, ← integral_finsetSum _ fun l _ => iφ l]
    exact setIntegral_mono_on ((memLp_box hVcont).integrable_sq.const_mul _)
      (integrable_finsetSum _ fun l _ => iφ l) (measurableSet_boxSetND b3 L)
      fun x hx => hlow x hx (V x)
  calc ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) = m⁻¹ * (m * ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L)) := by field_simp
    _ ≤ m⁻¹ * ∑ l, L ^ 2 / 12 * ((2 * M l + 4) / c₀ ^ 2) * (‖g - b‖ ^ 2 + δ ^ 2) := by
        gcongr
        exact hle.trans (Finset.sum_le_sum fun l _ => hval l)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- A gauge direction tested with a fixed function is controlled by the `L²` norm of its field. -/
theorem exists_test_bound {L : ℝ} {a : R3 → ℝ} (ha : ContDiff ℝ 1 a) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : R3 → R3) (K : Set R3), IsGaugeField L V K →
      (∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x ∂(μBox3 L)) ^ 2 ≤
        C * ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) := by
  have haψ : ContDiff ℝ 1 fun x => a x * ψ x := ha.mul hψ
  have haψc : HasCompactSupport fun x => a x * ψ x := hψc.mul_left
  have hdψ := continuous_gradVec_coord_h1 hψ
  have hdaψ := continuous_gradVec_coord_h1 haψ
  set h : Fin 3 → R3 → ℝ := fun k x =>
    (if i = j then a x * gradVec ψ x k else 0) - (if k = i then gradVec (fun z => a z * ψ z) x j
      else 0) - if k = j then gradVec (fun z => a z * ψ z) x i else 0
  have hh : ∀ k, Continuous (h k) := fun k => by
    have h1 := ha.continuous.mul (hdψ k)
    have h2 := hdaψ i
    have h3 := hdaψ j
    simp only [h]
    split_ifs <;> fun_prop
  refine ⟨3 * ∑ k, ∫ x, h k x ^ 2 ∂(μBox3 L), mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _), fun V K hF => ?_⟩
  have hVk : ∀ k : Fin 3, ContDiff ℝ 1 fun z => V z k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp (hF.smooth.of_le (by norm_num))
  have haV : ∀ k : Fin 3, ContDiff ℝ 1 fun z => a z * V z k := fun k => ha.mul (hVk k)
  have hdV := fun k => continuous_gradVec_coord_h1 (hVk k)
  have hdaV := fun k => continuous_gradVec_coord_h1 (haV k)
  have hVoff : ∀ x, x ∉ boxSetND b3 L → V x = 0 := fun x hx =>
    hF.vanish x fun h' => hx (hF.subset_box h')
  have hoff : ∀ x, x ∉ boxSetND b3 L → gaugeDir V (fun z => a z • (1 : M3)) x i j = 0 :=
    fun x hx => by rw [hF.gaugeDir_of_not_mem fun h' => hx (hF.subset_box h')]; rfl
  -- integrate by parts
  have ibp : ∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x = ∑ k, ∫ x, h k x * V x k := by
    have p1 := integral_mul_gradVec haψ (hVk i) haψc j
    have p2 := integral_mul_gradVec haψ (hVk j) haψc i
    have p3 : ∀ k, ∫ x, ψ x * gradVec (fun z => a z * V z k) x k =
        -∫ x, gradVec ψ x k * (a x * V x k) := fun k => integral_mul_gradVec hψ (haV k) hψc k
    have I : ∀ {f : R3 → ℝ}, Continuous f → HasCompactSupport f → Integrable f := fun h1 h2 =>
      h1.integrable_of_hasCompactSupport h2
    have dψc : ∀ k, HasCompactSupport fun x => gradVec ψ x k := fun k =>
      hψc.fderiv_apply (𝕜 := ℝ) _
    have daψc : ∀ k, HasCompactSupport fun x => gradVec (fun z => a z * ψ z) x k := fun k =>
      haψc.fderiv_apply (𝕜 := ℝ) _
    have j1 : Integrable fun x => a x * ψ x * gradVec (fun z => V z i) x j :=
      I (haψ.continuous.mul (hdV i j)) haψc.mul_right
    have j2 : Integrable fun x => a x * ψ x * gradVec (fun z => V z j) x i :=
      I (haψ.continuous.mul (hdV j i)) haψc.mul_right
    have j3 : ∀ k, Integrable fun x => ψ x * gradVec (fun z => a z * V z k) x k := fun k =>
      I (hψ.continuous.mul (hdaV k k)) hψc.mul_right
    have k1 := I ((hdaψ j).mul (hVk i).continuous) (daψc j).mul_right
    have k2 := I ((hdaψ i).mul (hVk j).continuous) (daψc i).mul_right
    have k3 : ∀ k, Integrable fun x => gradVec ψ x k * (a x * V x k) := fun k =>
      I ((hdψ k).mul (haV k).continuous) (dψc k).mul_right
    have lhs : ∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x =
        (∫ x, a x * ψ x * gradVec (fun z => V z i) x j) +
          (∫ x, a x * ψ x * gradVec (fun z => V z j) x i) -
          (if i = j then ∑ k, ∫ x, ψ x * gradVec (fun z => a z * V z k) x k else 0) := by
      have j12 : Integrable fun x => a x * ψ x * gradVec (fun z => V z i) x j +
        a x * ψ x * gradVec (fun z => V z j) x i := j1.add j2
      by_cases hij : i = j
      · rw [ite_eq_left hij, ← integral_finsetSum _ fun k _ => j3 k, ← integral_add j1 j2,
          ← integral_sub j12 (integrable_finsetSum _ fun k _ => j3 k)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [gaugeDir_smul_one ha (hF.smooth.of_le (by norm_num)), ite_eq_left hij,
          ← Finset.mul_sum]
        ring
      · rw [ite_eq_right hij, sub_zero, ← integral_add j1 j2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [gaugeDir_smul_one ha (hF.smooth.of_le (by norm_num)), ite_eq_right hij]
        ring
    have rhs : ∀ k, ∫ x, h k x * V x k =
        (if i = j then ∫ x, gradVec ψ x k * (a x * V x k) else 0) -
          (if k = i then ∫ x, gradVec (fun z => a z * ψ z) x j * V x i else 0) -
          (if k = j then ∫ x, gradVec (fun z => a z * ψ z) x i * V x j else 0) := fun k => by
      have q1 : Integrable fun x => if i = j then gradVec ψ x k * (a x * V x k) else 0 := by
        split_ifs; exacts [k3 k, integrable_zero _ _ _]
      have q2 : Integrable fun x => if k = i then
          gradVec (fun z => a z * ψ z) x j * V x i else 0 := by
        split_ifs; exacts [k1, integrable_zero _ _ _]
      have q3 : Integrable fun x => if k = j then
          gradVec (fun z => a z * ψ z) x i * V x j else 0 := by
        split_ifs; exacts [k2, integrable_zero _ _ _]
      have e : ∀ (p : Prop) [Decidable p] (f : R3 → ℝ),
          (if p then ∫ x, f x else 0) = ∫ x, if p then f x else 0 := fun p _ f => by
        split_ifs <;> simp
      have q12 : Integrable fun x => (if i = j then gradVec ψ x k * (a x * V x k) else 0) -
          if k = i then gradVec (fun z => a z * ψ z) x j * V x i else 0 := q1.sub q2
      rw [e, e, e, ← integral_sub q1 q2, ← integral_sub q12 q3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [h]
      have g1 : (if i = j then gradVec ψ x k * (a x * V x k) else 0) =
          (if i = j then a x * gradVec ψ x k else 0) * V x k := by
        split_ifs <;> ring
      have g2 : (if k = i then gradVec (fun z => a z * ψ z) x j * V x i else 0) =
          (if k = i then gradVec (fun z => a z * ψ z) x j else 0) * V x k := by
        split_ifs with c
        · rw [c]
        · ring
      have g3 : (if k = j then gradVec (fun z => a z * ψ z) x i * V x j else 0) =
          (if k = j then gradVec (fun z => a z * ψ z) x i else 0) * V x k := by
        split_ifs with c
        · rw [c]
        · ring
      rw [g1, g2, g3]
      ring
    rw [lhs, p1, p2]
    simp only [rhs, p3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs
    · rw [Finset.sum_neg_distrib]; ring
    · simp; ring
  have e1 : ∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x ∂(μBox3 L) =
      ∑ k, ∫ x, h k x * V x k ∂(μBox3 L) := by
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
      (μ := volume) (f := fun x => gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x)
      fun x hx => by simp [hoff x hx]
    refine h1.trans (ibp.trans (Finset.sum_congr rfl fun k _ => ?_))
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
      fun x hx => by simp [hVoff x hx]).symm
  have hV2 : ∀ k, ∫ x, V x k ^ 2 ∂(μBox3 L) ≤ ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) := fun k => by
    refine integral_mono (memLp_box (hVk k).continuous).integrable_sq
      (memLp_box hF.smooth.continuous.norm).integrable_sq fun x => ?_
    simp only
    rw [EuclideanSpace.norm_sq_eq]
    simpa using Finset.single_le_sum (f := fun k => ‖V x k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  rw [e1]
  calc (∑ k, ∫ x, h k x * V x k ∂(μBox3 L)) ^ 2 ≤
      3 * ∑ k, (∫ x, h k x * V x k ∂(μBox3 L)) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
          (f := fun k => ∫ x, h k x * V x k ∂(μBox3 L))
        simpa using this
    _ ≤ 3 * ∑ k, (∫ x, h k x ^ 2 ∂(μBox3 L)) * ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) := by
        gcongr with k
        exact (integral_mul_sq_le (memLp_box (hh k)) (memLp_box (hVk k).continuous)).trans
          (mul_le_mul_of_nonneg_left (hV2 k) (integral_nonneg fun x => sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-! ### The slice meets the gauge directions only in zero -/

theorem exists_field_of_mem_span {L : ℝ} {A : AnisoMatR 3} {g : L2M L}
    (hg : g ∈ Submodule.span ℝ (gaugeL2Set L A)) : g ∈ gaugeL2Set L A := by
  have zero_mem : (0 : L2M L) ∈ gaugeL2Set L A := by
    refine ⟨fun _ => 0, ∅, ⟨contDiff_const, isCompact_empty, by simp, by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero E9 2 (μBox3 L)] with x hx
    rw [hx]
    have h0 : gaugeJac (fun _ : R3 => (0 : R3)) x = 0 := by
      ext i j; simp [gaugeJac, clmToMat]
    ext p
    simp [gaugeDir, h0]
  have sub_mem : ∀ g h, g ∈ gaugeL2Set L A → h ∈ gaugeL2Set L A → g - h ∈ gaugeL2Set L A := by
    rintro g h ⟨V, K, hV, hg⟩ ⟨W, K', hW, hh⟩
    refine ⟨_, _, isGaugeField_sub hV hW, ?_⟩
    filter_upwards [Lp.coeFn_sub g h, hg, hh] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, gaugeDir_sub (hV.smooth.differentiable (by norm_num))
      (hW.smooth.differentiable (by norm_num))]
    rfl
  have neg_mem : ∀ g, g ∈ gaugeL2Set L A → -g ∈ gaugeL2Set L A := fun g hg => by
    simpa using sub_mem 0 g zero_mem hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem
  | add x y _ _ hx hy => simpa using sub_mem x (-y) hx (neg_mem y hy)
  | smul c x _ hx =>
    obtain ⟨V, K, hV, hx⟩ := hx
    refine ⟨fun z => c • V z, K, ⟨hV.smooth.const_smul c, hV.compact, hV.inside,
      fun z hz => by simp [hV.vanish z hz]⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hx] with z h1 h2
    rw [h1, Pi.smul_apply, h2]
    have hJ : gaugeJac (fun z => c • V z) z = c • gaugeJac V z := by
      ext i j
      simp only [gaugeJac, clmToMat, Matrix.smul_apply]
      rw [fderiv_fun_const_smul (hV.smooth.differentiable (by norm_num) z)]
      rfl
    ext p
    simp only [PiLp.smul_apply, toE9_apply, gaugeDir, hJ, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.smul_apply, Matrix.of_apply, map_smul, smul_eq_mul]
    ring

/-- **The slice is transversal to the gauge directions.** If `b` is in the `L²` closure of the gauge
directions at `a · 1` and `div (b ∇y_l) = 0` for solutions `y_l` of the background equation whose
gradients span, then `b = 0`. -/
theorem eq_zero_of_mem_gaugeClosure_of_near {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L)
    {a : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hpos : ∀ x, 0 < a x) {y : ι → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ 3 (y l))
    (hsol : ∀ l, ∀ x ∈ boxSetND b3 L, ∑ j, gradVec (fun z => a z * gradVec (y l) z j) x j = 0)
    {m : ℝ} (hm : 0 < m) {b : L2M L} (hb : b ∈ gaugeClosure L fun z => a z • (1 : M3))
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ b' : L2M L, ‖b - b'‖ ≤ δ ∧ IsNearSlice L y a m δ b') : b = 0 := by
  obtain ⟨C₀, hC₀, hfield₀⟩ := exists_field_bound hL ha hpos hy hsol hm
  set C : ℝ := 2 * C₀
  have hC : 0 ≤ C := by positivity
  have hfield : ∀ (g : L2M L) (V : R3 → R3) (K : Set R3), IsGaugeField L V K →
      (g : R3 → E9) =ᵐ[μBox3 L] (fun x => toE9 (gaugeDir V (fun z => a z • (1 : M3)) x)) →
      ∫ x, ‖V x‖ ^ 2 ∂(μBox3 L) ≤ C * ‖g - b‖ ^ 2 := fun g V K hF hg => by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hη' : 0 < η / (3 * C₀ + 1) := by positivity
    obtain ⟨b', hb', hn⟩ := hnear √(η / (3 * C₀ + 1)) (Real.sqrt_pos.2 hη')
    have h1 := hfield₀ b' g _ (Real.sqrt_nonneg _) hn V K hF hg
    have h2 : ‖g - b'‖ ≤ ‖g - b‖ + ‖b - b'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : ‖b - b'‖ ^ 2 ≤ η / (3 * C₀ + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq (Real.sq_sqrt hη'.le)
    have h4 : ‖g - b'‖ ^ 2 ≤ 2 * ‖g - b‖ ^ 2 + 2 * ‖b - b'‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖g - b‖ - ‖b - b'‖)]
    rw [Real.sq_sqrt hη'.le] at h1
    have h5 : C₀ * (3 * (η / (3 * C₀ + 1))) ≤ η := by
      rw [show C₀ * (3 * (η / (3 * C₀ + 1))) = 3 * C₀ * η / (3 * C₀ + 1) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ _ := h1
      _ ≤ C₀ * (2 * ‖g - b‖ ^ 2 + 3 * (η / (3 * C₀ + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀
      _ ≤ _ := by simp only [C]; linarith
  have hcoord : ∀ i j, MemLp (fun x => b x (i, j)) 2 (μBox3 L) := fun i j =>
    (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp b)
  have htest : ∀ i j (ψ : R3 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, b x (i, j) * ψ x ∂(μBox3 L) = 0 := by
    intro i j ψ hψ hψc
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨C', hC', hbd⟩ := exists_test_bound (L := L) ha hψ1 hψc i j
    have hψL : MemLp ψ 2 (μBox3 L) := memLp_box hψ1.continuous
    set P := ∫ x, ψ x ^ 2 ∂(μBox3 L)
    have hP : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
    set I := ∫ x, b x (i, j) * ψ x ∂(μBox3 L)
    have key : ∀ g ∈ Submodule.span ℝ (gaugeL2Set L fun z => a z • (1 : M3)),
        I ^ 2 ≤ (2 * P + 2 * (C' * C)) * ‖g - b‖ ^ 2 := by
      intro g hg
      obtain ⟨V, K, hF, hgV⟩ := exists_field_of_mem_span hg
      have h1 := (hbd V K hF).trans (mul_le_mul_of_nonneg_left (hfield g V K hF hgV) hC')
      have hD : MemLp (fun x => (g - b) x (i, j)) 2 (μBox3 L) :=
        (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp (g - b))
      have hgL : MemLp (fun x => g x (i, j)) 2 (μBox3 L) :=
        (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp g)
      have h2 : (∫ x, (g - b) x (i, j) * ψ x ∂(μBox3 L)) ^ 2 ≤ ‖g - b‖ ^ 2 * P := by
        refine (integral_mul_sq_le hD hψL).trans (mul_le_mul_of_nonneg_right ?_ hP)
        rw [← integral_norm_sq]
        refine integral_mono hD.integrable_sq (integrable_norm_sq L _) fun x => ?_
        simp only
        rw [EuclideanSpace.norm_sq_eq]
        simpa using Finset.single_le_sum (f := fun p => ‖(g - b) x p‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j))
      have h3 : ∫ x, (g - b) x (i, j) * ψ x ∂(μBox3 L) =
          (∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x ∂(μBox3 L)) - I := by
        have e : ∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x ∂(μBox3 L) =
            ∫ x, g x (i, j) * ψ x ∂(μBox3 L) := by
          refine integral_congr_ae ?_
          filter_upwards [hgV] with x hx
          rw [hx]; rfl
        have i1 : Integrable (fun x => g x (i, j) * ψ x) (μBox3 L) := hgL.integrable_mul hψL
        have i2 : Integrable (fun x => b x (i, j) * ψ x) (μBox3 L) :=
          (hcoord i j).integrable_mul hψL
        rw [e, ← integral_sub i1 i2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g b] with x hx
        rw [hx, Pi.sub_apply, PiLp.sub_apply, sub_mul]
      rw [h3] at h2
      generalize (∫ x, gaugeDir V (fun z => a z • (1 : M3)) x i j * ψ x ∂(μBox3 L)) = G at h1 h2
      nlinarith [sq_nonneg (2 * G - I), sq_nonneg (G - I + G)]
    have hcl : b ∈ closure
        (Submodule.span ℝ (gaugeL2Set L fun z => a z • (1 : M3)) : Set (L2M L)) :=
      hb
    set Q := 2 * P + 2 * (C' * C)
    have hle : I ^ 2 ≤ Q * ‖b - b‖ ^ 2 := by
      have hclosed : IsClosed {g : L2M L | I ^ 2 ≤ Q * ‖g - b‖ ^ 2} :=
        isClosed_le continuous_const
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      exact closure_minimal (fun g hg => key g hg) hclosed hcl
    rw [sub_self, norm_zero] at hle
    have : I ^ 2 ≤ 0 := by simpa using hle
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have hae : ∀ i j, ∀ᵐ x ∂(μBox3 L), b x (i, j) = 0 := fun i j => by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hcoord i j).integrable (by norm_num)).locallyIntegrable) fun ψ hψ hψc => ?_
    simpa only [smul_eq_mul, mul_comm] using htest i j ψ hψ hψc
  refine Lp.ext ?_
  have hall : ∀ᵐ x ∂(μBox3 L), ∀ p : Fin 3 × Fin 3, b x p = 0 :=
    ae_all_iff.2 fun p => hae p.1 p.2
  filter_upwards [hall, Lp.coeFn_zero E9 2 (μBox3 L)] with x h1 h2
  rw [h2]
  ext p
  exact h1 p

/-- A field in the slice satisfies the condition above with `σ = 0` and every `δ`. -/
theorem InSlice.isNearSlice {ι : Type*} [Fintype ι] {L : ℝ} {y : ι → R3 → ℝ} {b : L2M L}
    (h : InSlice L y b) (a : R3 → ℝ) {m : ℝ} (hm : ∀ x ∈ closedBox3 L, ∀ w : R3,
      m * ‖w‖ ^ 2 ≤ ∑ l, (∑ j, w j * gradVec (y l) x j) ^ 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsNearSlice L y a m δ b := by
  refine ⟨fun _ _ => 0, ∅, isCompact_empty, by simp, fun _ => contDiff_const,
    fun _ _ _ => rfl, fun x hx w => ?_, fun l ψ hψ hψc => ?_⟩
  · simpa using hm x (boxSetND_subset_closedBox3 L hx) w
  · rw [h l ψ hψ hψc]
    simp only [gradVec, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, integral_zero, add_zero, abs_zero]
    exact mul_nonneg hδ (Real.sqrt_nonneg _)

/-- **The slice meets the closure of the gauge directions only in `0`.** -/
theorem eq_zero_of_mem_gaugeClosure {ι : Type*} [Finite ι] {L : ℝ} (hL : 0 < L) {a : R3 → ℝ}
    (ha : ContDiff ℝ 1 a) (hpos : ∀ x, 0 < a x) {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ 3 (y l))
    (hsol : ∀ l, ∀ x ∈ boxSetND b3 L, ∑ j, gradVec (fun z => a z * gradVec (y l) z j) x j = 0)
    (hspan : Spanning L y) {b : L2M L} (hb : b ∈ gaugeClosure L fun z => a z • (1 : M3))
    (hslice : InSlice L y b) : b = 0 := by
  cases nonempty_fintype ι
  obtain ⟨m, hm, hlow⟩ := hspan.exists_lower fun l => (hy l).of_le (by norm_num)
  exact eq_zero_of_mem_gaugeClosure_of_near hL ha hpos hy hsol hm hb fun δ hδ =>
    ⟨b, by simpa using hδ.le, hslice.isNearSlice a hlow hδ.le⟩

/-! ### Backgrounds with three explicit solutions -/

/-- `y_l(x) = ∫₀^{x_l} 1 / a_l`. -/
def prodCoord (p : Fin 3 → ℝ → ℝ) (l : Fin 3) (x : R3) : ℝ := ∫ t in (0 : ℝ)..x l, (p l t)⁻¹

section Product

variable {p : Fin 3 → ℝ → ℝ} (hp : ∀ l, ContDiff ℝ 2 (p l)) (hp0 : ∀ l t, 0 < p l t)

include hp hp0

theorem hasDerivAt_prodCoord (l : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, (p l t)⁻¹) (p l t)⁻¹ t := by
  have hc : Continuous fun t => (p l t)⁻¹ := (hp l).continuous.inv₀ fun t => (hp0 l t).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem contDiff_prodCoord (l : Fin 3) : ContDiff ℝ 3 (prodCoord p l) := by
  have h : ContDiff ℝ 3 fun s => ∫ t in (0 : ℝ)..s, (p l t)⁻¹ := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_prodCoord hp hp0 l t).differentiableAt, by simp, ?_⟩
    rw [show (deriv fun s => ∫ t in (0 : ℝ)..s, (p l t)⁻¹) = fun t => (p l t)⁻¹ from
      funext fun t => (hasDerivAt_prodCoord hp hp0 l t).deriv]
    exact (hp l).inv fun t => (hp0 l t).ne'
  exact h.comp (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff

theorem gradVec_prodCoord (l j : Fin 3) (x : R3) :
    gradVec (prodCoord p l) x j = if j = l then (p l (x l))⁻¹ else 0 := by
  have h := (hasDerivAt_prodCoord hp hp0 l (x l)).comp_hasFDerivAt x
    (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).hasFDerivAt
  rw [gradVec, show prodCoord p l = (fun s => ∫ t in (0 : ℝ)..s, (p l t)⁻¹) ∘
    (EuclideanSpace.proj l : R3 →L[ℝ] ℝ) from rfl, h.fderiv]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl, Ne.symm hjl]

theorem spanning_prodCoord (L : ℝ) : Spanning L (prodCoord p) := fun x _ w hw => by
  ext l
  have h := hw l
  simp only [gradVec_prodCoord hp hp0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  simpa [(hp0 l (x l)).ne'] using h

theorem div_prodCoord (l : Fin 3) (x : R3) :
    ∑ j, gradVec (fun z => (∏ k, p k (z k)) * gradVec (prodCoord p l) z j) x j = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjl : j = l
  · subst hjl
    -- the flux does not depend on `x_j`
    have hline : ∀ t : ℝ, (∏ k, p k ((x + t • EuclideanSpace.single j (1 : ℝ)) k)) *
        gradVec (prodCoord p j) (x + t • EuclideanSpace.single j (1 : ℝ)) j =
          (∏ k, p k (x k)) * gradVec (prodCoord p j) x j := fun t => by
      simp only [gradVec_prodCoord hp hp0, ite_true]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun k => p k (x k)) (Finset.mem_univ j)]
      have e : ∏ k ∈ Finset.univ.erase j, p k ((x + t • EuclideanSpace.single j (1 : ℝ)) k) =
          ∏ k ∈ Finset.univ.erase j, p k (x k) := Finset.prod_congr rfl fun k hk => by
        simp [(Finset.mem_erase.1 hk).1]
      rw [e]
      have h1 := (hp0 j (x j)).ne'
      have h2 := (hp0 j ((x + t • EuclideanSpace.single j (1 : ℝ)) j)).ne'
      field_simp
    have hd : DifferentiableAt ℝ
        (fun z : R3 => (∏ k, p k (z k)) * gradVec (prodCoord p j) z j) x := by
      have h1 : ContDiff ℝ 1 fun z : R3 => ∏ k, p k (z k) := contDiff_prod fun k _ =>
        ((hp k).of_le (by norm_num)).comp (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
      have h2 : ContDiff ℝ 1 fun z => gradVec (prodCoord p j) z j :=
        contDiff_gradVec (n := 1) ((contDiff_prodCoord hp hp0 j).of_le (by norm_num)) j
      exact (h1.mul h2).differentiable (by norm_num) x
    rw [gradVec, ← hd.lineDeriv_eq_fderiv, lineDeriv]
    simp only [hline, deriv_const]
  · have : (fun z : R3 => (∏ k, p k (z k)) * gradVec (prodCoord p l) z j) = fun _ => 0 :=
      funext fun z => by rw [gradVec_prodCoord hp hp0, ite_eq_right hjl, mul_zero]
    rw [this]; simp [gradVec]

/-- The transversality theorem for every product background, with no hypothesis on solutions. -/
theorem eq_zero_of_mem_gaugeClosure_prod {L : ℝ} (hL : 0 < L) {b : L2M L}
    (hb : b ∈ gaugeClosure L fun z => (∏ k, p k (z k)) • (1 : M3))
    (hslice : InSlice L (prodCoord p) b) : b = 0 :=
  eq_zero_of_mem_gaugeClosure hL
    (contDiff_prod fun k _ =>
      ((hp k).of_le (by norm_num)).comp (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff)
    (fun x => Finset.prod_pos fun k _ => hp0 k (x k)) (contDiff_prodCoord hp hp0)
    (fun l x _ => div_prodCoord hp hp0 l x) (spanning_prodCoord hp hp0 L) hb hslice

end Product

/-! ### Injectivity of the linearized problem -/

/-- **The linearized problem at `γ² · 1` is injective on the slice.** A symmetric field on the
sub-cube that is invisible to first order and satisfies `div (Z ∇y_l) = 0` for solutions `y_l` of
the background equation with spanning gradients is zero. -/
theorem slice_injective {ι : Type*} [Finite ι] {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ 3 (y l))
    (hsol : ∀ l, ∀ x ∈ boxSetND b3 L',
      ∑ j, gradVec (fun z => (γ z) ^ 2 * gradVec (y l) z j) x j = 0)
    (hspan : Spanning L' y) (Z : L2M L')
    (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x))
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
    (hslice : InSlice L' y Z) : Z = 0 :=
  eq_zero_of_mem_gaugeClosure hL' ((hγ.of_le (by simp)).pow 2) (fun x => pow_pos (hpos x) 2)
    hy hsol hspan ((subCube_kernel_smooth hL hL' hL'L hc hγ hpos hA hE hAL Z hZ).1 hdata) hslice

end MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
