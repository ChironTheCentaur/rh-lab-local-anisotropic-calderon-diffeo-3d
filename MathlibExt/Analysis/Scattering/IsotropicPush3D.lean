/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicCoordinates3D

/-!
# The conductivity in new coordinates, near a variable isotropic background

Let `y : ℝ³ → ℝ³` be a smooth diffeomorphism whose components solve `div (γ² ∇y_l) = 0`, and let
`A = γ² · 1 + P` have solutions `y_l + v_l` with `v_l` small and zero off the open cube.
Then `F = y⁻¹ ∘ (y + v)` is a diffeomorphism that fixes everything off the open cube, with
`y_l ∘ F = y_l + v_l`, and `H = F_* A - γ² · 1` is small, zero off the cube, and
satisfies `div (H ∇y_l) = 0` for each `l`.

## Main results

* `weak_div_ball`: a weak equation on a ball holds for test functions of class `C¹`.
* `integral_push`: the weak form of `F_* A` in the old coordinates.
* `weak_eq_push`: the equation of `F_* A` for `(y + v) ∘ F⁻¹`.
* `exists_normal_form`: the diffeomorphism `F`, and the size of `H`.
* `exists_normal_form_inverse`: the same, with bounds of the derivatives of `F⁻¹`.
* `inGauge_push`: the equation `div (H ∇y_l) = 0`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicPush3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
/-- Real `3 × 3` matrices. -/
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-- The standard basis vector `eᵢ`. -/
local notation "𝐞" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-! ### Weak equations on a ball -/

/-- A weak equation `div q = 0` on a ball, with `q` of class `C¹`, holds for `C¹` test functions. -/
theorem weak_div_ball {R' : ℝ} {q : Fin 3 → R3 → ℝ} (hq : ∀ i, ContDiff ℝ 1 (q i))
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' → ∑ i, ∫ x, q i x * gradVec φ x i = 0)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball (0 : R3) R') :
    ∑ i, ∫ x, q i x * gradVec ψ x i = 0 := by
  have hdc : ∀ i, Continuous fun x => fderiv ℝ (q i) x (𝐞 i) := fun i =>
    ((hq i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ibp : ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = -∫ x, φ x * ∑ i, fderiv ℝ (q i) x (𝐞 i) := by
    intro φ hφ hφc
    have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
    have i1 : ∀ i, Integrable fun x => fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have h1 : ∀ i, ∫ x, q i x * gradVec φ x i = -∫ x, fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (i1 i)
        (((hq i).continuous.mul (hφd i)).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
        (((hq i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        (fun x _ => (hq i).differentiable (by norm_num) x)
        (fun x _ => hφ.differentiable (by norm_num) x)
    simp only [h1, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => i1 i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => ∑ i, fderiv ℝ (q i) x (𝐞 i)) (U := Metric.ball (0 : R3) R')
    ((continuous_finsetSum _ fun i _ => hdc i).locallyIntegrable.locallyIntegrableOn _)
    fun φ hφ hφc hφs => by
      have h1 := ibp φ (hφ.of_le (by simp)) hφc
      rw [h φ hφ hφc hφs] at h1
      simpa using h1.symm
  rw [ibp ψ hψ hψc, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  by_cases hxs : x ∈ tsupport ψ
  · simp [hx (hψs hxs)]
  · simp [image_eq_zero_of_notMem_tsupport hxs]

/-- A pointwise equation `div (γ² ∇u) = 0` on a ball gives the weak one. -/
theorem isRealSol_of_pointwise {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) {u : R3 → ℝ}
    (hu : ContDiff ℝ ∞ u) {R' : ℝ} (h : ∀ x ∈ Metric.ball (0 : R3) R',
      ∑ j, gradVec (fun z => γ z ^ 2 * gradVec u z j) x j = 0) : IsRealSol (isoMat γ) R' u := by
  intro φ hφ hφc hφs
  simp only [sum_isoMat]
  have hq : ∀ i, ContDiff ℝ 1 fun x => γ x ^ 2 * gradVec u x i := fun i =>
    ((hγ.pow 2).of_le (by simp)).mul (contDiff_infty.mp (contDiff_pd hu i) 1)
  have hdc : ∀ i, Continuous fun x => fderiv ℝ (fun x => γ x ^ 2 * gradVec u x i) x (𝐞 i) :=
    fun i => ((hq i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ1
  have i1 : ∀ i, Integrable fun x =>
      fderiv ℝ (fun x => γ x ^ 2 * gradVec u x i) x (𝐞 i) * φ x := fun i =>
    ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have h1 : ∀ i, ∫ x, γ x ^ 2 * gradVec u x i * gradVec φ x i =
      -∫ x, fderiv ℝ (fun x => γ x ^ 2 * gradVec u x i) x (𝐞 i) * φ x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (i1 i)
      (((hq i).continuous.mul (hφd i)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      (((hq i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hq i).differentiable (by norm_num) x)
      (fun x _ => hφ1.differentiable (by norm_num) x)
  simp only [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => i1 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [← Finset.sum_mul]
  by_cases hxs : x ∈ tsupport φ
  · have := h x (hφs hxs)
    simp only [gradVec] at this ⊢
    rw [this]; simp
  · simp [image_eq_zero_of_notMem_tsupport hxs]

/-! ### The weak form of the push-forward -/

theorem gradVec_comp_F {L : ℝ} (D : CubeDiffeo L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (x : R3)
    (i : Fin 3) : gradVec (φ ∘ D.F) x i = ∑ k, gradVec φ (D.F x) k * D.jac x k i := by
  have hc := ((hφ.differentiable (by norm_num) (D.F x)).hasFDerivAt.comp x
    (D.differentiable_F x).hasFDerivAt).fderiv
  rw [gradVec, hc, ContinuousLinearMap.comp_apply]
  set w := fderiv ℝ D.F x (EuclideanSpace.single i 1) with hw
  have hw' : w = ∑ k, D.jac x k i • 𝐞 k := by
    ext l
    simp only [D.jac_apply, ← hw]
    fin_cases l <;> simp [Fin.sum_univ_three]
  rw [hw', map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- The change of variables `y = F x` in the weak form. -/
theorem integral_push {L : ℝ} (D : CubeDiffeo L) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {u φ : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ y, (∑ j, D.push A y i j * gradVec u y j) * gradVec φ y i =
      ∑ i, ∫ x, (∑ j, A x i j * gradVec (u ∘ D.F) x j) * gradVec (φ ∘ D.F) x i := by
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  have hF1 : ContDiff ℝ 1 D.F := D.smooth_F.of_le (by norm_num)
  have hψ : ContDiff ℝ 1 (φ ∘ D.F) := hφ.comp hF1
  have hψc : HasCompactSupport (φ ∘ D.F) := hφc.comp_homeomorph e
  have huc := continuous_gradVec_coord_h1 hu
  have huF := continuous_gradVec_coord_h1 (hu.comp hF1)
  have i1 : ∀ i, Integrable fun y => (∑ j, D.push A y i j * gradVec u y j) * gradVec φ y i :=
    fun i => ((continuous_finsetSum _ fun j _ =>
      (D.contDiff_push hA i j).continuous.mul (huc j)).mul
        (continuous_gradVec_coord_h1 hφ i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : ∀ i, Integrable fun x =>
      (∑ j, A x i j * gradVec (u ∘ D.F) x j) * gradVec (φ ∘ D.F) x i :=
    fun i => ((continuous_finsetSum _ fun j _ => (hA i j).continuous.mul (huF j)).mul
      (continuous_gradVec_coord_h1 hψ i)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i2 i]
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    MeasurableSet.univ (f := D.F) (f' := fderiv ℝ D.F)
    (fun x _ => (D.differentiable_F x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun y => ∑ i, (∑ j, D.push A y i j * gradVec u y j) * gradVec φ y i)
  have hr : range D.F = univ := e.surjective.range_eq
  rw [image_univ, hr, Measure.restrict_univ] at hcv
  rw [hcv]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hdet : |(fderiv ℝ D.F x).det| = |(D.jac x).det| := by
    rw [CubeDiffeo.jac, clmToMat_det_eq]
  have hd := abs_pos.2 (D.det_jac_ne x)
  simp only [smul_eq_mul, hdet, D.push_F, pushforwardMatAt, gradVec_comp_F D hφ,
    gradVec_comp_F D hu, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply]
  generalize |(D.jac x).det| = t at hd
  have ht : ∀ a, t * (t⁻¹ * a) = a := fun a => by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [Finset.mul_sum]
  simp only [mul_assoc, ← Finset.mul_sum, ht]
  simp only [Fin.sum_univ_three]
  ring

/-! ### The equation for `H` -/

/-- **The equation in the new coordinates.** If `W ∘ F = y + v`, where `y` solves the equation of
`γ² · 1` and `y + v` that of `A`, then `div (F_* A ∇W - γ² ∇y) = 0`. -/
theorem weak_eq_push {L ℓ R' : ℝ} (hℓ : 0 < ℓ) (hR : ℓ < R') (D : CubeDiffeo L)
    (hfix : ∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {y v W : R3 → ℝ}
    (hy : ContDiff ℝ ∞ y) (hv : ContDiff ℝ 2 v) (hW : ContDiff ℝ 1 W)
    (hWF : ∀ x, W (D.F x) = y x + v x) (hsol : IsRealSol (isoMat γ) R' y)
    (hAv : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
        ∑ i, ∫ x, (∑ j, A x i j * (gradVec y x j + gradVec v x j)) * gradVec φ x i = 0)
    (hs : ∀ x, x ∉ boxSetND b3 ℓ → D.push A x - isoMat γ x = 0)
    (hWy : ∀ x, x ∉ Metric.closedBall (0 : R3) ℓ → ∀ j, gradVec W x j = gradVec y x j) :
    IsWeakDivFree fun i x => ((∑ j, D.push A x i j * gradVec W x j -
      ∑ j, isoMat γ x i j * gradVec y x j : ℝ) : ℂ) := by
  have hball := boxSetND_subset_closedBall hℓ
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by simp)
  have hyc := continuous_gradVec_coord_h1 hy1
  have hWc := continuous_gradVec_coord_h1 hW
  have hPc : ∀ i j, Continuous fun x => D.push A x i j := fun i j =>
    (D.contDiff_push hA i j).continuous
  have hIc : ∀ i j, Continuous fun x => isoMat γ x i j := fun i j => by
    simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
    exact (hγ.continuous.pow 2).mul continuous_const
  have c1 : ∀ i, Continuous fun x => ∑ j, D.push A x i j * gradVec W x j := fun i =>
    continuous_finsetSum _ fun j _ => (hPc i j).mul (hWc j)
  have c2 : ∀ i, Continuous fun x => ∑ j, isoMat γ x i j * gradVec y x j := fun i =>
    continuous_finsetSum _ fun j _ => (hIc i j).mul (hyc j)
  refine isWeakDivFree_ofReal (fun i ψ h1 h2 => (((c1 i).sub (c2 i)).mul
    h1).integrable_of_hasCompactSupport h2.mul_left) fun φ hφ hφc => ?_
  -- cut the test function off
  let χ : ContDiffBump (0 : R3) := ⟨(ℓ + R') / 2, (ℓ + 3 * R') / 4, by linarith, by linarith⟩
  set φ' : R3 → ℝ := fun x => χ x * φ x
  have hφ' : ContDiff ℝ ∞ φ' := χ.contDiff.mul hφ
  have hφ'1 : ContDiff ℝ 1 φ' := hφ'.of_le (by simp)
  have hφ'c : HasCompactSupport φ' := hφc.mul_left
  have hφ's : tsupport φ' ⊆ Metric.closedBall (0 : R3) ((ℓ + 3 * R') / 4) :=
    (closure_mono (Function.support_mul_subset_left _ _)).trans χ.tsupport_eq.le
  have hφ'b : tsupport φ' ⊆ Metric.ball (0 : R3) R' :=
    hφ's.trans (Metric.closedBall_subset_ball (by linarith))
  have hgr : ∀ x ∈ Metric.closedBall (0 : R3) ℓ, ∀ i, gradVec φ' x i = gradVec φ x i :=
    fun x hx i => by
    have : φ' =ᶠ[𝓝 x] φ := by
      have hb : Metric.ball (0 : R3) ((ℓ + R') / 2) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hx)
      filter_upwards [hb] with z hz
      have h1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      simp only [φ', h1, one_mul]
    rw [gradVec, this.fderiv_eq]; rfl
  have hφ'd := continuous_gradVec_coord_h1 hφ'1
  have hφ'dc : ∀ i, HasCompactSupport fun x => gradVec φ' x i := fun i =>
    hφ'c.fderiv_apply (𝕜 := ℝ) _
  have e1 : ∀ i, ∫ x, (∑ j, D.push A x i j * gradVec W x j -
      ∑ j, isoMat γ x i j * gradVec y x j) * gradVec φ x i =
      (∫ x, (∑ j, D.push A x i j * gradVec W x j) * gradVec φ' x i) -
        ∫ x, (∑ j, isoMat γ x i j * gradVec y x j) * gradVec φ' x i := fun i => by
    have i1 : Integrable fun x => (∑ j, D.push A x i j * gradVec W x j) * gradVec φ' x i :=
      ((c1 i).mul (hφ'd i)).integrable_of_hasCompactSupport (hφ'dc i).mul_left
    have i2 : Integrable fun x => (∑ j, isoMat γ x i j * gradVec y x j) * gradVec φ' x i :=
      ((c2 i).mul (hφ'd i)).integrable_of_hasCompactSupport (hφ'dc i).mul_left
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_mul]
    by_cases hx : x ∈ Metric.closedBall (0 : R3) ℓ
    · rw [hgr x hx]
    · have h0 : D.push A x = isoMat γ x := sub_eq_zero.1 (hs x fun h => hx (hball h))
      simp only [h0, hWy x hx, sub_self, zero_mul]
  simp only [e1, Finset.sum_sub_distrib]
  rw [hsol φ' hφ' hφ'c hφ'b, sub_zero, integral_push D hA hW hφ'1 hφ'c]
  have hyF' : W ∘ D.F = fun x => y x + v x := funext hWF
  have hg : ∀ x j, gradVec (W ∘ D.F) x j = gradVec y x j + gradVec v x j := fun x j => by
    rw [hyF', gradVec, fderiv_fun_add (hy1.differentiable (by norm_num) x)
      (hv.differentiable (by norm_num) x)]; rfl
  simp only [hg]
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  refine weak_div_ball (fun i => ContDiff.sum fun j _ => (hA i j).mul
    ((contDiff_infty.mp (contDiff_pd hy j) 1).add
      ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)))
    hAv (hφ'1.comp (D.smooth_F.of_le (by norm_num))) (hφ'c.comp_homeomorph e) ?_
  refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith : (ℓ + 3 * R') / 4 < R'))
  by_contra hx'
  have hxb : x ∉ boxSetND b3 ℓ := fun h =>
    hx' (Metric.closedBall_subset_closedBall (by linarith) (hball h))
  refine hx ?_
  change φ' (D.F x) = 0
  rw [hfix x (exists_le_abs_of_notMem hxb)]
  exact image_eq_zero_of_notMem_tsupport fun h => hx' (hφ's h)

/-- **The gauge condition.** If `y_l ∘ F = y_l + v_l`, where `y_l` solves the equation of `γ² · 1`
and `y_l + v_l` that of `A`, then `H = F_* A - γ² · 1` satisfies `div (H ∇y_l) = 0`. -/
theorem inGauge_push {L ℓ R' : ℝ} (hℓ : 0 < ℓ) (hR : ℓ < R') (D : CubeDiffeo L)
    (hfix : ∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {y v : Fin 3 → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ ∞ (y l)) (hv : ∀ l, ContDiff ℝ 2 (v l))
    (hyF : ∀ l x, y l (D.F x) = y l x + v l x) (hsol : ∀ l, IsRealSol (isoMat γ) R' (y l))
    (hAv : ∀ l, ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
        ∑ i, ∫ x, (∑ j, A x i j * (gradVec (y l) x j + gradVec (v l) x j)) * gradVec φ x i = 0)
    (hs : ∀ x, x ∉ boxSetND b3 ℓ → D.push A x - isoMat γ x = 0) :
    InGauge y fun x => D.push A x - isoMat γ x := by
  intro l
  have h := weak_eq_push hℓ hR D hfix hγ hA (hy l) (hv l) ((hy l).of_le (by simp)) (hyF l) (hsol l)
    (hAv l) hs fun _ _ _ => rfl
  have e : (fun i x => ∑ k, (((D.push A x - isoMat γ x) i k : ℝ) : ℂ) * ((pd (y l) k x : ℝ) : ℂ)) =
      fun i x => ((∑ j, D.push A x i j * gradVec (y l) x j -
        ∑ j, isoMat γ x i j * gradVec (y l) x j : ℝ) : ℂ) := by
    funext i x
    rw [← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sub_apply]
    change _ = _ * ((pd (y l) k x : ℝ) : ℂ) - _ * ((pd (y l) k x : ℝ) : ℂ)
    push_cast; ring
  rw [e]
  exact h

/-! ### The diffeomorphism -/

theorem small_mul_one {n : ℕ} {a : ℝ} {f : R3 → ℝ} (hf : Small n a f) (i j : Fin 3) :
    Small n a fun x => f x * (1 : M3) i j := by
  by_cases h : i = j
  · subst h; simpa only [Matrix.one_apply_eq, mul_one] using hf
  · have e : (fun x => f x * (1 : M3) i j) = fun _ => 0 := by funext x; simp [h]
    rw [e]
    refine ⟨contDiff_const, fun k _ x => ?_⟩
    have : iteratedFDeriv ℝ k (fun _ : R3 => (0 : ℝ)) = 0 := iteratedFDeriv_fun_zero
    rw [this]; simpa using hf.nonneg

/-- **The normal form.** For small `v` and `P` there is a diffeomorphism `F`, equal to the identity
off the open cube, with `y ∘ F = y + v`, and `F_* (γ² · 1 + P)` is close to `γ² · 1`. The
derivatives of the inverse are bounded. -/
theorem exists_normal_form_inverse {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) {y X : R3 → R3} (hy : ContDiff ℝ ∞ y) (hX : ContDiff ℝ ∞ X)
    (hXy : ∀ x, X (y x) = x) (hyX : ∀ z, y (X z) = z) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (v : Fin 3 → R3 → ℝ) (P : R3 → M3), δ ≤ δ₀ →
      (∀ l, Small 6 δ (v l)) → (∀ l (x : R3), (∃ j, ℓ / 2 ≤ |x j|) → v l x = 0) →
      MSmall 5 δ P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
        (∀ x l, y (D.F x) l = y x l + v l x) ∧
        MSmall 5 (C * δ) (fun x => D.push (fun x => isoMat γ x + P x) x - isoMat γ x) ∧
        (∀ x, x ∉ boxSetND b3 ℓ → D.push (fun x => isoMat γ x + P x) x - isoMat γ x = 0) ∧
        ContDiff ℝ 5 D.G ∧ ∀ k, 1 ≤ k → k ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ k D.G x‖ ≤ 2 ^ k := by
  have hball := boxSetND_subset_closedBall hℓ
  have hp2 : ∀ x, γ x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hpos x).ne'
  have hg2 : ContDiff ℝ ∞ fun x => γ x ^ 2 := hγ.pow 2
  have hXl : ∀ l, ContDiff ℝ ∞ fun z => X z l := fun l =>
    (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff.comp hX
  choose c₁ hc₁ hc using fun l => small_comp_sub 6 (hXl l) hy ℓ
  obtain ⟨χ, hχ, hχc, hχ1⟩ := IsotropicSmallComposition3D.exists_cutoff ℓ
  obtain ⟨K, hK⟩ := exists_small (n := 5) (contDiff_infty.mp (hχ.mul
    (hg2.inv hp2)) 5) hχc.mul_right
  obtain ⟨K₂, hK₂⟩ := exists_small (n := 5) (contDiff_infty.mp (hχ.mul hg2) 5) hχc.mul_right
  obtain ⟨C₃, hC₃, hc₃⟩ := small_comp_sub 5 hg2 (y := id) contDiff_id ℓ
  have hK0 := hK.nonneg
  have hK20 := hK₂.nonneg
  set C₂ : ℝ := 1 + ∑ l, c₁ l + 2 ^ 5 * K
  have hs0 : 0 ≤ ∑ l, c₁ l := Finset.sum_nonneg fun l _ => hc₁ l
  have hC₂ : 1 ≤ C₂ := by simp only [C₂]; nlinarith
  set N : ℝ := (Nat.factorial 5 : ℝ) * C₂ * 2 ^ 5 with hN
  have hN0 : 0 < N := by positivity
  set C : ℝ := 1 + C₃ * N + 2 ^ 5 * (C₃ * N * 100) + 2 ^ 5 * (K₂ * (10 ^ 9 * C₂)) with hCdef
  refine ⟨C, by positivity, min 1 (min (10 ^ 7 * C₂)⁻¹ N⁻¹), by positivity,
    fun δ v P hδ hv hv0 hP hP0 => ?_⟩
  have hδ0 := (hv 0).nonneg
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have d1 : 10 ^ 7 * (C₂ * δ) ≤ 1 := by
    have : δ ≤ (10 ^ 7 * C₂)⁻¹ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc 10 ^ 7 * (C₂ * δ) = 10 ^ 7 * C₂ * δ := by ring
      _ ≤ 10 ^ 7 * C₂ * (10 ^ 7 * C₂)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have d2 : N * δ ≤ 1 := by
    have : δ ≤ N⁻¹ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc N * δ ≤ N * N⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hN0.ne'
  have hvb : ∀ l x, x ∉ Metric.closedBall (0 : R3) ℓ → v l x = 0 := fun l x hx =>
    hv0 l x (exists_le_abs_of_notMem fun h => hx (hball h))
  -- the displacement
  set v' : Fin 3 → R3 → ℝ := fun l x => X (y x + vecOf v x) l - X (y x) l
  have hv's : ∀ l, Small 6 (C₂ * δ) (v' l) := fun l => (hc l δ v hδ1 hv hvb).mono (by
    have h1 : c₁ l ≤ ∑ l, c₁ l := Finset.single_le_sum (fun i _ => hc₁ i) (Finset.mem_univ l)
    gcongr
    simp only [C₂]; nlinarith)
  have hvec0 : ∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → vecOf v x = 0 := fun x hx => by
    ext l; rw [vecOf_apply, hv0 l x hx]; rfl
  have hv'0 : ∀ l (x : R3), (∃ j, ℓ / 2 ≤ |x j|) → v' l x = 0 := fun l x hx => by
    simp only [v']; rw [hvec0 x hx, add_zero, sub_self]
  obtain ⟨D, hDF, hDK, hF6, hG6, hGb⟩ := exists_cubeDiffeo (L := ℓ) hv's
    (by norm_num [Nat.factorial]; linarith) hv'0
  have hDfix : ∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x := fun x hx => by
    have : vecOf (fun l => v' l) x = 0 := by ext l; rw [vecOf_apply, hv'0 l x hx]; rfl
    rw [hDF]; simp only; rw [this, add_zero]
  have hGfix : ∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.G x = x := fun x hx => by
    conv_lhs => rw [← hDfix x hx]
    exact D.left_inv x
  have hFX : ∀ x, D.F x = X (y x + vecOf v x) := fun x => by
    rw [hDF]; ext l
    change x l + vecOf v' x l = _
    rw [vecOf_apply]; simp only [v', hXy]; ring
  -- `P / γ²`
  set M : R3 → M3 := fun x => (γ x ^ 2)⁻¹ • P x
  have hM : MSmall 5 (C₂ * δ) M := fun i j => by
    have h := (hK.mul (hP i j)).mono (b := C₂ * δ) (by
      rw [← mul_assoc]; gcongr; simp only [C₂]; linarith)
    have e : (fun x => χ x * (γ x ^ 2)⁻¹ * P x i j) = fun x => M x i j := by
      funext x
      by_cases hx : x ∈ boxSetND b3 ℓ
      · simp [M, hχ1 x (hball hx)]
      · simp [M, hP0 x hx]
    exact e ▸ h
  have hv5 : ∀ l, Small 5 (C₂ * δ) (v' l) := fun l =>
    IsotropicSmallComposition3D.Small.of_le (hv's l) (by norm_num)
  have hE := mSmall_push D hv's hDF (hG6.of_le (by norm_num))
    (fun k h1 h2 => hGb k h1 (by omega)) hM d1
  set E : R3 → M3 := fun z => D.push (fun x => 1 + M x) z - 1
  have hE0 : ∀ z, z ∉ boxSetND b3 ℓ → E z = 0 := fun z hz => by
    ext i j
    refine eq_zero_of_le_abs hℓ (hE i j).1.continuous (fun x hx => ?_) z
      (exists_le_abs_of_notMem hz)
    have hxK : x ∉ D.K := by
      rw [hDK, mem_closedBox3_iff]; push Not; exact hx
    have h1 : E x = 0 := by
      simp only [E]
      rw [D.push_of_not_mem _ hxK]; simp [M, hP0 x (notMem_of_lt_abs hx)]
    change E x i j = 0
    rw [h1]; rfl
  -- the factor `γ² ∘ G`
  set v₂ : Fin 3 → R3 → ℝ := fun l z => -v' l (D.G z)
  have hv₂ : ∀ l, Small 5 (N * δ) (v₂ l) := fun l =>
    (((hv5 l).comp (hG6.of_le (by norm_num)) fun k h1 h2 => hGb k h1 (by omega)).neg).mono
      (le_of_eq (by simp only [N]; ring))
  have hGv : ∀ z, D.G z = z + vecOf v₂ z := fun z => by
    have h := D.right_inv z
    rw [hDF] at h
    ext l
    have h1 := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) h) l
    change D.G z l + vecOf v' (D.G z) l = z l at h1
    change D.G z l = z l + vecOf v₂ z l
    rw [vecOf_apply] at h1 ⊢
    simp only [v₂]; linarith
  have hsm := hc₃ (N * δ) v₂ d2 hv₂ fun l z hz => by
    have hz' := exists_le_abs_of_notMem fun h => hz (hball h)
    simp only [v₂]; rw [hGfix z hz', hv'0 l z hz', neg_zero]
  set s : R3 → ℝ := fun z => γ (id z + vecOf v₂ z) ^ 2 - γ (id z) ^ 2
  have hsG : ∀ z, γ (D.G z) ^ 2 = γ z ^ 2 + s z := fun z => by
    simp only [s, id, hGv z]; ring
  have hpush : ∀ z, D.push (fun x => isoMat γ x + P x) z - isoMat γ z =
      (s z) • (1 : M3) + s z • E z + (χ z * γ z ^ 2) • E z := fun z => by
    have h1 : ∀ x, isoMat γ x + P x = γ x ^ 2 • (1 + M x) := fun x => by
      simp only [isoMat, M, smul_add, smul_smul, mul_inv_cancel₀ (hp2 x), one_smul]
    have h2 : D.push (fun x => isoMat γ x + P x) z = γ (D.G z) ^ 2 • (1 + E z) := by
      simp only [h1, E, add_sub_cancel, CubeDiffeo.push_apply, pushforwardMatAt,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm]
    have h3 : (χ z * γ z ^ 2) • E z = γ z ^ 2 • E z := by
      by_cases hz : z ∈ boxSetND b3 ℓ
      · rw [hχ1 z (hball hz), one_mul]
      · rw [hE0 z hz, smul_zero, smul_zero]
    rw [h2, h3, hsG, isoMat, add_smul, smul_add, smul_add]
    abel
  have hsE0 : ∀ z, z ∉ boxSetND b3 ℓ →
      D.push (fun x => isoMat γ x + P x) z - isoMat γ z = 0 := fun z hz => by
    have h1 : s z = 0 := by
      have := hsG z
      rw [hGfix z (exists_le_abs_of_notMem hz)] at this; linarith
    rw [hpush, h1, hE0 z hz]; simp
  refine ⟨D, hDfix, fun x l => ?_, fun i j => ?_, hsE0,
    hG6.of_le (by norm_num), fun k h1 h2 => hGb k h1 (by omega)⟩
  · rw [hFX, hyX]
    change y x l + vecOf v x l = _
    rw [vecOf_apply]
  · have h1 := small_mul_one hsm i j
    have h2 := hsm.mul (hE i j)
    have h3 := hK₂.mul (hE i j)
    have e : (fun x => (D.push (fun x => isoMat γ x + P x) x - isoMat γ x) i j) =
        fun z => s z * (1 : M3) i j + s z * E z i j + χ z * γ z ^ 2 * E z i j := by
      funext z; rw [hpush]; simp
    rw [e]
    refine ((h1.add h2).add h3).mono ?_
    have q1 : 10 ^ 9 * (C₂ * δ) ≤ 100 := by linarith
    have q2 : 2 ^ 5 * (C₃ * (N * δ) * (10 ^ 9 * (C₂ * δ))) ≤ 2 ^ 5 * (C₃ * (N * δ) * 100) := by
      gcongr
    calc _ ≤ C₃ * (N * δ) + 2 ^ 5 * (C₃ * (N * δ) * 100) + 2 ^ 5 * (K₂ * (10 ^ 9 * (C₂ * δ))) := by
          gcongr
      _ ≤ C * δ := by rw [hCdef]; nlinarith

/-- **The normal form.** For small `v` and `P` there is a diffeomorphism `F`, equal to the identity
off the open cube, with `y ∘ F = y + v`, and `F_* (γ² · 1 + P)` is close to `γ² · 1`. -/
theorem exists_normal_form {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) {y X : R3 → R3} (hy : ContDiff ℝ ∞ y) (hX : ContDiff ℝ ∞ X)
    (hXy : ∀ x, X (y x) = x) (hyX : ∀ z, y (X z) = z) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (v : Fin 3 → R3 → ℝ) (P : R3 → M3), δ ≤ δ₀ →
      (∀ l, Small 6 δ (v l)) → (∀ l (x : R3), (∃ j, ℓ / 2 ≤ |x j|) → v l x = 0) →
      MSmall 5 δ P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
        (∀ x l, y (D.F x) l = y x l + v l x) ∧
        MSmall 5 (C * δ) (fun x => D.push (fun x => isoMat γ x + P x) x - isoMat γ x) ∧
        ∀ x, x ∉ boxSetND b3 ℓ → D.push (fun x => isoMat γ x + P x) x - isoMat γ x = 0 := by
  obtain ⟨C, hC, δ₀, hδ₀, h⟩ := exists_normal_form_inverse hℓ hγ hpos hy hX hXy hyX
  refine ⟨C, hC, δ₀, hδ₀, fun δ v P h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨D, e1, e2, e3, e4, -⟩ := h δ v P h1 h2 h3 h4 h5
  exact ⟨D, e1, e2, e3, e4⟩

end MathlibExt.Analysis.Scattering.IsotropicPush3D
