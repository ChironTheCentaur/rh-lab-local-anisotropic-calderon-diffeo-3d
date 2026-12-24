/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicVanishing3D
public import MathlibExt.Analysis.Scattering.IsotropicDataBound3D
public import MathlibExt.Analysis.Scattering.EllipticSmoothness3D

/-!
# The normalisation for more than three solutions

Let `y_l` be smooth functions with a smooth frame `a`, `∑ l, a k l ∂_j y_l = δ_kj` on a ball. For
three functions one can arrange `div (H ∇y_l) = 0` by a change of coordinates. For more functions
one can only arrange that small functions `w_l`, supported in the ball, satisfy

* `div ((γ² + H) ∇(y_l + w_l)) = 0`, and
* `∑ l, a k l w_l = 0` for every `k`.

This file shows that this weaker condition suffices for `IsotropicVanishing3D`.

## Main results

* `WeakPair`: the condition.
* `WeakPair.weakGauge`: `H` is in the approximate slice, with error `2 τ ‖H‖`.
* `exists_energy_le`: `∫ (|∇w_l|² + w_l²) ≤ C ∫ |H|²`.
* `exists_divDefect`: the bound of `κ · M̂` that the high frequency estimate needs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff InnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicPairing3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicVanishing3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

variable {ι : Type*} [Fintype ι]

/-- `(γ² + H) ∇w`. -/
def flux (γ : R3 → ℝ) (H : R3 → M3) (w : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  γ x ^ 2 * pd w i x + ∑ j, H x i j * pd w j x

/-- `H` and `w`, supported in the ball of radius `R` and of size `τ`, with
`div ((γ² + H) ∇(y_l + w_l)) = 0`, given that `div (γ² ∇y_l) = 0`, and `∑ l, a k l w_l = 0`. -/
structure WeakPair (R c τ : ℝ) (y : ι → R3 → ℝ) (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ)
    (H : R3 → M3) (w : ι → R3 → ℝ) : Prop where
  cont : Continuous H
  zero_off : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0
  bound : ∀ x i j, |H x i j| ≤ τ
  smooth : ∀ l, ContDiff ℝ 2 (w l)
  w_zero : ∀ l x, x ∉ Metric.closedBall (0 : R3) R → w l x = 0
  w_bound : ∀ l i x, |pd (w l) i x| ≤ τ
  frame : ∀ k x, ∑ l, a k l x * w l x = 0
  ell : ∀ x (v : Fin 3 → ℝ),
    c * ∑ i, v i ^ 2 ≤ ∑ i, (γ x ^ 2 * v i + ∑ j, H x i j * v j) * v i
  eq : ∀ l, IsWeakDivFree fun i x =>
    ((∑ j, H x i j * pd (y l) j x + flux γ H (w l) i x : ℝ) : ℂ)

/-! ### Elementary facts -/

theorem continuous_pd {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) : Continuous (pd f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_one_pd {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) : ContDiff ℝ 1 (pd f i) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem pd_zero_off {f : R3 → ℝ} {R : ℝ} (hf : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0)
    (i : Fin 3) (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) R) : pd f i x = 0 := by
  have hts : tsupport f ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun z hz => by_contra fun h => hz (hf z h)) Metric.isClosed_closedBall
  rw [pd, fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hts h)]; rfl

theorem integrable_ball {f : R3 → ℝ} {R : ℝ} (hf : Continuous f)
    (h0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall _ _) h0)

theorem setIntegral_box {f : R3 → ℝ} {R L : ℝ} (h : 2 * R < L)
    (h0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) :
    ∫ x, f x ∂(μBox3 L) = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    h0 x fun h' => hx (closedBall_subset_box h h')

theorem fderiv_ofReal_comp {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (x : R3) (i : Fin 3) :
    fderiv ℝ (fun x => (ψ x : ℂ)) x (𝐞 i) = (pd ψ i x : ℂ) := by
  have := (ofRealCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [show (fun x => (ψ x : ℂ)) = ofRealCLM ∘ ψ from rfl, this]
  rfl

theorem sum_mul_sq_le (H : M3) (v : Fin 3 → ℝ) :
    ∑ i, (∑ j, H i j * v j) ^ 2 ≤ (∑ i, ∑ j, H i j ^ 2) * ∑ j, v j ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

namespace WeakPair

variable {R c τ : ℝ} {y w : ι → R3 → ℝ} {a : Fin 3 → ι → R3 → ℝ} {γ : R3 → ℝ} {H : R3 → M3}

theorem continuous_flux (h : WeakPair R c τ y a γ H w) (hγ : Continuous γ) (l : ι) (i : Fin 3) :
    Continuous (flux γ H (w l) i) := by
  have hw := fun j => continuous_pd ((h.smooth l).of_le (by norm_num)) j
  exact ((hγ.pow 2).mul (hw i)).add (continuous_finsetSum _ fun j _ =>
    (h.cont.matrix_elem i j).mul (hw j))

theorem flux_zero (h : WeakPair R c τ y a γ H w) (l : ι) (i : Fin 3) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) R) : flux γ H (w l) i x = 0 := by
  simp [flux, h.zero_off x hx, pd_zero_off (h.w_zero l) i x hx]

/-- The equation, tested with complex functions of any support. -/
theorem test (h : WeakPair R c τ y a γ H w) (hy : ∀ l, ContDiff ℝ ∞ (y l)) (hγ : Continuous γ)
    (hR : 0 ≤ R) (l : ι) {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ∑ i, ∫ x, (∑ j, (H x i j : ℂ) * (pd (y l) j x : ℂ)) * fderiv ℝ φ x (𝐞 i) =
      -∑ i, ∫ x, (flux γ H (w l) i x : ℂ) * fderiv ℝ φ x (𝐞 i) := by
  have hyc := fun j => (contDiff_pd (hy l) j).continuous
  have hd : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have c1 : ∀ i, Continuous fun x => ∑ j, (H x i j : ℂ) * (pd (y l) j x : ℂ) := fun i =>
    continuous_finsetSum _ fun j _ => (continuous_ofReal.comp (h.cont.matrix_elem i j)).mul
      (continuous_ofReal.comp (hyc j))
  have c2 : ∀ i, Continuous fun x => (flux γ H (w l) i x : ℂ) := fun i =>
    continuous_ofReal.comp (h.continuous_flux hγ l i)
  have ic : ∀ {f : R3 → ℂ}, Continuous f → (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      Integrable f := fun hf h0 =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall _ _) h0)
  have z1 : ∀ i x, x ∉ Metric.closedBall (0 : R3) R →
      ∑ j, (H x i j : ℂ) * (pd (y l) j x : ℂ) = 0 := fun i x hx => by simp [h.zero_off x hx]
  have z2 : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → (flux γ H (w l) i x : ℂ) = 0 :=
    fun i x hx => by simp [h.flux_zero l i x hx]
  have key := div_c1_ball (R := R) (h.eq l) (fun i => by
      push_cast
      exact ic ((c1 i).add (c2 i)) fun x hx => by rw [z1 i x hx, z2 i x hx, add_zero]) hR
    (fun i x hx => by push_cast; rw [z1 i x hx, z2 i x hx, add_zero]) hφ
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  have i1 : Integrable fun x => (∑ j, (H x i j : ℂ) * (pd (y l) j x : ℂ)) * fderiv ℝ φ x (𝐞 i) :=
    ic ((c1 i).mul (hd i)) fun x hx => by rw [z1 i x hx, zero_mul]
  have i2 : Integrable fun x => (flux γ H (w l) i x : ℂ) * fderiv ℝ φ x (𝐞 i) :=
    ic ((c2 i).mul (hd i)) fun x hx => by rw [z2 i x hx, zero_mul]
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  push_cast
  ring

/-- The equation, tested with real functions of any support. -/
theorem test_real (h : WeakPair R c τ y a γ H w) (hy : ∀ l, ContDiff ℝ ∞ (y l))
    (hγ : Continuous γ) (hR : 0 ≤ R) (l : ι) {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x, ∑ i, (∑ j, H x i j * pd (y l) j x) * pd ψ i x =
      -∫ x, ∑ i, flux γ H (w l) i x * pd ψ i x := by
  have hyc := fun j => (contDiff_pd (hy l) j).continuous
  have hd := continuous_pd hψ
  have h1 := h.test hy hγ hR l (φ := fun x => (ψ x : ℂ)) (ofRealCLM.contDiff.comp hψ)
  simp only [fderiv_ofReal_comp hψ] at h1
  have i1 : ∀ i, Integrable fun x => (∑ j, H x i j * pd (y l) j x) * pd ψ i x := fun i =>
    integrable_ball (R := R) ((continuous_finsetSum _ fun j _ =>
      (h.cont.matrix_elem i j).mul (hyc j)).mul (hd i)) fun x hx => by simp [h.zero_off x hx]
  have i2 : ∀ i, Integrable fun x => flux γ H (w l) i x * pd ψ i x := fun i =>
    integrable_ball (R := R) ((h.continuous_flux hγ l i).mul (hd i)) fun x hx => by
      simp [h.flux_zero l i x hx]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  apply ofReal_injective
  push_cast
  simp only [← integral_complex_ofReal]
  push_cast
  exact h1

/-- **`H` is in the approximate slice.** -/
theorem weakGauge (h : WeakPair R c τ y a γ H w) (hy : ∀ l, ContDiff ℝ ∞ (y l))
    (hγ : Continuous γ) (hR : 0 ≤ R) {L : ℝ} (hRL : 2 * R < L) (hτ : 0 ≤ τ) :
    WeakGauge L R y a γ H (2 * τ * √(∫ x, frobSq (H x))) := fun b hb => by
  refine mem_nearSet.2 ⟨w, h.smooth, h.w_zero, h.frame, fun l ψ hψ hψc => ?_⟩
  have hyc := fun j => (contDiff_pd (hy l) j).continuous
  have hwc := fun j => continuous_pd ((h.smooth l).of_le (by norm_num)) j
  have hd := continuous_pd hψ
  have hu : ∀ i, Continuous fun x => ∑ j, H x i j * pd (w l) j x := fun i =>
    continuous_finsetSum _ fun j _ => (h.cont.matrix_elem i j).mul (hwc j)
  have hFc : Continuous fun x => frobSq (H x) := by
    unfold frobSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (h.cont.matrix_elem i j).pow 2
  have hF0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → frobSq (H x) = 0 := fun x hx => by
    simp [frobSq, h.zero_off x hx]
  -- the left side is minus the term with `H ∇w`
  have e1 : ∫ x, ∑ i, ∑ j, ofE9 (b x) i j * gradVec (y l) x j * gradVec ψ x i ∂(μBox3 L) =
      ∫ x, ∑ i, (∑ j, H x i j * pd (y l) j x) * pd ψ i x := by
    rw [← setIntegral_box (R := R) hRL fun x hx => by simp [h.zero_off x hx]]
    refine integral_congr_ae ?_
    filter_upwards [hb] with x hx
    simp only [hx, ofE9_toE9, Finset.sum_mul]
    rfl
  have e2 : ∫ x, γ x ^ 2 * ∑ i, gradVec (w l) x i * gradVec ψ x i ∂(μBox3 L) =
      (∫ x, ∑ i, flux γ H (w l) i x * pd ψ i x) -
        ∫ x, ∑ i, (∑ j, H x i j * pd (w l) j x) * pd ψ i x := by
    rw [setIntegral_box (R := R) hRL fun x hx => ?_, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [flux]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change γ x ^ 2 * (pd (w l) i x * pd ψ i x) = _
      ring
    · exact integrable_ball (R := R) (continuous_finsetSum _ fun i _ =>
        (h.continuous_flux hγ l i).mul (hd i)) fun x hx => by simp [h.flux_zero l _ x hx]
    · exact integrable_ball (R := R) (continuous_finsetSum _ fun i _ => (hu i).mul (hd i))
        fun x hx => by simp [h.zero_off x hx]
    · have : ∀ i, gradVec (w l) x i = 0 := fun i => pd_zero_off (h.w_zero l) i x hx
      simp [this]
  rw [e1, h.test_real hy hγ hR l hψ, e2, neg_add_eq_sub, sub_sub_cancel_left, abs_neg,
    ← setIntegral_box (R := R) hRL fun x hx => by simp [h.zero_off x hx]]
  refine (IsotropicDataBound3D.abs_integral_sum_le (fun i => memLp_box (hu i))
    fun i => memLp_box (hd i)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have e3 : 2 * τ * √(∫ x, frobSq (H x)) = √((2 * τ) ^ 2 * ∫ x, frobSq (H x)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e3, setIntegral_box (R := R) hRL fun x hx => by simp [h.zero_off x hx],
    ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono (integrable_ball (R := R)
    (continuous_finsetSum _ fun i _ => (hu i).pow 2) fun x hx => by simp [h.zero_off x hx])
      ((integrable_ball hFc hF0).const_mul _) fun x => ?_)
  refine (sum_mul_sq_le (H x) fun j => pd (w l) j x).trans ?_
  have h3 : ∑ j, pd (w l) j x ^ 2 ≤ (2 * τ) ^ 2 := by
    have : ∀ j, pd (w l) j x ^ 2 ≤ τ ^ 2 := fun j => sq_le_sq' (abs_le.1 (h.w_bound l j x)).1
      (abs_le.1 (h.w_bound l j x)).2
    calc _ ≤ ∑ _j : Fin 3, τ ^ 2 := Finset.sum_le_sum fun j _ => this j
      _ ≤ _ := by simp; nlinarith [sq_nonneg τ]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)

end WeakPair

/-! ### The energy estimate -/

/-- **`w` is bounded by `H`** in the energy norm. -/
theorem exists_energy_le {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) {y : ι → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ ∞ (y l)) {γ : R3 → ℝ} (hγ : Continuous γ) (a : Fin 3 → ι → R3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (H : R3 → M3) (w : ι → R3 → ℝ), WeakPair R c τ y a γ H w →
      ∀ l, ∫ x, (∑ i, pd (w l) i x ^ 2 + w l x ^ 2) ≤ C * ∫ x, frobSq (H x) := by
  have hyc := fun l j => (contDiff_pd (hy l) j).continuous
  obtain ⟨Y, hY⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun (l : ι) _ => continuous_finsetSum Finset.univ
      fun (j : Fin 3) _ => (hyc l j).pow 2).continuousOn
  set Y' := max Y 0
  have hY' : 0 ≤ Y' := le_max_right _ _
  set L := 2 * R + 1
  have hL : 0 < L := by positivity
  have hRL : 2 * R < L := by simp [L]
  refine ⟨(1 + L ^ 2 / 12) * (Y' / c ^ 2), by positivity, fun τ H w h l => ?_⟩
  have hw1 : ContDiff ℝ 1 (w l) := (h.smooth l).of_le (by norm_num)
  have hwc := fun j => continuous_pd hw1 j
  have hw0 := fun j => pd_zero_off (h.w_zero l) j
  have hFc : Continuous fun x => frobSq (H x) := by
    unfold frobSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (h.cont.matrix_elem i j).pow 2
  have iF : Integrable fun x => frobSq (H x) := integrable_ball (R := R) hFc fun x hx => by
    simp [frobSq, h.zero_off x hx]
  have iD : Integrable fun x => ∑ i, pd (w l) i x ^ 2 := integrable_ball (R := R)
    (continuous_finsetSum _ fun i _ => (hwc i).pow 2) fun x hx => by simp [hw0 _ x hx]
  have iW : Integrable fun x => w l x ^ 2 := integrable_ball (R := R)
    ((h.smooth l).continuous.pow 2) fun x hx => by simp [h.w_zero l x hx]
  -- the gradient
  have h1 := h.test_real hy hγ hR l hw1
  have h2 : c * ∫ x, ∑ i, pd (w l) i x ^ 2 ≤ ∫ x, ∑ i, flux γ H (w l) i x * pd (w l) i x := by
    rw [← integral_const_mul]
    exact integral_mono (iD.const_mul c) (integrable_ball (R := R) (continuous_finsetSum _
      fun i _ => (h.continuous_flux hγ l i).mul (hwc i)) fun x hx => by simp [hw0 _ x hx])
        fun x => h.ell x fun i => pd (w l) i x
  have h3 : -∫ x, ∑ i, (∑ j, H x i j * pd (y l) j x) * pd (w l) i x ≤
      c / 2 * (∫ x, ∑ i, pd (w l) i x ^ 2) + Y' / (2 * c) * ∫ x, frobSq (H x) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iD.const_mul _) (iF.const_mul _)]
    refine integral_mono (integrable_ball (R := R) (continuous_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => (h.cont.matrix_elem i j).mul (hyc l j)).mul (hwc i))
        fun x hx => by simp [hw0 _ x hx]).neg ((iD.const_mul _).add (iF.const_mul _)) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have h4 := sum_mul_sq_le (H x) fun j => pd (y l) j x
      have h5 : ∑ j, pd (y l) j x ^ 2 ≤ Y' :=
        (Finset.single_le_sum (f := fun l => ∑ j, pd (y l) j x ^ 2) (fun l _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ l)).trans
            (((Real.le_norm_self _).trans (hY x hx)).trans (le_max_left _ _))
      have h6 : 0 ≤ ∑ i, ∑ j, H x i j ^ 2 := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h7 := h4.trans (mul_le_mul_of_nonneg_left h5 h6)
      set p : Fin 3 → ℝ := fun i => ∑ j, H x i j * pd (y l) j x
      have h8 : ∀ i, -(p i * pd (w l) i x) ≤ c / 2 * pd (w l) i x ^ 2 + p i ^ 2 / (2 * c) :=
        fun i => by
          have : c / 2 * pd (w l) i x ^ 2 + p i ^ 2 / (2 * c) + p i * pd (w l) i x =
              (c * pd (w l) i x + p i) ^ 2 / (2 * c) := by field_simp; ring
          have h9 : 0 ≤ (c * pd (w l) i x + p i) ^ 2 / (2 * c) := by positivity
          linarith
      calc -∑ i, p i * pd (w l) i x ≤ ∑ i, (c / 2 * pd (w l) i x ^ 2 + p i ^ 2 / (2 * c)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ => h8 i
        _ = c / 2 * ∑ i, pd (w l) i x ^ 2 + (∑ i, p i ^ 2) / (2 * c) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
        _ ≤ c / 2 * ∑ i, pd (w l) i x ^ 2 + (∑ i, ∑ j, H x i j ^ 2) * Y' / (2 * c) := by gcongr
        _ = _ := by simp only [frobSq]; ring
    · simp [hw0 _ x hx, h.zero_off x hx, frobSq]
  have h4 : ∫ x, ∑ i, pd (w l) i x ^ 2 ≤ Y' / c ^ 2 * ∫ x, frobSq (H x) := by
    have h5 : c / 2 * ∫ x, ∑ i, pd (w l) i x ^ 2 ≤ Y' / (2 * c) * ∫ x, frobSq (H x) := by
      linarith
    calc _ = 2 / c * (c / 2 * ∫ x, ∑ i, pd (w l) i x ^ 2) := by field_simp
      _ ≤ 2 / c * (Y' / (2 * c) * ∫ x, frobSq (H x)) := by gcongr
      _ = _ := by field_simp
  -- Poincaré
  have h5 : ∫ x, w l x ^ 2 ≤ L ^ 2 / 12 * ∫ x, ∑ i, pd (w l) i x ^ 2 := by
    have hzero : ∀ (j : Fin 3) (t : ℝ) (z : Fin 2 → ℝ), L / 2 ≤ |t| →
        w l (BoxGreensAlessandriniDtN.boxPoint b3 j t z) = 0 := fun j t z ht => by
      refine h.w_zero l _ fun hx => ?_
      have h6 := (PiLp.norm_apply_le _ j).trans (mem_closedBall_zero_iff.1 hx)
      rw [← InteriorGradientL4DtN3D.inner_b3, BoxGreensAlessandriniDtN.boxPoint_inner_same,
        Real.norm_eq_abs] at h6
      linarith
    have h7 := CalderonLiouvilleEIT.box_poincare_ineq_ND b3 hL (h.smooth l) fun j z _ =>
      ⟨hzero j _ z (le_abs_self _), hzero j _ z (by rw [neg_div, abs_neg]; exact le_abs_self _)⟩
    have e : ∀ x (j : Fin 3), fderiv ℝ (w l) x (b3 j) = pd (w l) j x := fun x j => by
      simp [pd, b3]
    simp only [e] at h7
    have e1 := setIntegral_box (f := fun x => w l x ^ 2) hRL fun x hx => by
      simp [h.w_zero l x hx]
    have e2 := setIntegral_box (f := fun x => ∑ i, pd (w l) i x ^ 2) hRL fun x hx => by
      simp [hw0 _ x hx]
    rw [← e1, ← e2]
    refine h7.trans (le_of_eq ?_)
    norm_num
  rw [integral_add iD iW]
  calc _ ≤ (1 + L ^ 2 / 12) * ∫ x, ∑ i, pd (w l) i x ^ 2 := by linarith
    _ ≤ (1 + L ^ 2 / 12) * (Y' / c ^ 2 * ∫ x, frobSq (H x)) := by gcongr
    _ = _ := by ring

/-! ### The transform of `div (H ∇y_l)` -/

/-- `a γ⁻²`. -/
def wt (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ) (j : Fin 3) (l : ι) (x : R3) : ℝ :=
  a j l x * (γ x ^ 2)⁻¹

/-- The part of order zero. -/
def lowPart (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ) (H : R3 → M3) (w : ι → R3 → ℝ) (j i : Fin 3)
    (x : R3) : ℝ :=
  ∑ l, (flux γ H (w l) i x * pd (wt a γ j l) i x +
    (pd (w l) i x * pd (a j l) i x + w l x * pd (pd (a j l) i) i x))

/-- The part of order one, which is quadratic. -/
def highPart (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ) (H : R3 → M3) (w : ι → R3 → ℝ) (j i : Fin 3)
    (x : R3) : ℝ :=
  ∑ l, (∑ k, H x i k * pd (w l) k x) * wt a γ j l x

omit [Fintype ι] in
theorem contDiff_wt {a : Fin 3 → ι → R3 → ℝ} {γ : R3 → ℝ} (ha : ∀ j l, ContDiff ℝ ∞ (a j l))
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (j : Fin 3) (l : ι) : ContDiff ℝ ∞ (wt a γ j l) :=
  (ha j l).mul ((hγ.pow 2).inv fun x => (pow_pos (hpos x) 2).ne')

theorem pd_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pd (fun x => f x * g x) i x = pd f i x * g x + f x * pd g i x := by
  simp only [pd]
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem pd_sum {f : ι → R3 → ℝ} {x : R3} (hf : ∀ l, DifferentiableAt ℝ (f l) x) (i : Fin 3) :
    pd (fun x => ∑ l, f l x) i x = ∑ l, pd (f l) i x := by
  simp only [pd]
  rw [fderiv_fun_sum fun l _ => hf l]
  simp

theorem hat_add {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (κ : R3) :
    hat (fun x => f x + g x) κ = hat f κ + hat g κ := by
  have hb : ∀ {f : R3 → ℂ}, Integrable f → Integrable fun x => f x * ew (cvec 0 (-κ)) x :=
    fun hf => hf.mul_bdd (c := 1) (contDiff_ew _).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_ew_imag _ x).le)
  simp only [hat, add_mul]
  exact integral_add (hb hf) (hb hg)

theorem hat_mul_pd {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 3)
    (κ : R3) : hat (fun x => (pd f i x : ℂ)) κ = -((κ i : ℂ) * I) * hat (fun x => (f x : ℂ)) κ := by
  have h := EllipticSmoothness3D.hat_dd (f := fun x => (f x : ℂ)) (ofRealCLM.contDiff.comp hf)
    (hc.comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero) i κ
  have e : EllipticSmoothness3D.dd i (fun x => (f x : ℂ)) = fun x => (pd f i x : ℂ) :=
    funext fun x => fderiv_ofReal_comp hf x i
  rw [e] at h
  rw [h]
  simp [cvec]

section Transform

variable {R c τ : ℝ} {y w : ι → R3 → ℝ} {a : Fin 3 → ι → R3 → ℝ} {γ : R3 → ℝ} {H : R3 → M3}

theorem continuous_lowPart (h : WeakPair R c τ y a γ H w) (ha : ∀ j l, ContDiff ℝ ∞ (a j l))
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (j i : Fin 3) :
    Continuous (lowPart a γ H w j i) :=
  continuous_finsetSum _ fun l _ => ((h.continuous_flux hγ.continuous l i).mul
    (contDiff_pd (contDiff_wt ha hγ hpos j l) i).continuous).add
      (((continuous_pd ((h.smooth l).of_le (by norm_num)) i).mul
        (contDiff_pd (ha j l) i).continuous).add ((h.smooth l).continuous.mul
          (contDiff_pd (contDiff_pd (ha j l) i) i).continuous))

theorem continuous_highPart (h : WeakPair R c τ y a γ H w) (ha : ∀ j l, ContDiff ℝ ∞ (a j l))
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (j i : Fin 3) :
    Continuous (highPart a γ H w j i) :=
  continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun k _ =>
    (h.cont.matrix_elem i k).mul (continuous_pd ((h.smooth l).of_le (by norm_num)) k)).mul
      (contDiff_wt ha hγ hpos j l).continuous

theorem lowPart_zero (h : WeakPair R c τ y a γ H w) (j i : Fin 3) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) R) : lowPart a γ H w j i x = 0 := by
  simp [lowPart, h.flux_zero _ i x hx, pd_zero_off (h.w_zero _) i x hx, h.w_zero _ x hx]

theorem highPart_zero (h : WeakPair R c τ y a γ H w) (j i : Fin 3) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) R) : highPart a γ H w j i x = 0 := by
  simp [highPart, h.zero_off x hx]

theorem integrable_ofReal {f : R3 → ℝ} (hf : Continuous f)
    (h0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : Integrable fun x => (f x : ℂ) :=
  (integrable_ball hf h0).ofReal

/-- The transform of `div (H ∇y_l)`, tested with the frame, has no term that is linear in `w` with
a factor `κ`: this is where the condition `∑ a k l w_l = 0` enters. -/
theorem divRem_eq (h : WeakPair R c τ y a γ H w) (hy : ∀ l, ContDiff ℝ ∞ (y l))
    (ha : ∀ j l, ContDiff ℝ ∞ (a j l)) (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (hR : 0 ≤ R)
    (κ : R3) (j : Fin 3) : divRem y a γ H κ j =
      -∑ i, (hat (fun x => (lowPart a γ H w j i x : ℂ)) κ +
        (κ i : ℂ) * I * hat (fun x => (highPart a γ H w j i x : ℂ)) κ) := by
  set osc : R3 → ℂ := ew (cvec 0 (-κ))
  have cosc : ContDiff ℝ ∞ osc := contDiff_ew _
  have cρ := contDiff_wt ha hγ hpos
  have hw1 : ∀ l, ContDiff ℝ 1 (w l) := fun l => (h.smooth l).of_le (by norm_num)
  have h1 : divRem y a γ H κ j = -∑ l, ∑ i, ∫ x, (flux γ H (w l) i x : ℂ) *
      fderiv ℝ (fun z => (wt a γ j l z : ℂ) * osc z) x (𝐞 i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => h.test hy hγ.continuous hR l
      ((contDiff_ofReal_mul (cρ j l) cosc).of_le (by simp))
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the function `p = ∑ w_l ∂_i a_l`
  set p : R3 → ℝ := fun x => ∑ l, w l x * pd (a j l) i x
  have cp : ContDiff ℝ 1 p := ContDiff.sum fun l _ =>
    (hw1 l).mul ((contDiff_pd (ha j l) i).of_le (by simp))
  have hp0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → p x = 0 := fun x hx => by
    simp [p, h.w_zero _ x hx]
  have hpd : ∀ x, pd p i x = ∑ l, (pd (w l) i x * pd (a j l) i x +
      w l x * pd (pd (a j l) i) i x) := fun x => by
    have d1 := fun l => (hw1 l).differentiable (by simp) x
    have d2 := fun l => (contDiff_pd (ha j l) i).differentiable (by simp) x
    rw [pd_sum (fun l => (d1 l).fun_mul (d2 l)) i]
    exact Finset.sum_congr rfl fun l _ => pd_mul (d1 l) (d2 l) i
  have hframe : ∀ x, ∑ l, a j l x * pd (w l) i x = -p x := fun x => by
    have d1 := fun l => (hw1 l).differentiable (by simp) x
    have d2 := fun l => (ha j l).differentiable (by simp) x
    have h2 : pd (fun x => ∑ l, a j l x * w l x) i x = 0 := by
      rw [show (fun x => ∑ l, a j l x * w l x) = fun _ => 0 from funext (h.frame j)]
      simp [pd]
    rw [pd_sum (fun l => (d2 l).fun_mul (d1 l)) i] at h2
    simp only [pd_mul (d2 _) (d1 _), Finset.sum_add_distrib] at h2
    simp only [p, mul_comm (w _ x)]
    linarith
  set g : R3 → ℝ := fun x => ∑ l, flux γ H (w l) i x * pd (wt a γ j l) i x
  have cfl := fun l => h.continuous_flux hγ.continuous l i
  have cg : Continuous g := continuous_finsetSum _ fun l _ =>
    (cfl l).mul (contDiff_pd (cρ j l) i).continuous
  have hg0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0 := fun x hx => by
    simp [g, h.flux_zero _ i x hx]
  have cpd := continuous_pd cp i
  have hpd0 := pd_zero_off hp0 i
  have cQ := continuous_highPart h ha hγ hpos j i
  have hQ0 := highPart_zero h j i
  have e1 : hat (fun x => (lowPart a γ H w j i x : ℂ)) κ =
      hat (fun x => (g x : ℂ)) κ + hat (fun x => (pd p i x : ℂ)) κ := by
    rw [← hat_add (integrable_ofReal cg hg0) (integrable_ofReal cpd hpd0)]
    congr 1
    funext x
    rw [hpd, lowPart, Finset.sum_add_distrib]
    simp only [g]
    push_cast; rfl
  have hosc : ∀ {f : R3 → ℝ}, Continuous f → (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      Integrable fun x => (f x : ℂ) * osc x := fun hf h0 =>
    (integrable_ofReal hf h0).mul_bdd (c := 1) cosc.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_ew_imag _ x).le)
  have ifl : ∀ l, Integrable fun x => (flux γ H (w l) i x : ℂ) *
      fderiv ℝ (fun z => (wt a γ j l z : ℂ) * osc z) x (𝐞 i) := fun l =>
    ((continuous_ofReal.comp (cfl l)).mul (((contDiff_ofReal_mul (cρ j l) cosc).continuous_fderiv
      (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
          simp [h.flux_zero l i x hx])
  have hc := HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) hp0
  rw [e1, hat_mul_pd cp hc, ← integral_finsetSum _ fun l _ => ifl l]
  have hpt : ∀ x, ∑ l, (flux γ H (w l) i x : ℂ) *
      fderiv ℝ (fun z => (wt a γ j l z : ℂ) * osc z) x (𝐞 i) = (g x : ℂ) * osc x +
        ((κ i : ℂ) * I * ((highPart a γ H w j i x : ℂ) * osc x) -
          (κ i : ℂ) * I * ((p x : ℂ) * osc x)) := fun x => by
    have h2 : ∑ l, flux γ H (w l) i x * wt a γ j l x = highPart a γ H w j i x - p x := by
      rw [sub_eq_add_neg, ← hframe, highPart, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := (hpos x).ne'
      simp only [flux, wt]
      field_simp
      ring
    have h3 := congrArg ((↑) : ℝ → ℂ) h2
    push_cast at h3
    simp only [fderiv_ofReal_mul (cρ j _) cosc, osc, IsotropicHighFrequency3D.fderiv_ew_neg]
    rw [← mul_sub, ← sub_mul, ← h3]
    simp only [g]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [hpt]
  have j1 := (hosc cQ hQ0).const_mul ((κ i : ℂ) * I)
  have j2 := (hosc cp.continuous hp0).const_mul ((κ i : ℂ) * I)
  have j3 : Integrable fun x => (κ i : ℂ) * I * ((highPart a γ H w j i x : ℂ) * osc x) -
      (κ i : ℂ) * I * ((p x : ℂ) * osc x) := j1.sub j2
  rw [integral_add (hosc cg hg0) j3, integral_sub j1 j2,
    integral_const_mul, integral_const_mul]
  simp only [hat]
  ring

end Transform

/-! ### The remainder in the frequency estimate -/

/-- Cauchy–Schwarz for two sums. -/
theorem sq_sum_add_le (c u : ι → Fin 3 → ℝ) (d v : ι → ℝ) :
    (∑ l, (∑ k, c l k * u l k + d l * v l)) ^ 2 ≤
      (∑ l, (∑ k, c l k ^ 2 + d l ^ 2)) * ∑ l, (∑ k, u l k ^ 2 + v l ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × Option (Fin 3)))
    (fun p => p.2.elim (d p.1) (c p.1)) fun p => p.2.elim (v p.1) (u p.1)
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Option.elim] at h
  simpa only [add_comm (_ * _) (∑ k, _), add_comm (_ ^ 2) (∑ k, _)] using h

/-- A bound for the coefficients. -/
def coeffSq (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j, ∑ i, ∑ l, (9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) +
    pd (pd (a j l) i) i x ^ 2 + 3 * Fintype.card ι * wt a γ j l x ^ 2)

theorem le_coeffSq (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ) (x : R3) (j i : Fin 3) :
    ∑ l, (9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) +
      pd (pd (a j l) i) i x ^ 2 + 3 * Fintype.card ι * wt a γ j l x ^ 2) ≤ coeffSq a γ x := by
  have h0 : ∀ j i, 0 ≤ ∑ l, (9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) +
      pd (pd (a j l) i) i x ^ 2 + 3 * Fintype.card ι * wt a γ j l x ^ 2) := fun j i =>
    Finset.sum_nonneg fun l _ => by positivity
  exact (Finset.single_le_sum (f := fun i => ∑ l, (9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 +
    pd (a j l) i x ^ 2) + pd (pd (a j l) i) i x ^ 2 + 3 * Fintype.card ι * wt a γ j l x ^ 2))
      (fun i _ => h0 j i) (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, ∑ l,
        (9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) +
          pd (pd (a j l) i) i x ^ 2 + 3 * Fintype.card ι * wt a γ j l x ^ 2))
            (fun j _ => Finset.sum_nonneg fun i _ => h0 j i) (Finset.mem_univ j))

section Pointwise

variable {R c τ : ℝ} {y w : ι → R3 → ℝ} {a : Fin 3 → ι → R3 → ℝ} {γ : R3 → ℝ} {H : R3 → M3}

theorem lowPart_sq_le (h : WeakPair R c τ y a γ H w) (hτ : τ ≤ 1) (j i : Fin 3) (x : R3) :
    lowPart a γ H w j i x ^ 2 ≤
      coeffSq a γ x * ∑ l, (∑ k, pd (w l) k x ^ 2 + w l x ^ 2) := by
  have hH : ∀ k, H x i k ^ 2 ≤ 1 := fun k => by
    have := (h.bound x i k).trans hτ
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  set C : ι → Fin 3 → ℝ := fun l k => (if k = i then γ x ^ 2 * pd (wt a γ j l) i x else 0) +
    H x i k * pd (wt a γ j l) i x + if k = i then pd (a j l) i x else 0
  have e : lowPart a γ H w j i x = ∑ l, (∑ k, C l k * pd (w l) k x +
      pd (pd (a j l) i) i x * w l x) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [C, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, flux, Finset.sum_mul]
    have : ∀ k, H x i k * pd (wt a γ j l) i x * pd (w l) k x =
        H x i k * pd (w l) k x * pd (wt a γ j l) i x := fun k => by ring
    simp only [this]
    ring
  rw [e]
  refine (sq_sum_add_le C _ _ _).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => by positivity))
  refine (Finset.sum_le_sum fun l _ => ?_).trans (le_coeffSq a γ x j i)
  have h1 : ∀ k, C l k ^ 2 ≤
      3 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) := fun k => by
    have h2 : ∀ p q r : ℝ, (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
      nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
    refine (h2 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h3 : (H x i k * pd (wt a γ j l) i x) ^ 2 ≤ pd (wt a γ j l) i x ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (hH k)
    have h4 : 0 ≤ γ x ^ 4 * pd (wt a γ j l) i x ^ 2 := by positivity
    split_ifs
    · nlinarith
    · nlinarith [sq_nonneg (pd (a j l) i x)]
  have h2 : ∑ k, C l k ^ 2 ≤
      9 * ((γ x ^ 4 + 1) * pd (wt a γ j l) i x ^ 2 + pd (a j l) i x ^ 2) :=
    (Finset.sum_le_sum fun k _ => h1 k).trans_eq (by simp; ring)
  have h3 : 0 ≤ 3 * (Fintype.card ι : ℝ) * wt a γ j l x ^ 2 := by positivity
  linarith

theorem highPart_sq_le (h : WeakPair R c τ y a γ H w) (j i : Fin 3) (x : R3) :
    highPart a γ H w j i x ^ 2 ≤ coeffSq a γ x * (τ ^ 2 * frobSq (H x)) := by
  have h1 : ∀ l, (∑ k, H x i k * pd (w l) k x) ^ 2 ≤ frobSq (H x) * (3 * τ ^ 2) := fun l => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by unfold frobSq; positivity))
    · exact Finset.single_le_sum (f := fun i => ∑ k, H x i k ^ 2)
        (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    · calc _ ≤ ∑ _k : Fin 3, τ ^ 2 := Finset.sum_le_sum fun k _ =>
            sq_le_sq' (abs_le.1 (h.w_bound l k x)).1 (abs_le.1 (h.w_bound l k x)).2
        _ = _ := by simp
  have hF : 0 ≤ frobSq (H x) := by unfold frobSq; positivity
  calc highPart a γ H w j i x ^ 2 ≤ (∑ l, (∑ k, H x i k * pd (w l) k x) ^ 2) *
        ∑ l, wt a γ j l x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ _l : ι, frobSq (H x) * (3 * τ ^ 2)) * ∑ l, wt a γ j l x ^ 2 := by
        gcongr with l; exact h1 l
    _ = (∑ l, 3 * Fintype.card ι * wt a γ j l x ^ 2) * (τ ^ 2 * frobSq (H x)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        gcongr
        exact (Finset.sum_le_sum fun l _ => le_add_of_nonneg_left (by positivity)).trans
          (le_coeffSq a γ x j i)

end Pointwise

theorem integrable_sq_hat {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable fun κ => ‖hat f κ‖ ^ 2 := by
  have h0 : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
  refine ((integrable_comp_smul_iff volume _ h0).2
    (FourierPlancherelL1L2.memLp_two_fourier hf1 hf2).norm.integrable_sq).congr
      (Eventually.of_forall fun κ => ?_)
  simp only [hat_eq_fourier]

/-- **The bound of `κ · M̂` under the weaker normalisation.** -/
theorem exists_divDefect {R R' c : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hc : 0 < c) {y : ι → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ ∞ (y l)) {a : Fin 3 → ι → R3 → ℝ} (ha : IsFrame y R a) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ E : (Fin 3 → ℤ) → ℝ, (∀ k, 0 ≤ E k) ∧ Summable E ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (τ : ℝ) (H : R3 → M3) (w : ι → R3 → ℝ), 0 ≤ τ → τ ≤ 1 → WeakPair R c τ y a γ H w →
        ∃ N : R3 → ℝ,
          DivDefect (1 / (2 * R')) E Λ (τ ^ 2) (divSq γ H) (∫ x, frobSq (H x)) N := by
  obtain ⟨E, hE0, hE, hdiv⟩ := exists_div_bound_rem hy hR hRR (L := 2 * R') le_rfl ha hγ hpos
  obtain ⟨C, hC, hen⟩ := exists_energy_le hR hc hy hγ.continuous a
  have cρ := contDiff_wt ha.1 hγ hpos
  have cB : Continuous (coeffSq a γ) := by
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun l _ => ?_
    have h1 := (contDiff_pd (cρ j l) i).continuous
    have h2 := (contDiff_pd (ha.1 j l) i).continuous
    have h3 := (contDiff_pd (contDiff_pd (ha.1 j l) i) i).continuous
    have h4 := (cρ j l).continuous
    have h5 := hγ.continuous
    fun_prop
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn cB.continuousOn
  set B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBx : ∀ x ∈ Metric.closedBall (0 : R3) R, coeffSq a γ x ≤ B := fun x hx =>
    ((Real.le_norm_self _).trans (hB₀ x hx)).trans (le_max_left _ _)
  set T : ℝ := (2 * Real.pi) ^ 3
  have hT : 0 < T := by positivity
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨E, hE0, hE, 162 * T * (B * (n * C) + B), by positivity, fun τ H w hτ hτ1 h => ?_⟩
  set G : Fin 3 → Fin 3 → R3 → ℂ := fun j i => hat fun x => (lowPart a γ H w j i x : ℂ)
  set Q : Fin 3 → Fin 3 → R3 → ℂ := fun j i => hat fun x => (highPart a γ H w j i x : ℂ)
  set X := ∫ x, frobSq (H x)
  have hF0 : ∀ x, 0 ≤ frobSq (H x) := fun x => by unfold frobSq; positivity
  have hX : 0 ≤ X := integral_nonneg hF0
  have hFc : Continuous fun x => frobSq (H x) := by
    unfold frobSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (h.cont.matrix_elem i j).pow 2
  have iF : Integrable fun x => frobSq (H x) := integrable_ball (R := R) hFc fun x hx => by
    simp [frobSq, h.zero_off x hx]
  -- Plancherel
  have hl2 : ∀ {f : R3 → ℝ}, Continuous f → (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      Integrable (fun κ => ‖hat (fun x => (f x : ℂ)) κ‖ ^ 2) ∧
        ∫ κ, ‖hat (fun x => (f x : ℂ)) κ‖ ^ 2 = T * ∫ x, f x ^ 2 := fun {f} hf h0 => by
    have h1 : Integrable fun x => (f x : ℂ) := integrable_ofReal hf h0
    have h2 : MemLp (fun x => (f x : ℂ)) 2 :=
      (continuous_ofReal.comp hf).memLp_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [h0 x hx])
    refine ⟨integrable_sq_hat h1 h2, (integral_norm_sq_hat h1 h2).trans ?_⟩
    simp [T]
  have cG := continuous_lowPart h ha.1 hγ hpos
  have cQ := continuous_highPart h ha.1 hγ hpos
  have hG := fun j i => hl2 (cG j i) (lowPart_zero h j i)
  have hQ := fun j i => hl2 (cQ j i) (highPart_zero h j i)
  have hw1 : ∀ l, ContDiff ℝ 1 (w l) := fun l => (h.smooth l).of_le (by norm_num)
  have iS : ∀ l, Integrable fun x => ∑ k, pd (w l) k x ^ 2 + w l x ^ 2 := fun l =>
    integrable_ball (R := R) ((continuous_finsetSum _ fun k _ =>
      (continuous_pd (hw1 l) k).pow 2).add ((hw1 l).continuous.pow 2)) fun x hx => by
        simp [pd_zero_off (h.w_zero l) _ x hx, h.w_zero l x hx]
  have hG2 : ∀ j i, ∫ x, lowPart a γ H w j i x ^ 2 ≤ B * (n * C) * X := fun j i => by
    calc _ ≤ ∫ x, B * ∑ l, (∑ k, pd (w l) k x ^ 2 + w l x ^ 2) := by
          refine integral_mono (integrable_ball (R := R) ((cG j i).pow 2) fun x hx => by
            simp [lowPart_zero h j i x hx]) ((integrable_finsetSum _ fun l _ => iS l).const_mul B)
              fun x => ?_
          have h0 : 0 ≤ ∑ l, (∑ k, pd (w l) k x ^ 2 + w l x ^ 2) :=
            Finset.sum_nonneg fun _ _ => by positivity
          by_cases hx : x ∈ Metric.closedBall (0 : R3) R
          · exact (lowPart_sq_le h hτ1 j i x).trans (mul_le_mul_of_nonneg_right (hBx x hx) h0)
          · simp only [lowPart_zero h j i x hx]
            rw [zero_pow two_ne_zero]; exact mul_nonneg hB h0
      _ = B * ∑ l, ∫ x, (∑ k, pd (w l) k x ^ 2 + w l x ^ 2) := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ => iS l]
      _ ≤ B * ∑ _l : ι, C * X := by gcongr with l; exact hen τ H w h l
      _ = _ := by simp [n]; ring
  have hQ2 : ∀ j i, ∫ x, highPart a γ H w j i x ^ 2 ≤ B * τ ^ 2 * X := fun j i => by
    calc _ ≤ ∫ x, B * (τ ^ 2 * frobSq (H x)) := by
          refine integral_mono (integrable_ball (R := R) ((cQ j i).pow 2) fun x hx => by
            simp [highPart_zero h j i x hx]) ((iF.const_mul _).const_mul B) fun x => ?_
          have h0 : 0 ≤ τ ^ 2 * frobSq (H x) := mul_nonneg (sq_nonneg _) (hF0 x)
          by_cases hx : x ∈ Metric.closedBall (0 : R3) R
          · exact (highPart_sq_le h j i x).trans (mul_le_mul_of_nonneg_right (hBx x hx) h0)
          · simp only [highPart_zero h j i x hx]
            rw [zero_pow two_ne_zero]; exact mul_nonneg hB h0
      _ = _ := by rw [integral_const_mul, integral_const_mul]; ring
  -- the remainder
  set N : R3 → ℝ := fun κ => ∑ j, ∑ i, (‖G j i κ‖ + ‖κ‖ * ‖Q j i κ‖)
  have hN0 : ∀ κ, 0 ≤ N κ := fun κ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
    positivity
  have hNc : Continuous N := by
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
    exact (continuous_hat (integrable_ofReal (cG j i) (lowPart_zero h j i))).norm.add
      (continuous_norm.mul (continuous_hat (integrable_ofReal (cQ j i) (highPart_zero h j i))).norm)
  have hmaj : ∀ K : ℝ, 1 ≤ K → ∀ κ : R3, K ≤ ‖κ‖ → (N κ / ‖κ‖) ^ 2 ≤
      18 * ∑ j, ∑ i, (K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2) := fun K hK κ hκ => by
    have hκ0 : 0 < ‖κ‖ := by linarith
    have h1 : N κ / ‖κ‖ = ∑ j, ∑ i, (‖κ‖⁻¹ * ‖G j i κ‖ + ‖Q j i κ‖) := by
      simp only [N, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h2 : ∀ j i, (‖κ‖⁻¹ * ‖G j i κ‖ + ‖Q j i κ‖) ^ 2 ≤
        2 * (K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2) := fun j i => by
      have h3 : ‖κ‖⁻¹ ^ 2 ≤ K⁻¹ := by
        have h4 : ‖κ‖⁻¹ ≤ K⁻¹ := inv_anti₀ (by linarith) hκ
        have h5 : ‖κ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h6 : 0 < ‖κ‖⁻¹ := inv_pos.2 hκ0
        nlinarith
      have h4 : (‖κ‖⁻¹ * ‖G j i κ‖) ^ 2 ≤ K⁻¹ * ‖G j i κ‖ ^ 2 := by
        rw [mul_pow]; gcongr
      nlinarith [sq_nonneg (‖κ‖⁻¹ * ‖G j i κ‖ - ‖Q j i κ‖)]
    rw [h1, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))).trans ?_
    calc _ ≤ (9 : ℝ) * ∑ p : Fin 3 × Fin 3, 2 * (K⁻¹ * ‖G p.1 p.2 κ‖ ^ 2 + ‖Q p.1 p.2 κ‖ ^ 2) := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          norm_num
          exact Finset.sum_le_sum fun p _ => h2 p.1 p.2
      _ = _ := by rw [← Finset.mul_sum]; ring
  have iT : ∀ K : ℝ, Integrable fun κ => 18 * ∑ j, ∑ i, (K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2) :=
    fun K => (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      ((hG j i).1.const_mul _).add (hQ j i).1).const_mul _
  have hms : ∀ K : ℝ, MeasurableSet {κ : R3 | K ≤ ‖κ‖} := fun K =>
    measurableSet_le measurable_const measurable_norm
  have hint : ∀ K : ℝ, 1 ≤ K → IntegrableOn (fun κ => (N κ / ‖κ‖) ^ 2) {κ : R3 | K ≤ ‖κ‖} :=
    fun K hK => (iT K).integrableOn.mono' ((hNc.measurable.div measurable_norm).pow_const
      2).aestronglyMeasurable ((ae_restrict_iff' (hms K)).2 (Eventually.of_forall fun κ hκ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hmaj K hK κ hκ))
  refine ⟨N, hN0, fun κ j => ?_, hint, fun K hK => ?_⟩
  · have hFb : ∀ x, frobSq (H x) ≤ (3 * τ) ^ 2 := fun x => by
      calc frobSq (H x) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, τ ^ 2 := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.1 (h.bound x i j)).1
              (abs_le.1 (h.bound x i j)).2
        _ = _ := by simp; ring
    refine (hdiv H _ (fun i j => (h.cont.matrix_elem i j).measurable) h.zero_off hFb κ j).trans
      (add_le_add le_rfl ?_)
    rw [divRem_eq h hy ha.1 hγ hpos hR, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Finset.single_le_sum
      (f := fun j => ∑ i, (‖G j i κ‖ + ‖κ‖ * ‖Q j i κ‖)) (fun j _ => Finset.sum_nonneg fun i _ => by
        positivity) (Finset.mem_univ j))
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le κ i) (norm_nonneg _)
  · have hK0 : 0 < K := by linarith
    calc _ ≤ ∫ κ in {κ : R3 | K ≤ ‖κ‖},
          18 * ∑ j, ∑ i, (K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2) :=
          setIntegral_mono_on (hint K hK) (iT K).integrableOn (hms K) fun κ hκ => hmaj K hK κ hκ
      _ ≤ ∫ κ, 18 * ∑ j, ∑ i, (K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2) :=
          setIntegral_le_integral (iT K) (Eventually.of_forall fun κ => by
            have := inv_pos.2 hK0
            exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
              Finset.sum_nonneg fun i _ => by positivity))
      _ = 18 * ∑ j, ∑ i, (K⁻¹ * (T * ∫ x, lowPart a γ H w j i x ^ 2) +
            T * ∫ x, highPart a γ H w j i x ^ 2) := by
          have i1 : ∀ j i, Integrable fun κ => K⁻¹ * ‖G j i κ‖ ^ 2 + ‖Q j i κ‖ ^ 2 := fun j i =>
            ((hG j i).1.const_mul _).add (hQ j i).1
          rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _
            fun i _ => i1 j i]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun i _ => i1 j i]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add ((hG j i).1.const_mul _) (hQ j i).1, integral_const_mul, (hG j i).2,
            (hQ j i).2]
      _ ≤ 18 * ∑ _j : Fin 3, ∑ _i : Fin 3, (K⁻¹ * (T * (B * (n * C) * X)) +
            T * (B * τ ^ 2 * X)) := by
          gcongr with j _ i _
          · exact hG2 j i
          · exact hQ2 j i
      _ = 162 * T * (B * (n * C) * K⁻¹ + B * τ ^ 2) * X := by simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          rw [mul_assoc (162 * T)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 0 ≤ B * (n * C) * τ ^ 2 := by positivity
          have h2 : 0 ≤ B * K⁻¹ := by positivity
          linarith

end MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D
