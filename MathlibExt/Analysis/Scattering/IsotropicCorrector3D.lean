/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-!
# Error estimate for exponential solutions near an isotropic background

Let `γ` be smooth and positive on `ℝ³` and let `ζ = τ (b₀ + i b₁)` be a null vector. If `w` is
supported in a ball, with gradient `g`, and solves `div (γ² g + F) = 0` weakly, then for `τ` large

`‖e^{-ζ·x} g‖ ≤ C τ ‖e^{-ζ·x} F‖` and `‖e^{-ζ·x} w‖ ≤ C ‖e^{-ζ·x} F‖`

in `L²`, with `C` depending on `γ` and the ball only. For `γ = 1` this is
`NearConstantCorrector3D.linear_estimate`.

## Route

The function `z = γ w` solves `Δz + div (γ⁻¹ F) = (Δγ) w - γ⁻² ∇γ · F`. At one frequency of the
shifted lattice a zero order term costs a factor `τ` less than a divergence, so the term with `w` is
absorbed for `τ` large.

## Main results

* `exists_linear_estimate`: the estimate above.
* `exists_corrector_estimate`: if `w` corrects a background solution with gradient `U`,
  `|e^{-ζ·x} U| ≤ M τ`, for the matrix `γ² · 1 + H`, then `‖e^{-ζ·x} ∇w‖² ≤ C M² τ⁴ ‖H‖²`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.IsotropicCorrector3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Weak calculus with smooth factors -/

/-- Partial derivative of a real function. -/
def pd (γ : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := fderiv ℝ γ x (𝐞 i)

theorem contDiff_pd {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (i : Fin 3) : ContDiff ℝ ∞ (pd γ i) :=
  (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_ofReal_mul {ρ : R3 → ℝ} {φ : R3 → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ)
    (x : R3) (i : Fin 3) : fderiv ℝ (fun y => (ρ y : ℂ) * φ y) x (𝐞 i) =
      (pd ρ i x : ℂ) * φ x + (ρ x : ℂ) * fderiv ℝ φ x (𝐞 i) := by
  have h1 : HasFDerivAt (fun y => (ρ y : ℂ)) (ofRealCLM.comp (fderiv ℝ ρ x)) x :=
    ofRealCLM.hasFDerivAt.comp x (hρ.differentiable (by simp) x).hasFDerivAt
  rw [(h1.fun_mul (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [pd]
  ring

theorem contDiff_ofReal_mul {ρ : R3 → ℝ} {φ : R3 → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun y => (ρ y : ℂ) * φ y :=
  (ofRealCLM.contDiff.comp hρ).mul hφ

theorem integrable_mul_test {f φ : R3 → ℂ} (hf : MemLp f 2) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable fun x => f x * φ x :=
  hf.integrable_mul (hφ.memLp_of_hasCompactSupport (p := 2) hc)

theorem integrable_add' {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun x => f x + g x := hf.add hg

theorem integrable_sub' {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun x => f x - g x := hf.sub hg

/-- `∇(ρ w) = ρ ∇w + w ∇ρ`, weakly. -/
theorem isWeakGrad_mul {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hw : MemLp w 2)
    (hg : ∀ i, MemLp (g i) 2) (h : IsWeakGrad w g) {ρ : R3 → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    IsWeakGrad (fun x => (ρ x : ℂ) * w x)
      fun i x => (ρ x : ℂ) * g i x + (pd ρ i x : ℂ) * w x := by
  intro φ hφ hφc i
  have hh := h _ (contDiff_ofReal_mul hρ hφ) hφc.mul_left i
  have cρ : Continuous fun x => (ρ x : ℂ) := continuous_ofReal.comp hρ.continuous
  have cp : Continuous fun x => (pd ρ i x : ℂ) :=
    continuous_ofReal.comp (contDiff_pd hρ i).continuous
  have cφ : Continuous fun x => fderiv ℝ φ x (𝐞 i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφd : HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) := hφc.fderiv_apply (𝕜 := ℝ) _
  have i1 : Integrable fun x => w x * ((pd ρ i x : ℂ) * φ x) :=
    integrable_mul_test hw (cp.mul hφ.continuous) hφc.mul_left
  have i2 : Integrable fun x => w x * ((ρ x : ℂ) * fderiv ℝ φ x (𝐞 i)) :=
    integrable_mul_test hw (cρ.mul cφ) hφd.mul_left
  have i3 : Integrable fun x => g i x * ((ρ x : ℂ) * φ x) :=
    integrable_mul_test (hg i) (cρ.mul hφ.continuous) hφc.mul_left
  have e1 : ∫ x, w x * fderiv ℝ (fun y => (ρ y : ℂ) * φ y) x (𝐞 i) =
      (∫ x, w x * ((pd ρ i x : ℂ) * φ x)) + ∫ x, w x * ((ρ x : ℂ) * fderiv ℝ φ x (𝐞 i)) := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [fderiv_ofReal_mul hρ hφ]; ring)
  have e2 : ∫ x, ((ρ x : ℂ) * g i x + (pd ρ i x : ℂ) * w x) * φ x =
      (∫ x, g i x * ((ρ x : ℂ) * φ x)) + ∫ x, w x * ((pd ρ i x : ℂ) * φ x) := by
    rw [← integral_add i3 i1]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e3 : ∫ x, (ρ x : ℂ) * w x * fderiv ℝ φ x (𝐞 i) =
      ∫ x, w x * ((ρ x : ℂ) * fderiv ℝ φ x (𝐞 i)) :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e2, e3]
  linear_combination hh - e1

/-- The zero order term `(Δγ) w - γ⁻² ∇γ · F`. -/
def zeroTerm (γ : R3 → ℝ) (w : R3 → ℂ) (F : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  ∑ i, ((pd (pd γ i) i x : ℂ) * w x - ((((γ x)⁻¹) ^ 2 * pd γ i x : ℝ) : ℂ) * F i x)

/-- **The equation for `γ w`.** If `div (γ² ∇w + F) = 0`, then
`div (∇(γ w) + γ⁻¹ F) = (Δγ) w - γ⁻² ∇γ · F`. -/
theorem weak_schrodinger {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {w : R3 → ℂ}
    {g F : Fin 3 → R3 → ℂ} (hw : MemLp w 2) (hg : ∀ i, MemLp (g i) 2) (hF : ∀ i, MemLp (F i) 2)
    (hgrad : IsWeakGrad w g)
    (hdiv : IsWeakDivFree fun i x => ((γ x ^ 2 : ℝ) : ℂ) * g i x + F i x)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ i, ∫ x, (((γ x : ℂ) * g i x + (pd γ i x : ℂ) * w x) + (((γ x)⁻¹ : ℝ) : ℂ) * F i x) *
      fderiv ℝ φ x (𝐞 i)) + ∫ x, zeroTerm γ w F x * φ x = 0 := by
  have hγi : ContDiff ℝ ∞ fun x => (γ x)⁻¹ := hγ.inv fun x => (hpos x).ne'
  have hpi : ∀ i x, pd (fun x => (γ x)⁻¹) i x = -((γ x)⁻¹ ^ 2 * pd γ i x) := fun i x => by
    have := (hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x
      (hγ.differentiable (by simp) x).hasFDerivAt
    rw [pd, show (fun x => (γ x)⁻¹) = (fun y : ℝ => y⁻¹) ∘ γ from rfl, this.fderiv]
    simp [pd]
  have h1 := hdiv _ (contDiff_ofReal_mul hγi hφ) hφc.mul_left
  have h2 := fun i => hgrad _ (contDiff_ofReal_mul (contDiff_pd hγ i) hφ) hφc.mul_left i
  have C : ∀ {ρ : R3 → ℝ}, ContDiff ℝ ∞ ρ → Continuous fun x => (ρ x : ℂ) := fun h =>
    continuous_ofReal.comp h.continuous
  have cφ : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφd : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    hφc.fderiv_apply (𝕜 := ℝ) _
  have cγ := C hγ
  have cγi := C hγi
  have cp := fun i => C (contDiff_pd hγ i)
  have cpp := fun i => C (contDiff_pd (contDiff_pd hγ i) i)
  -- the six kinds of terms
  have a1 : ∀ i, Integrable fun x => g i x * ((γ x : ℂ) * fderiv ℝ φ x (𝐞 i)) := fun i =>
    integrable_mul_test (hg i) (cγ.mul (cφ i)) (hφd i).mul_left
  have a2 : ∀ i, Integrable fun x => w x * ((pd γ i x : ℂ) * fderiv ℝ φ x (𝐞 i)) := fun i =>
    integrable_mul_test hw ((cp i).mul (cφ i)) (hφd i).mul_left
  have a3 : ∀ i, Integrable fun x => F i x * ((((γ x)⁻¹ : ℝ) : ℂ) * fderiv ℝ φ x (𝐞 i)) :=
    fun i => integrable_mul_test (hF i) (cγi.mul (cφ i)) (hφd i).mul_left
  have a4 : ∀ i, Integrable fun x => w x * ((pd (pd γ i) i x : ℂ) * φ x) := fun i =>
    integrable_mul_test hw ((cpp i).mul hφ.continuous) hφc.mul_left
  have a5 : ∀ i, Integrable fun x =>
      F i x * (((((γ x)⁻¹) ^ 2 * pd γ i x : ℝ) : ℂ) * φ x) := fun i =>
    integrable_mul_test (hF i) ((C ((hγi.pow 2).mul (contDiff_pd hγ i))).mul hφ.continuous)
      hφc.mul_left
  have a6 : ∀ i, Integrable fun x => g i x * ((pd γ i x : ℂ) * φ x) := fun i =>
    integrable_mul_test (hg i) ((cp i).mul hφ.continuous) hφc.mul_left
  have e1 : ∀ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * g i x + F i x) *
      fderiv ℝ (fun y => (((γ y)⁻¹ : ℝ) : ℂ) * φ y) x (𝐞 i) =
      ((∫ x, g i x * ((γ x : ℂ) * fderiv ℝ φ x (𝐞 i))) +
        ∫ x, F i x * ((((γ x)⁻¹ : ℝ) : ℂ) * fderiv ℝ φ x (𝐞 i))) -
      ((∫ x, g i x * ((pd γ i x : ℂ) * φ x)) +
        ∫ x, F i x * (((((γ x)⁻¹) ^ 2 * pd γ i x : ℝ) : ℂ) * φ x)) := fun i => by
    rw [← integral_add (a1 i) (a3 i), ← integral_add (a6 i) (a5 i),
      ← integral_sub (integrable_add' (a1 i) (a3 i)) (integrable_add' (a6 i) (a5 i))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h0 : (γ x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos x).ne'
    simp only [fderiv_ofReal_mul hγi hφ, hpi]
    push_cast
    field_simp
    ring
  have e2 : ∀ i, ∫ x, w x * fderiv ℝ (fun y => (pd γ i y : ℂ) * φ y) x (𝐞 i) =
      (∫ x, w x * ((pd (pd γ i) i x : ℂ) * φ x)) +
        ∫ x, w x * ((pd γ i x : ℂ) * fderiv ℝ φ x (𝐞 i)) := fun i => by
    rw [← integral_add (a4 i) (a2 i)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [fderiv_ofReal_mul (contDiff_pd hγ i) hφ]; ring)
  have e3 : ∀ i, ∫ x, (((γ x : ℂ) * g i x + (pd γ i x : ℂ) * w x) +
      (((γ x)⁻¹ : ℝ) : ℂ) * F i x) * fderiv ℝ φ x (𝐞 i) =
      (∫ x, g i x * ((γ x : ℂ) * fderiv ℝ φ x (𝐞 i))) +
        (∫ x, w x * ((pd γ i x : ℂ) * fderiv ℝ φ x (𝐞 i))) +
        ∫ x, F i x * ((((γ x)⁻¹ : ℝ) : ℂ) * fderiv ℝ φ x (𝐞 i)) := fun i => by
    rw [← integral_add (a1 i) (a2 i), ← integral_add (integrable_add' (a1 i) (a2 i)) (a3 i)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e4 : ∫ x, zeroTerm γ w F x * φ x = ∑ i, ((∫ x, w x * ((pd (pd γ i) i x : ℂ) * φ x)) -
      ∫ x, F i x * (((((γ x)⁻¹) ^ 2 * pd γ i x : ℝ) : ℂ) * φ x)) := by
    simp_rw [← fun i => integral_sub (a4 i) (a5 i)]
    rw [← integral_finsetSum _ fun i _ => integrable_sub' (a4 i) (a5 i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [zeroTerm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e1] at h1
  simp only [e2] at h2
  rw [e4, Finset.sum_congr rfl fun i _ => e3 i, ← Finset.sum_add_distrib, ← h1]
  exact Finset.sum_congr rfl fun i _ => by linear_combination h2 i

/-! ### One frequency -/

/-- Algebra at one frequency, with a zero order term `f`. -/
theorem mode_bound_zero {z W : Fin 3 → ℂ} {c f : ℂ} {k τ : ℝ} (hτ : 0 < τ)
    (hz : ∑ j, ‖z j‖ ^ 2 ≤ k * τ * ‖∑ j, z j ^ 2‖) (hzτ : τ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2)
    (h : ∑ j, z j * (z j * c + W j) = f) :
    (∑ j, ‖z j‖ ^ 2) * ‖c‖ ^ 2 ≤ 2 * k ^ 2 * (τ ^ 2 * ∑ j, ‖W j‖ ^ 2 + ‖f‖ ^ 2) := by
  set S := ∑ j, ‖z j‖ ^ 2
  set P := ‖∑ j, z j ^ 2‖
  set V := ∑ j, ‖W j‖ ^ 2
  have hS : 0 < S := (by positivity : 0 < τ ^ 2).trans_le hzτ
  have hV : 0 ≤ V := by positivity
  have h1 : (∑ j, z j ^ 2) * c = f - ∑ j, z j * W j := by
    rw [Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ‖∑ j, z j * W j‖ ^ 2 ≤ S * V := by
    have : ‖∑ j, z j * W j‖ ≤ ∑ j, ‖z j‖ * ‖W j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h3 : (P * ‖c‖) ^ 2 ≤ 2 * (S * V) + 2 * ‖f‖ ^ 2 := by
    have : P * ‖c‖ ≤ ‖f‖ + ‖∑ j, z j * W j‖ := by
      rw [← norm_mul, h1]; exact norm_sub_le _ _
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith [sq_nonneg (‖f‖ - ‖∑ j, z j * W j‖)]
  refine le_of_mul_le_mul_left ?_ hS
  calc S * (S * ‖c‖ ^ 2) = S ^ 2 * ‖c‖ ^ 2 := by ring
    _ ≤ (k * τ * P) ^ 2 * ‖c‖ ^ 2 := by gcongr
    _ = k ^ 2 * τ ^ 2 * (P * ‖c‖) ^ 2 := by ring
    _ ≤ k ^ 2 * τ ^ 2 * (2 * (S * V) + 2 * ‖f‖ ^ 2) := by gcongr
    _ = 2 * k ^ 2 * (S * (τ ^ 2 * V)) + 2 * k ^ 2 * (τ ^ 2 * ‖f‖ ^ 2) := by ring
    _ ≤ 2 * k ^ 2 * (S * (τ ^ 2 * V)) + 2 * k ^ 2 * (S * ‖f‖ ^ 2) := by gcongr
    _ = S * (2 * k ^ 2 * (τ ^ 2 * V + ‖f‖ ^ 2)) := by ring

/-! ### The estimate for `γ w` -/

/-- **Linear estimate with a zero order term.** -/
theorem schrodinger_estimate (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ : ℝ} (hR : 0 ≤ R)
    (hτ : 1 ≤ τ) {z f : R3 → ℂ} {h W : Fin 3 → R3 → ℂ} (hz : MemLp z 2) (hh : ∀ i, MemLp (h i) 2)
    (hW : ∀ i, MemLp (W i) 2) (hf : MemLp f 2)
    (hzs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → z x = 0)
    (hhs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → h i x = 0)
    (hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0)
    (hfs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) (hgrad : IsWeakGrad z h)
    (heq : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∑ i, ∫ x, (h i x + W i x) * fderiv ℝ φ x (𝐞 i)) + ∫ x, f x * φ x = 0) :
    (∑ i, ∫ x, ‖h i x * ew (nullVec b τ) x‖ ^ 2 ≤ 2 * (2 * R + 4) ^ 2 *
      (τ ^ 2 * (∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2) +
        ∫ x, ‖f x * ew (nullVec b τ) x‖ ^ 2)) ∧
    τ ^ 2 * ∫ x, ‖z x * ew (nullVec b τ) x‖ ^ 2 ≤ 2 * (2 * R + 4) ^ 2 *
      (τ ^ 2 * (∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2) +
        ∫ x, ‖f x * ew (nullVec b τ) x‖ ^ 2) := by
  have hL : (0 : ℝ) < 2 * R + 1 := by linarith
  have h0 : 0 < τ := by linarith
  have sW := (hasSum_sum (s := Finset.univ) fun i _ => hasSum_modes b hR τ (hW i) (hWs i)).mul_left
    (τ ^ 2)
  have sR := (sW.add (hasSum_modes b hR τ hf hfs)).mul_left (2 * (2 * R + 4) ^ 2)
  have sH := hasSum_sum (s := Finset.univ) fun i _ => hasSum_modes b hR τ (hh i) (hhs i)
  have sZ := (hasSum_modes b hR τ hz hzs).mul_left (τ ^ 2)
  have key : ∀ n : Fin 3 → ℤ,
      (∑ j, ‖modeVec b (2 * R + 1) τ n j‖ ^ 2) *
        ‖∫ x, z x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2 ≤
      2 * (2 * R + 4) ^ 2 * (τ ^ 2 * (∑ i, ‖∫ x, W i x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) +
        ‖∫ x, f x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) := by
    intro n
    set ζ := modeVec b (2 * R + 1) τ n
    have hint : ∀ {f : R3 → ℂ}, MemLp f 2 → (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
        Integrable fun x => f x * ew ζ x := fun {f} hf hfs => by
      have h1 := memLp_mul_ew hf hfs ζ
      refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : R3) R)
        fun x hx => ?_).1 ?_
      · by_contra h; exact hx (by simp [hfs x h])
      · have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
          isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume)).ne
        exact (h1.restrict _).integrable (by norm_num)
    refine mode_bound_zero h0 ?_ ?_ (W := fun i => ∫ x, W i x * ew ζ x) ?_
    · have := modeVec_symbol b hL hτ n
      rwa [show 2 * R + 1 + 3 = 2 * R + 4 by ring] at this
    · rw [show ζ = cvec (τ • b 0) (τ • b 1 + freq b (2 * R + 1) n) from rfl, sum_norm_sq_cvec,
        norm_smul, b.orthonormal.1 0, mul_one, Real.norm_of_nonneg h0.le]
      nlinarith [sq_nonneg ‖τ • b 1 + freq b (2 * R + 1) n‖]
    · obtain ⟨φ, p1, p2, p3⟩ := exists_cutoff_ew ζ R
      have hq := heq φ p1 p2
      have e1 : ∀ i, ∫ x, (h i x + W i x) * fderiv ℝ φ x (𝐞 i) =
          -(ζ i * (ζ i * (∫ x, z x * ew ζ x) + ∫ x, W i x * ew ζ x)) := fun i => by
        rw [← coeff_grad hgrad hzs hhs, ← integral_add (hint (hh i) (hhs i)) (hint (hW i) (hWs i)),
          ← neg_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R
        · simp only [(p3 x hx).2 i]; ring
        · simp [hhs i x hx, hWs i x hx]
      have e2 : ∫ x, f x * φ x = ∫ x, f x * ew ζ x :=
        integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Metric.closedBall (0 : R3) R
          · simp only [(p3 x hx).1]
          · simp [hfs x hx])
      simp only [e1, e2, Finset.sum_neg_distrib] at hq
      linear_combination -hq
  have m2 : ∀ n : Fin 3 → ℤ, τ ^ 2 * ‖∫ x, z x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2 ≤
      2 * (2 * R + 4) ^ 2 * (τ ^ 2 * (∑ i, ‖∫ x, W i x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) +
        ‖∫ x, f x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) := fun n => by
    refine le_trans ?_ (key n)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [modeVec, sum_norm_sq_cvec, norm_smul, b.orthonormal.1 0, mul_one,
      Real.norm_of_nonneg h0.le]
    nlinarith [sq_nonneg ‖τ • b 1 + freq b (2 * R + 1) n‖]
  have m1 : ∀ n : Fin 3 → ℤ, ∑ i, ‖∫ x, h i x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2 ≤
      2 * (2 * R + 4) ^ 2 * (τ ^ 2 * (∑ i, ‖∫ x, W i x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) +
        ‖∫ x, f x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2) := fun n => by
    refine le_of_eq_of_le ?_ (key n)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [coeff_grad hgrad hzs hhs, norm_mul, mul_pow]
  have k1 := hasSum_le m1 sH sR
  have k2 := hasSum_le m2 sZ sR
  rw [← Finset.mul_sum, ← Finset.mul_sum] at k1
  rw [← Finset.mul_sum] at k2
  constructor
  · refine le_of_mul_le_mul_left ?_ (pow_pos hL 3)
    linarith
  · refine le_of_mul_le_mul_left ?_ (pow_pos hL 3)
    linarith

/-! ### Weighted integrals over the ball -/

/-- A continuous multiple of an `L²` function supported in a ball is in `L²`. -/
theorem memLp_mul_ball {c f : R3 → ℂ} {R : ℝ} (hc : Continuous c) (hf : MemLp f 2)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : MemLp (fun x => c x * f x) 2 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_le_mul (c := C) hf (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · rw [norm_mul]; gcongr; exact hC x hx
  · simp [hs x hx]

theorem weighted_mono {ι : Type*} [Fintype ι] {R : ℝ} {f : ι → R3 → ℂ} {u : R3 → ℂ}
    {F : Fin 3 → R3 → ℂ} (hf : ∀ i, MemLp (f i) 2) (hu : MemLp u 2) (hF : ∀ i, MemLp (F i) 2)
    (hfs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → f i x = 0)
    (hus : ∀ x, x ∉ Metric.closedBall (0 : R3) R → u x = 0)
    (hFs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0) {a B : ℝ}
    (h : ∀ x ∈ Metric.closedBall (0 : R3) R,
      ∑ i, ‖f i x‖ ^ 2 ≤ a * ‖u x‖ ^ 2 + B * ∑ j, ‖F j x‖ ^ 2) (z : Fin 3 → ℂ) :
    ∑ i, ∫ x, ‖f i x * ew z x‖ ^ 2 ≤
      a * (∫ x, ‖u x * ew z x‖ ^ 2) + B * ∑ j, ∫ x, ‖F j x * ew z x‖ ^ 2 := by
  have i1 := fun i => (memLp_mul_ew (hf i) (hfs i) z).norm.integrable_sq
  have i2 := (memLp_mul_ew hu hus z).norm.integrable_sq
  have i3 := fun i => (memLp_mul_ew (hF i) (hFs i) z).norm.integrable_sq
  have i4 : Integrable fun x => ∑ j, ‖F j x * ew z x‖ ^ 2 := integrable_finsetSum _ fun j _ => i3 j
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i3 i,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul a) (i4.const_mul B)]
  refine integral_mono (integrable_finsetSum _ fun i _ => i1 i)
    ((i2.const_mul a).add (i4.const_mul B)) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · simp only [norm_mul, mul_pow, ← Finset.sum_mul]
    calc (∑ i, ‖f i x‖ ^ 2) * ‖ew z x‖ ^ 2
        ≤ (a * ‖u x‖ ^ 2 + B * ∑ j, ‖F j x‖ ^ 2) * ‖ew z x‖ ^ 2 := by gcongr; exact h x hx
      _ = _ := by ring
  · simp [hfs _ x hx, hus x hx, hFs _ x hx]

/-! ### The linear estimate -/

theorem norm_zeroTerm_sq_le {γ : R3 → ℝ} {M : ℝ} {x : R3} (_hM : 0 ≤ M) (hpos : 0 < γ x)
    (h1 : (γ x)⁻¹ ≤ M) (h2 : ∀ i, |pd γ i x| ≤ M) (h3 : ∀ i, |pd (pd γ i) i x| ≤ M) (w : R3 → ℂ)
    (F : Fin 3 → R3 → ℂ) :
    ‖zeroTerm γ w F x‖ ^ 2 ≤ 18 * M ^ 2 * ‖w x‖ ^ 2 + 6 * M ^ 6 * ∑ i, ‖F i x‖ ^ 2 := by
  have hi : 0 ≤ (γ x)⁻¹ := (inv_pos.2 hpos).le
  have hb : ‖zeroTerm γ w F x‖ ≤ 3 * M * ‖w x‖ + M ^ 3 * ∑ i, ‖F i x‖ := by
    have : ∀ i, ‖(pd (pd γ i) i x : ℂ) * w x - ((((γ x)⁻¹) ^ 2 * pd γ i x : ℝ) : ℂ) * F i x‖ ≤
        M * ‖w x‖ + M ^ 3 * ‖F i x‖ := fun i => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hi 2)]
      have : (γ x)⁻¹ ^ 2 * |pd γ i x| ≤ M ^ 2 * M :=
        mul_le_mul (pow_le_pow_left₀ hi h1 2) (h2 i) (abs_nonneg _) (by positivity)
      gcongr
      · exact h3 i
      · linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => this i).trans_eq ?_)
    simp only [Fin.sum_univ_three]; ring
  have hs : (∑ i, ‖F i x‖) ^ 2 ≤ 3 * ∑ i, ‖F i x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i => ‖F i x‖)
    simpa using this
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h5 : (M ^ 3) ^ 2 * (∑ i, ‖F i x‖) ^ 2 ≤ (M ^ 3) ^ 2 * (3 * ∑ i, ‖F i x‖ ^ 2) := by gcongr
  nlinarith [sq_nonneg (3 * M * ‖w x‖ - M ^ 3 * ∑ i, ‖F i x‖)]

/-- **Linear estimate at an isotropic background.** If `w`, with weak gradient `g`, vanishes off the
ball of radius `R` and `div (γ² g + F) = 0`, then for `τ ≥ τ₀` and `ζ = τ (b₀ + i b₁)`
`‖e^{-ζ·x} g‖² ≤ C τ² ‖e^{-ζ·x} F‖²` and `‖e^{-ζ·x} w‖² ≤ C ‖e^{-ζ·x} F‖²`. -/
theorem exists_linear_estimate {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {R : ℝ}
    (hR : 0 ≤ R) : ∃ C τ₀ : ℝ, 0 < C ∧ 1 ≤ τ₀ ∧
      ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), τ₀ ≤ τ →
      ∀ (w : R3 → ℂ) (g F : Fin 3 → R3 → ℂ), MemLp w 2 → (∀ i, MemLp (g i) 2) →
        (∀ i, MemLp (F i) 2) → (∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0) →
        (∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) →
        (∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0) → IsWeakGrad w g →
        (IsWeakDivFree fun i x => ((γ x ^ 2 : ℝ) : ℂ) * g i x + F i x) →
        ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
            C * τ ^ 2 * ∑ i, ∫ x, ‖F i x * ew (nullVec b τ) x‖ ^ 2 ∧
          ∫ x, ‖w x * ew (nullVec b τ) x‖ ^ 2 ≤
            C * ∑ i, ∫ x, ‖F i x * ew (nullVec b τ) x‖ ^ 2 := by
  have hγi : ContDiff ℝ ∞ fun x => (γ x)⁻¹ := hγ.inv fun x => (hpos x).ne'
  -- one bound for all coefficients
  obtain ⟨M, hM1, hMi, hM2, hM3⟩ : ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ Metric.closedBall (0 : R3) R, (γ x)⁻¹ ≤ M) ∧
      (∀ x ∈ Metric.closedBall (0 : R3) R, ∀ i, |pd γ i x| ≤ M) ∧
      ∀ x ∈ Metric.closedBall (0 : R3) R, ∀ i, |pd (pd γ i) i x| ≤ M := by
    set s : R3 → ℝ := fun x => 1 + (γ x)⁻¹ + (∑ i, |pd γ i x|) + ∑ i, |pd (pd γ i) i x|
    have hs : Continuous s := ((continuous_const.add hγi.continuous).add
      (continuous_finsetSum _ fun i _ => (contDiff_pd hγ i).continuous.abs)).add
      (continuous_finsetSum _ fun i _ => (contDiff_pd (contDiff_pd hγ i) i).continuous.abs)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hs.continuousOn
    have hM' : ∀ x ∈ Metric.closedBall (0 : R3) R, s x ≤ M := fun x hx =>
      (le_abs_self _).trans (hM x hx)
    have p1 : ∀ x, 0 ≤ (γ x)⁻¹ := fun x => (inv_pos.2 (hpos x)).le
    have p2 : ∀ x i, |pd γ i x| ≤ ∑ i, |pd γ i x| := fun x i =>
      Finset.single_le_sum (f := fun i => |pd γ i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have p3 : ∀ x i, |pd (pd γ i) i x| ≤ ∑ i, |pd (pd γ i) i x| := fun x i =>
      Finset.single_le_sum (f := fun i => |pd (pd γ i) i x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have q2 : ∀ x, 0 ≤ ∑ i, |pd γ i x| := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have q3 : ∀ x, 0 ≤ ∑ i, |pd (pd γ i) i x| := fun x =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨M, ?_, fun x hx => ?_, fun x hx i => ?_, fun x hx i => ?_⟩
    · have := hM' 0 (Metric.mem_closedBall_self hR)
      simp only [s] at this
      linarith [p1 0, q2 0, q3 0]
    all_goals
      have := hM' x hx
      simp only [s] at this
    · linarith [p1 x, q2 x, q3 x]
    · linarith [p1 x, p2 x i, q3 x]
    · linarith [p1 x, q2 x, p3 x i]
  have hM0 : 0 < M := by linarith
  set k := 2 * R + 4 with hk
  have hk4 : 4 ≤ k := by linarith
  set C₀ := 28 * k ^ 2 * M ^ 6 with hC₀
  have hC₀p : 0 < C₀ := by positivity
  have hM2' : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM1
  refine ⟨8 * M ^ 6 * C₀, 9 * k * M ^ 2, by positivity, by nlinarith, fun b τ hτ₀ w g F hw hg hF
    hws hgs hFs hgrad hdiv => ?_⟩
  have hτ : 1 ≤ τ := le_trans (by nlinarith) hτ₀
  have hτ2 : 1 ≤ τ ^ 2 := one_le_pow₀ hτ
  have hbig : 72 * k ^ 2 * M ^ 4 ≤ τ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hτ₀ 2
    have h0 : 0 ≤ k ^ 2 * M ^ 4 := by positivity
    nlinarith
  have cγ : Continuous fun x => (γ x : ℂ) := continuous_ofReal.comp hγ.continuous
  have cγi : Continuous fun x => (((γ x)⁻¹ : ℝ) : ℂ) := continuous_ofReal.comp hγi.continuous
  have cp := fun i => continuous_ofReal.comp (contDiff_pd hγ i).continuous
  have cpp := fun i => continuous_ofReal.comp (contDiff_pd (contDiff_pd hγ i) i).continuous
  have cq := fun i => continuous_ofReal.comp ((hγi.pow 2).mul (contDiff_pd hγ i)).continuous
  set z : R3 → ℂ := fun x => (γ x : ℂ) * w x
  set h : Fin 3 → R3 → ℂ := fun i x => (γ x : ℂ) * g i x + (pd γ i x : ℂ) * w x
  set W : Fin 3 → R3 → ℂ := fun i x => (((γ x)⁻¹ : ℝ) : ℂ) * F i x
  have hz : MemLp z 2 := memLp_mul_ball cγ hw hws
  have hh : ∀ i, MemLp (h i) 2 := fun i =>
    (memLp_mul_ball cγ (hg i) (hgs i)).add (memLp_mul_ball (cp i) hw hws)
  have hW : ∀ i, MemLp (W i) 2 := fun i => memLp_mul_ball cγi (hF i) (hFs i)
  have hf : MemLp (zeroTerm γ w F) 2 := memLp_finsetSum _ fun i _ =>
    (memLp_mul_ball (cpp i) hw hws).sub (memLp_mul_ball (cq i) (hF i) (hFs i))
  have hzs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → z x = 0 := fun x hx => by simp [z, hws x hx]
  have hhs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → h i x = 0 := fun i x hx => by
    simp [h, hws x hx, hgs i x hx]
  have hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0 := fun i x hx => by
    simp [W, hFs i x hx]
  have hfs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → zeroTerm γ w F x = 0 := fun x hx => by
    simp [zeroTerm, hws x hx, hFs _ x hx]
  obtain ⟨est1, est2⟩ := schrodinger_estimate b hR hτ hz hh hW hf hzs hhs hWs hfs
    (isWeakGrad_mul hw hg hgrad hγ)
    fun φ hφ hφc => weak_schrodinger hγ hpos hw hg hF hgrad hdiv hφ hφc
  have hwz : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖w x‖ ≤ M * ‖z x‖ := fun x hx => by
    have h0 : (γ x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos x).ne'
    have : w x = (((γ x)⁻¹ : ℝ) : ℂ) * z x := by simp only [z]; push_cast; field_simp
    rw [this, norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 (hpos x)).le]
    gcongr; exact hMi x hx
  have hwz2 : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖w x‖ ^ 2 ≤ M ^ 2 * ‖z x‖ ^ 2 := fun x hx => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hwz x hx) 2
  set e := nullVec b τ
  -- the three pointwise comparisons
  have b1 := weighted_mono (ι := Fin 3) hW hz hF hWs hzs hFs (a := 0) (B := M ^ 2) (fun x hx => by
    rw [zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [W]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 (hpos x)).le]
    gcongr; exact hMi x hx) e
  have b2 := weighted_mono (ι := Unit) (f := fun _ => zeroTerm γ w F) (fun _ => hf) hz hF
    (fun _ => hfs) hzs hFs (a := 18 * M ^ 4) (B := 6 * M ^ 6) (fun x hx => by
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
      refine (norm_zeroTerm_sq_le hM0.le (hpos x) (hMi x hx) (hM2 x hx) (hM3 x hx) w F).trans ?_
      have := mul_le_mul_of_nonneg_left (hwz2 x hx) (by positivity : 0 ≤ 18 * M ^ 2)
      nlinarith) e
  have b3 := weighted_mono (ι := Fin 3) hg hz hh hgs hzs hhs (a := 6 * M ^ 6) (B := 2 * M ^ 2)
    (fun x hx => by
      have hi : ∀ i, ‖g i x‖ ^ 2 ≤ 2 * M ^ 6 * ‖z x‖ ^ 2 + 2 * M ^ 2 * ‖h i x‖ ^ 2 := fun i => by
        have h0 : (γ x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos x).ne'
        have e1 : g i x = (((γ x)⁻¹ : ℝ) : ℂ) * (h i x - (pd γ i x : ℂ) * w x) := by
          simp only [h]; push_cast; field_simp; ring
        have e2 : ‖g i x‖ ≤ M * ‖h i x‖ + M ^ 3 * ‖z x‖ := by
          rw [e1, norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 (hpos x)).le]
          have e3 : ‖h i x - (pd γ i x : ℂ) * w x‖ ≤ ‖h i x‖ + M * (M * ‖z x‖) := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_real, Real.norm_eq_abs]
            gcongr
            · exact hM2 x hx i
            · exact hwz x hx
          calc _ ≤ M * (‖h i x‖ + M * (M * ‖z x‖)) := by gcongr; exact hMi x hx
            _ = _ := by ring
        have := pow_le_pow_left₀ (norm_nonneg _) e2 2
        nlinarith [sq_nonneg (M * ‖h i x‖ - M ^ 3 * ‖z x‖)]
      refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
      simp only [Fin.sum_univ_three]; ring) e
  have b4 := weighted_mono (ι := Unit) (f := fun _ => w) (fun _ => hw) hz hF
    (fun _ => hws) hzs hFs (a := M ^ 2) (B := 0) (fun x hx => by
      simpa using hwz2 x hx) e
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, zero_mul,
    zero_add, add_zero] at b1 b2 b4
  set Φ := ∑ i, ∫ x, ‖F i x * ew e x‖ ^ 2
  set Z := ∫ x, ‖z x * ew e x‖ ^ 2
  set Y := ∑ i, ∫ x, ‖h i x * ew e x‖ ^ 2
  set VW := ∑ i, ∫ x, ‖W i x * ew e x‖ ^ 2
  set f₀ := ∫ x, ‖zeroTerm γ w F x * ew e x‖ ^ 2
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have hZ : 0 ≤ Z := integral_nonneg fun x => by positivity
  have hrhs : 2 * k ^ 2 * (τ ^ 2 * VW + f₀) ≤ C₀ / 2 * (τ ^ 2 * Φ) + τ ^ 2 * Z / 2 := by
    have c1 : τ ^ 2 * VW ≤ M ^ 6 * (τ ^ 2 * Φ) := by
      calc τ ^ 2 * VW ≤ τ ^ 2 * (M ^ 2 * Φ) := by gcongr
        _ = M ^ 2 * (τ ^ 2 * Φ) := by ring
        _ ≤ M ^ 6 * (τ ^ 2 * Φ) := by gcongr; norm_num
    have c2 : 6 * M ^ 6 * Φ ≤ 6 * M ^ 6 * (τ ^ 2 * Φ) := by
      gcongr; exact le_mul_of_one_le_left hΦ hτ2
    have c3 : 2 * k ^ 2 * (18 * M ^ 4 * Z) ≤ τ ^ 2 * Z / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hbig hZ]
    calc 2 * k ^ 2 * (τ ^ 2 * VW + f₀)
        ≤ 2 * k ^ 2 * (M ^ 6 * (τ ^ 2 * Φ) + (18 * M ^ 4 * Z + 6 * M ^ 6 * (τ ^ 2 * Φ))) := by
          gcongr; linarith
      _ = C₀ / 2 * (τ ^ 2 * Φ) + 2 * k ^ 2 * (18 * M ^ 4 * Z) := by rw [hC₀]; ring
      _ ≤ _ := by linarith
  have hZ1 : τ ^ 2 * Z ≤ C₀ * (τ ^ 2 * Φ) := by linarith
  have hZ2 : Z ≤ C₀ * Φ := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < τ ^ 2)
    linarith
  have hY : Y ≤ C₀ * (τ ^ 2 * Φ) := by linarith
  have hM26 : M ^ 2 ≤ M ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM1
  have hZ3 : Z ≤ C₀ * (τ ^ 2 * Φ) := hZ2.trans (by gcongr; exact le_mul_of_one_le_left hΦ hτ2)
  constructor
  · calc _ ≤ 6 * M ^ 6 * Z + 2 * M ^ 2 * Y := b3
      _ ≤ 6 * M ^ 6 * (C₀ * (τ ^ 2 * Φ)) + 2 * M ^ 6 * (C₀ * (τ ^ 2 * Φ)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ M ^ 2 * Z := b4
      _ ≤ (8 * M ^ 6) * (C₀ * Φ) := by gcongr; linarith
      _ = _ := by ring

/-! ### The corrector -/

/-- `H (U + g)`. -/
def fluxOf (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (U g : Fin 3 → R3 → ℂ) (i : Fin 3) (x : R3) : ℂ :=
  ∑ j, (H x i j : ℂ) * (U j x + g j x)

theorem sum_norm_sq_fluxOf_le (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (U g : Fin 3 → R3 → ℂ)
    (z : Fin 3 → ℂ) (x : R3) :
    ∑ i, ‖fluxOf H U g i x * ew z x‖ ^ 2 ≤
      frobSq (H x) * (2 * ∑ j, ‖U j x * ew z x‖ ^ 2 + 2 * ∑ j, ‖g j x * ew z x‖ ^ 2) := by
  have h2 : ∑ j, ‖U j x * ew z x + g j x * ew z x‖ ^ 2 ≤
      2 * ∑ j, ‖U j x * ew z x‖ ^ 2 + 2 * ∑ j, ‖g j x * ew z x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U j x * ew z x) (g j x * ew z x)) 2
    nlinarith [sq_nonneg (‖U j x * ew z x‖ - ‖g j x * ew z x‖)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by unfold frobSq; positivity))
  rw [frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖fluxOf H U g i x * ew z x‖ ^ 2
      = ‖∑ j, (H x i j : ℂ) * (U j x * ew z x + g j x * ew z x)‖ ^ 2 := by
        rw [fluxOf, Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, |H x i j| * ‖U j x * ew z x + g j x * ew z x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
        exact Finset.sum_le_sum fun j _ => by rw [norm_mul, norm_real, Real.norm_eq_abs]
    _ ≤ (∑ j, |H x i j| ^ 2) * ∑ j, ‖U j x * ew z x + g j x * ew z x‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]

theorem abs_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : frobSq M ≤ δ ^ 2)
    (i j : Fin 3) : |M i j| ≤ δ := by
  refine abs_le_of_sq_le_sq ?_ hδ
  refine le_trans ?_ h
  exact (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem memLp_fluxOf {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) {U g : Fin 3 → R3 → ℂ} (hU : ∀ i, Continuous (U i)) (hg : ∀ i, MemLp (g i) 2)
    (i : Fin 3) : MemLp (fluxOf H U g i) 2 := by
  have hind : MemLp ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℝ)) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne)
  refine memLp_finsetSum _ fun j _ => ?_
  have hHmc : Measurable fun x => (H x i j : ℂ) := measurable_ofReal.comp (hHm i j)
  have hHe := fun x => abs_entry_le hδ (hHb x) i j
  have h1 : MemLp (fun x => (H x i j : ℂ) * g j x) 2 :=
    MemLp.of_le_mul (c := δ) (hg j) (hHmc.aestronglyMeasurable.mul (hg j).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hHe x) (norm_nonneg _))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hU j).continuousOn
  have h2 : MemLp (fun x => (H x i j : ℂ) * U j x) 2 := by
    refine MemLp.of_le_mul (c := δ * C) hind
      (hHmc.aestronglyMeasurable.mul (hU j).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      simp only [hx, indicator_of_mem, norm_one, mul_one]
      exact mul_le_mul (hHe x) (hC x hx) (norm_nonneg _) hδ
    · simp [hx, hHs x hx]
  refine (h2.add h1).congr_norm ?_ (Eventually.of_forall fun x => ?_)
  · exact hHmc.aestronglyMeasurable.mul
      ((hU j).aestronglyMeasurable.add (hg j).aestronglyMeasurable)
  · simp only [Pi.add_apply, mul_add]

/-- **Corrector estimate at an isotropic background.** Let `U` be the gradient of a background
solution with `|e^{-ζ·x} U| ≤ M τ` on the ball, and let the correction `w`, with gradient `g`,
satisfy `div (γ² g + H (U + g)) = 0`. If `τ ≥ τ₀` and `4 C τ² δ² ≤ 1`, `|H| ≤ δ`, then
`‖e^{-ζ·x} g‖² ≤ 4 C M² τ⁴ ‖H‖²` and `‖e^{-ζ·x} w‖² ≤ 4 C M² τ² ‖H‖²`. -/
theorem exists_corrector_estimate {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    {R : ℝ} (hR : 0 ≤ R) : ∃ C τ₀ : ℝ, 0 < C ∧ 1 ≤ τ₀ ∧
      ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), τ₀ ≤ τ →
      ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ M : ℝ) (U : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
        (g : Fin 3 → R3 → ℂ), (∀ i j, Measurable fun x => H x i j) →
        (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
        0 ≤ δ → 4 * C * τ ^ 2 * δ ^ 2 ≤ 1 → (∀ i, Continuous (U i)) →
        (∀ x ∈ Metric.closedBall (0 : R3) R,
          ∑ i, ‖U i x * ew (nullVec b τ) x‖ ^ 2 ≤ M ^ 2 * τ ^ 2) →
        MemLp w 2 → (∀ i, MemLp (g i) 2) →
        (∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0) →
        (∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) → IsWeakGrad w g →
        (IsWeakDivFree fun i x => ((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) →
        ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
            4 * C * M ^ 2 * τ ^ 4 * ∫ x, frobSq (H x) ∧
          ∫ x, ‖w x * ew (nullVec b τ) x‖ ^ 2 ≤
            4 * C * M ^ 2 * τ ^ 2 * ∫ x, frobSq (H x) := by
  obtain ⟨C, τ₀, hC, hτ₀, hest⟩ := exists_linear_estimate hγ hpos hR
  refine ⟨C, τ₀, hC, hτ₀, fun b τ hτ H δ M U w g hHm hHs hHb hδ hsmall hU hUb hw hg hws hgs hgrad
    hdiv => ?_⟩
  set z := nullVec b τ
  have hτ1 : 0 < τ := by linarith
  have hF := memLp_fluxOf hHm hHs hHb hδ hU hg
  have hFs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → fluxOf H U g i x = 0 := fun i x hx => by
    simp [fluxOf, hHs x hx]
  obtain ⟨e1, e2⟩ := hest b τ hτ w g _ hw hg hF hws hgs hFs hgrad hdiv
  have hHint := integrable_frobSq hHm hHs hHb
  have hDi : ∀ i, Integrable fun x => ‖g i x * ew z x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hg i) (hgs i) z).norm.integrable_sq
  have hWi : ∀ i, Integrable fun x => ‖fluxOf H U g i x * ew z x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hF i) (hFs i) z).norm.integrable_sq
  set N := ∑ i, ∫ x, ‖g i x * ew z x‖ ^ 2
  set Φ := ∑ i, ∫ x, ‖fluxOf H U g i x * ew z x‖ ^ 2
  set A := ∫ x, frobSq (H x)
  have hN : N = ∫ x, ∑ i, ‖g i x * ew z x‖ ^ 2 := (integral_finsetSum _ fun i _ => hDi i).symm
  have hbound : Φ ≤ 2 * (M ^ 2 * τ ^ 2) * A + 2 * δ ^ 2 * N := by
    rw [hN]
    simp only [Φ, A]
    rw [← integral_finsetSum _ fun i _ => hWi i, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hHint.const_mul _) ((integrable_finsetSum _ fun i _ => hDi i).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun i _ => hWi i)
      ((hHint.const_mul _).add ((integrable_finsetSum _ fun i _ => hDi i).const_mul _)) fun x => ?_
    have h0 : 0 ≤ ∑ i, ‖g i x * ew z x‖ ^ 2 := by positivity
    have hf0 : 0 ≤ frobSq (H x) := by unfold frobSq; positivity
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · refine (sum_norm_sq_fluxOf_le H U g z x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (hHb x) h0, mul_le_mul_of_nonneg_left (hUb x hx) hf0]
    · simp only [hFs _ x hx, zero_mul, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have hA0 : 0 ≤ A := integral_nonneg fun x => by unfold frobSq; positivity
  have h1 : N ≤ C * τ ^ 2 * (2 * (M ^ 2 * τ ^ 2) * A + 2 * δ ^ 2 * N) :=
    e1.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
  have h2 := mul_le_mul_of_nonneg_right hsmall hN0
  have h3 : N ≤ 4 * C * M ^ 2 * τ ^ 4 * A := by nlinarith
  refine ⟨h3, ?_⟩
  have h4 : ∫ x, ‖w x * ew z x‖ ^ 2 ≤ C * (2 * (M ^ 2 * τ ^ 2) * A + 2 * δ ^ 2 * N) :=
    e2.trans (mul_le_mul_of_nonneg_left hbound hC.le)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < τ ^ 2)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ τ ^ 2)
  nlinarith

/-- **From two equations to the equation of the corrector.** If `div (γ² U) = 0` and
`div ((γ² + H) (U + g)) = 0` hold in a ball of radius `R' > R`, and `H`, `g` vanish off the ball of
radius `R`, then `div (γ² g + H (U + g)) = 0` on `ℝ³`. -/
theorem isWeakDivFree_of_local {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) {R R' δ : ℝ} (hR : 0 ≤ R)
    (hRR : R < R') {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) {U g : Fin 3 → R3 → ℂ} (hU : ∀ i, Continuous (U i)) (hg : ∀ i, MemLp (g i) 2)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hback : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
        ∑ i, ∫ x, ((γ x ^ 2 : ℝ) : ℂ) * U i x * fderiv ℝ φ x (𝐞 i) = 0)
    (hsol : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
        ∑ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * (U i x + g i x) + fluxOf H U g i x) *
          fderiv ℝ φ x (𝐞 i) = 0) :
    IsWeakDivFree fun i x => ((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x := by
  intro φ hφ hφc
  set r := (R + R') / 2 with hr
  set r' := (R + 3 * R') / 4 with hr'
  let χ : ContDiffBump (0 : R3) := ⟨r, r', by linarith, by linarith⟩
  set η : R3 → ℂ := fun x => ((χ x : ℝ) : ℂ) * φ x
  have hη : ContDiff ℝ ∞ η := contDiff_ofReal_mul χ.contDiff hφ
  have hηc : HasCompactSupport η := hφc.mul_left
  have hηs : tsupport η ⊆ Metric.ball (0 : R3) R' := by
    have h1 : tsupport η ⊆ Metric.closedBall (0 : R3) r' := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      by_contra h
      refine hx ?_
      have : (χ x : ℝ) = 0 := χ.zero_of_le_dist (by
        have := lt_of_not_ge fun h' => h (Metric.mem_closedBall.2 h')
        exact this.le)
      simp [η, this]
    exact h1.trans (Metric.closedBall_subset_ball (by linarith))
  have hev : ∀ x ∈ Metric.closedBall (0 : R3) R, ∀ i,
      fderiv ℝ η x (𝐞 i) = fderiv ℝ φ x (𝐞 i) := fun x hx i => by
    have hxr : x ∈ Metric.ball (0 : R3) r :=
      Metric.closedBall_subset_ball (by linarith) hx
    have : η =ᶠ[nhds x] φ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
      simp [η, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    rw [this.fderiv_eq]
  have h1 := hback η hη hηc hηs
  have h2 := hsol η hη hηc hηs
  have cη : ∀ i, Continuous fun x => fderiv ℝ η x (𝐞 i) := fun i =>
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have dη : ∀ i, HasCompactSupport fun x => fderiv ℝ η x (𝐞 i) := fun i =>
    hηc.fderiv_apply (𝕜 := ℝ) _
  have cγ : Continuous fun x => ((γ x ^ 2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (hγ.continuous.pow 2)
  have j1 : ∀ i, Integrable fun x => ((γ x ^ 2 : ℝ) : ℂ) * U i x * fderiv ℝ η x (𝐞 i) := fun i =>
    ((cγ.mul (hU i)).mul (cη i)).integrable_of_hasCompactSupport (dη i).mul_left
  have j2 : ∀ i, Integrable fun x =>
      (((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) * fderiv ℝ η x (𝐞 i) := fun i =>
    integrable_mul_test ((memLp_mul_ball cγ (hg i) (hgs i)).add
      (memLp_fluxOf hHm hHs hHb hδ hU hg i)) (cη i) (dη i)
  have e : ∀ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * (U i x + g i x) + fluxOf H U g i x) *
      fderiv ℝ η x (𝐞 i) = (∫ x, ((γ x ^ 2 : ℝ) : ℂ) * U i x * fderiv ℝ η x (𝐞 i)) +
        ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) * fderiv ℝ φ x (𝐞 i) := fun i => by
    have e' : ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) * fderiv ℝ φ x (𝐞 i) =
        ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) * fderiv ℝ η x (𝐞 i) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R
        · simp only [hev x hx i]
        · simp [hgs i x hx, fluxOf, hHs x hx])
    rw [e', ← integral_add (j1 i) (j2 i)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  simp only [e, Finset.sum_add_distrib, h1, zero_add] at h2
  exact h2

end MathlibExt.Analysis.Scattering.IsotropicCorrector3D
