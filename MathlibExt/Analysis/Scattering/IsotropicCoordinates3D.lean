/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicBootstrap3D
public import MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
public import MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

/-!
# Coordinates near a variable isotropic background

Let `Y` be a smooth solution of `div (γ² ∇Y) = 0` near the closed cube `Q_ℓ`, and let `P`, zero off
the cube and small in `C¹⁸`, be such that `γ² · 1 + P` has the boundary data of `γ² · 1`. Then there
is a function `v`, zero off the open cube and small in `C⁶`, with
`div ((γ² · 1 + P) ∇(Y + v)) = 0`.

## Route

`v` is the corrector of `IsotropicBoundaryData3D`. With `b = ∇ log γ²` and `M = P / γ²` it solves
`div (∇v + M ∇(Y + v)) = -b · (∇v + M ∇(Y + v))`, which has the form of
`IsotropicBootstrap3D.lintegral_grad_le`. The low frequencies are controlled by the energy estimate
`‖∇v‖ ≤ C ‖P ∇Y‖`.

## Main results

* `exists_small_rep_of_hat`: a bound for the transform of the gradient gives one in `C⁶`.
* `weak_shift`: the equation divided by `γ²`.
* `exists_small_coord`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff

namespace MathlibExt.Analysis.Scattering.IsotropicCoordinates3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D (hat)
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D hiding exists_real_solution
open MathlibExt.Analysis.Scattering.NearConstantBootstrap3D (pHat)
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D
open MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
open MathlibExt.Analysis.Scattering.IsotropicBootstrap3D
open MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `3 × 3` real matrices. -/
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### From the transform to the function -/

theorem isWeakGrad_ext_real {L : ℝ} (hL : 0 < L) {U : H1Box3 L} (hU : U ∈ H10Box3 L hL) :
    IsWeakGrad (fun x => (ext0 U 0 x : ℂ)) fun i x => (ext0 U i.succ x : ℂ) := by
  intro φ hφ hφc i
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hic : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have I0 : ∀ {ψ : R3 → ℝ} (k), Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => ext0 U k x * ψ x := fun k h1 h2 =>
    (memLp_ext0 U k).integrable_mul (h1.memLp_of_hasCompactSupport (p := 2) h2)
  have hdr := continuous_gradVec_coord_h1 (hr.of_le (by simp)) i
  have hdi := continuous_gradVec_coord_h1 (hi.of_le (by simp)) i
  have h1 := weakGrad_ext hL hU hr hrc i
  have h2 := weakGrad_ext hL hU hi hic i
  have h3 := I0 0 hdr (hrc.fderiv_apply (𝕜 := ℝ) _)
  have h4 := I0 0 hdi (hic.fderiv_apply (𝕜 := ℝ) _)
  simp only [gradVec_re hφ] at h3
  simp only [gradVec_im hφ] at h4
  rw [integral_ofReal_mul h3 h4,
    integral_ofReal_mul (I0 i.succ hr.continuous hrc) (I0 i.succ hi.continuous hic)]
  simp only [← gradVec_re hφ, ← gradVec_im hφ]
  rw [h1, h2]
  push_cast; ring

/-- If the transform of `∇U`, `U ∈ H¹₀(Q_L)`, has weighted integral at most `D`, then `U` agrees
with a function that is zero off the open cube and at most `(1 + L) D` in `C⁶`. -/
theorem exists_small_rep_of_hat {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D) {U : H1Box3 L}
    (hU : U ∈ H10Box3 L hL)
    (hest : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ 5) *
      ∑ i, ‖hat (fun x => (ext0 U (Fin.succ i) x : ℂ)) κ‖ₑ ≤ ENNReal.ofReal D) :
    ∃ v : R3 → ℝ, Small 6 ((1 + L) * D) v ∧
      (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → v x = 0) ∧
      ∀ i, (fun x => gradVec v x i) =ᵐ[volume] ext0 U i.succ := by
  have hball := boxSetND_subset_closedBall hL
  have hm : ∀ k, MemLp (fun x => (ext0 U k x : ℂ)) 2 := fun k => (memLp_ext0 U k).ofReal
  have hgrad := isWeakGrad_ext_real hL hU
  have hz : ∀ k x, x ∉ Metric.closedBall (0 : R3) L → (ext0 U k x : ℂ) = 0 := fun k x hx => by
    rw [ext0_of_notMem _ _ fun h => hx (hball h)]; rfl
  obtain ⟨w, hwC, hwe, hwb⟩ := exists_smooth_rep 5 (hm 0) (fun i => hm i.succ) (hz 0)
    (fun i => hz i.succ) hgrad (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hest)
  have hΘ : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ D := fun k h1 h2 x => by
    refine (hwb k h1 h2 x).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hest).trans ?_)
    rw [ENNReal.toReal_ofReal hD]
  set v : R3 → ℝ := fun x => (w x).re
  have hvC : ContDiff ℝ 6 v := Complex.reCLM.contDiff.comp hwC
  have hve : v =ᵐ[volume] ext0 U 0 := by
    filter_upwards [hwe] with x hx
    simp only [v, hx, Complex.ofReal_re]
  have hvb : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ D := fun k h1 h2 x => by
    have h3 := Complex.reCLM.norm_iteratedFDeriv_comp_left hwC.contDiffAt
      (by exact_mod_cast h2 : (k : ℕ∞ω) ≤ ((5 + 1 : ℕ) : ℕ∞ω)) (x := x)
    rw [Complex.reCLM_norm, one_mul] at h3
    exact h3.trans (hΘ k h1 h2 x)
  have hv0 : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → v x = 0 := by
    refine eq_zero_of_le_abs hL hvC.continuous fun x hx => ?_
    have ho : IsOpen {x : R3 | ∃ j, L / 2 < |x j|} := by
      rw [show {x : R3 | ∃ j, L / 2 < |x j|} = ⋃ j, {x : R3 | L / 2 < |x j|} by ext; simp]
      exact isOpen_iUnion fun j => isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := v) (g := fun _ => 0) ?_ ho
      hvC.continuous.continuousOn continuousOn_const hx
    filter_upwards [ae_restrict_of_ae hve, ae_restrict_mem ho.measurableSet] with y h1 h2
    rw [h1, ext0_of_notMem _ _ (notMem_of_lt_abs h2)]
  have hvd := hvC.differentiable (by norm_num)
  have hsup : ∀ x, |v x| ≤ D * L := fun x => by
    by_cases hx : ∃ j, L / 2 ≤ |x j|
    · rw [hv0 x hx, abs_zero]; positivity
    · push Not at hx
      have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
        (C := D) (fun z _ => hvd z)
        (fun z _ => by simpa [norm_iteratedFDeriv_one] using hvb 1 le_rfl (by norm_num) z)
        (mem_univ (x + L • 𝐞 0)) (mem_univ x)
      rw [hv0 (x + L • 𝐞 0) ⟨0, ?_⟩, sub_zero, Real.norm_eq_abs] at h1
      · refine h1.trans (le_of_eq ?_)
        rw [sub_add_cancel_left, norm_neg, norm_smul]
        simp [abs_of_pos hL]
      · have := (abs_lt.1 (hx 0)).1
        have h2 : (x + L • 𝐞 0 : R3) 0 = x 0 + L := by simp
        rw [h2]
        exact le_trans (by linarith) (le_abs_self _)
  refine ⟨v, ⟨hvC, fun k hk x => ?_⟩, hv0, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hsup x).trans (by nlinarith)
    · exact (hvb k h hk x).trans (by nlinarith [mul_nonneg hD hL.le])
  · have hv1 : ContDiff ℝ 1 v := hvC.of_le (by norm_num)
    have hdc := continuous_gradVec_coord_h1 hv1 i
    refine ae_eq_of_integral_contDiff_smul_eq hdc.locallyIntegrable
      ((memLp_ext0 U _).locallyIntegrable (by norm_num)) fun φ hφ hφc => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hdφ := continuous_gradVec_coord_h1 hφ1 i
    have h1 : ∫ x, v x * gradVec φ x i = -∫ x, gradVec v x i * φ x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
        ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        ((hvC.continuous.mul hdφ).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
        ((hvC.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        (fun x _ => hvd x) (fun x _ => hφ1.differentiable (by norm_num) x)
    have h2 : ∫ x, v x * gradVec φ x i = ∫ x, ext0 U 0 x * gradVec φ x i :=
      integral_congr_ae (by filter_upwards [hve] with x hx; rw [hx])
    have h3 := weakGrad_ext hL hU hφ hφc i
    simp only [smul_eq_mul, mul_comm (φ _)]
    linarith

/-! ### The equation divided by `γ²` -/

/-- The logarithmic derivative `∂_i γ² / γ²`. -/
def logGrad (γ : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := gradVec (fun y => γ y ^ 2) x i / γ x ^ 2

theorem contDiff_logGrad {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (i : Fin 3) :
    ContDiff ℝ ∞ (logGrad γ i) :=
  (((hγ.pow 2).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).div (hγ.pow 2)
    fun x => (pow_pos (hpos x) 2).ne'

/-- If `div (γ² q) = 0` near the ball of radius `ℓ`, off which `q = 0`, then
`div q = -∇ log γ² · q` on `ℝ³`. -/
theorem weak_shift {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {ℓ R' : ℝ} (hℓ : 0 < ℓ)
    (hR : ℓ < R') {q : Fin 3 → R3 → ℝ} (hq : ∀ i, Integrable (q i))
    (hq0 : ∀ i x, x ∉ Metric.closedBall (0 : R3) ℓ → q i x = 0)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' → ∑ i, ∫ x, γ x ^ 2 * q i x * gradVec φ x i = 0)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∑ i, ∫ x, q i x * gradVec ψ x i = ∫ x, (∑ i, logGrad γ i x * q i x) * ψ x := by
  let χ : ContDiffBump (0 : R3) := ⟨(2 * ℓ + R') / 3, (ℓ + 2 * R') / 3, by linarith, by linarith⟩
  have hg2 : ContDiff ℝ ∞ fun y => γ y ^ 2 := hγ.pow 2
  have hp2 : ∀ x, γ x ^ 2 ≠ 0 := fun x => (pow_pos (hpos x) 2).ne'
  have hφ : ContDiff ℝ ∞ fun x => χ x * (ψ x / γ x ^ 2) := χ.contDiff.mul (hψ.div hg2 hp2)
  have hφc : HasCompactSupport fun x => χ x * (ψ x / γ x ^ 2) := χ.hasCompactSupport.mul_right
  have hφs : tsupport (fun x => χ x * (ψ x / γ x ^ 2)) ⊆ Metric.ball (0 : R3) R' := by
    refine (tsupport_mul_subset_left (f := χ)).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (ℓ + 2 * R') / 3 < R' by linarith)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd : ∀ x ∈ Metric.closedBall (0 : R3) ℓ, ∀ i,
      gradVec (fun x => χ x * (ψ x / γ x ^ 2)) x i =
        gradVec ψ x i / γ x ^ 2 - ψ x * logGrad γ i x / γ x ^ 2 := by
    intro x hx i
    have hxb : x ∈ Metric.ball (0 : R3) ((2 * ℓ + R') / 3) :=
      Metric.closedBall_subset_ball (show ℓ < (2 * ℓ + R') / 3 by linarith) hx
    have hev : (fun x => χ x * (ψ x / γ x ^ 2)) =ᶠ[nhds x] fun x => ψ x / γ x ^ 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
    have h1 := (hψ1.differentiable (by simp) x).hasFDerivAt.mul
      ((hasDerivAt_inv (hp2 x)).comp_hasFDerivAt x (hg2.differentiable (by simp) x).hasFDerivAt)
    have h1' : HasFDerivAt (fun x => ψ x / γ x ^ 2) _ x := h1
    rw [gradVec, hev.fderiv_eq, h1'.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, logGrad, gradVec,
      Function.comp_apply]
    field_simp [(hpos x).ne']
    ring
  have hcψ : ∀ i, Continuous fun x => gradVec ψ x i := continuous_gradVec_coord_h1 hψ1
  have hcψc : ∀ i, HasCompactSupport fun x => gradVec ψ x i := fun i =>
    hψc.fderiv_apply (𝕜 := ℝ) _
  have i1 : ∀ i, Integrable fun x => q i x * gradVec ψ x i := fun i => by
    obtain ⟨M, hM⟩ := (hcψc i).exists_bound_of_continuous (hcψ i)
    exact (hq i).mul_bdd (hcψ i).aestronglyMeasurable (Eventually.of_forall hM)
  have hcl : ∀ i, Continuous fun x => logGrad γ i x * ψ x := fun i =>
    (contDiff_logGrad hγ hpos i).continuous.mul hψ.continuous
  have i2 : ∀ i, Integrable fun x => q i x * (logGrad γ i x * ψ x) := fun i => by
    obtain ⟨M, hM⟩ := (hψc.mul_left (f := logGrad γ i)).exists_bound_of_continuous (hcl i)
    exact (hq i).mul_bdd (hcl i).aestronglyMeasurable (Eventually.of_forall hM)
  have h0 := h _ hφ hφc hφs
  have e : ∀ i, ∫ x, γ x ^ 2 * q i x * gradVec (fun x => χ x * (ψ x / γ x ^ 2)) x i =
      (∫ x, q i x * gradVec ψ x i) - ∫ x, q i x * (logGrad γ i x * ψ x) := fun i => by
    rw [← integral_sub (i1 i) (i2 i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) ℓ
    · simp only [hd x hx i]
      field_simp [(hpos x).ne']
    · simp [hq0 i x hx]
  simp only [e, Finset.sum_sub_distrib] at h0
  rw [sub_eq_zero.1 h0, ← integral_finsetSum _ fun i _ => i2 i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A real weak equation, tested with complex functions. -/
theorem weak_complex {q : Fin 3 → R3 → ℝ} {t : R3 → ℝ} (hq : ∀ i, Integrable (q i))
    (ht : Integrable t) (h : ∀ ψ : R3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∑ i, ∫ x, q i x * gradVec ψ x i = ∫ x, t x * ψ x) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, (q i x : ℂ) * fderiv ℝ φ x (𝐞 i) = ∫ x, (t x : ℂ) * φ x := by
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ ∞ fun y => (φ y).im := imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hic : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have I0 : ∀ {f ψ : R3 → ℝ}, Integrable f → Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => f x * ψ x := fun hf h1 h2 => by
    obtain ⟨M, hM⟩ := h2.exists_bound_of_continuous h1
    exact hf.mul_bdd h1.aestronglyMeasurable (Eventually.of_forall hM)
  have j1 := fun i => I0 (hq i) (continuous_gradVec_coord_h1 (hr.of_le (by simp)) i)
    (hrc.fderiv_apply (𝕜 := ℝ) _)
  have j2 := fun i => I0 (hq i) (continuous_gradVec_coord_h1 (hi.of_le (by simp)) i)
    (hic.fderiv_apply (𝕜 := ℝ) _)
  have h1 := h _ hr hrc
  have h2 := h _ hi hic
  simp only [gradVec_re hφ] at j1 h1
  simp only [gradVec_im hφ] at j2 h2
  rw [integral_ofReal_mul (I0 ht hr.continuous hrc) (I0 ht hi.continuous hic), ← h1, ← h2]
  simp only [fun i => integral_ofReal_mul (j1 i) (j2 i), Finset.sum_add_distrib, ofReal_sum,
    Finset.sum_mul]

/-! ### Bounds -/

/-- A function that is small in `C¹⁸` and supported in a ball has a small weighted transform. -/
theorem nice_of_small (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (f : R3 → ℝ), Small 18 δ f →
    (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      Nice 5 R (ENNReal.ofReal (B * δ)) fun x => (f x : ℂ) := by
  obtain ⟨B, hB, h⟩ := lintegral_pHat_le R
  refine ⟨B, hB, fun δ f hf hs => ⟨continuous_ofReal.comp hf.1.continuous, fun x hx => by
    simp [hs x hx], ?_⟩⟩
  refine (lintegral_mono fun κ => ?_).trans (h δ (fun x => Matrix.of fun _ _ => f x)
    (fun _ _ => hf) fun x hx => by ext; simp [hs x hx])
  unfold bigWt pHat
  gcongr
  exact (Finset.single_le_sum (f := fun _ : Fin 3 => ‖hat (fun x => (f x : ℂ)) κ‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ 0)).trans (Finset.single_le_sum
      (f := fun _ : Fin 3 => ∑ _j : Fin 3, ‖hat (fun x => (f x : ℂ)) κ‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ 0))

/-- `∑ ∫ |∂_i U| ≤ (3 |Q_ℓ|)^{1/2} ‖∇U‖`. -/
theorem sum_integral_ext0_le {ℓ : ℝ} (U : H1Box3 ℓ) :
    ∑ i, ∫ x, ‖(ext0 U (Fin.succ i) x : ℂ)‖ ≤
      √(h1GradNormSq ℓ U) * √(3 * (μBox3 ℓ).real univ) := by
  have h := abs_integral_sum_le (ℓ := ℓ) (a := fun x i => |gradAt U x i|) (b := fun _ _ => 1)
    (fun i => (memLp_gradAt U i).abs) fun i => memLp_const 1
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const, smul_eq_mul] at h
  rw [← h1GradNormSq_eq] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h.trans_eq ?_))
  · have hi : ∀ i, Integrable (fun x => |gradAt U x i|) (μBox3 ℓ) := fun i =>
      ((memLp_gradAt U i).abs).integrable (by norm_num)
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 ℓ) fun x hx => by
      simp [ext0_of_notMem _ _ hx]]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 ℓ) fun x hx => ?_
    simp [ext0, indicator_of_mem hx, gradAt]
  · congr 2; push_cast; ring

/-- `‖P ∇Y‖ ≤ 3 ε A (3 |Q_ℓ|)^{1/2}` if the entries of `P` are at most `ε` and `|∂_j Y| ≤ A`. -/
theorem mulGrad_emb_le {ℓ ε A : ℝ} (hℓ : 0 < ℓ) (hε : 0 ≤ ε) (hA : 0 ≤ A) {P : R3 → M3}
    (hP : ∀ x i j, |P x i j| ≤ ε) {Y : R3 → ℝ} (hY : ContDiff ℝ 1 Y)
    (hYA : ∀ x ∈ boxSetND b3 ℓ, ∀ j, |gradVec Y x j| ≤ A) :
    √(∫ x, ∑ i, mulGrad P (embH1 ℓ hℓ Y hY) x i ^ 2 ∂(μBox3 ℓ)) ≤
      3 * ε * A * √(3 * (μBox3 ℓ).real univ) := by
  have h1 : ∫ x, ∑ i, mulGrad P (embH1 ℓ hℓ Y hY) x i ^ 2 ∂(μBox3 ℓ) ≤
      ∫ _x, 3 * (3 * ε * A) ^ 2 ∂(μBox3 ℓ) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _) (integrable_const _) ?_
    filter_upwards [(memLp_two_μBox3_of_continuous ℓ (continuous_jet4 hY)).coeFn_toLp,
      ae_restrict_mem (measurableSet_boxSetND b3 ℓ)] with x h1 hx
    have h1' : (embH1 ℓ hℓ Y hY).1 x = jet4 Y x := h1
    have h2 : ∀ j, gradAt (embH1 ℓ hℓ Y hY) x j = gradVec Y x j := fun j => by
      simp [gradAt, h1', jet4]
    have h3 : ∀ i, mulGrad P (embH1 ℓ hℓ Y hY) x i ^ 2 ≤ (3 * ε * A) ^ 2 := fun i => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |mulGrad P (embH1 ℓ hℓ Y hY) x i| = |∑ j, P x i j * gradVec Y x j| := by
            simp only [mulGrad, Matrix.mulVec, dotProduct, h2]
        _ ≤ ∑ _j : Fin 3, ε * A := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul (hP x i j) (hYA x hx j) (abs_nonneg _) hε)
        _ = _ := by simp; ring
    calc ∑ i, mulGrad P (embH1 ℓ hℓ Y hY) x i ^ 2 ≤ ∑ _i : Fin 3, (3 * ε * A) ^ 2 :=
          Finset.sum_le_sum fun i _ => h3 i
      _ = _ := by simp
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [integral_const, smul_eq_mul, show (μBox3 ℓ).real univ * (3 * (3 * ε * A) ^ 2) =
    (3 * ε * A) ^ 2 * (3 * (μBox3 ℓ).real univ) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-! ### One coordinate -/

theorem flux_identity {γ : R3 → ℝ} {x : R3} (h : γ x ^ 2 ≠ 0) (P : M3) (y g : Fin 3 → ℝ)
    (i : Fin 3) :
    γ x ^ 2 * (g i + (∑ j, P i j * (γ x ^ 2)⁻¹ * y j + ∑ j, P i j * (γ x ^ 2)⁻¹ * g j)) =
      (∑ j, (isoMat γ x + P) i j * (y j + g j)) - ∑ j, isoMat γ x i j * y j := by
  have e1 : ∀ (a : ℝ) (j : Fin 3), γ x ^ 2 * (P i j * (γ x ^ 2)⁻¹ * a) = P i j * a :=
    fun a j => by rw [show γ x ^ 2 * (P i j * (γ x ^ 2)⁻¹ * a) = γ x ^ 2 * (γ x ^ 2)⁻¹ *
      (P i j * a) by ring, mul_inv_cancel₀ h, one_mul]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_isoMat, mul_add,
    Finset.mul_sum, e1]
  ring

/-- The equation of a corrector `U` of `Y`, divided by `γ²`. The coefficients `M`, `S`, `T`, `e` are
prescribed on the cube only. -/
theorem corrector_equation {ℓ R' : ℝ} (hℓ : 0 < ℓ) (hR : ℓ < R') {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {Y : R3 → ℝ} (hY1 : ContDiff ℝ 1 Y)
    (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j) {P : R3 → M3}
    (hAc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
    (hPs : ∀ x, x ∉ boxSetND b3 ℓ → P x = 0) (hYs : IsRealSol (isoMat γ) R' Y) {U : H1Box3 ℓ}
    (hUs : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' → ∑ i, ∫ x, (∑ j, (isoMat γ x + P x) i j *
        (gradVec Y x j + ext0 U j.succ x)) * gradVec φ x i = 0)
    {M : Fin 3 → Fin 3 → R3 → ℝ} {S e : Fin 3 → R3 → ℝ} {T : R3 → ℝ}
    (hM : ∀ i j, ∀ x ∈ boxSetND b3 ℓ, M i j x = P x i j * (γ x ^ 2)⁻¹)
    (hS : ∀ i, ∀ x ∈ boxSetND b3 ℓ, S i x = ∑ j, M i j x * gradVec Y x j)
    (hS0 : ∀ i x, x ∉ boxSetND b3 ℓ → S i x = 0)
    (hT : ∀ x ∈ boxSetND b3 ℓ, T x = ∑ i, logGrad γ i x * S i x)
    (hT0 : ∀ x, x ∉ boxSetND b3 ℓ → T x = 0)
    (he : ∀ j, ∀ x ∈ boxSetND b3 ℓ, e j x = logGrad γ j x + ∑ i, logGrad γ i x * M i j x)
    (iq : ∀ i, Integrable fun x => ext0 U (Fin.succ i) x +
      (S i x + ∑ j, M i j x * ext0 U (Fin.succ j) x)) :
    ∀ ψ : R3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∑ i, ∫ x, (ext0 U (Fin.succ i) x + (S i x + ∑ j, M i j x * ext0 U (Fin.succ j) x)) *
        gradVec ψ x i = ∫ x, (T x + ∑ j, e j x * ext0 U (Fin.succ j) x) * ψ x := by
  have hball := boxSetND_subset_closedBall hℓ
  have hg0 : ∀ i x, x ∉ boxSetND b3 ℓ → ext0 U i x = 0 := fun i x hx => ext0_of_notMem _ _ hx
  set q : Fin 3 → R3 → ℝ := fun i x => ext0 U (Fin.succ i) x +
    (S i x + ∑ j, M i j x * ext0 U (Fin.succ j) x) with hq
  have hq0 : ∀ i x, x ∉ boxSetND b3 ℓ → q i x = 0 := fun i x hx => by
    simp only [q, hg0 _ x hx, hS0 i x hx, mul_zero, Finset.sum_const_zero, add_zero]
  have hγq : ∀ i x, γ x ^ 2 * q i x =
      (∑ j, (isoMat γ x + P x) i j * (gradVec Y x j + ext0 U j.succ x)) -
        ∑ j, isoMat γ x i j * gradVec Y x j := fun i x => by
    by_cases hx : x ∈ boxSetND b3 ℓ
    · simp only [q, hS i x hx, hM _ _ x hx]
      exact flux_identity (pow_pos (hpos x) 2).ne' (P x) (fun j => gradVec Y x j)
        (fun j => ext0 U j.succ x) i
    · simp [hq0 i x hx, hPs x hx, hg0 _ x hx]
  intro ψ hψ hψc
  have h := weak_shift hγ hpos hℓ hR iq (fun i x hx => hq0 i x fun h => hx (hball h)) (by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have j1 : ∀ i, Integrable fun x => (∑ j, (isoMat γ x + P x) i j *
        (gradVec Y x j + ext0 U j.succ x)) * gradVec φ x i := fun i => by
      have h := integrable_fluxR_mul (H := fun x => isoMat γ x + P x - 1) (by simpa using hAc)
        hY1 U i (continuous_gradVec_coord_h1 hφ1 i) (hφc.fderiv_apply (𝕜 := ℝ) _)
      simpa [fluxR] using h
    have j2 := integrable_flux0 h0c hY1 hφ1 hφc
    have h3 : ∀ i, ∫ x, γ x ^ 2 * q i x * gradVec φ x i =
        (∫ x, (∑ j, (isoMat γ x + P x) i j * (gradVec Y x j + ext0 U j.succ x)) *
          gradVec φ x i) - ∫ x, (∑ j, isoMat γ x i j * gradVec Y x j) * gradVec φ x i :=
      fun i => by
        rw [← integral_sub (j1 i) (j2 i)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hγq]; ring)
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, hUs φ hφ hφc hφs,
      hYs φ hφ hφc hφs, sub_zero]) hψ hψc
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 ℓ
  · simp only [hT x hx, he _ x hx, Fin.sum_univ_three]
    ring
  · simp only [hT0 x hx, hg0 _ x hx, hS0 _ x hx, mul_zero, Finset.sum_const_zero,
      add_zero, zero_mul]

/-- The coefficients of the equation: functions on `ℝ³`, bounded in `C¹⁸`, with the values of
`corrector_equation` on the cube. -/
theorem exists_coefficients {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) {Y : R3 → ℝ} (hY : ContDiff ℝ ∞ Y) :
    ∃ ρ C₀ C₁ : ℝ, ℓ ≤ ρ ∧ 0 ≤ C₀ ∧ 1 ≤ C₁ ∧
      (∀ x ∈ boxSetND b3 ℓ, ∀ j, |gradVec Y x j| ≤ C₀) ∧
      ∀ (ε : ℝ) (P : R3 → M3), ε ≤ 1 → MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      ∃ (M : Fin 3 → Fin 3 → R3 → ℝ) (S e : Fin 3 → R3 → ℝ) (T : R3 → ℝ),
        ((∀ i j, Small 18 (C₁ * ε) (M i j)) ∧ (∀ i, Small 18 (C₁ * ε) (S i)) ∧
          Small 18 (C₁ * ε) T ∧ ∀ j, Small 18 C₁ (e j)) ∧
        ((∀ i j x, x ∉ boxSetND b3 ℓ → M i j x = 0) ∧ (∀ i x, x ∉ boxSetND b3 ℓ → S i x = 0) ∧
          (∀ x, x ∉ boxSetND b3 ℓ → T x = 0) ∧
          ∀ j x, x ∉ Metric.closedBall (0 : R3) ρ → e j x = 0) ∧
        (∀ i j, ∀ x ∈ boxSetND b3 ℓ, M i j x = P x i j * (γ x ^ 2)⁻¹) ∧
        (∀ i, ∀ x ∈ boxSetND b3 ℓ, S i x = ∑ j, M i j x * gradVec Y x j) ∧
        (∀ x ∈ boxSetND b3 ℓ, T x = ∑ i, logGrad γ i x * S i x) ∧
        ∀ j, ∀ x ∈ boxSetND b3 ℓ, e j x = logGrad γ j x + ∑ i, logGrad γ i x * M i j x := by
  have hball := boxSetND_subset_closedBall hℓ
  have hp2 : ∀ x, γ x ^ 2 ≠ 0 := fun x => (pow_pos (hpos x) 2).ne'
  -- the fixed functions, cut off
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff ℓ
  obtain ⟨ρ₀, hρ₀⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : R3)
  set ρ := max ℓ ρ₀
  have hχ0 : ∀ x, x ∉ Metric.closedBall (0 : R3) ρ → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx
      (Metric.closedBall_subset_closedBall (le_max_right _ _) (hρ₀ h))
  have hout : ∀ x, x ∉ Metric.closedBall (0 : R3) ρ → x ∉ boxSetND b3 ℓ := fun x hx h =>
    hx (Metric.closedBall_subset_closedBall (le_max_left _ _) (hball h))
  set α : R3 → ℝ := fun x => χ x * (γ x ^ 2)⁻¹
  set β : Fin 3 → R3 → ℝ := fun i x => χ x * logGrad γ i x
  set Z : Fin 3 → R3 → ℝ := fun j x => χ x * gradVec Y x j
  have hYd : ∀ j, ContDiff ℝ ∞ fun x => gradVec Y x j := fun j =>
    (hY.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h18 : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (18 : ℕ) f := fun h =>
    contDiff_infty.mp h 18
  obtain ⟨a₁, ha₁⟩ := exists_small (n := 18) (f := α)
    (h18 (hχ.mul ((hγ.pow 2).inv hp2))) hχc.mul_right
  choose a₂ ha₂ using fun i => exists_small (n := 18) (f := β i)
    (h18 (hχ.mul (contDiff_logGrad hγ hpos i))) hχc.mul_right
  choose a₃ ha₃ using fun i => exists_small (n := 18) (f := Z i)
    (h18 (hχ.mul (hYd i))) hχc.mul_right
  set C₀ : ℝ := 1 + a₁ + ∑ i, a₂ i + ∑ i, a₃ i
  have p1 := ha₁.nonneg
  have p2 := fun i => (ha₂ i).nonneg
  have p3 := fun i => (ha₃ i).nonneg
  have s2 : 0 ≤ ∑ i, a₂ i := Finset.sum_nonneg fun i _ => p2 i
  have s3 : 0 ≤ ∑ i, a₃ i := Finset.sum_nonneg fun i _ => p3 i
  have hC₀ : 1 ≤ C₀ := by simp only [C₀]; linarith
  have hα : Small 18 C₀ α := ha₁.mono (by simp only [C₀]; linarith)
  have hβ : ∀ i, Small 18 C₀ (β i) := fun i => (ha₂ i).mono (by
    have := Finset.single_le_sum (f := a₂) (fun i _ => p2 i) (Finset.mem_univ i)
    simp only [C₀]; linarith)
  have hZ : ∀ i, Small 18 C₀ (Z i) := fun i => (ha₃ i).mono (by
    have := Finset.single_le_sum (f := a₃) (fun i _ => p3 i) (Finset.mem_univ i)
    simp only [C₀]; linarith)
  set A : ℝ := 2 ^ 18 * C₀ with hAdef
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith
  have hC₀A : C₀ ≤ A := by simp only [A]; nlinarith
  set C₁ : ℝ := 9 * A ^ 3
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith [sq_nonneg A]
  have hC₁ : 1 ≤ C₁ := by simp only [C₁]; nlinarith
  refine ⟨ρ, C₀, C₁, le_max_left _ _, by linarith, hC₁, fun x hx j => by
    simpa [Z, hχ1 x (hball hx)] using (hZ j).abs_le x, fun ε P hε1 hP hPs => ?_⟩
  have hε0 : 0 ≤ ε := hP.nonneg
  set M : Fin 3 → Fin 3 → R3 → ℝ := fun i j x => P x i j * α x
  set S : Fin 3 → R3 → ℝ := fun i x => ∑ j, M i j x * Z j x
  set T : R3 → ℝ := fun x => ∑ i, β i x * S i x
  set e : Fin 3 → R3 → ℝ := fun j x => β j x + ∑ i, β i x * M i j x
  have hM0 : ∀ i j x, x ∉ boxSetND b3 ℓ → M i j x = 0 := fun i j x hx => by simp [M, hPs x hx]
  have hS0 : ∀ i x, x ∉ boxSetND b3 ℓ → S i x = 0 := fun i x hx => by
    simp only [S, hM0 _ _ x hx, zero_mul, Finset.sum_const_zero]
  have hMs : ∀ i j, Small 18 (A * ε) (M i j) := fun i j =>
    ((hP i j).mul hα).mono (le_of_eq (by simp only [A]; ring))
  have hSs : ∀ i, Small 18 (3 * (A ^ 2 * ε)) (S i) := fun i =>
    Small.sum fun j => ((hMs i j).mul (hZ j)).mono (le_of_eq (by simp only [A]; ring))
  have hTs : Small 18 (3 * (3 * (A ^ 3 * ε))) T :=
    Small.sum fun i => ((hβ i).mul (hSs i)).mono (le_of_eq (by simp only [A]; ring))
  have hes : ∀ j, Small 18 (C₀ + 3 * (A ^ 2 * ε)) (e j) := fun j =>
    (hβ j).add (Small.sum fun i => ((hβ i).mul (hMs i j)).mono (le_of_eq (by simp only [A]; ring)))
  have hAε : A ^ 2 * ε ≤ A ^ 2 := mul_le_of_le_one_right (by positivity) hε1
  refine ⟨M, S, e, T, ⟨fun i j => (hMs i j).mono (by simp only [C₁]; gcongr; nlinarith),
    fun i => (hSs i).mono (by simp only [C₁]; rw [← mul_assoc]; gcongr; nlinarith),
    hTs.mono (le_of_eq (by simp only [C₁]; ring)),
    fun j => (hes j).mono (by simp only [C₁]; nlinarith)⟩,
    ⟨hM0, hS0, fun x hx => ?_, fun j x hx => ?_⟩,
    fun i j x hx => ?_, fun i x hx => ?_, fun x hx => ?_, fun j x hx => ?_⟩
  · simp [T, hS0 _ x hx]
  · simp [e, β, hχ0 x hx]
  · simp [M, α, hχ1 x (hball hx)]
  · simp [S, Z, hχ1 x (hball hx)]
  · simp [T, β, hχ1 x (hball hx)]
  · simp [e, β, hχ1 x (hball hx)]

/-- **One coordinate near a variable background.** Let `div (γ² ∇Y) = 0` in a ball containing the
closed cube `Q_ℓ`. If `P`, zero off `Q_ℓ`, is `ε`-small in `C¹⁸` and `γ² · 1 + P` has the boundary
data of `γ² · 1`, there is `v`, zero off the open cube and `B ε`-small in `C⁶`, with
`div ((γ² · 1 + P) ∇(Y + v)) = 0` in that ball. -/
theorem exists_small_coord {ℓ R' c C : ℝ} (hℓ : 0 < ℓ) (hR : ℓ < R') (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {Y : R3 → ℝ} (hY : ContDiff ℝ ∞ Y)
    (hYs : IsRealSol (isoMat γ) R' Y) (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
    (hE0 : IsAnisoElliptic c C (isoMat γ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B : ℝ, 0 < B ∧ ∀ (ε : ℝ) (P : R3 → M3), ε ≤ ε₀ → MSmall 18 ε P →
      (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      ∀ (hA : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
        (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x),
      HasEqualWeakH1AnisoDtN hℓ hc hA h0c hE hE0 →
      ∃ v : R3 → ℝ, Small 6 (B * ε) v ∧ (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → v x = 0) ∧
        ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Metric.ball (0 : R3) R' →
          ∑ i, ∫ x, (∑ j, (isoMat γ x + P x) i j * (gradVec Y x j + gradVec v x j)) *
            gradVec φ x i = 0 := by
  have hball := boxSetND_subset_closedBall hℓ
  have hY1 : ContDiff ℝ 1 Y := hY.of_le (by simp)
  obtain ⟨ρ, C₀, C₁, hρ, hC₀, hC₁, hYC, hcoef⟩ := exists_coefficients hℓ hγ hpos hY
  have hout : ∀ x, x ∉ Metric.closedBall (0 : R3) ρ → x ∉ boxSetND b3 ℓ := fun x hx h =>
    hx (Metric.closedBall_subset_closedBall hρ (hball h))
  obtain ⟨B, hB, hnice⟩ := nice_of_small ρ
  set K : ℝ := 24 * (B * C₁) + 1
  have hBC : 0 < B * C₁ := by positivity
  have hK : 1 ≤ K := by simp only [K]; linarith
  set V := ∫⁻ κ in Metric.closedBall (0 : R3) K, bigWt 5 κ
  have hV : V ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((1 + K) ^ (2 * 5 + 4)) *
      volume (Metric.closedBall (0 : R3) K)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (isCompact_closedBall _ _).measure_lt_top.ne) ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun κ hκ => ?_
    rw [mem_closedBall_zero_iff] at hκ
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  set W : ℝ := 3 * (μBox3 ℓ).real univ
  have hW : 0 ≤ W := by positivity
  set C₂ : ℝ := 3 * C₀ / c * √W * √W
  have hC₂ : 0 ≤ C₂ := by positivity
  set D : ℝ := 16 * (B * C₁) + 2 * (V.toReal * C₂)
  have hD : 0 < D := by positivity
  refine ⟨min 1 ((72 * (B * C₁))⁻¹), by positivity, (1 + ℓ) * D, by positivity, ?_⟩
  intro ε P hε hP hPs hAc hE hdtn
  have hε0 : 0 ≤ ε := hP.nonneg
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hε2 : 72 * (B * C₁) * ε ≤ 1 := by
    calc 72 * (B * C₁) * ε ≤ 72 * (B * C₁) * (72 * (B * C₁))⁻¹ := by
          gcongr; exact hε.trans (min_le_right _ _)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨U, hU, hUe, hUs⟩ := exists_real_solution hℓ hR hc hAc h0c hE hE0 hPs hdtn
    (by exact_mod_cast contDiff_infty.mp hY 2) hYs
  set g : Fin 3 → R3 → ℝ := fun i => ext0 U i.succ
  have hg0 : ∀ i x, x ∉ boxSetND b3 ℓ → g i x = 0 := fun i x hx => ext0_of_notMem _ _ hx
  have hg1 : ∀ i, Integrable (g i) := fun i => by
    have h := integrable_of_ball (R := ℓ) (memLp_ext0 U i.succ).ofReal fun x hx => by
      rw [ext0_of_notMem _ _ fun h => hx (hball h)]; rfl
    simpa using h.re
  -- the coefficients of the equation
  obtain ⟨M, S, e, T, ⟨hMs, hSs, hTs, hes⟩, ⟨hM0, hS0, hT0, he0⟩, eM, eS, eT, ee⟩ :=
    hcoef ε P hε1 hP hPs
  have nM := fun i j => hnice _ _ (hMs i j) fun x hx => hM0 i j x (hout x hx)
  have nS := fun i => hnice _ _ (hSs i) fun x hx => hS0 i x (hout x hx)
  have nT := hnice _ _ hTs fun x hx => hT0 x (hout x hx)
  have ne := fun j => hnice _ _ (hes j) (he0 j)
  -- the equation for `q = ∇v + M ∇(Y + v)`
  have iMg : ∀ i j, Integrable fun x => M i j x * g j x := fun i j => by
    have h := (nM i j).integrable_mul (hg1 j).ofReal
    exact h.re.congr (Eventually.of_forall fun x => by simp)
  have iS : ∀ i, Integrable (S i) := fun i => by simpa using (nS i).integrable.re
  have iT : Integrable T := by simpa using nT.integrable.re
  have ieg : ∀ j, Integrable fun x => e j x * g j x := fun j => by
    have h := (ne j).integrable_mul (hg1 j).ofReal
    exact h.re.congr (Eventually.of_forall fun x => by simp)
  set q : Fin 3 → R3 → ℝ := fun i x => g i x + (S i x + ∑ j, M i j x * g j x)
  have iq : ∀ i, Integrable (q i) := fun i =>
    (hg1 i).add ((iS i).add (integrable_finsetSum _ fun j _ => iMg i j))
  have hreal := corrector_equation hℓ hR hγ hpos hY1 h0c hAc hPs hYs hUs eM eS hS0 eT hT0 ee iq
  have hdiv : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, ((g i x : ℂ) + ((S i x : ℂ) + ∑ j, (M i j x : ℂ) * (g j x : ℂ))) *
        fderiv ℝ φ x (𝐞 i) = ∫ x, ((T x : ℂ) + ∑ j, (e j x : ℂ) * (g j x : ℂ)) * φ x := by
    intro φ hφ hφc
    have h := weak_complex iq (iT.add (integrable_finsetSum _ fun j _ => ieg j)) hreal hφ hφc
    simpa [q] using h
  -- the size of `∇v`
  have hgn : ∑ i, ENNReal.ofReal (∫ x, ‖(g i x : ℂ)‖) ≤ ENNReal.ofReal (C₂ * ε) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ((sum_integral_ext0_le U).trans ?_)
    have h1 := hUe.trans (mulGrad_emb_le hℓ hε0 hC₀
      (fun x i j => (hP i j).abs_le x) hY1 hYC)
    have h2 : √(h1GradNormSq ℓ U) ≤ 3 * ε * C₀ * √W / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact h1
    calc _ ≤ 3 * ε * C₀ * √W / c * √W := by gcongr
      _ = _ := by simp only [C₂]; ring
  have hsmall : 18 * ENNReal.ofReal (B * (C₁ * ε)) +
      ENNReal.ofReal (2 / K) * (3 * ENNReal.ofReal (B * C₁)) ≤ 1 / 2 := by
    rw [show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 / K * (3 * (B * C₁)) ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      simp only [K]; linarith
    have h2 : 18 * (B * (C₁ * ε)) ≤ 1 / 4 := by linarith
    linarith
  have hz : ∀ k x, x ∉ Metric.closedBall (0 : R3) ρ → (ext0 U k x : ℂ) = 0 := fun k x hx => by
    rw [ext0_of_notMem _ _ (hout x hx)]; rfl
  have hest := lintegral_grad_le 5 hK ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top nS nT nM ne
    (fun i => (memLp_ext0 U i.succ).ofReal) (hz 0) (fun i => hz i.succ) (isWeakGrad_ext_real hℓ hU)
    hdiv hsmall
  have hest' : _ ≤ ENNReal.ofReal (D * ε) := hest.trans (by
    calc _ ≤ 16 * ENNReal.ofReal (B * (C₁ * ε)) + 2 * (V * ENNReal.ofReal (C₂ * ε)) := by
          gcongr
          exact hgn
      _ = ENNReal.ofReal (D * ε) := by
          nth_rw 1 [← ENNReal.ofReal_toReal hV]
          rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [D]; ring)
  obtain ⟨v, hv, hv0, hvg⟩ := exists_small_rep_of_hat hℓ (by positivity) hU hest'
  refine ⟨v, by rw [mul_assoc]; exact hv, hv0, fun φ hφ hφc hφs => ?_⟩
  rw [← hUs φ hφ hφc hφs]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hvg 0, hvg 1, hvg 2] with x h0 h1 h2
  have hk : ∀ k, gradVec v x k = ext0 U k.succ x := fun k => by
    fin_cases k
    exacts [h0, h1, h2]
  simp only [hk]

end MathlibExt.Analysis.Scattering.IsotropicCoordinates3D
