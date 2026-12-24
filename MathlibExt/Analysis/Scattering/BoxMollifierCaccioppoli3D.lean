/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollifiers and Interior Estimates on `ℝᵈ` (shared regularity module)

Shared module for the 3D interior-regularity rungs (DKSU anisotropic Calderón, rung 2) and for
interior unique continuation (non-convex inclusion detection). Everything is stated on
`ℝᵈ = EuclideanSpace ℝ (Fin d)` for arbitrary `d`, in particular `d = 3`.

## Main results

* `moll ε`: an explicit radial `C^∞` mollifier of scale `ε`, nonnegative, even, supported in
  `closedBall 0 ε`, with `∫ moll ε = 1` (`integral_moll`).
* `mollify ε f = moll ε ⋆ f` for `f : ℝᵈ → ℂ`:
  `contDiff_mollify` (smooth for `f ∈ L¹_loc`),
  `fderiv_mollify_apply` (derivative falls on the kernel, `f ∈ L¹_loc`),
  `fderiv_mollify_apply_of_contDiff` (derivative commutes with mollification, `f ∈ C¹`),
  `mollify_congr_ball` (locality: `mollify ε f x` only sees `f` on `ball x ε`).
* `memLp_mollify_and_integral_sq_le` (Young: `‖moll ε ⋆ f‖_{L²} ≤ ‖f‖_{L²}`) and
  `tendsto_integral_norm_sq_mollify_sub` (`moll ε ⋆ f → f` in `L²(ℝᵈ)`).
* `tendsto_setIntegral_norm_sq_mollify_sub`: local version, `f ∈ L²(V)` for an open `V`,
  `K ⊆ V` compact: `∫_K ‖moll ε ⋆ f - f‖² → 0`.
* `laplacian_mollify_eq_integral`: `Δ(moll ε ⋆ f)(x) = ∫ Δ(moll ε)(x - y) f(y) dy`, `f ∈ L¹_loc`.
* `IsWeaklyHarmonicOn V u` (`∫ Δφ · u = 0` for real `C^∞_c` tests `φ` with `tsupport φ ⊆ V`) and
  `laplacian_mollify_eq_zero_of_weaklyHarmonic`: the mollification is classically harmonic at
  every `x` with `closedBall x ε ⊆ V`; real-valued corollary
  `laplacian_re_mollify_eq_zero_of_weaklyHarmonic`.
* `caccioppoli_ineq`, `caccioppoli_of_contDiff`: interior energy (Caccioppoli) inequality for
  `div(a ∇u) = G + div H`, `a` elliptic and bounded on a compact `S`, tested with `η² u`:
  `∫_S η² ‖∇u‖² ≤ (2 C / l) ∫_S (u² + G² + ‖H‖²)`, `C = caccConst l Λ M` explicit.

## Honest scope

Standard real analysis, not new mathematics. The weak Laplacian test class is real-valued
`C^∞` with compact support inside `V`. `L²` convergence is for the `ε → 0⁺` filter. The
Caccioppoli inequality is for real `C¹` functions and continuous data; the weak identity is
assumed only for the single test function `η² u`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D

open MeasureTheory Metric Real Set Topology Filter
open scoped ENNReal Convolution

variable {d : ℕ}

/-- `ℝᵈ` as Euclidean space. -/
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Explicit radial mollifier on `ℝᵈ` -/

/-- Smooth radial cutoff: `1` on `closedBall 0 (1/2)`, `0` outside `ball 0 1`, values in `[0,1]`. -/
noncomputable def bumpRaw (z : Rd) : ℝ :=
  1 - Real.smoothTransition (4 * (‖z‖ ^ 2 - 1 / 4))

lemma contDiff_bumpRaw : ContDiff ℝ (⊤ : ℕ∞) (bumpRaw (d := d)) := by
  unfold bumpRaw
  refine contDiff_const.sub (Real.smoothTransition.contDiff.comp ?_)
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)

lemma bumpRaw_nonneg (z : Rd) : 0 ≤ bumpRaw z := by
  unfold bumpRaw
  linarith [Real.smoothTransition.le_one (4 * (‖z‖ ^ 2 - 1 / 4))]

lemma bumpRaw_eq_one_of_norm_le {z : Rd} (hz : ‖z‖ ≤ 1 / 2) : bumpRaw z = 1 := by
  unfold bumpRaw
  have hle : 4 * (‖z‖ ^ 2 - 1 / 4) ≤ 0 := by nlinarith [norm_nonneg z]
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma bumpRaw_eq_zero_of_norm_ge {z : Rd} (hz : 1 ≤ ‖z‖) : bumpRaw z = 0 := by
  unfold bumpRaw
  have hge : 1 ≤ 4 * (‖z‖ ^ 2 - 1 / 4) := by nlinarith [norm_nonneg z]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma bumpRaw_neg (z : Rd) : bumpRaw (-z) = bumpRaw z := by
  unfold bumpRaw; rw [norm_neg]

lemma hasCompactSupport_bumpRaw : HasCompactSupport (bumpRaw (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd) 1) fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (bumpRaw_eq_zero_of_norm_ge (le_of_not_ge hlt))

/-- Total Lebesgue mass of `bumpRaw` on `ℝᵈ`. -/
noncomputable def bumpMass (d : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), bumpRaw z

lemma bumpMass_pos (d : ℕ) : 0 < bumpMass d := by
  unfold bumpMass
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  have hint : Integrable (bumpRaw (d := d)) volume :=
    contDiff_bumpRaw.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpRaw
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_pos : 0 < volume B := isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hge : (volume B).toReal ≤ ∫ z : EuclideanSpace ℝ (Fin d), bumpRaw z := by
    have h1 : (volume B).toReal =
        ∫ z : EuclideanSpace ℝ (Fin d), B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z := by
      rw [integral_indicator_one hB_meas, Measure.real]
    have hind : Integrable (B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) volume :=
      (integrable_indicator_iff hB_meas).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin))
    rw [h1]
    refine integral_mono hind hint fun z ↦ ?_
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz, Pi.one_apply,
        bumpRaw_eq_one_of_norm_le (mem_ball_zero_iff.mp hz).le]
    · rw [Set.indicator_of_notMem hz]
      exact bumpRaw_nonneg z
  linarith [ENNReal.toReal_pos hB_pos.ne' hB_fin]

/-- Normalized `C^∞` radial mollifier of scale `ε` on `ℝᵈ`. -/
noncomputable def moll (ε : ℝ) (z : Rd) : ℝ :=
  (ε ^ d * bumpMass d)⁻¹ * bumpRaw (ε⁻¹ • z)

lemma contDiff_moll (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (moll (d := d) ε) := by
  unfold moll
  exact contDiff_const.mul (contDiff_bumpRaw.comp (contDiff_const_smul ε⁻¹))

lemma moll_nonneg {ε : ℝ} (hε : 0 < ε) (z : Rd) : 0 ≤ moll ε z := by
  unfold moll
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg hε.le _) (bumpMass_pos d).le))
    (bumpRaw_nonneg _)

lemma moll_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {z : Rd} (hz : ε ≤ ‖z‖) :
    moll ε z = 0 := by
  unfold moll
  have hge : 1 ≤ ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    exact (le_inv_mul_iff₀ hε).mpr (by linarith)
  rw [bumpRaw_eq_zero_of_norm_ge hge, mul_zero]

lemma moll_neg (ε : ℝ) (z : Rd) : moll ε (-z) = moll ε z := by
  unfold moll; rw [smul_neg, bumpRaw_neg]

lemma hasCompactSupport_moll {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (moll (d := d) ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd) ε) fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (moll_eq_zero_of_norm_ge hε (le_of_not_ge hlt))

lemma tsupport_moll_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (moll (d := d) ε) ⊆ closedBall 0 ε :=
  closure_minimal (fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (moll_eq_zero_of_norm_ge hε (le_of_not_ge hlt))) isClosed_closedBall

lemma integral_moll {ε : ℝ} (hε : 0 < ε) : (∫ z : Rd, moll ε z) = 1 := by
  unfold moll
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Rd)) (bumpRaw (d := d)) ε⁻¹
      (hR := inv_nonneg.mpr hε.le),
    inv_pow, inv_inv, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]
  change (ε ^ d * bumpMass d)⁻¹ * (ε ^ d * bumpMass d) = 1
  exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hε.ne') (bumpMass_pos d).ne')

lemma integrable_moll {ε : ℝ} (hε : 0 < ε) : Integrable (moll (d := d) ε) volume :=
  (contDiff_moll ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll hε)

/-! ### 2. Convolution with a smooth compactly supported kernel; mollification -/

open ContinuousLinearMap in
/-- Derivative of `k ⋆ f` for a `C¹` compactly supported kernel and `f ∈ L¹_loc`: the
derivative falls on the kernel. -/
theorem fderiv_conv_apply {k : Rd → ℝ} (hk : HasCompactSupport k) (hk1 : ContDiff ℝ 1 k)
    {f : Rd → ℂ} (hf : LocallyIntegrable f volume) (x e : Rd) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) x e =
      ((fun t => fderiv ℝ k t e) ⋆[lsmul ℝ ℝ, volume] f) x := by
  have h := hk.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk1 hf x
  rw [h.fderiv]
  have hex := (hk.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL Rd)
    (hk1.continuous_fderiv one_ne_zero) hf x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex, convolution_def]
  rfl

lemma hasCompactSupport_fderiv_apply {k : Rd → ℝ} (hk : HasCompactSupport k) (e : Rd) :
    HasCompactSupport fun t => fderiv ℝ k t e :=
  (hk.fderiv ℝ).mono fun t ht h0 => ht (by simp [h0])

lemma contDiff_fderiv_apply {k : Rd → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (e : Rd) :
    ContDiff ℝ (⊤ : ℕ∞) fun t => fderiv ℝ k t e :=
  (hk.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const

open ContinuousLinearMap in
/-- `∂_e (k ⋆ f) = (∂_e k) ⋆ f` as functions, `k ∈ C^∞_c`, `f ∈ L¹_loc`. -/
theorem fderiv_conv_eq {k : Rd → ℝ} (hk : HasCompactSupport k) (hk1 : ContDiff ℝ (⊤ : ℕ∞) k)
    {f : Rd → ℂ} (hf : LocallyIntegrable f volume) (e : Rd) :
    (fun x => fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) x e) =
      (fun t => fderiv ℝ k t e) ⋆[lsmul ℝ ℝ, volume] f :=
  funext fun x => fderiv_conv_apply hk (hk1.of_le (by exact_mod_cast le_top)) hf x e

/-- Second derivatives of a `C²` function, as an iterated directional derivative. -/
theorem fderiv_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Rd → F} (hw : ContDiff ℝ 2 w) (x a b : Rd) :
    fderiv ℝ (fderiv ℝ w) x a b = fderiv ℝ (fun y => fderiv ℝ w y b) x a := by
  have hc : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hc (differentiableAt_const b)]
  simp

/-- Mollification `moll ε ⋆ f` of `f : ℝᵈ → ℂ`. -/
noncomputable def mollify (ε : ℝ) (f : Rd → ℂ) : Rd → ℂ :=
  moll ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma mollify_apply_sub (ε : ℝ) (f : Rd → ℂ) (z : Rd) :
    mollify ε f z = ∫ w : Rd, (moll ε w : ℂ) * f (z - w) := by
  unfold mollify
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

lemma mollify_apply (ε : ℝ) (f : Rd → ℂ) (z : Rd) :
    mollify ε f z = ∫ w : Rd, (moll ε (z - w) : ℂ) * f w := by
  unfold mollify
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

/-- **Locality:** `mollify ε f x` only depends on `f` on `ball x ε`. -/
theorem mollify_congr_ball {ε : ℝ} (hε : 0 < ε) {f g : Rd → ℂ} {x : Rd}
    (hfg : ∀ y ∈ ball x ε, f y = g y) : mollify ε f x = mollify ε g x := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ ball x ε
  · simp only [hfg w hw]
  · have hge : ε ≤ ‖x - w‖ := by
      rw [mem_ball_iff_norm, not_lt, norm_sub_rev] at hw; exact hw
    simp [moll_eq_zero_of_norm_ge hε hge]

lemma contDiff_mollify {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ} (hf : LocallyIntegrable f volume)
    {n : ℕ∞} : ContDiff ℝ n (mollify ε f) :=
  (hasCompactSupport_moll hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_moll ε |>.of_le (by exact_mod_cast le_top)) hf

/-- Derivative of the mollification of `f ∈ L¹_loc`: it falls on the kernel. -/
theorem fderiv_mollify_apply {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : LocallyIntegrable f volume) (x e : Rd) :
    fderiv ℝ (mollify ε f) x e =
      ∫ y : Rd, (fderiv ℝ (moll ε) (x - y) e : ℂ) * f y := by
  unfold mollify
  rw [fderiv_conv_apply (hasCompactSupport_moll hε)
    ((contDiff_moll ε).of_le (by exact_mod_cast le_top)) hf, convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

lemma hasFDerivAt_comp_sub_left {u : Rd → ℂ} (hu : ContDiff ℝ 1 u) (x t : Rd) :
    HasFDerivAt (fun s => u (x - s)) (-(fderiv ℝ u (x - t))) t := by
  have h := ((hu.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  refine h.congr_fderiv ?_
  ext1 v
  simp

/-- **Derivatives commute with mollification** for `f ∈ C¹`:
`∂_e (moll ε ⋆ f) = moll ε ⋆ ∂_e f`. -/
theorem fderiv_mollify_apply_of_contDiff {ε : ℝ} (hε : 0 < ε) {u : Rd → ℂ}
    (hu : ContDiff ℝ 1 u) (x e : Rd) :
    fderiv ℝ (mollify ε u) x e = mollify ε (fun y => fderiv ℝ u y e) x := by
  have hρc : HasCompactSupport (moll (d := d) ε) := hasCompactSupport_moll hε
  have hρ1 : ContDiff ℝ 1 (moll (d := d) ε) :=
    (contDiff_moll ε).of_le (by exact_mod_cast le_top)
  unfold mollify
  rw [fderiv_conv_apply hρc hρ1 hu.continuous.locallyIntegrable]
  have hDu : Continuous fun y => fderiv ℝ u y e :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg : ∀ t, HasFDerivAt (fun s => u (x - s)) (-(fderiv ℝ u (x - t))) t :=
    hasFDerivAt_comp_sub_left hu x
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := moll ε) (g := fun s => u (x - s)) (v := e) ?_ ?_ ?_
    (fun t _ => (hρ1.differentiable one_ne_zero) t) (fun t _ => (hg t).differentiableAt)
  · simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    simp only [(hg _).fderiv] at hibp
    simp only [neg_apply, smul_neg, integral_neg] at hibp
    rw [neg_eq_iff_eq_neg.mp hibp.symm, neg_neg]
  · exact (((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      (hu.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (hasCompactSupport_fderiv_apply hρc e))
  · have hfun : (fun t => moll ε t • fderiv ℝ (fun s => u (x - s)) t e) =
        fun t => moll ε t • (-(fderiv ℝ u (x - t) e)) := by
      funext t; rw [(hg t).fderiv]; rfl
    rw [hfun]
    exact (hρ1.continuous.smul (hDu.comp (continuous_const.sub continuous_id)).neg
      ).integrable_of_hasCompactSupport hρc.smul_right
  · exact (hρ1.continuous.smul (hu.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hρc.smul_right

/-! ### 3. `L²` Young inequality and `L²` convergence of mollification -/

lemma mollify_eq_zero_of_norm_ge {ε R : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : ∀ w : Rd, R ≤ ‖w‖ → f w = 0) {z : Rd} (hz : R + ε ≤ ‖z‖) :
    mollify ε f z = 0 := by
  rw [mollify_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : R ≤ ‖w‖
  · simp [hf w hw]
  · have hzw : ε ≤ ‖z - w‖ := by
      have h1 := norm_sub_norm_le z w
      linarith
    simp [moll_eq_zero_of_norm_ge hε hzw]

lemma norm_sq_mollify_le_integral {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : MemLp f 2 volume) (z : Rd) :
    ‖mollify ε f z‖ ^ 2 ≤ ∫ w : Rd, moll ε w * ‖f (z - w)‖ ^ 2 := by
  have hf_sub : MemLp (fun w : Rd ↦ f (z - w)) 2 volume := by
    have hmp : MeasurePreserving (fun w : Rd ↦ z - w) volume volume :=
      Measure.measurePreserving_sub_left volume z
    exact hf.comp_measurePreserving hmp
  have hsq_int : Integrable (fun w : Rd ↦ ‖f (z - w)‖ ^ 2) volume := hf_sub.norm.integrable_sq
  obtain ⟨M, hM⟩ := ((contDiff_moll (d := d) ε).continuous).bounded_above_of_compact_support
    (hasCompactSupport_moll hε)
  have hrad_bdd : ∀ w : Rd, moll ε w ≤ M := fun w ↦ by
    have := hM w
    rwa [Real.norm_eq_abs, abs_of_nonneg (moll_nonneg hε w)] at this
  have hM_nn : 0 ≤ M := le_trans (moll_nonneg hε 0) (hrad_bdd 0)
  have hprod_sq_int : Integrable (fun w : Rd ↦ moll ε w * ‖f (z - w)‖ ^ 2) volume := by
    refine hsq_int.const_mul M |>.mono'
      (((contDiff_moll ε).continuous.aestronglyMeasurable).mul
        (hf_sub.aestronglyMeasurable.norm.pow 2)) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (moll_nonneg hε w) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hrad_bdd w) (sq_nonneg _)
  have hprod_int : Integrable (fun w : Rd ↦ moll ε w * ‖f (z - w)‖) volume := by
    have hdom : Integrable (fun w : Rd ↦ moll ε w + moll ε w * ‖f (z - w)‖ ^ 2) volume :=
      (integrable_moll hε).add hprod_sq_int
    refine hdom.mono'
      (((contDiff_moll ε).continuous.aestronglyMeasurable).mul
        hf_sub.aestronglyMeasurable.norm) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (moll_nonneg hε w) (norm_nonneg _))]
    have h1 : ‖f (z - w)‖ ≤ 1 + ‖f (z - w)‖ ^ 2 := by nlinarith [norm_nonneg (f (z - w))]
    nlinarith [moll_nonneg hε w]
  have hnorm_le : ‖mollify ε f z‖ ≤ ∫ w : Rd, moll ε w * ‖f (z - w)‖ := by
    rw [mollify_apply_sub]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (moll_nonneg hε w)]
  have hcs : (∫ w : Rd, moll ε w * ‖f (z - w)‖) ^ 2 ≤
      (∫ w : Rd, moll ε w) * (∫ w : Rd, moll ε w * ‖f (z - w)‖ ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ w : Rd, moll ε w) +
        2 * t * (∫ w : Rd, moll ε w * ‖f (z - w)‖) +
        (∫ w : Rd, moll ε w * ‖f (z - w)‖ ^ 2) := by
      intro t
      have hnn : 0 ≤ ∫ w : Rd, moll ε w * (t + ‖f (z - w)‖) ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (moll_nonneg hε w) (sq_nonneg _)
      have hexp : (fun w : Rd ↦ moll ε w * (t + ‖f (z - w)‖) ^ 2) =
          fun w : Rd ↦ (t ^ 2 * moll ε w + 2 * t * (moll ε w * ‖f (z - w)‖)) +
            moll ε w * ‖f (z - w)‖ ^ 2 := by
        ext w; ring
      have ha1 : Integrable (fun w : Rd ↦ t ^ 2 * moll ε w) volume :=
        (integrable_moll hε).const_mul (t ^ 2)
      have ha2 : Integrable (fun w : Rd ↦ 2 * t * (moll ε w * ‖f (z - w)‖)) volume :=
        hprod_int.const_mul (2 * t)
      have ha12 : Integrable (fun w : Rd ↦
          t ^ 2 * moll ε w + 2 * t * (moll ε w * ‖f (z - w)‖)) volume := ha1.add ha2
      rw [hexp, integral_add ha12 hprod_sq_int,
        integral_add ha1 ha2,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have h1 := hquad (-(∫ w : Rd, moll ε w * ‖f (z - w)‖))
    rw [integral_moll hε] at h1 ⊢
    nlinarith
  rw [integral_moll hε, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- **Young `L²` contraction for mollification:** `mollify ε` maps `L²(Rd)` into `L²(Rd)`
with `‖mollify ε f‖_{L²}² ≤ ‖f‖_{L²}²`. -/
theorem memLp_mollify_and_integral_sq_le {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (mollify ε f) 2 volume ∧
      (∫ z : Rd, ‖mollify ε f z‖ ^ 2) ≤ ∫ z : Rd, ‖f z‖ ^ 2 := by
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hm_cont : Continuous (mollify ε f) := (contDiff_mollify hε hf_loc (n := 0)).continuous
  have hsq_int : Integrable (fun z : Rd ↦ ‖f z‖ ^ 2) volume := hf.norm.integrable_sq
  have hprod_int : Integrable (fun p : Rd × Rd ↦ moll ε p.2 * ‖f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Rd × Rd ↦ moll ε p.2 * ‖f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : Rd × Rd ↦ moll ε p.2) (volume.prod volume) :=
        ((contDiff_moll ε).continuous.comp continuous_snd).aestronglyMeasurable
      have hmp_sub : MeasurePreserving (fun p : Rd × Rd ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have h2 : AEStronglyMeasurable (fun p : Rd × Rd ↦ ‖f (p.1 - p.2)‖ ^ 2)
          (volume.prod volume) := by
        have hbase : AEStronglyMeasurable (fun p : Rd × Rd ↦ ‖f p.1‖ ^ 2) (volume.prod volume) :=
          (hf.aestronglyMeasurable.norm.pow 2).comp_fst
        exact hbase.comp_measurePreserving hmp_sub
      exact h1.mul h2
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (fun z : Rd ↦ z - w) volume volume :=
        measurePreserving_sub_right volume w
      have hsub_sq : Integrable (fun z : Rd ↦ ‖f (z - w)‖ ^ 2) volume :=
        (hf.comp_measurePreserving hmp).norm.integrable_sq
      exact hsub_sq.const_mul (moll ε w)
    · have heq : (fun w : Rd ↦ ∫ z : Rd, ‖moll ε w * ‖f (z - w)‖ ^ 2‖) =
          fun w : Rd ↦ moll ε w * ∫ z : Rd, ‖f z‖ ^ 2 := by
        ext w
        have hpt : (fun z : Rd ↦ ‖moll ε w * ‖f (z - w)‖ ^ 2‖) =
            fun z : Rd ↦ moll ε w * ‖f (z - w)‖ ^ 2 := by
          ext z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (moll_nonneg hε w) (sq_nonneg _))]
        rw [hpt, integral_const_mul,
          integral_sub_right_eq_self (fun z : Rd ↦ ‖f z‖ ^ 2) w]
      rw [heq]
      exact (integrable_moll hε).mul_const _
  have hRHS_eq : (∫ z : Rd, ∫ w : Rd, moll ε w * ‖f (z - w)‖ ^ 2) = ∫ z : Rd, ‖f z‖ ^ 2 := by
    rw [integral_integral_swap hprod_int]
    have hinner : (fun w : Rd ↦ ∫ z : Rd, moll ε w * ‖f (z - w)‖ ^ 2) =
        fun w : Rd ↦ moll ε w * ∫ z : Rd, ‖f z‖ ^ 2 := by
      ext w
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun z : Rd ↦ ‖f z‖ ^ 2) w]
    rw [hinner, integral_mul_const, integral_moll hε, one_mul]
  have hdom_int : Integrable (fun z : Rd ↦ ∫ w : Rd, moll ε w * ‖f (z - w)‖ ^ 2) volume :=
    hprod_int.integral_prod_left
  have hm_sq_int : Integrable (fun z : Rd ↦ ‖mollify ε f z‖ ^ 2) volume := by
    refine hdom_int.mono' (hm_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_mollify_le_integral hε hf z
  have hm_memLp : MemLp (mollify ε f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm_cont.aestronglyMeasurable).mpr hm_sq_int
  have hle : (∫ z : Rd, ‖mollify ε f z‖ ^ 2) ≤ ∫ z : Rd, ‖f z‖ ^ 2 := by
    rw [← hRHS_eq]
    exact integral_mono hm_sq_int hdom_int (norm_sq_mollify_le_integral hε hf)
  exact ⟨hm_memLp, hle⟩

lemma mollify_sub {ε : ℝ} (hε : 0 < ε) {f g : Rd → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (z : Rd) :
    mollify ε (fun w ↦ f w - g w) z = mollify ε f z - mollify ε g z := by
  have hint_fn : ∀ h : Rd → ℂ, MemLp h 2 volume →
      Integrable (fun w : Rd ↦ (moll ε w : ℂ) * h (z - w)) volume := by
    intro h hh
    have hh_sub : MemLp (fun w : Rd ↦ h (z - w)) 2 volume :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
    have hrad_l2 : MemLp (fun w : Rd ↦ (moll ε w : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp (contDiff_moll ε).continuous).memLp_of_hasCompactSupport
        ((hasCompactSupport_moll hε).comp_left Complex.ofReal_zero)
    exact hrad_l2.integrable_mul hh_sub
  rw [mollify_apply_sub, mollify_apply_sub, mollify_apply_sub]
  have hpt : (fun w : Rd ↦ (moll ε w : ℂ) * (f (z - w) - g (z - w))) =
      fun w : Rd ↦ (moll ε w : ℂ) * f (z - w) - (moll ε w : ℂ) * g (z - w) := by
    ext w; ring
  rw [hpt, integral_sub (hint_fn f hf) (hint_fn g hg)]

/-- **`L²` convergence of mollification:** for every `f ∈ L²(Rd)`,
`∫ ‖mollify ε f z - f z‖² dz → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_norm_sq_mollify_sub {f : Rd → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ z : Rd, ‖mollify ε f z - f z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη_pos : 0 < Real.sqrt (δ / 10) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hg_cs, hfg_eLp, hg_cont, hg_memLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hfg_sq : (∫ z : Rd, ‖f z - g z‖ ^ 2) ≤ δ / 10 := by
    have h1 : (∫ z : Rd, ‖f z - g z‖ ^ 2) = (eLpNorm (f - g) 2 volume).toReal ^ 2 := by
      have hmem : MemLp (f - g) 2 volume := hf.sub hg_memLp
      rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have hnn : 0 ≤ ∫ z : Rd, ‖(f - g) z‖ ^ (2 : ℝ) :=
        integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn]
      norm_num
    rw [h1]
    have htoReal : (eLpNorm (f - g) 2 volume).toReal ≤ Real.sqrt (δ / 10) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg_eLp
      rwa [ENNReal.toReal_ofReal hη_pos.le] at this
    calc (eLpNorm (f - g) 2 volume).toReal ^ 2
        ≤ (Real.sqrt (δ / 10)) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      _ = δ / 10 := Real.sq_sqrt (by positivity)
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : Rd)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let V : ℝ := (volume (closedBall (0 : Rd) (R₁ + 1))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hηg_pos : 0 < Real.sqrt (δ / (10 * (V + 1))) := Real.sqrt_pos.mpr (by positivity)
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hηg_pos
  have hIoo : Set.Ioo (0 : ℝ) (min 1 r) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one hr_pos)
  filter_upwards [hIoo] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
  have hε_ltr : ε < r := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hgg_pt : ∀ z : Rd, ‖mollify ε g z - g z‖ ≤ Real.sqrt (δ / (10 * (V + 1))) := by
    intro z
    have hsub : mollify ε g z - g z = ∫ w : Rd, (moll ε w : ℂ) * (g (z - w) - g z) := by
      rw [mollify_apply_sub]
      have hg_int : Integrable (fun w : Rd ↦ (moll ε w : ℂ) * g (z - w)) volume := by
        have hcont : Continuous (fun w : Rd ↦ (moll ε w : ℂ) * g (z - w)) :=
          (Complex.continuous_ofReal.comp (contDiff_moll ε).continuous).mul
            (hg_cont.comp (continuous_const.sub continuous_id))
        have hcs : HasCompactSupport (fun w : Rd ↦ (moll ε w : ℂ) * g (z - w)) :=
          HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_moll hε_pos).isCompact
            fun w hw ↦ by
              by_contra hnot
              exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hconst_int : Integrable (fun w : Rd ↦ (moll ε w : ℂ) * g z) volume :=
        (Complex.ofRealCLM.integrable_comp (integrable_moll hε_pos)).mul_const (g z)
      have h1 : (∫ w : Rd, (moll ε w : ℂ) * g z) = g z := by
        have hof : (∫ w : Rd, (moll ε w : ℂ)) = (∫ w : Rd, moll ε w : ℝ) :=
          Complex.ofRealCLM.integral_comp_comm (integrable_moll hε_pos)
        rw [integral_mul_const, hof, integral_moll hε_pos,
          Complex.ofReal_one, one_mul]
      conv_lhs => rw [← h1]
      rw [← integral_sub hg_int hconst_int]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ w : Rd, ‖(moll ε w : ℂ) * (g (z - w) - g z)‖ ≤
        moll ε w * Real.sqrt (δ / (10 * (V + 1))) := by
      intro w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (moll_nonneg hε_pos w)]
      by_cases hw : ε ≤ ‖w‖
      · rw [moll_eq_zero_of_norm_ge hε_pos hw, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hε_pos w)
        have hdist : dist (z - w) z < r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith
        rw [← dist_eq_norm]
        exact (hr_uc hdist).le
    have hnorm_int : Integrable (fun w : Rd ↦ ‖(moll ε w : ℂ) * (g (z - w) - g z)‖) volume := by
      have hcont : Continuous (fun w : Rd ↦ ‖(moll ε w : ℂ) * (g (z - w) - g z)‖) :=
        ((Complex.continuous_ofReal.comp (contDiff_moll ε).continuous).mul
          ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
      have hcs : HasCompactSupport (fun w : Rd ↦ ‖(moll ε w : ℂ) * (g (z - w) - g z)‖) :=
        HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_moll hε_pos).isCompact
          fun w hw ↦ by
            by_contra hnot
            exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hcont.integrable_of_hasCompactSupport hcs
    calc ∫ w : Rd, ‖(moll ε w : ℂ) * (g (z - w) - g z)‖
        ≤ ∫ w : Rd, moll ε w * Real.sqrt (δ / (10 * (V + 1))) :=
          integral_mono hnorm_int ((integrable_moll hε_pos).mul_const _) hbd
      _ = Real.sqrt (δ / (10 * (V + 1))) := by
          rw [integral_mul_const, integral_moll hε_pos, one_mul]
  have hgg_van : ∀ z : Rd, R₁ + 1 < ‖z‖ → mollify ε g z - g z = 0 := by
    intro z hz
    have hg0 : ∀ w : Rd, R₁ ≤ ‖w‖ → g w = 0 := fun w hw ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport g hne)
      rw [mem_closedBall_zero_iff] at hmem
      linarith [le_max_left R 0]
    rw [mollify_eq_zero_of_norm_ge hε_pos hg0 (by linarith), hg0 z (by linarith), sub_self]
  have hgg_sq : (∫ z : Rd, ‖mollify ε g z - g z‖ ^ 2) ≤ δ / 10 := by
    have hmem_mg : MemLp (mollify ε g) 2 volume :=
      (memLp_mollify_and_integral_sq_le hε_pos hg_memLp).1
    have hint_gg : Integrable (fun z : Rd ↦ ‖mollify ε g z - g z‖ ^ 2) volume :=
      (hmem_mg.sub hg_memLp).norm.integrable_sq
    let B : Set Rd := closedBall (0 : Rd) (R₁ + 1)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_fin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hdom_B : Integrable (Set.indicator B (fun _ : Rd ↦ δ / (10 * (V + 1)))) volume :=
      (integrable_indicator_iff hB_meas).mpr
        (integrableOn_const (C := δ / (10 * (V + 1))) (hs := hB_fin))
    have hle_B : ∀ z : Rd, ‖mollify ε g z - g z‖ ^ 2 ≤
        Set.indicator B (fun _ : Rd ↦ δ / (10 * (V + 1))) z := by
      intro z
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]
        calc ‖mollify ε g z - g z‖ ^ 2
            ≤ (Real.sqrt (δ / (10 * (V + 1)))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hgg_pt z) 2
          _ = δ / (10 * (V + 1)) := Real.sq_sqrt (by positivity)
      · rw [Set.indicator_of_notMem hz]
        have hgt : R₁ + 1 < ‖z‖ := by
          change z ∉ closedBall (0 : Rd) (R₁ + 1) at hz
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hz
        rw [hgg_van z hgt, norm_zero, sq, mul_zero]
    calc ∫ z : Rd, ‖mollify ε g z - g z‖ ^ 2
        ≤ ∫ z : Rd, Set.indicator B (fun _ : Rd ↦ δ / (10 * (V + 1))) z :=
          integral_mono hint_gg hdom_B hle_B
      _ = V * (δ / (10 * (V + 1))) := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (V + 1) * (δ / (10 * (V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 10 := by field_simp [show V + 1 ≠ 0 by positivity]
  have hmem_mf := (memLp_mollify_and_integral_sq_le hε_pos hf).1
  have hmem_mg := (memLp_mollify_and_integral_sq_le hε_pos hg_memLp).1
  have hmem_mfg := (memLp_mollify_and_integral_sq_le hε_pos (hf.sub hg_memLp))
  have htri : ∀ z : Rd, ‖mollify ε f z - f z‖ ^ 2 ≤
      3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 +
        3 * ‖mollify ε g z - g z‖ ^ 2 + 3 * ‖f z - g z‖ ^ 2 := by
    intro z
    have hdec : mollify ε f z - f z =
        mollify ε (fun w ↦ f w - g w) z + (mollify ε g z - g z) - (f z - g z) := by
      rw [mollify_sub hε_pos hf hg_memLp z]; ring
    have hn : ‖mollify ε f z - f z‖ ≤
        ‖mollify ε (fun w ↦ f w - g w) z‖ + ‖mollify ε g z - g z‖ + ‖f z - g z‖ := by
      rw [hdec]
      linarith [norm_sub_le (mollify ε (fun w ↦ f w - g w) z + (mollify ε g z - g z)) (f z - g z),
        norm_add_le (mollify ε (fun w ↦ f w - g w) z) (mollify ε g z - g z)]
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hsq3 _ _ _)
  have hint1 : Integrable (fun z : Rd ↦ ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) volume :=
    hmem_mfg.1.norm.integrable_sq
  have hint2 : Integrable (fun z : Rd ↦ ‖mollify ε g z - g z‖ ^ 2) volume :=
    (hmem_mg.sub hg_memLp).norm.integrable_sq
  have hint3 : Integrable (fun z : Rd ↦ ‖f z - g z‖ ^ 2) volume :=
    (hf.sub hg_memLp).norm.integrable_sq
  have hint_lhs : Integrable (fun z : Rd ↦ ‖mollify ε f z - f z‖ ^ 2) volume :=
    (hmem_mf.sub hf).norm.integrable_sq
  have hle_tot : (∫ z : Rd, ‖mollify ε f z - f z‖ ^ 2) ≤
      3 * (∫ z : Rd, ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) +
        3 * (∫ z : Rd, ‖mollify ε g z - g z‖ ^ 2) +
        3 * (∫ z : Rd, ‖f z - g z‖ ^ 2) := by
    have ha1 : Integrable (fun z : Rd ↦ 3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) volume :=
      hint1.const_mul 3
    have ha2 : Integrable (fun z : Rd ↦ 3 * ‖mollify ε g z - g z‖ ^ 2) volume :=
      hint2.const_mul 3
    have ha3 : Integrable (fun z : Rd ↦ 3 * ‖f z - g z‖ ^ 2) volume :=
      hint3.const_mul 3
    have ha12 : Integrable (fun z : Rd ↦
        3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 + 3 * ‖mollify ε g z - g z‖ ^ 2) volume :=
      ha1.add ha2
    have hmono : (∫ z : Rd, ‖mollify ε f z - f z‖ ^ 2) ≤
        ∫ z : Rd, (3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 +
          3 * ‖mollify ε g z - g z‖ ^ 2) + 3 * ‖f z - g z‖ ^ 2 :=
      integral_mono hint_lhs (ha12.add ha3) htri
    rw [integral_add ha12 ha3, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    exact hmono
  have hnn : 0 ≤ ∫ z : Rd, ‖mollify ε f z - f z‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hyoung : (∫ z : Rd, ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) ≤
      ∫ z : Rd, ‖f z - g z‖ ^ 2 := hmem_mfg.2
  linarith

/-! ### 4. Local `L²` convergence on compact subsets of an open set -/

/-- **Local `L²` convergence of mollification:** for `f ∈ L²(V)` on an open `V` and a compact
`K ⊆ V`, `∫_K ‖mollify ε f - f‖² → 0` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_norm_sq_mollify_sub {V K : Set Rd} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) {f : Rd → ℂ} (hf : MemLp f 2 (volume.restrict V)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in K, ‖mollify ε f z - f z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  set W := cthickening δ K
  have hW : MeasurableSet W := isClosed_cthickening.measurableSet
  set g : Rd → ℂ := W.indicator f
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hW.nullMeasurableSet).mpr
      (hf.mono_measure (Measure.restrict_mono hδV le_rfl))
  have hlim := tendsto_integral_norm_sq_mollify_sub hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _) ?_
  have hIoo : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  filter_upwards [hIoo] with ε hε
  have hfg : ∀ z ∈ K, ‖mollify ε f z - f z‖ ^ 2 = ‖mollify ε g z - g z‖ ^ 2 := by
    intro z hz
    have hzW : z ∈ W := self_subset_cthickening K hz
    have hball : ∀ y ∈ ball z ε, f y = g y := by
      intro y hy
      have hyW : y ∈ W := mem_cthickening_of_dist_le y z δ K hz
        ((mem_ball.mp hy).le.trans hε.2.le)
      exact (Set.indicator_of_mem hyW f).symm
    rw [mollify_congr_ball hε.1 hball, show f z = g z from (Set.indicator_of_mem hzW f).symm]
  have hint : Integrable (fun z ↦ ‖mollify ε g z - g z‖ ^ 2) volume :=
    (((memLp_mollify_and_integral_sq_le hε.1 hg).1).sub hg).norm.integrable_sq
  calc ∫ z in K, ‖mollify ε f z - f z‖ ^ 2
      = ∫ z in K, ‖mollify ε g z - g z‖ ^ 2 :=
        setIntegral_congr_fun hK.measurableSet hfg
    _ ≤ ∫ z, ‖mollify ε g z - g z‖ ^ 2 :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-! ### 5. Laplacian of a mollification and weakly harmonic functions -/

open InnerProductSpace Laplacian

lemma contDiff_two_of_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Rd → F}
    (h : ContDiff ℝ (⊤ : ℕ∞) k) : ContDiff ℝ 2 k :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The `i`-th pure second derivative `∂_i ∂_i k` of `k`, in the standard basis. -/
noncomputable def secondDeriv (i : Fin d) (k : Rd → ℝ) (t : Rd) : ℝ :=
  fderiv ℝ (fun s => fderiv ℝ k s (EuclideanSpace.basisFun (Fin d) ℝ i)) t
    (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem laplacian_eq_sum_secondDeriv {k : Rd → ℝ} (hk : ContDiff ℝ 2 k) (t : Rd) :
    Δ k t = ∑ i, secondDeriv i k t := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis k (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact fderiv_fderiv_apply hk t _ _

theorem laplacian_eq_sum_fderiv_fderiv {w : Rd → ℂ} (hw : ContDiff ℝ 2 w) (x : Rd) :
    Δ w x = ∑ i, fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
      (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis w (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact fderiv_fderiv_apply hw x _ _

open ContinuousLinearMap in
/-- **Laplacian of a convolution:** `Δ(k ⋆ f)(x) = ∫ Δk(x - y) f(y) dy` for `k ∈ C^∞_c` and
`f ∈ L¹_loc`. -/
theorem laplacian_conv_apply {k : Rd → ℝ} (hk : HasCompactSupport k)
    (hk1 : ContDiff ℝ (⊤ : ℕ∞) k) {f : Rd → ℂ} (hf : LocallyIntegrable f volume) (x : Rd) :
    Δ (k ⋆[lsmul ℝ ℝ, volume] f) x = ∫ y, (Δ k (x - y) : ℂ) * f y := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hkf : ContDiff ℝ 2 (k ⋆[lsmul ℝ ℝ, volume] f) :=
    hk.contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_two_of_top hk1) hf
  have hk2 : ContDiff ℝ 2 k := contDiff_two_of_top hk1
  rw [laplacian_eq_sum_fderiv_fderiv hkf x]
  have hterm : ∀ i, fderiv ℝ (fun y => fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) y (b i)) x (b i) =
      ∫ y, (secondDeriv i k (x - y) : ℂ) * f y := by
    intro i
    rw [fderiv_conv_eq hk hk1 hf (b i),
      fderiv_conv_apply (hasCompactSupport_fderiv_apply hk (b i))
        ((contDiff_fderiv_apply hk1 (b i)).of_le (by exact_mod_cast le_top)) hf,
      convolution_eq_swap]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [Complex.real_smul, secondDeriv, b]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hint : ∀ i, Integrable (fun y => (secondDeriv i k (x - y) : ℂ) * f y) volume := by
    intro i
    have hc : Continuous (secondDeriv i k) :=
      ((contDiff_fderiv_apply (contDiff_fderiv_apply hk1 (b i)) (b i)).continuous)
    have hcs : HasCompactSupport (secondDeriv i k) :=
      hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hk (b i)) (b i)
    have hc' : Continuous fun y => (secondDeriv i k (x - y) : ℂ) :=
      Complex.continuous_ofReal.comp (hc.comp (continuous_const.sub continuous_id))
    have hcs' : HasCompactSupport fun y => (secondDeriv i k (x - y) : ℂ) := by
      have h1 : HasCompactSupport fun y => secondDeriv i k (x - y) := by
        have := hcs.comp_homeomorph ((Homeomorph.neg Rd).trans (Homeomorph.addLeft x))
        convert this using 1
        funext y; simp [sub_eq_add_neg]
      exact h1.comp_left Complex.ofReal_zero
    exact hf.integrable_smul_left_of_hasCompactSupport hc' hcs'
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [laplacian_eq_sum_secondDeriv hk2, Complex.ofReal_sum, Finset.sum_mul]

/-- `Δ(mollify ε f)(x) = ∫ Δ(moll ε)(x - y) f(y) dy` for `f ∈ L¹_loc`. -/
theorem laplacian_mollify_eq_integral {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : LocallyIntegrable f volume) (x : Rd) :
    Δ (mollify ε f) x = ∫ y, (Δ (moll ε) (x - y) : ℂ) * f y :=
  laplacian_conv_apply (hasCompactSupport_moll hε) (contDiff_moll ε) hf x

/-- `Δ_y [k(x - y)] = (Δk)(x - y)` for `k ∈ C²`. -/
theorem laplacian_comp_sub_left {k : Rd → ℝ} (hk : ContDiff ℝ 2 k) (x y : Rd) :
    Δ (fun s => k (x - s)) y = Δ k (x - y) := by
  have hk' : ContDiff ℝ 2 (fun s => k (x - s)) := hk.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_sum_secondDeriv hk', laplacian_eq_sum_secondDeriv hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold secondDeriv
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  have hd1 : ∀ s, fderiv ℝ (fun s => k (x - s)) s e = -fderiv ℝ k (x - s) e := by
    intro s
    have h := ((hk.differentiable two_ne_zero) (x - s)).hasFDerivAt.comp s
      ((hasFDerivAt_const x s).sub (hasFDerivAt_id s))
    rw [show (fun s => k (x - s)) = k ∘ HSub.hSub x from rfl, h.fderiv]
    simp
  have hg : ContDiff ℝ 1 fun s => fderiv ℝ k s e :=
    (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  simp_rw [hd1]
  have h2 := (((hg.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg
  rw [show (fun s => -fderiv ℝ k (x - s) e) = -((fun s => fderiv ℝ k s e) ∘ HSub.hSub x)
    from rfl, h2.fderiv]
  simp

/-- `u` is **weakly harmonic on `V`**: `∫ Δφ · u = 0` for every real `C^∞` test function `φ`
with compact support inside `V`. -/
def IsWeaklyHarmonicOn (V : Set Rd) (u : Rd → ℂ) : Prop :=
  ∀ φ : Rd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∫ y, (Δ φ y : ℂ) * u y = 0

/-- The test function `y ↦ moll ε (x - y)`. -/
lemma tsupport_moll_sub_subset {ε : ℝ} (hε : 0 < ε) (x : Rd) :
    tsupport (fun y => moll (d := d) ε (x - y)) ⊆ closedBall x ε := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hlt
  exact hy (moll_eq_zero_of_norm_ge hε (le_of_not_ge hlt))

/-- **Weakly harmonic ⇒ the mollification is classically harmonic** at every `x` whose
closed `ε`-ball lies in `V` (`u ∈ L¹_loc(ℝᵈ)`). -/
theorem laplacian_mollify_eq_zero_of_weaklyHarmonic {V : Set Rd} {u : Rd → ℂ}
    (hu : LocallyIntegrable u volume) (hweak : IsWeaklyHarmonicOn V u) {ε : ℝ} (hε : 0 < ε)
    {x : Rd} (hx : closedBall x ε ⊆ V) : Δ (mollify ε u) x = 0 := by
  rw [laplacian_mollify_eq_integral hε hu]
  have hk2 : ContDiff ℝ 2 (moll (d := d) ε) := contDiff_two_of_top (contDiff_moll ε)
  have h := hweak (fun y => moll ε (x - y))
    ((contDiff_moll ε).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_moll_sub_subset hε x)))
    ((tsupport_moll_sub_subset hε x).trans hx)
  simp_rw [laplacian_comp_sub_left hk2 x] at h
  exact h

lemma laplacian_moll_eq_zero {ε : ℝ} (hε : 0 < ε) {z : Rd} (hz : ε < ‖z‖) :
    Δ (moll (d := d) ε) z = 0 := by
  have hev : moll (d := d) ε =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z‖ - ε))] with w hw
    have hd := mem_ball_iff_norm.mp hw
    have hge : ε ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le z w
      rw [norm_sub_rev z w] at h1
      linarith
    exact moll_eq_zero_of_norm_ge hε hge
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl

/-- **Local Weyl-type step:** if `u ∈ L¹_loc(V)` is weakly harmonic on the open set `V`, then
`mollify ε u` is classically harmonic at every `x` with `closedBall x ε ⊆ V`. -/
theorem laplacian_mollify_eq_zero_of_weaklyHarmonicOn {V : Set Rd} (hV : IsOpen V)
    {u : Rd → ℂ} (hu : LocallyIntegrableOn u V volume) (hweak : IsWeaklyHarmonicOn V u)
    {ε : ℝ} (hε : 0 < ε) {x : Rd} (hx : closedBall x ε ⊆ V) : Δ (mollify ε u) x = 0 := by
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open hV hx
  rw [cthickening_closedBall hδ.le hε.le] at hδV
  set W := closedBall x (δ + ε)
  have hW : MeasurableSet W := isClosed_closedBall.measurableSet
  set v : Rd → ℂ := W.indicator u
  have hv : LocallyIntegrable v volume :=
    ((integrable_indicator_iff hW).mpr
      (hu.integrableOn_compact_subset hδV (isCompact_closedBall x _))).locallyIntegrable
  have hloc : mollify ε u =ᶠ[𝓝 x] mollify ε v := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with y hy
    refine mollify_congr_ball hε fun w hw ↦ ?_
    have hwW : w ∈ W := by
      rw [mem_closedBall]
      have := dist_triangle w y x
      linarith [mem_ball.mp hw, mem_ball.mp hy]
    exact (Set.indicator_of_mem hwW u).symm
  rw [(laplacian_congr_nhds hloc).eq_of_nhds, laplacian_mollify_eq_integral hε hv]
  have hk2 : ContDiff ℝ 2 (moll (d := d) ε) := contDiff_two_of_top (contDiff_moll ε)
  have h := hweak (fun y => moll ε (x - y))
    ((contDiff_moll ε).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_moll_sub_subset hε x)))
    ((tsupport_moll_sub_subset hε x).trans hx)
  simp_rw [laplacian_comp_sub_left hk2 x] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ W
  · simp only [v, Set.indicator_of_mem hy]
  · have hgt : ε < ‖x - y‖ := by
      rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
      linarith
    simp [v, laplacian_moll_eq_zero hε hgt]

/-- Real-valued weak harmonicity: `∫ Δφ · u = 0` for real `C^∞_c` tests supported in `V`. -/
def IsWeaklyHarmonicOnReal (V : Set Rd) (u : Rd → ℝ) : Prop :=
  ∀ φ : Rd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∫ y, Δ φ y * u y = 0

lemma IsWeaklyHarmonicOnReal.ofReal {V : Set Rd} {u : Rd → ℝ}
    (h : IsWeaklyHarmonicOnReal V u) : IsWeaklyHarmonicOn V (fun y => (u y : ℂ)) := by
  intro φ hφ hcs hsupp
  have h0 := h φ hφ hcs hsupp
  calc ∫ y, (Δ φ y : ℂ) * (u y : ℂ) = ((∫ y, Δ φ y * u y : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; push_cast; rfl
    _ = 0 := by rw [h0, Complex.ofReal_zero]

/-- **Real-valued corollary:** for real `u ∈ L¹_loc(V)` weakly harmonic on the open set `V`, the
real mollification `x ↦ Re (mollify ε u x) = ∫ moll ε (x - y) u(y) dy` is classically harmonic at
every `x` with `closedBall x ε ⊆ V`. -/
theorem laplacian_re_mollify_eq_zero_of_weaklyHarmonic {V : Set Rd} (hV : IsOpen V)
    {u : Rd → ℝ} (hu : LocallyIntegrableOn u V volume) (hweak : IsWeaklyHarmonicOnReal V u)
    {ε : ℝ} (hε : 0 < ε) {x : Rd} (hx : closedBall x ε ⊆ V) :
    Δ (fun z => (mollify ε (fun y => (u y : ℂ)) z).re) x = 0 := by
  have hu' : LocallyIntegrableOn (fun y => (u y : ℂ)) V volume := by
    intro y hy
    obtain ⟨t, ht, hint⟩ := hu y hy
    exact ⟨t, ht, hint.ofReal⟩
  have hc : ContDiffAt ℝ 2 (mollify ε (fun y => (u y : ℂ))) x := by
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open hV hx
    rw [cthickening_closedBall hδ.le hε.le] at hδV
    set W := closedBall x (δ + ε)
    have hW : MeasurableSet W := isClosed_closedBall.measurableSet
    set v : Rd → ℂ := W.indicator fun y => (u y : ℂ)
    have hv : LocallyIntegrable v volume :=
      ((integrable_indicator_iff hW).mpr
        (hu'.integrableOn_compact_subset hδV (isCompact_closedBall x _))).locallyIntegrable
    have hloc : mollify ε v =ᶠ[𝓝 x] mollify ε (fun y => (u y : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with y hy
      refine (mollify_congr_ball hε fun w hw ↦ ?_).symm
      have hwW : w ∈ W := by
        rw [mem_closedBall]
        have := dist_triangle w y x
        linarith [mem_ball.mp hw, mem_ball.mp hy]
      exact (Set.indicator_of_mem hwW (fun y => (u y : ℂ))).symm
    exact ((contDiff_mollify hε hv (n := 2)).contDiffAt).congr_of_eventuallyEq hloc.symm
  have h := hc.laplacian_CLM_comp_left (l := Complex.reCLM)
  simp only [Function.comp_def, Complex.reCLM_apply] at h
  rw [h, laplacian_mollify_eq_zero_of_weaklyHarmonicOn hV hu' hweak.ofReal hε hx,
    Complex.zero_re]


/-! ### 6. Caccioppoli (interior energy) inequality for `div(a ∇u) = G + div H` -/

section Caccioppoli

open scoped RealInnerProductSpace

lemma young_aux {l a b : ℝ} (hl : 0 < l) : a * b ≤ l / 4 * a ^ 2 + b ^ 2 / l := by
  have h1 : 0 ≤ (l * a / 2 - b) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  have h2 : (l * a / 2 - b) ^ 2 / l = l / 4 * a ^ 2 + b ^ 2 / l - a * b := by
    field_simp; ring
  linarith

/-- Constant of the Caccioppoli inequality. -/
noncomputable def caccConst (l Λ M : ℝ) : ℝ := 1 + M + 1 / l + 4 * Λ ^ 2 * M ^ 2 / l

/-- Pointwise core of the Caccioppoli inequality: the right-hand side terms of the energy
identity are bounded by half the energy density plus `C (u² + G² + ‖H‖²)`. -/
lemma caccioppoli_pointwise {l Λ M : ℝ} (hl : 0 < l) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (a : Rd →L[ℝ] Rd) (ha_bd : ‖a‖ ≤ Λ) {η u G : ℝ} {ξ Dη H : Rd} (hη : |η| ≤ 1)
    (hDη : ‖Dη‖ ≤ M) :
    G * (η ^ 2 * u) + η ^ 2 * ⟪H, ξ⟫ + 2 * η * u * ⟪H, Dη⟫ - 2 * η * u * ⟪a ξ, Dη⟫ ≤
      l / 2 * (η ^ 2 * ‖ξ‖ ^ 2) + caccConst l Λ M * (u ^ 2 + G ^ 2 + ‖H‖ ^ 2) := by
  have hη2 : η ^ 2 ≤ 1 := by
    have := abs_le.mp hη; nlinarith
  have hη0 : 0 ≤ |η| := abs_nonneg η
  have hp : (|η| * ‖ξ‖) ^ 2 = η ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
  -- (1)
  have h1 : G * (η ^ 2 * u) ≤ (G ^ 2 + u ^ 2) / 2 := by
    have hGu : G * (η ^ 2 * u) ≤ |G| * |u| := by
      calc G * (η ^ 2 * u) ≤ |G * (η ^ 2 * u)| := le_abs_self _
        _ = η ^ 2 * (|G| * |u|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]; ring
        _ ≤ 1 * (|G| * |u|) :=
            mul_le_mul_of_nonneg_right hη2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |G| * |u| := one_mul _
    nlinarith [sq_nonneg (|G| - |u|), sq_abs G, sq_abs u]
  -- (2)
  have h2 : η ^ 2 * ⟪H, ξ⟫ ≤ l / 4 * (η ^ 2 * ‖ξ‖ ^ 2) + ‖H‖ ^ 2 / l := by
    have hi : η ^ 2 * ⟪H, ξ⟫ ≤ (|η| * ‖ξ‖) * (|η| * ‖H‖) := by
      calc η ^ 2 * ⟪H, ξ⟫ ≤ η ^ 2 * (‖H‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm H ξ) (sq_nonneg η)
        _ = (|η| * ‖ξ‖) * (|η| * ‖H‖) := by rw [← sq_abs η]; ring
    have hy := young_aux (a := |η| * ‖ξ‖) (b := |η| * ‖H‖) hl
    have hH : (|η| * ‖H‖) ^ 2 ≤ ‖H‖ ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ‖H‖]
    have hH' : (|η| * ‖H‖) ^ 2 / l ≤ ‖H‖ ^ 2 / l := div_le_div_of_nonneg_right hH hl.le
    rw [hp] at hy
    linarith
  -- (3)
  have h3 : 2 * η * u * ⟪H, Dη⟫ ≤ M * (u ^ 2 + ‖H‖ ^ 2) := by
    have hi : 2 * η * u * ⟪H, Dη⟫ ≤ 2 * (|u| * ‖H‖) * M := by
      calc 2 * η * u * ⟪H, Dη⟫ ≤ |2 * η * u * ⟪H, Dη⟫| := le_abs_self _
        _ = 2 * |η| * |u| * |⟪H, Dη⟫| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ 2 * 1 * |u| * (‖H‖ * M) := by
            gcongr
            exact (abs_real_inner_le_norm H Dη).trans
              (mul_le_mul_of_nonneg_left hDη (norm_nonneg H))
        _ = 2 * (|u| * ‖H‖) * M := by ring
    nlinarith [sq_nonneg (|u| - ‖H‖), sq_abs u, mul_nonneg hM (sq_nonneg (|u| - ‖H‖))]
  -- (4)
  have h4 : -(2 * η * u * ⟪a ξ, Dη⟫) ≤
      l / 4 * (η ^ 2 * ‖ξ‖ ^ 2) + 4 * Λ ^ 2 * M ^ 2 * u ^ 2 / l := by
    have hi : -(2 * η * u * ⟪a ξ, Dη⟫) ≤ (|η| * ‖ξ‖) * (2 * Λ * M * |u|) := by
      have haξ : ‖a ξ‖ ≤ Λ * ‖ξ‖ :=
        (a.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ha_bd (norm_nonneg ξ))
      calc -(2 * η * u * ⟪a ξ, Dη⟫) ≤ |2 * η * u * ⟪a ξ, Dη⟫| := neg_le_abs _
        _ = 2 * |η| * |u| * |⟪a ξ, Dη⟫| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ 2 * |η| * |u| * ((Λ * ‖ξ‖) * M) := by
            gcongr
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul haξ hDη (norm_nonneg _) (mul_nonneg hΛ (norm_nonneg _)))
        _ = (|η| * ‖ξ‖) * (2 * Λ * M * |u|) := by ring
    have hy := young_aux (a := |η| * ‖ξ‖) (b := 2 * Λ * M * |u|) hl
    have hb : (2 * Λ * M * |u|) ^ 2 = 4 * Λ ^ 2 * M ^ 2 * u ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hp, hb] at hy
    linarith
  -- collect
  have hC1 : 1 / 2 + M + 4 * Λ ^ 2 * M ^ 2 / l ≤ caccConst l Λ M := by
    unfold caccConst; have : 0 ≤ 1 / l := by positivity
    linarith
  have hC2 : 1 / 2 ≤ caccConst l Λ M := by
    unfold caccConst; have : 0 ≤ 1 / l := by positivity
    have : 0 ≤ 4 * Λ ^ 2 * M ^ 2 / l := by positivity
    linarith
  have hC3 : 1 / l + M ≤ caccConst l Λ M := by
    unfold caccConst; have : 0 ≤ 4 * Λ ^ 2 * M ^ 2 / l := by positivity
    linarith
  have hsum : (G ^ 2 + u ^ 2) / 2 + ‖H‖ ^ 2 / l + M * (u ^ 2 + ‖H‖ ^ 2) +
      4 * Λ ^ 2 * M ^ 2 * u ^ 2 / l ≤ caccConst l Λ M * (u ^ 2 + G ^ 2 + ‖H‖ ^ 2) := by
    have e : (G ^ 2 + u ^ 2) / 2 + ‖H‖ ^ 2 / l + M * (u ^ 2 + ‖H‖ ^ 2) +
        4 * Λ ^ 2 * M ^ 2 * u ^ 2 / l =
        (1 / 2 + M + 4 * Λ ^ 2 * M ^ 2 / l) * u ^ 2 + 1 / 2 * G ^ 2 +
          (1 / l + M) * ‖H‖ ^ 2 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hC1 (sq_nonneg u),
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg G),
      mul_le_mul_of_nonneg_right hC3 (sq_nonneg ‖H‖)]
  linarith

/-- **Caccioppoli (interior energy) inequality.** Let `a` be a continuous field of operators on
`ℝᵈ`, elliptic (`l ‖ξ‖² ≤ ⟪a ξ, ξ⟫`) and bounded (`‖a‖ ≤ Λ`) on a compact `S`, and let
`η, u, G : ℝᵈ → ℝ`, `Dη, Du, H : ℝᵈ → ℝᵈ` be continuous with `|η| ≤ 1`, `‖Dη‖ ≤ M` on `S`.
If the weak form of `div(a ∇u) = G + div H` holds on `S` for the test function `η² u`, whose
gradient is `η² Du + 2 η u Dη`, then
`∫_S η² ‖Du‖² ≤ (2 C / l) ∫_S (u² + G² + ‖H‖²)` with `C = caccConst l Λ M`.
The gradient slots `Du, Dη` are arbitrary fields here; `caccioppoli_of_contDiff` plugs in real
gradients. -/
theorem caccioppoli_ineq {S : Set Rd} (hS : IsCompact S) {l Λ M : ℝ} (hl : 0 < l)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) {a : Rd → Rd →L[ℝ] Rd} (ha : Continuous a)
    (ha_ell : ∀ x ∈ S, ∀ ξ : Rd, l * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫) (ha_bd : ∀ x ∈ S, ‖a x‖ ≤ Λ)
    {η u G : Rd → ℝ} {Du Dη H : Rd → Rd} (hηc : Continuous η) (huc : Continuous u)
    (hGc : Continuous G) (hDuc : Continuous Du) (hDηc : Continuous Dη) (hHc : Continuous H)
    (hη : ∀ x ∈ S, |η x| ≤ 1) (hDη : ∀ x ∈ S, ‖Dη x‖ ≤ M)
    (hweak : ∫ x in S, ⟪a x (Du x), η x ^ 2 • Du x + (2 * η x * u x) • Dη x⟫ =
      (∫ x in S, G x * (η x ^ 2 * u x)) +
        ∫ x in S, ⟪H x, η x ^ 2 • Du x + (2 * η x * u x) • Dη x⟫) :
    ∫ x in S, η x ^ 2 * ‖Du x‖ ^ 2 ≤
      (2 * caccConst l Λ M / l) * ∫ x in S, (u x ^ 2 + G x ^ 2 + ‖H x‖ ^ 2) := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hint : ∀ {f : Rd → ℝ}, Continuous f → IntegrableOn f S volume :=
    fun hf => hf.continuousOn.integrableOn_compact hS
  have haDu : Continuous fun x => a x (Du x) := ha.clm_apply hDuc
  set C := caccConst l Λ M
  set E : Rd → ℝ := fun x => η x ^ 2 * ⟪a x (Du x), Du x⟫
  set T : Rd → ℝ := fun x => 2 * η x * u x * ⟪a x (Du x), Dη x⟫
  set R : Rd → ℝ := fun x => G x * (η x ^ 2 * u x) + η x ^ 2 * ⟪H x, Du x⟫ +
    2 * η x * u x * ⟪H x, Dη x⟫ - T x
  set P : Rd → ℝ := fun x => η x ^ 2 * ‖Du x‖ ^ 2
  set Y : Rd → ℝ := fun x => u x ^ 2 + G x ^ 2 + ‖H x‖ ^ 2
  have hEc : Continuous E := (hηc.pow 2).mul (haDu.inner hDuc)
  have hTc : Continuous T :=
    ((continuous_const.mul hηc).mul huc).mul (haDu.inner hDηc)
  have hHDu : Continuous fun x => η x ^ 2 * ⟪H x, Du x⟫ := (hηc.pow 2).mul (hHc.inner hDuc)
  have hHDη : Continuous fun x => 2 * η x * u x * ⟪H x, Dη x⟫ :=
    ((continuous_const.mul hηc).mul huc).mul (hHc.inner hDηc)
  have hGu : Continuous fun x => G x * (η x ^ 2 * u x) := hGc.mul ((hηc.pow 2).mul huc)
  have hRc : Continuous R := ((hGu.add hHDu).add hHDη).sub hTc
  have hPc : Continuous P := (hηc.pow 2).mul (hDuc.norm.pow 2)
  have hYc : Continuous Y := ((huc.pow 2).add (hGc.pow 2)).add (hHc.norm.pow 2)
  -- the weak identity rearranged: `∫ E = ∫ R`
  have hsplitL : ∀ x, ⟪a x (Du x), η x ^ 2 • Du x + (2 * η x * u x) • Dη x⟫ = E x + T x := by
    intro x; simp only [E, T, inner_add_right, inner_smul_right]
  have hsplitH : ∀ x, ⟪H x, η x ^ 2 • Du x + (2 * η x * u x) • Dη x⟫ =
      η x ^ 2 * ⟪H x, Du x⟫ + 2 * η x * u x * ⟪H x, Dη x⟫ := by
    intro x; simp only [inner_add_right, inner_smul_right]
  simp_rw [hsplitL, hsplitH] at hweak
  rw [integral_add (hint hEc) (hint hTc), integral_add (hint hHDu) (hint hHDη)] at hweak
  have hER : ∫ x in S, E x = ∫ x in S, R x := by
    have h1 : ∫ x in S, R x = (∫ x in S, G x * (η x ^ 2 * u x)) +
        ((∫ x in S, η x ^ 2 * ⟪H x, Du x⟫) + ∫ x in S, 2 * η x * u x * ⟪H x, Dη x⟫) -
          ∫ x in S, T x := by
      simp only [R]
      rw [integral_sub (f := fun x => G x * (η x ^ 2 * u x) + η x ^ 2 * ⟪H x, Du x⟫ +
          2 * η x * u x * ⟪H x, Dη x⟫) (hint ((hGu.add hHDu).add hHDη))
          (hint hTc),
        integral_add (f := fun x => G x * (η x ^ 2 * u x) + η x ^ 2 * ⟪H x, Du x⟫)
          (hint (hGu.add hHDu)) (hint hHDη),
        integral_add (hint hGu) (hint hHDu)]
      ring
    rw [h1]; linarith
  -- lower bound by ellipticity, upper bound pointwise
  have hlow : l * ∫ x in S, P x ≤ ∫ x in S, E x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint hPc).const_mul l) (hint hEc) hSm fun x hx => ?_
    simp only [P, E]
    have := ha_ell x hx (Du x)
    nlinarith [sq_nonneg (η x)]
  have hup : ∫ x in S, R x ≤ l / 2 * (∫ x in S, P x) + C * ∫ x in S, Y x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hPc).const_mul _) ((hint hYc).const_mul _)]
    refine setIntegral_mono_on (hint hRc) (((hint hPc).const_mul _).add
      ((hint hYc).const_mul _)) hSm fun x hx => ?_
    simp only [R, T, P, Y]
    have := caccioppoli_pointwise (ξ := Du x) (H := H x) (G := G x) (u := u x) hl hΛ hM (a x)
      (ha_bd x hx) (hη x hx) (hDη x hx)
    linarith
  have hY0 : 0 ≤ ∫ x in S, Y x :=
    setIntegral_nonneg hSm fun x _ => by simp only [Y]; positivity
  have hfin : l / 2 * ∫ x in S, P x ≤ C * ∫ x in S, Y x := by linarith
  have e : 2 * C / l * ∫ x in S, Y x = (C * ∫ x in S, Y x) / (l / 2) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

lemma gradient_sq_mul {η u : Rd → ℝ} {x : Rd} (hη : DifferentiableAt ℝ η x)
    (hu : DifferentiableAt ℝ u x) :
    gradient (fun y => η y ^ 2 * u y) x =
      η x ^ 2 • gradient u x + (2 * η x * u x) • gradient η x := by
  have h : HasFDerivAt (fun y => η y ^ 2 * u y)
      (η x ^ 2 • fderiv ℝ u x + (2 * η x * u x) • fderiv ℝ η x) x := by
    have h1 := (hη.hasFDerivAt.pow 2).mul hu.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [gradient, h.fderiv, map_add, map_smul, map_smul]
  rfl

/-- **Caccioppoli inequality for `C¹` functions:** the weak form of `div(a ∇u) = G + div H` on
`S`, tested with `η² u`, gives `∫_S η² ‖∇u‖² ≤ (2 C / l) ∫_S (u² + G² + ‖H‖²)`. -/
theorem caccioppoli_of_contDiff {S : Set Rd} (hS : IsCompact S) {l Λ M : ℝ} (hl : 0 < l)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) {a : Rd → Rd →L[ℝ] Rd} (ha : Continuous a)
    (ha_ell : ∀ x ∈ S, ∀ ξ : Rd, l * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫) (ha_bd : ∀ x ∈ S, ‖a x‖ ≤ Λ)
    {η u G : Rd → ℝ} {H : Rd → Rd} (hη1 : ContDiff ℝ 1 η) (hu1 : ContDiff ℝ 1 u)
    (hGc : Continuous G) (hHc : Continuous H)
    (hη : ∀ x ∈ S, |η x| ≤ 1) (hDη : ∀ x ∈ S, ‖gradient η x‖ ≤ M)
    (hweak : ∫ x in S, ⟪a x (gradient u x), gradient (fun y => η y ^ 2 * u y) x⟫ =
      (∫ x in S, G x * (η x ^ 2 * u x)) +
        ∫ x in S, ⟪H x, gradient (fun y => η y ^ 2 * u y) x⟫) :
    ∫ x in S, η x ^ 2 * ‖gradient u x‖ ^ 2 ≤
      (2 * caccConst l Λ M / l) * ∫ x in S, (u x ^ 2 + G x ^ 2 + ‖H x‖ ^ 2) := by
  have hgrad : ∀ {f : Rd → ℝ}, ContDiff ℝ 1 f → Continuous (gradient f) := by
    intro f hf
    have : gradient f = fun x => (InnerProductSpace.toDual ℝ Rd).symm (fderiv ℝ f x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ Rd).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hprod : ∀ x, gradient (fun y => η y ^ 2 * u y) x =
      η x ^ 2 • gradient u x + (2 * η x * u x) • gradient η x := fun x =>
    gradient_sq_mul ((hη1.differentiable one_ne_zero) x) ((hu1.differentiable one_ne_zero) x)
  simp_rw [hprod] at hweak
  exact caccioppoli_ineq hS hl hΛ hM ha ha_ell ha_bd hη1.continuous hu1.continuous hGc
    (hgrad hu1) (hgrad hη1) hHc hη hDη hweak

end Caccioppoli

end MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
