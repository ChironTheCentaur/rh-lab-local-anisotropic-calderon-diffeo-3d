/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Exponential solutions for a conductivity close to the identity: the error estimate

First step towards local uniqueness, up to a change of coordinates, in the anisotropic Calderón
problem near a constant background. Let `ζ = τ (b₀ + i b₁)` with `b` an orthonormal basis of `ℝ³`
and `τ ≥ 1`, and let `H` be a bounded matrix field supported in the ball of radius `R`. If
`u = e^{ζ·x} + w` solves `div ((1 + H) ∇u) = 0` weakly on `ℝ³` and the error `w` vanishes off the
same ball, then

  `‖e^{-ζ·x} ∇w‖_{L²} ≤ √8 K τ² ‖H‖_{L²}`  as long as  `K τ ‖H‖_∞ ≤ 1/2`,  `K = 2R + 4`.

So the frequency may grow like `1 / ‖H‖_∞`, and the bound is linear in the `L²` norm of `H`.
Neither smoothness of `H` nor `div H = 0` is used.

## Route

On a box of side `L = 2R + 1` aligned with `b`, test with `e^{-(ζ + iκ)·x}` for the frequencies `κ`
of the dual lattice, shifted by half a step along `b₀`. With `z = ζ + iκ` the equation reads
`(z·z) ŵ = - z·Ŵ`, `W = H ∇u`, and the shift gives `|z|² ≤ (L + 3) τ |z·z|` at every frequency.
Parseval then gives the linear estimate, and the part of `W` containing `w` is absorbed.

## Main results

* `norm_sq_le_symbol`: the symbol bound.
* `hasSum_box`: Parseval on a rotated box.
* `linear_estimate`: `‖e^{-ζ·x} ∇w‖ ≤ (2R + 4) τ ‖e^{-ζ·x} W‖` for `div (∇w + W) = 0`.
* `corrector_estimate`: the estimate above, for the equation `div (∇w + H ∇u) = 0`.
* `solution_estimate`: the same for the equation `div ((1 + H) ∇u) = 0` itself.

The estimate serves the local uniqueness problem studied by Lin (arXiv:2609.17261) and
Muñoz-Thon–Stefanov (arXiv:2609.13400). The method is the classical one of Sylvester–Uhlmann and
Hähner; no novelty is claimed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantCorrector3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### The symbol -/

/-- The complex vector `u + i v`. -/
def cvec (u v : R3) (j : Fin 3) : ℂ := (u j : ℂ) + (v j : ℂ) * I

theorem sum_norm_sq_cvec (u v : R3) : ∑ j, ‖cvec u v j‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, cvec, Complex.normSq_add_mul_I]
  simp

theorem sum_sq_cvec (u v : R3) :
    ∑ j, cvec u v j ^ 2 = ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪u, v⟫ : ℝ) : ℂ) * I := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [cvec, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  push_cast
  linear_combination ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) * I_sq

/-- **Symbol bound.** For `z = u + i v` with `|u| = τ ≥ 1` and `|u·v| ≥ τ π / L`,
`|z|² ≤ (L + 3) τ |z·z|`. -/
theorem norm_sq_le_symbol {u v : R3} {τ L : ℝ} (hτ : 1 ≤ τ) (hL : 0 < L) (hu : ‖u‖ = τ)
    (huv : τ * (Real.pi / L) ≤ |⟪u, v⟫|) :
    ∑ j, ‖cvec u v j‖ ^ 2 ≤ (L + 3) * τ * ‖∑ j, cvec u v j ^ 2‖ := by
  rw [sum_norm_sq_cvec, sum_sq_cvec, hu]
  set p : ℂ := ((τ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪u, v⟫ : ℝ) : ℂ) * I
  have hre : |τ ^ 2 - ‖v‖ ^ 2| ≤ ‖p‖ := by
    have := Complex.abs_re_le_norm p
    rwa [show p.re = τ ^ 2 - ‖v‖ ^ 2 by simp [p, -ofReal_pow]] at this
  have him : 2 * |⟪u, v⟫| ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p
    rwa [show p.im = 2 * ⟪u, v⟫ by simp [p, -ofReal_pow], abs_mul, abs_two] at this
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
  rcases le_total (‖v‖ ^ 2) (2 * τ ^ 2) with h | h
  · have h1 : 2 * (τ * 3) ≤ L * ‖p‖ := by
      have h2 : τ * 3 ≤ L * |⟪u, v⟫| := by
        calc τ * 3 ≤ τ * Real.pi := by gcongr; exact Real.pi_gt_three.le
          _ = L * (τ * (Real.pi / L)) := by field_simp
          _ ≤ _ := by gcongr
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ τ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ τ) hp0]
  · have h1 : ‖v‖ ^ 2 - τ ^ 2 ≤ ‖p‖ := (neg_sub (τ ^ 2) (‖v‖ ^ 2) ▸ neg_le_abs _).trans hre
    have h2 : τ ^ 2 + ‖v‖ ^ 2 ≤ 3 * ‖p‖ := by nlinarith
    have h3 : ‖p‖ ≤ τ * ‖p‖ := le_mul_of_one_le_left hp0 hτ
    nlinarith [mul_nonneg hL.le (mul_nonneg (by linarith : (0 : ℝ) ≤ τ) hp0)]

/-! ### Parseval on a rotated box -/

/-- The periodic mode `e^{-2πi n·y / L}` in the coordinates of the basis `b`. -/
def perMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) (x : R3) : ℂ :=
  cexp (-(∑ j, ((2 * Real.pi * n j / L * ⟪b j, x⟫ : ℝ) : ℂ)) * I)

theorem continuous_perMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    Continuous (perMode b L n) := by
  unfold perMode; fun_prop

theorem mFourier_neg_eq_perMode (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) (t : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier (-n) t = perMode b L n (torusToBoxND b L t) := by
  let y := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t
  have ht : (fun j : Fin 3 => (y.1 j : UnitAddCircle)) = t := by
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
      (UnitAddTorus.measurableEquivPiIoc fun _ : Fin 3 => (-1 / 2 : ℝ)).symm_apply_apply t
  have hcoord : ∀ j : Fin 3, ⟪b j, torusToBoxND b L t⟫ = L * y.1 j := fun j => by
    rw [← b.repr_apply_apply]
    unfold torusToBoxND
    rw [LinearIsometryEquiv.apply_symm_apply]
  conv_lhs => rw [← ht]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, perMode, hcoord]
  rw [← Complex.exp_sum]
  congr 1
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Pi.neg_apply]
  push_cast
  field_simp

/-- **Parseval on the box** of side `L` aligned with `b`. -/
theorem hasSum_box (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) {F : R3 → ℂ}
    (hF : MemLp F 2) (hsupp : ∀ x, x ∉ boxSetND b L → F x = 0) :
    HasSum (fun n : Fin 3 → ℤ => ‖∫ x, F x * perMode b L n x‖ ^ 2) (L ^ 3 * ∫ x, ‖F x‖ ^ 2) := by
  have hFr : MemLp F 2 (volume.restrict (boxSetND b L)) := hF.restrict _
  have hG : MemLp (F ∘ torusToBoxND b L) 2 (torusMeasureND 3) := by
    have h1 : MemLp F 2 (Measure.map (torusToBoxND b L) (torusMeasureND 3)) := by
      rw [map_torusToBoxND_eq b hL]; exact hFr.smul_measure ENNReal.ofReal_ne_top
    exact (memLp_map_measure_iff h1.aestronglyMeasurable
      (measurable_torusToBoxND b L).aemeasurable).mp h1
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff (hG.toLp _)
  have hc : ∀ n, UnitAddTorus.mFourierCoeff (hG.toLp _) n =
      ((L ^ 3)⁻¹ : ℝ) • ∫ x, F x * perMode b L n x := by
    intro n
    have h1 : UnitAddTorus.mFourierCoeff (hG.toLp _) n =
        ∫ t, (fun x => F x * perMode b L n x) (torusToBoxND b L t) ∂(torusMeasureND 3) := by
      refine integral_congr_ae (hG.coeFn_toLp.mono fun t ht => ?_)
      simp only [ht, Function.comp_apply, smul_eq_mul, mFourier_neg_eq_perMode b hL, mul_comm]
    rw [h1, integral_torusToBoxND b hL (f := fun x => F x * perMode b L n x)
      (hFr.aestronglyMeasurable.mul (continuous_perMode b L n).aestronglyMeasurable)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hsupp x hx]]
  have hi : ∫ t, ‖(hG.toLp _ : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 = (L ^ 3)⁻¹ * ∫ x, ‖F x‖ ^ 2 := by
    have h1 : ∫ t, ‖(hG.toLp _ : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 =
        ∫ t, (fun x => ‖F x‖ ^ 2) (torusToBoxND b L t) ∂(torusMeasureND 3) :=
      integral_congr_ae (hG.coeFn_toLp.mono fun t ht => by simp only [ht, Function.comp_apply])
    rw [h1, integral_torusToBoxND b hL (f := fun x => ‖F x‖ ^ 2)
      (hFr.aestronglyMeasurable.norm.pow 2), smul_eq_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hsupp x hx]]
  rw [hi] at hs
  have hs' := hs.mul_left ((L ^ 3) ^ 2)
  have hL3 : L ^ 3 ≠ 0 := by positivity
  convert hs' using 1
  · funext n
    rw [hc, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  · field_simp

/-! ### The test exponentials -/

/-- `e^{-z·x}`. -/
def ew (z : Fin 3 → ℂ) (x : R3) : ℂ := cexp (-∑ j, z j * (x j : ℂ))

theorem contDiff_ew (z : Fin 3 → ℂ) : ContDiff ℝ ∞ (ew z) := by
  unfold ew
  refine (ContDiff.neg (ContDiff.sum fun j _ => contDiff_const.mul ?_)).cexp
  exact ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem ew_ne_zero (z : Fin 3 → ℂ) (x : R3) : ew z x ≠ 0 := Complex.exp_ne_zero _

theorem fderiv_ew (z : Fin 3 → ℂ) (x : R3) (i : Fin 3) :
    fderiv ℝ (ew z) x (𝐞 i) = -z i * ew z x := by
  have h1 : ∀ j : Fin 3, HasFDerivAt (fun y : R3 => (y j : ℂ))
      (ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)) x := fun j =>
    (ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => cexp (-∑ j, z j * (y j : ℂ))) _ x :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).const_mul (z j)).fun_neg).cexp
  rw [show ew z = fun y : R3 => cexp (-∑ j, z j * (y j : ℂ)) from rfl, h2.fderiv]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Weak gradient relation: `g = ∇w`. -/
def IsWeakGrad (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i,
    ∫ x, w x * fderiv ℝ φ x (𝐞 i) = -∫ x, g i x * φ x

/-- Weak form of `div F = 0`. -/
def IsWeakDivFree (F : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = 0

/-- A test function equal to `e^{-z·x}` near the ball of radius `R`. -/
theorem exists_cutoff_ew (z : Fin 3 → ℂ) (R : ℝ) :
    ∃ φ : R3 → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ Metric.closedBall (0 : R3) R,
        φ x = ew z x ∧ ∀ i, fderiv ℝ φ x (𝐞 i) = -z i * ew z x := by
  let χ : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun x => (χ x : ℂ) * ew z x, (ofRealCLM.contDiff.comp χ.contDiff).mul (contDiff_ew z),
    (χ.hasCompactSupport.comp_left ofReal_zero).mul_right, fun x hx => ?_⟩
  have hxR : x ∈ Metric.ball (0 : R3) (|R| + 1) :=
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by linarith [le_abs_self R]))
  have hev : (fun x => (χ x : ℂ) * ew z x) =ᶠ[nhds x] ew z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), ofReal_one, one_mul]
  exact ⟨hev.eq_of_nhds, fun i => by rw [hev.fderiv_eq, fderiv_ew]⟩

/-! ### The estimate at one frequency -/

theorem coeff_grad {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {R : ℝ} (h : IsWeakGrad w g)
    (hw : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hg : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (z : Fin 3 → ℂ) (i : Fin 3) :
    ∫ x, g i x * ew z x = z i * ∫ x, w x * ew z x := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_ew z R
  have hh := h φ h1 h2 i
  have e1 : ∫ x, w x * fderiv ℝ φ x (𝐞 i) = ∫ x, -z i * (w x * ew z x) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [(h3 x hx).2 i]; ring
      · simp [hw x hx])
  have e2 : ∫ x, g i x * φ x = ∫ x, g i x * ew z x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [(h3 x hx).1]
      · simp [hg i x hx])
  rw [e1, e2, integral_const_mul] at hh
  linear_combination hh

theorem coeff_div {F : Fin 3 → R3 → ℂ} {R : ℝ} (h : IsWeakDivFree F)
    (hF : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0) (z : Fin 3 → ℂ) :
    ∑ i, z i * ∫ x, F i x * ew z x = 0 := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_ew z R
  have hh := h φ h1 h2
  have e : ∀ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = -(z i * ∫ x, F i x * ew z x) := fun i => by
    rw [← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp only [(h3 x hx).2 i]; ring
    · simp [hF i x hx]
  simp only [e, Finset.sum_neg_distrib, neg_eq_zero] at hh
  exact hh

/-- Algebra at one frequency: `ĝ = ŵ z`, `z·(ĝ + Ŵ) = 0` and `|z|² ≤ K |z·z|` give
`|ĝ| ≤ K |Ŵ|`. -/
theorem mode_bound {z W : Fin 3 → ℂ} {c : ℂ} {K : ℝ}
    (hz : ∑ j, ‖z j‖ ^ 2 ≤ K * ‖∑ j, z j ^ 2‖) (h : ∑ j, z j * (z j * c + W j) = 0) :
    ∑ j, ‖z j * c‖ ^ 2 ≤ K ^ 2 * ∑ j, ‖W j‖ ^ 2 := by
  set S := ∑ j, ‖z j‖ ^ 2
  set P := ‖∑ j, z j ^ 2‖
  set V := ∑ j, ‖W j‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have hV : 0 ≤ V := by positivity
  have hl : ∑ j, ‖z j * c‖ ^ 2 = S * ‖c‖ ^ 2 := by
    simp only [norm_mul, mul_pow, ← Finset.sum_mul, S]
  have hP : (P * ‖c‖) ^ 2 ≤ S * V := by
    have h1 : (∑ j, z j ^ 2) * c = -∑ j, z j * W j := by
      rw [Finset.sum_mul, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← h]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : P * ‖c‖ ≤ ∑ j, ‖z j‖ * ‖W j‖ := by
      rw [← norm_mul, h1, norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [hl]
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc S * (S * ‖c‖ ^ 2) = S ^ 2 * ‖c‖ ^ 2 := by ring
      _ ≤ (K * P) ^ 2 * ‖c‖ ^ 2 := by gcongr
      _ = K ^ 2 * (P * ‖c‖) ^ 2 := by ring
      _ ≤ K ^ 2 * (S * V) := by gcongr
      _ = S * (K ^ 2 * V) := by ring

/-! ### Frequencies on the shifted lattice -/

/-- The lattice frequency, shifted by half a step along `b 0`. -/
def freq (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) : R3 :=
  (∑ j, (2 * Real.pi * n j / L) • b j) + (Real.pi / L) • b 0

/-- The complex null vector `ζ = τ (b₀ + i b₁)`. -/
def nullVec (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) : Fin 3 → ℂ := cvec (τ • b 0) (τ • b 1)

/-- `ζ + iκ`. -/
def modeVec (b : OrthonormalBasis (Fin 3) ℝ R3) (L τ : ℝ) (n : Fin 3 → ℤ) : Fin 3 → ℂ :=
  cvec (τ • b 0) (τ • b 1 + freq b L n)

theorem inner_freq (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    ⟪b 0, freq b L n⟫ = (2 * n 0 + 1) * (Real.pi / L) := by
  have h : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := fun i j =>
    orthonormal_iff_ite.1 b.orthonormal i j
  simp only [freq, inner_add_right, inner_sum, inner_smul_right, h]
  simp
  ring

theorem modeVec_symbol (b : OrthonormalBasis (Fin 3) ℝ R3) {L τ : ℝ} (hL : 0 < L) (hτ : 1 ≤ τ)
    (n : Fin 3 → ℤ) :
    ∑ j, ‖modeVec b L τ n j‖ ^ 2 ≤ (L + 3) * τ * ‖∑ j, modeVec b L τ n j ^ 2‖ := by
  have h0 : (0 : ℝ) < τ := by linarith
  refine norm_sq_le_symbol hτ hL ?_ ?_
  · rw [norm_smul, b.orthonormal.1 0, mul_one, Real.norm_of_nonneg h0.le]
  · have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
    rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, h01, inner_freq]
    simp only [conj_trivial, mul_zero, zero_add, abs_mul, abs_of_pos h0]
    rw [abs_of_pos (div_pos Real.pi_pos hL)]
    have h1 : (1 : ℝ) ≤ |2 * (n 0 : ℝ) + 1| := by
      have : (1 : ℤ) ≤ |2 * n 0 + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : 0 < Real.pi / L := div_pos Real.pi_pos hL
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos h0 h2).le]

/-- The half-step phase. -/
def half (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) : ℂ :=
  cexp (((-(Real.pi / L * ⟪b 0, x⟫) : ℝ) : ℂ) * I)

theorem norm_half (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) : ‖half b L x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem ew_modeVec (b : OrthonormalBasis (Fin 3) ℝ R3) (L τ : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    ew (modeVec b L τ n) x = ew (nullVec b τ) x * half b L x * perMode b L n x := by
  unfold ew half perMode
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hκ : ⟪freq b L n, x⟫ =
      (∑ j, 2 * Real.pi * n j / L * ⟪b j, x⟫) + Real.pi / L * ⟪b 0, x⟫ := by
    simp only [freq, inner_add_left, sum_inner, inner_smul_left, conj_trivial]
  have hκ' : ∑ j, ((freq b L n j : ℂ) * (x j : ℂ)) =
      (∑ j, ((2 * Real.pi * n j / L * ⟪b j, x⟫ : ℝ) : ℂ)) +
        ((Real.pi / L * ⟪b 0, x⟫ : ℝ) : ℂ) := by
    rw [← ofReal_sum, ← ofReal_add, ← hκ, PiLp.inner_apply]
    simp [mul_comm]
  have hs : ∑ j, modeVec b L τ n j * (x j : ℂ) =
      ∑ j, nullVec b τ j * (x j : ℂ) + (∑ j, ((freq b L n j : ℂ) * (x j : ℂ))) * I := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [modeVec, nullVec, cvec, PiLp.add_apply]
    push_cast; ring
  rw [hs, hκ']
  push_cast; ring

/-! ### The linear estimate -/

/-- Multiplying an `L²` function supported in a ball by `e^{-z·x}` keeps it in `L²`. -/
theorem memLp_mul_ew {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 2)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) (z : Fin 3 → ℂ) :
    MemLp (fun x => f x * ew z x) 2 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (contDiff_ew z).continuous.continuousOn
  refine MemLp.of_le_mul (c := C) hf
    (hf.aestronglyMeasurable.mul (contDiff_ew z).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · rw [norm_mul, mul_comm]; gcongr; exact hC x hx
  · simp [hs x hx]

/-- Parseval for the shifted exponentials `e^{-(ζ + iκ)·x}`. -/
theorem hasSum_modes (b : OrthonormalBasis (Fin 3) ℝ R3) {R : ℝ} (hR : 0 ≤ R) (τ : ℝ) {f : R3 → ℂ}
    (hf : MemLp f 2) (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) :
    HasSum (fun n : Fin 3 → ℤ => ‖∫ x, f x * ew (modeVec b (2 * R + 1) τ n) x‖ ^ 2)
      ((2 * R + 1) ^ 3 * ∫ x, ‖f x * ew (nullVec b τ) x‖ ^ 2) := by
  have hL : (0 : ℝ) < 2 * R + 1 := by linarith
  have hhc : Continuous (half b (2 * R + 1)) := by unfold half; fun_prop
  have h1 := memLp_mul_ew hf hs (nullVec b τ)
  have h2 : MemLp (fun x => f x * ew (nullVec b τ) x * half b (2 * R + 1) x) 2 :=
    h1.of_le (h1.aestronglyMeasurable.mul hhc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_half, mul_one])
  have h3 := hasSum_box b hL h2 fun x hx => by
    rw [hs x fun h => hx (closedBall_subset_boxSetND (by linarith) b h)]; simp
  simp only [norm_mul _ (half b (2 * R + 1) _), norm_half, mul_one] at h3
  convert h3 using 5 with n
  funext x
  rw [ew_modeVec]; ring

/-- Linear estimate from a symbol bound: if `|z|² ≤ K |z·z|` for all `z = ζ + iκ`, `κ` on the
shifted lattice, then `div (∇w + W) = 0` gives `‖e^{-ζ·x} ∇w‖ ≤ K ‖e^{-ζ·x} W‖`. -/
theorem linear_estimate_of_symbol (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ K : ℝ} (hR : 0 ≤ R)
    (hsym : ∀ n, ∑ j, ‖modeVec b (2 * R + 1) τ n j‖ ^ 2 ≤
      K * ‖∑ j, modeVec b (2 * R + 1) τ n j ^ 2‖)
    {w : R3 → ℂ} {g W : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (hW : ∀ i, MemLp (W i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0)
    (hgrad : IsWeakGrad w g) (hdiv : IsWeakDivFree fun i x => g i x + W i x) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      K ^ 2 * ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 := by
  have hL : (0 : ℝ) < 2 * R + 1 := by linarith
  have hG := hasSum_sum (s := Finset.univ) fun i _ => hasSum_modes b hR τ (hg i) (hgs i)
  have hV := (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_modes b hR τ (hW i) (hWs i)).mul_left (K ^ 2)
  have key := hasSum_le (fun n => ?_) hG hV
  · rw [← Finset.mul_sum, ← Finset.mul_sum] at key
    refine le_of_mul_le_mul_left ?_ (pow_pos hL 3)
    linarith
  · set z := modeVec b (2 * R + 1) τ n
    have hint : ∀ {f : R3 → ℂ}, MemLp f 2 → (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
        Integrable fun x => f x * ew z x := fun {f} hf hfs => by
      have h1 := memLp_mul_ew hf hfs z
      refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : R3) R)
        fun x hx => ?_).1 ?_
      · by_contra h; exact hx (by simp [hfs x h])
      · have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
          isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume)).ne
        exact (h1.restrict _).integrable (by norm_num)
    have hd := coeff_div (R := R) hdiv (fun i x hx => by simp [hgs i x hx, hWs i x hx]) z
    have hsplit : ∀ i, ∫ x, (g i x + W i x) * ew z x =
        z i * (∫ x, w x * ew z x) + ∫ x, W i x * ew z x := fun i => by
      simp only [add_mul]
      rw [integral_add (hint (hg i) (hgs i)) (hint (hW i) (hWs i)), coeff_grad hgrad hws hgs]
    simp only [hsplit] at hd
    have := mode_bound (hsym n) hd
    simpa only [coeff_grad hgrad hws hgs] using this

/-- **Linear estimate.** If `div (∇w + W) = 0` weakly and everything vanishes off the ball of
radius `R`, then `‖e^{-ζ·x} ∇w‖ ≤ (2R + 4) τ ‖e^{-ζ·x} W‖` for `ζ = τ (b₀ + i b₁)`, `τ ≥ 1`. -/
theorem linear_estimate (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 1 ≤ τ)
    {w : R3 → ℂ} {g W : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (hW : ∀ i, MemLp (W i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0)
    (hgrad : IsWeakGrad w g) (hdiv : IsWeakDivFree fun i x => g i x + W i x) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      ((2 * R + 4) * τ) ^ 2 * ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 := by
  refine linear_estimate_of_symbol b hR (fun n => ?_) hg hW hws hgs hWs hgrad hdiv
  have := modeVec_symbol b (by linarith : (0 : ℝ) < 2 * R + 1) hτ n
  rwa [show 2 * R + 1 + 3 = 2 * R + 4 by ring] at this

/-! ### The error estimate -/

/-- `H (ζ e^{ζ·x} + g)`, the flux perturbation `H ∇u` for `u = e^{ζ·x} + w`, `g = ∇w`. -/
def flux (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ) (i : Fin 3)
    (x : R3) : ℂ := ∑ j, (H x i j : ℂ) * (z j * (ew z x)⁻¹ + g j x)

/-- Squared Frobenius norm. -/
def frobSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem sum_norm_sq_flux_le (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℂ)
    (g : Fin 3 → R3 → ℂ) (x : R3) :
    ∑ i, ‖flux H z g i x * ew z x‖ ^ 2 ≤
      frobSq (H x) * (2 * ∑ j, ‖z j‖ ^ 2 + 2 * ∑ j, ‖g j x * ew z x‖ ^ 2) := by
  have h1 : ∀ i, flux H z g i x * ew z x =
      ∑ j, (H x i j : ℂ) * (z j + g j x * ew z x) := fun i => by
    rw [flux, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := ew_ne_zero z x
    field_simp
  have h2 : ∑ j, ‖z j + g j x * ew z x‖ ^ 2 ≤
      2 * ∑ j, ‖z j‖ ^ 2 + 2 * ∑ j, ‖g j x * ew z x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z j) (g j x * ew z x)) 2
    nlinarith [sq_nonneg (‖z j‖ - ‖g j x * ew z x‖)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by unfold frobSq; positivity))
  rw [frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h1]
  calc ‖∑ j, (H x i j : ℂ) * (z j + g j x * ew z x)‖ ^ 2
      ≤ (∑ j, |H x i j| * ‖z j + g j x * ew z x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
        exact Finset.sum_le_sum fun j _ => by rw [norm_mul, norm_real, Real.norm_eq_abs]
    _ ≤ (∑ j, |H x i j| ^ 2) * ∑ j, ‖z j + g j x * ew z x‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]

/-- For bounded `H` supported in a ball, `H ∇u` is in `L²`. -/
theorem memLp_flux {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (z : Fin 3 → ℂ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (i : Fin 3) :
    MemLp (flux H z g i) 2 := by
  have hHe : ∀ x i j, |H x i j| ≤ δ := fun x i j => by
    refine abs_le_of_sq_le_sq ?_ hδ
    refine le_trans ?_ (hHb x)
    exact (Finset.single_le_sum (f := fun j => H x i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, H x i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hind : MemLp ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℝ)) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne)
  have hinv : Continuous fun x => (ew z x)⁻¹ :=
    (contDiff_ew z).continuous.inv₀ (ew_ne_zero z)
  refine memLp_finsetSum _ fun j _ => ?_
  have hHmc : Measurable fun x => (H x i j : ℂ) := measurable_ofReal.comp (hHm i j)
  have h1 : MemLp (fun x => (H x i j : ℂ) * g j x) 2 :=
    MemLp.of_le_mul (c := δ) (hg j) (hHmc.aestronglyMeasurable.mul (hg j).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hHe x i j) (norm_nonneg _))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hinv.const_mul (z j)).continuousOn
  have h2 : MemLp (fun x => (H x i j : ℂ) * (z j * (ew z x)⁻¹)) 2 := by
    refine MemLp.of_le_mul (c := δ * C) hind
      (hHmc.aestronglyMeasurable.mul (hinv.const_mul (z j)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      simp only [hx, indicator_of_mem, norm_one, mul_one]
      exact mul_le_mul (hHe x i j) (hC x hx) (norm_nonneg _) hδ
    · simp [hx, hHs x hx]
  refine (h2.add h1).congr_norm ?_ (Eventually.of_forall fun x => ?_)
  · exact hHmc.aestronglyMeasurable.mul
      ((hinv.const_mul (z j)).aestronglyMeasurable.add (hg j).aestronglyMeasurable)
  · simp only [Pi.add_apply, mul_add]

theorem sum_norm_sq_nullVec (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) :
    ∑ j, ‖nullVec b τ j‖ ^ 2 = 2 * τ ^ 2 := by
  rw [nullVec, sum_norm_sq_cvec, norm_smul, norm_smul, b.orthonormal.1, b.orthonormal.1]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]; ring

theorem integrable_frobSq {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2) :
    Integrable fun x => frobSq (H x) := by
  have hind : MemLp ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℝ)) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne)
  have hm : Measurable fun x => frobSq (H x) := by
    unfold frobSq
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
      fun j _ => (hHm i j).pow_const 2
  refine (hind.integrable_sq.const_mul (δ ^ 2)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ frobSq (H x) := by unfold frobSq; positivity
  rw [Real.norm_of_nonneg h0]
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · simpa [hx] using hHb x
  · simp [hx, hHs x hx, frobSq]

/-- Absorbing the part of `H ∇u` that contains `∇w`: a linear estimate with constant `K` and
`2 K |H| ≤ 1` give `‖e^{-ζ·x} ∇w‖² ≤ 8 K² τ² ‖H‖²`. -/
theorem absorb_estimate (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ δ K : ℝ} (hK : 0 ≤ K)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hsmall : 2 * K * δ ≤ 1) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hlin : ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      K ^ 2 * ∑ i, ∫ x, ‖flux H (nullVec b τ) g i x * ew (nullVec b τ) x‖ ^ 2) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤ 8 * K ^ 2 * τ ^ 2 * ∫ x, frobSq (H x) := by
  set z := nullVec b τ
  have hHint := integrable_frobSq hHm hHs hHb
  have hflux : ∀ i, MemLp (flux H z g i) 2 := memLp_flux hHm hHs hHb hδ z hg
  have hfs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → flux H z g i x = 0 := fun i x hx => by
    simp [flux, hHs x hx]
  have hDi : ∀ i, Integrable fun x => ‖g i x * ew z x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hg i) (hgs i) z).norm.integrable_sq
  have hWi : ∀ i, Integrable fun x => ‖flux H z g i x * ew z x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hflux i) (hfs i) z).norm.integrable_sq
  set N := ∑ i, ∫ x, ‖g i x * ew z x‖ ^ 2
  have hN : N = ∫ x, ∑ i, ‖g i x * ew z x‖ ^ 2 := (integral_finsetSum _ fun i _ => hDi i).symm
  have hbound : ∑ i, ∫ x, ‖flux H z g i x * ew z x‖ ^ 2 ≤
      4 * τ ^ 2 * (∫ x, frobSq (H x)) + 2 * δ ^ 2 * N := by
    rw [hN, ← integral_finsetSum _ fun i _ => hWi i, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hHint.const_mul _) ((integrable_finsetSum _ fun i _ => hDi i).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun i _ => hWi i)
      ((hHint.const_mul _).add ((integrable_finsetSum _ fun i _ => hDi i).const_mul _)) fun x => ?_
    refine (sum_norm_sq_flux_le H z g x).trans ?_
    rw [sum_norm_sq_nullVec]
    have h0 : 0 ≤ ∑ i, ‖g i x * ew z x‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (hHb x) h0]
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have hKδ : (2 * K * δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsmall
  have h1 : N ≤ K ^ 2 * (4 * τ ^ 2 * (∫ x, frobSq (H x)) + 2 * δ ^ 2 * N) :=
    hlin.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg K))
  have h2 : K ^ 2 * (2 * δ ^ 2 * N) ≤ N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hKδ hN0]
  linarith

/-- **Error estimate.** Let `u = e^{ζ·x} + w`, `ζ = τ (b₀ + i b₁)`, `τ ≥ 1`, solve
`div ((1 + H) ∇u) = 0` weakly on `ℝ³`, with `H` and `w` supported in the ball of radius `R` and
`|H| ≤ δ`. If `2 (2R + 4) τ δ ≤ 1`, then `‖e^{-ζ·x} ∇w‖² ≤ 8 (2R + 4)² τ⁴ ‖H‖²`.
(`e^{ζ·x}` is harmonic, so the equation is `div (∇w + H ∇u) = 0`.) -/
theorem corrector_estimate (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ δ : ℝ} (hR : 0 ≤ R)
    (hτ : 1 ≤ τ) {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hsmall : 2 * ((2 * R + 4) * τ) * δ ≤ 1)
    {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hdiv : IsWeakDivFree fun i x => g i x + flux H (nullVec b τ) g i x) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      8 * (2 * R + 4) ^ 2 * τ ^ 4 * ∫ x, frobSq (H x) := by
  have h := absorb_estimate b (K := (2 * R + 4) * τ) (by positivity) hHm hHs hHb hδ hsmall hg hgs
    (linear_estimate b hR hτ hg (memLp_flux hHm hHs hHb hδ _ hg) hws hgs
      (fun i x hx => by simp [flux, hHs x hx]) hgrad hdiv)
  exact h.trans_eq (by ring)

theorem sum_sq_nullVec (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) :
    ∑ j, nullVec b τ j ^ 2 = 0 := by
  have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  rw [nullVec, sum_sq_cvec, norm_smul, norm_smul, b.orthonormal.1, b.orthonormal.1,
    inner_smul_left, inner_smul_right, h01]
  simp

theorem inv_ew (z : Fin 3 → ℂ) (x : R3) : (ew z x)⁻¹ = ew (-z) x := by
  simp [ew, ← Complex.exp_neg]

/-- `e^{ζ·x}` is harmonic: its gradient `ζ e^{ζ·x}` is weakly divergence free. -/
theorem isWeakDivFree_exp {z : Fin 3 → ℂ} (hz : ∑ j, z j ^ 2 = 0) :
    IsWeakDivFree fun i x => z i * (ew z x)⁻¹ := by
  intro φ hφ hφc
  have h1 : ∀ i, ∫ x, z i * (ew z x)⁻¹ * fderiv ℝ φ x (𝐞 i) =
      -(z i ^ 2 * ∫ x, ew (-z) x * φ x) := fun i => by
    have hd : ∀ x, fderiv ℝ (ew (-z)) x (𝐞 i) = z i * ew (-z) x := fun x => by
      rw [fderiv_ew]; simp
    have hdφ : Continuous fun x => fderiv ℝ φ x (𝐞 i) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdc : HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) := hφc.fderiv_apply (𝕜 := ℝ) _
    have hec := (contDiff_ew (-z)).continuous
    have hi : Integrable (fun x => fderiv ℝ (ew (-z)) x (𝐞 i) * φ x) volume := by
      have h0 : Integrable (fun x => z i * ew (-z) x * φ x) volume :=
        ((hec.const_mul (z i)).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
      exact h0.congr (Eventually.of_forall fun x => by simp only [hd])
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
      (f := ew (-z)) (g := φ) (v := 𝐞 i)
      hi
      ((hec.mul hdφ).integrable_of_hasCompactSupport hdc.mul_left)
      ((hec.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (contDiff_ew (-z)).differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)
    simp only [hd, mul_assoc, integral_const_mul] at h
    simp only [inv_ew, mul_assoc, integral_const_mul]
    rw [h]; ring
  simp only [h1, Finset.sum_neg_distrib, ← Finset.sum_mul, hz, zero_mul, neg_zero]

/-- Subtracting the harmonic function `e^{ζ·x}` from the equation `div ((1 + H) ∇u) = 0` for
`u = e^{ζ·x} + w` leaves `div (∇w + H ∇u) = 0`. -/
theorem isWeakDivFree_of_solution (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ δ : ℝ}
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hsol : IsWeakDivFree fun i x => ∑ j, ((1 + H x) i j : ℂ) *
      (nullVec b τ j * (ew (nullVec b τ) x)⁻¹ + g j x)) :
    IsWeakDivFree fun i x => g i x + flux H (nullVec b τ) g i x := by
  intro φ hφ hφc
  have hexp := isWeakDivFree_exp (sum_sq_nullVec b τ) φ hφ hφc
  have hs := hsol φ hφ hφc
  set z := nullVec b τ
  have hdφ : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    hφc.fderiv_apply (𝕜 := ℝ) _
  have hinv : Continuous fun x => (ew z x)⁻¹ :=
    (contDiff_ew z).continuous.inv₀ (ew_ne_zero z)
  have hsplit : ∀ i, ∫ x, (∑ j, ((1 + H x) i j : ℂ) * (z j * (ew z x)⁻¹ + g j x)) *
      fderiv ℝ φ x (𝐞 i) = (∫ x, z i * (ew z x)⁻¹ * fderiv ℝ φ x (𝐞 i)) +
        ∫ x, (g i x + flux H z g i x) * fderiv ℝ φ x (𝐞 i) := fun i => by
    rw [← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h1 : ∑ j, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) * (z j * (ew z x)⁻¹ + g j x) =
          z i * (ew z x)⁻¹ + g i x := by
        simp [Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ)]
      simp only [Matrix.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib, h1, flux]
      ring
    · exact ((hinv.const_mul (z i)).mul (hdφ i)).integrable_of_hasCompactSupport (hdc i).mul_left
    · exact ((hg i).add (memLp_flux hHm hHs hHb hδ z hg i)).integrable_mul
        ((hdφ i).memLp_of_hasCompactSupport (p := 2) (hdc i))
  simp only [hsplit, Finset.sum_add_distrib, hexp, zero_add] at hs
  exact hs

/-- **Error estimate for exponential solutions.** Let `ζ = τ (b₀ + i b₁)`, `τ ≥ 1`, and let `H` be a
measurable real matrix field with `|H| ≤ δ`, supported in the ball of radius `R`. Let `w`, with weak
gradient `g ∈ L²`, vanish off that ball, and let `u = e^{ζ·x} + w`, with gradient `ζ e^{ζ·x} + g`,
solve `div ((1 + H) ∇u) = 0` weakly on `ℝ³`. If `2 (2R + 4) τ δ ≤ 1`, then
`‖e^{-ζ·x} ∇w‖² ≤ 8 (2R + 4)² τ⁴ ‖H‖²` in `L²`. -/
theorem solution_estimate (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ δ : ℝ} (hR : 0 ≤ R)
    (hτ : 1 ≤ τ) {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hsmall : 2 * ((2 * R + 4) * τ) * δ ≤ 1)
    {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hsol : IsWeakDivFree fun i x => ∑ j, ((1 + H x) i j : ℂ) *
      (nullVec b τ j * (ew (nullVec b τ) x)⁻¹ + g j x)) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      8 * (2 * R + 4) ^ 2 * τ ^ 4 * ∫ x, frobSq (H x) := by
  exact corrector_estimate b hR hτ hHm hHs hHb hδ hsmall hg hws hgs hgrad
    (isWeakDivFree_of_solution b hHm hHs hHb hδ hg hsol)

end MathlibExt.Analysis.Scattering.NearConstantCorrector3D
