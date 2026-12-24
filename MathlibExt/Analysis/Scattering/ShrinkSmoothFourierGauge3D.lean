/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Shrink and smooth a Fourier-gauge field on a cube (`AH79B` rung 4c-2)

Let `S : ℝ³ → M₃(ℝ)` be a symmetric `L²` matrix field that vanishes off the closed cube
`Q̄_{L'} = [-L'/2, L'/2]³` and whose Fourier transform has the linearized gauge form
`𝓕 S_ij (ξ) = ξ_i w_j + ξ_j w_i - δ_ij ⟨ξ, w⟩` (`w = w(ξ) ∈ ℂ³`) at every `ξ ≠ 0`
(`FourierGaugeSym`). We approximate `S` in `L²(ℝ³)` by fields `T` that are `C^∞`, symmetric,
vanish off a strictly smaller closed cube `Q̄_s` (`s < L'`), and keep the Fourier gauge form.

The construction is `T = ρ_r ⋆ S(·/c)` with `c < 1` close to `1` and a normalized bump `ρ_r`
of small radius `r`: **dilate first, then mollify**, so that the support `c L' + 2 r` is below
`L'` once `r < (1 - c) L' / 2`.

* `eLpNorm_moll_le`: `‖ρ ⋆ u‖₂ ≤ ‖u‖₂` for a normalized bump `ρ` (Young's inequality with
  `‖ρ‖₁ = 1`, proved here by Jensen on the probability measure `ρ dt` and Tonelli).
* `exists_moll_close`: `ρ_r ⋆ u → u` in `L²` as `r → 0` (density of `C_c` and uniform continuity).
* `eLpNorm_dil_le`, `exists_dil_close`: `‖u(·/c)‖₂ ≤ ‖u‖₂` for `c ≤ 1`, and `u(·/c) → u` in `L²`
  as `c → 1⁻`.
* `fourier_moll`, `fourier_dil`: `𝓕(ρ ⋆ u) = 𝓕ρ · 𝓕u` (Mathlib's `Real.fourier_smul_convolution_eq`)
  and `𝓕(u(·/c))(ξ) = c³ 𝓕u(cξ)`; hence both operations keep `FourierGaugeSym`
  (`FourierGaugeSym.moll`, `FourierGaugeSym.dil`).
* `exists_smooth_shrink_approx` (**capstone**): the approximation statement above.

The zero-data condition plays no role here: only the Fourier gauge form is carried through.
This is the shape agreed with rung 4c-1 (smooth core) and rung 4d (assembly).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

open MeasureTheory Metric Set Filter Topology FourierTransform
open scoped ENNReal ContDiff Convolution RealInnerProductSpace Matrix

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Mollification and dilation of scalar functions -/

/-- Mollification `ρ ⋆ u` by the normalized bump `ρ = φ.normed volume`. -/
def moll (φ : ContDiffBump (0 : R3)) (u : R3 → ℝ) : R3 → ℝ :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

/-- Dilation `u(·/c)`. -/
def dil (c : ℝ) (u : R3 → ℝ) : R3 → ℝ := fun x => u (c⁻¹ • x)

theorem moll_apply (φ : ContDiffBump (0 : R3)) (u : R3 → ℝ) (x : R3) :
    moll φ u x = ∫ t, φ.normed volume t * u (x - t) := by
  simp [moll, convolution_def]

/-! ## `‖ρ ⋆ u‖₂ ≤ ‖u‖₂` -/

theorem normed_nonneg (φ : ContDiffBump (0 : R3)) (t : R3) : 0 ≤ φ.normed volume t :=
  φ.nonneg_normed t

theorem lintegral_eNorm_normed (φ : ContDiffBump (0 : R3)) :
    ∫⁻ t, ‖φ.normed volume t‖ₑ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
    (Eventually.of_forall (normed_nonneg φ))
  rw [φ.integral_normed, ENNReal.ofReal_one] at h
  rw [h]
  exact lintegral_congr fun t => Real.eNorm_eq_ofReal (normed_nonneg φ t)

/-- Jensen for the probability measure `ρ(t) dt`, at one point. -/
theorem sq_lintegral_le (φ : ContDiffBump (0 : R3)) {v : R3 → ℝ} (hv : Measurable v) :
    (∫⁻ t, ‖φ.normed volume t‖ₑ * ‖v t‖ₑ) ^ 2 ≤ ∫⁻ t, ‖φ.normed volume t‖ₑ * ‖v t‖ₑ ^ 2 := by
  set ρ' : R3 → ℝ≥0∞ := fun t => ‖φ.normed volume t‖ₑ
  have hρ' : Measurable ρ' := (φ.continuous_normed (μ := volume)).measurable.eNorm
  set ν := (volume : Measure R3).withDensity ρ'
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_eNorm_normed φ⟩
  have h1 : ∫⁻ t, ρ' t * ‖v t‖ₑ = eLpNorm v 1 ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_withDensity_eq_lintegral_mul _ hρ' hv.eNorm]
    all_goals first | rfl | exact hv.aestronglyMeasurable
  have h2 : eLpNorm v 2 ν = (∫⁻ t, ρ' t * ‖v t‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hv.aestronglyMeasurable (μ := ν))]
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ' (hv.eNorm.pow_const _)]
    simp only [ENNReal.toReal_ofNat, Pi.mul_apply, ENNReal.rpow_two]
  have h3 : eLpNorm v 1 ν ≤ eLpNorm v 2 ν :=
    eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
  rw [h1]
  calc eLpNorm v 1 ν ^ 2 ≤ eLpNorm v 2 ν ^ 2 := pow_le_pow_left₀ (zero_le) h3 2
    _ = ∫⁻ t, ρ' t * ‖v t‖ₑ ^ 2 := by
      rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem eNorm_moll_le (φ : ContDiffBump (0 : R3)) (u : R3 → ℝ) (x : R3) :
    ‖moll φ u x‖ₑ ≤ ∫⁻ t, ‖φ.normed volume t‖ₑ * ‖u (x - t)‖ₑ := by
  rw [moll_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun t => by rw [eNorm_mul]

theorem lintegral_sq_moll_le (φ : ContDiffBump (0 : R3)) {u : R3 → ℝ} (hu : Measurable u) :
    ∫⁻ x, ‖moll φ u x‖ₑ ^ 2 ≤ ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  set ρ' : R3 → ℝ≥0∞ := fun t => ‖φ.normed volume t‖ₑ
  have hρ' : Measurable ρ' := (φ.continuous_normed (μ := volume)).measurable.eNorm
  calc ∫⁻ x, ‖moll φ u x‖ₑ ^ 2 ≤ ∫⁻ x, ∫⁻ t, ρ' t * ‖u (x - t)‖ₑ ^ 2 := by
        refine lintegral_mono fun x => ?_
        refine (pow_le_pow_left₀ (zero_le) (eNorm_moll_le φ u x) 2).trans ?_
        exact sq_lintegral_le φ (hu.comp (measurable_const.sub measurable_id))
    _ = ∫⁻ t, ∫⁻ x, ρ' t * ‖u (x - t)‖ₑ ^ 2 := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        exact (hρ'.comp measurable_snd).mul
          ((hu.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const 2)
    _ = ∫⁻ t, ρ' t * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
        refine lintegral_congr fun t => ?_
        have hm : Measurable fun x : R3 => ‖u (x - t)‖ₑ ^ 2 :=
          (hu.comp (measurable_id.sub measurable_const)).eNorm.pow_const 2
        rw [lintegral_const_mul _ hm, lintegral_sub_right_eq_self (fun x => ‖u x‖ₑ ^ 2) t]
    _ = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
        rw [lintegral_mul_const _ hρ', lintegral_eNorm_normed, one_mul]

theorem eLpNorm_two_eq (u : R3 → ℝ) (hu : AEStronglyMeasurable u) :
    eLpNorm u 2 volume = (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu]
  simp

theorem moll_congr (φ : ContDiffBump (0 : R3)) {u v : R3 → ℝ} (h : u =ᵐ[volume] v) :
    moll φ u = moll φ v :=
  convolution_congr _ (EventuallyEq.refl _ _) h

/-- **Young's inequality with `‖ρ‖₁ = 1`.** -/
theorem eLpNorm_moll_le (φ : ContDiffBump (0 : R3)) {u : R3 → ℝ}
    (hu : AEStronglyMeasurable u) : eLpNorm (moll φ u) 2 volume ≤ eLpNorm u 2 volume := by
  rw [moll_congr φ hu.ae_eq_mk, eLpNorm_congr_ae hu.ae_eq_mk]
  have hm : Measurable (hu.mk u) := hu.stronglyMeasurable_mk.measurable
  have hcm : AEStronglyMeasurable (moll φ (hu.mk u)) :=
    (φ.integrable_normed (μ := volume)).aestronglyMeasurable.convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hm.aestronglyMeasurable
  rw [eLpNorm_two_eq _ hcm, eLpNorm_two_eq _ hm.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lintegral_sq_moll_le φ hm) (by norm_num)

/-! ## Uniform bounds on a compact set give `L²` bounds -/

theorem eLpNorm_le_of_bound {g : R3 → ℝ} {K : Set R3} (hK : IsCompact K)
    (hg : AEStronglyMeasurable g) (hz : ∀ x ∉ K, g x = 0) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    eLpNorm g 2 volume ≤ volume K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C := by
  have hind : K.indicator g = g := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hz x hx]
  rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
  refine (eLpNorm_le_of_ae_bound (C := C) hg.restrict
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)).trans ?_
  simp

theorem exists_bound_small {K : Set R3} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, volume K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C ≤ ENNReal.ofReal η := by
  set A : ℝ≥0∞ := volume K ^ (2 : ℝ≥0∞).toReal⁻¹
  have hA : A ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  set M : ℝ := A.toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨η / (M + 1), by positivity, ?_⟩
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Mollification converges in `L²` -/

theorem convolutionExistsAt_moll (φ : ContDiffBump (0 : R3)) {u : R3 → ℝ}
    (hu : LocallyIntegrable u volume) (x : R3) :
    ConvolutionExistsAt (φ.normed volume) u x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left _
    (φ.continuous_normed (μ := volume)) hu x

theorem moll_sub (φ : ContDiffBump (0 : R3)) {u v : R3 → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) : moll φ (u - v) = moll φ u - moll φ v := by
  funext x
  have h1 := convolutionExistsAt_moll φ hu x
  have h2 := convolutionExistsAt_moll φ hv x
  simp only [moll, convolution_def, Pi.sub_apply, map_sub] at h1 h2 ⊢
  exact integral_sub h1 h2

theorem moll_eq_zero_of_far (φ : ContDiffBump (0 : R3)) {u : R3 → ℝ} {x : R3}
    (hx : ∀ y ∈ Function.support u, φ.rOut ≤ dist x y) : moll φ u x = 0 := by
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
    (f := φ.normed volume) (g := u) (μ := volume) h
  rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ha
  have := hx b hb
  rw [dist_eq_norm, add_sub_cancel_right] at this
  linarith

/-- **Mollification converges in `L²`.** -/
theorem exists_moll_close {u : R3 → ℝ} (hu : MemLp u 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : R3), φ.rOut ≤ r →
      eLpNorm (moll φ u - u) 2 volume ≤ ENNReal.ofReal η := by
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨c, hcs, hcu, hcc, hcm⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal (η / 3)) (by simpa using hη3)
  set K := cthickening 1 (tsupport c)
  have hK : IsCompact K := hcs.isCompact.cthickening
  obtain ⟨C, hC, hCK⟩ := exists_bound_small hK hη3
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuous_iff.1
    (hcs.uniformContinuous_of_continuous hcc) C hC
  refine ⟨min (δ / 2) 1, by positivity, fun φ hφ => ?_⟩
  have hr1 : φ.rOut ≤ 1 := hφ.trans (min_le_right _ _)
  have hrδ : φ.rOut < δ := hφ.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have huL := hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcL := hcm.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  -- the continuous part
  have hcpt : eLpNorm (moll φ c - c) 2 volume ≤ ENNReal.ofReal (η / 3) := by
    refine (eLpNorm_le_of_bound hK ?_ (fun x hx => ?_) (fun x => ?_)).trans hCK
    · exact ((φ.hasCompactSupport_normed (μ := volume)).continuous_convolution_left _
        (φ.continuous_normed (μ := volume)) hcL).aestronglyMeasurable.sub
        hcc.aestronglyMeasurable
    · have hcx : c x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (self_subset_cthickening _ h))
      have hm : moll φ c x = 0 := moll_eq_zero_of_far φ fun y hy => by
        by_contra hlt
        have hlt' := lt_of_not_ge hlt
        exact hx (mem_cthickening_of_dist_le x y 1 _ (subset_tsupport _ hy) (by linarith))
      simp [hcx, hm]
    · have := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := volume) (x₀ := x)
        hcc.aestronglyMeasurable (fun y hy => (hδc (lt_of_lt_of_le (mem_ball.1 hy) hrδ.le)).le)
      simpa [moll, Real.dist_eq] using this
  have hsplit : moll φ u - u = moll φ (u - c) + (moll φ c - c) + (c - u) := by
    rw [moll_sub φ huL hcL]
    abel
  rw [hsplit]
  have hm1 : eLpNorm (moll φ (u - c)) 2 volume ≤ ENNReal.ofReal (η / 3) :=
    (eLpNorm_moll_le φ (hu.aestronglyMeasurable.sub hcc.aestronglyMeasurable)).trans hcu
  have hm3 : eLpNorm (c - u) 2 volume ≤ ENNReal.ofReal (η / 3) := by
    rwa [eLpNorm_sub_comm]
  calc eLpNorm (moll φ (u - c) + (moll φ c - c) + (c - u)) 2 volume
      ≤ eLpNorm (moll φ (u - c)) 2 volume + eLpNorm (moll φ c - c) 2 volume +
          eLpNorm (c - u) 2 volume :=
        (eLpNorm_add_le (p := 2) (by norm_num)).trans
          (add_le_add_left (eLpNorm_add_le (p := 2) (by norm_num)) _)
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by gcongr
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
      ring_nf

/-! ## Dilation converges in `L²` as `c → 1⁻` -/

theorem lintegral_dil (u : R3 → ℝ) (hu : Measurable u) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ‖dil c u x‖ₑ ^ 2 = ENNReal.ofReal (c ^ 3) * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have hF : Measurable fun y : R3 => ‖u y‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hmap := lintegral_map (μ := (volume : Measure R3)) hF (measurable_const_smul c⁻¹)
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'), lintegral_smul_measure] at hmap
  simp only [dil]
  rw [← hmap, finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]
  rfl

theorem dil_ae_congr {u v : R3 → ℝ} (h : u =ᵐ[volume] v) {c : ℝ} (hc : 0 < c) :
    dil c u =ᵐ[volume] dil c v :=
  (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc.ne')).ae_eq_comp h

theorem aestronglyMeasurable_dil {u : R3 → ℝ} (hu : AEStronglyMeasurable u) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (dil c u) :=
  hu.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc.ne'))

/-- A dilation by `c ≤ 1` does not increase the `L²` norm. -/
theorem eLpNorm_dil_le {u : R3 → ℝ} (hu : AEStronglyMeasurable u) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : eLpNorm (dil c u) 2 volume ≤ eLpNorm u 2 volume := by
  rw [eLpNorm_congr_ae (dil_ae_congr hu.ae_eq_mk hc), eLpNorm_congr_ae hu.ae_eq_mk]
  have hm : Measurable (hu.mk u) := hu.stronglyMeasurable_mk.measurable
  rw [eLpNorm_two_eq _ (aestronglyMeasurable_dil hm.aestronglyMeasurable hc),
    eLpNorm_two_eq _ hm.aestronglyMeasurable, lintegral_dil _ hm hc]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ENNReal.ofReal (c ^ 3) * ∫⁻ x, ‖hu.mk u x‖ₑ ^ 2 ≤ 1 * ∫⁻ x, ‖hu.mk u x‖ₑ ^ 2 := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hc.le hc1)
    _ = _ := one_mul _

theorem memLp_dil {u : R3 → ℝ} (hu : MemLp u 2 volume) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    MemLp (dil c u) 2 volume := by
  exact (eLpNorm_dil_le hu.aestronglyMeasurable hc hc1).trans_lt hu.eLpNorm_lt_top

theorem dil_sub (c : ℝ) (u v : R3 → ℝ) : dil c (u - v) = dil c u - dil c v := rfl

/-- **Dilation converges in `L²`.** -/
theorem exists_dil_close {u : R3 → ℝ} (hu : MemLp u 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ c₀ ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc c₀ 1,
      eLpNorm (dil c u - u) 2 volume ≤ ENNReal.ofReal η := by
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨g, hgs, hgu, hgc, -⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal (η / 3)) (by simpa using hη3)
  obtain ⟨R₀, hR₀⟩ := hgs.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hzero : ∀ y : R3, R < ‖y‖ → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    fun h => by
      have := mem_closedBall_zero_iff.1 (hR₀ h)
      linarith [le_max_left R₀ 1]
  set K := closedBall (0 : R3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC, hCK⟩ := exists_bound_small hK hη3
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuous_iff.1
    (hgs.uniformContinuous_of_continuous hgc) C hC
  set c₀ := R / (R + δ / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨c₀, ⟨hc₀, hc₀1⟩, fun c hc => ?_⟩
  have hcpos : 0 < c := hc₀.trans_le hc.1
  have hinv : c⁻¹ - 1 ≤ δ / 2 / R := by
    have : c⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hc.1
    have h2 : c₀⁻¹ = 1 + δ / 2 / R := by
      simp only [c₀, inv_div]
      field_simp
    linarith
  have hinv0 : 0 ≤ c⁻¹ - 1 := by
    have : 1 ≤ c⁻¹ := one_le_inv₀ hcpos |>.2 hc.2
    linarith
  have hnorm : ∀ x : R3, ‖c⁻¹ • x‖ = c⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcpos)]
  have hcpt : eLpNorm (dil c g - g) 2 volume ≤ ENNReal.ofReal (η / 3) := by
    refine (eLpNorm_le_of_bound hK ?_ (fun x hx => ?_) (fun x => ?_)).trans hCK
    · exact (aestronglyMeasurable_dil hgc.aestronglyMeasurable hcpos).sub
        hgc.aestronglyMeasurable
    · have hx' : R < ‖x‖ := by simpa [K] using hx
      have h1 : g x = 0 := hzero x hx'
      have h2 : g (c⁻¹ • x) = 0 := hzero _ (by
        rw [hnorm]
        have : 1 ≤ c⁻¹ := one_le_inv₀ hcpos |>.2 hc.2
        nlinarith [norm_nonneg x])
      simp [dil, h1, h2]
    · by_cases hx : ‖x‖ ≤ R
      · have hd : dist (c⁻¹ • x) x < δ := by
          rw [dist_eq_norm, show c⁻¹ • x - x = (c⁻¹ - 1) • x by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv0]
          calc (c⁻¹ - 1) * ‖x‖ ≤ δ / 2 / R * R := mul_le_mul hinv hx (norm_nonneg _)
                  (by positivity)
            _ = δ / 2 := by field_simp
            _ < δ := by linarith
        have := hδc hd
        rw [Real.dist_eq] at this
        simpa [dil] using this.le
      · push Not at hx
        have h1 : g x = 0 := hzero x hx
        have h2 : g (c⁻¹ • x) = 0 := hzero _ (by
          rw [hnorm]
          have : 1 ≤ c⁻¹ := one_le_inv₀ hcpos |>.2 hc.2
          nlinarith [norm_nonneg x])
        simp [dil, h1, h2, hC.le]
  have hsplit : dil c u - u = dil c (u - g) + (dil c g - g) + (g - u) := by
    rw [dil_sub]
    abel
  rw [hsplit]
  have hm1 : eLpNorm (dil c (u - g)) 2 volume ≤ ENNReal.ofReal (η / 3) :=
    (eLpNorm_dil_le (hu.aestronglyMeasurable.sub hgc.aestronglyMeasurable) hcpos hc.2).trans hgu
  have hm3 : eLpNorm (g - u) 2 volume ≤ ENNReal.ofReal (η / 3) := by
    rwa [eLpNorm_sub_comm]
  calc eLpNorm (dil c (u - g) + (dil c g - g) + (g - u)) 2 volume
      ≤ eLpNorm (dil c (u - g)) 2 volume + eLpNorm (dil c g - g) 2 volume +
          eLpNorm (g - u) 2 volume :=
        (eLpNorm_add_le (p := 2) (by norm_num)).trans
          (add_le_add_left (eLpNorm_add_le (p := 2) (by norm_num)) _)
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by gcongr
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
      ring_nf

/-! ## Fourier transforms of mollification and dilation -/

/-- `𝓕(ρ ⋆ u) = 𝓕ρ · 𝓕u`. -/
theorem fourier_moll (φ : ContDiffBump (0 : R3)) {u : R3 → ℝ} (hu : Integrable u) (ξ : R3) :
    𝓕 (fun x => (moll φ u x : ℂ)) ξ =
      𝓕 (fun x => (φ.normed volume x : ℂ)) ξ * 𝓕 (fun x => (u x : ℂ)) ξ := by
  have h : (fun x => (moll φ u x : ℂ)) =
      (fun x => (φ.normed volume x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
        (fun x => (u x : ℂ)) := by
    funext x
    rw [moll_apply, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    exact integral_ofReal.symm
  rw [h, ← smul_eq_mul]
  exact Real.fourier_smul_convolution_eq ((φ.integrable_normed (μ := volume)).ofReal)
    hu.ofReal ξ

/-- `𝓕(u(·/c))(ξ) = c³ 𝓕u(cξ)`. -/
theorem fourier_dil (u : R3 → ℝ) {c : ℝ} (hc : 0 < c) (ξ : R3) :
    𝓕 (fun x => (dil c u x : ℂ)) ξ = ((c ^ 3 : ℝ) : ℂ) * 𝓕 (fun x => (u x : ℂ)) (c • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have key := Measure.integral_comp_smul_of_nonneg (volume : Measure R3)
    (fun x => 𝐞 (-⟪x, ξ⟫) • ((dil c u x : ℝ) : ℂ)) c (hR := hc.le)
  have hrw : (fun x : R3 => 𝐞 (-⟪c • x, ξ⟫) • ((dil c u (c • x) : ℝ) : ℂ)) =
      fun x => 𝐞 (-⟪x, c • ξ⟫) • ((u x : ℝ) : ℂ) := by
    funext x
    simp only [dil, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, real_inner_smul_left,
      real_inner_smul_right]
  rw [hrw, finrank_euclideanSpace_fin] at key
  rw [key, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-! ## The Fourier gauge form is kept -/

/-- The linearized gauge form on the Fourier side, entrywise: for every `ξ ≠ 0` there is
`w ∈ ℂ³` with `𝓕 s_ij (ξ) = ξ_i w_j + ξ_j w_i - δ_ij ⟨ξ, w⟩`. This is `fourierAnisoGauge ξ w`
(`LinearizedAnisotropicCalderonTensorTomography3D`) written out. -/
def FourierGaugeSym (s : Fin 3 → Fin 3 → R3 → ℝ) : Prop :=
  ∀ ξ : R3, ξ ≠ 0 → ∃ w : Fin 3 → ℂ, ∀ i j : Fin 3,
    𝓕 (fun x => (s i j x : ℂ)) ξ =
      (ξ i : ℂ) * w j + (ξ j : ℂ) * w i - if i = j then ∑ k, (ξ k : ℂ) * w k else 0

theorem FourierGaugeSym.dil {s : Fin 3 → Fin 3 → R3 → ℝ} (h : FourierGaugeSym s) {c : ℝ}
    (hc : 0 < c) : FourierGaugeSym fun i j => dil c (s i j) := by
  intro ξ hξ
  obtain ⟨w, hw⟩ := h (c • ξ) (smul_ne_zero hc.ne' hξ)
  refine ⟨fun k => ((c ^ 4 : ℝ) : ℂ) * w k, fun i j => ?_⟩
  rw [fourier_dil _ hc, hw]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · rw [mul_sub, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ => show (c : ℂ) ^ 3 * ((c : ℂ) * (ξ k : ℂ) * w k) =
        (ξ k : ℂ) * ((c : ℂ) ^ 4 * w k) by ring]
    ring
  · ring

theorem FourierGaugeSym.moll {s : Fin 3 → Fin 3 → R3 → ℝ} (h : FourierGaugeSym s)
    (hint : ∀ i j, Integrable (s i j)) (φ : ContDiffBump (0 : R3)) :
    FourierGaugeSym fun i j => moll φ (s i j) := by
  intro ξ hξ
  obtain ⟨w, hw⟩ := h ξ hξ
  set a := 𝓕 (fun x => (φ.normed volume x : ℂ)) ξ
  refine ⟨fun k => a * w k, fun i j => ?_⟩
  rw [fourier_moll φ (hint i j), hw]
  split_ifs
  · rw [mul_sub, Finset.mul_sum,
      show ∑ k, a * ((ξ k : ℂ) * w k) = ∑ k, (ξ k : ℂ) * (a * w k) from
        Finset.sum_congr rfl fun k _ => by ring]
    ring
  · ring

/-! ## The capstone -/

/-- The closed cube `Q̄_a = {x | ∀ j, x j ∈ [-a/2, a/2]}` (the same set as
`InteriorGaugeKernelSubCube3D.closedBox3 a`). -/
def closedCube3 (a : ℝ) : Set R3 := {x | ∀ j : Fin 3, x j ∈ Icc (-a / 2) (a / 2)}

theorem isCompact_closedCube3 (a : ℝ) : IsCompact (closedCube3 a) := by
  have h : closedCube3 a =
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
        Set.univ.pi fun _ : Fin 3 => Icc (-a / 2) (a / 2) := by
    ext x
    simp only [closedCube3, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem integrable_of_memLp_closedCube3 {u : R3 → ℝ} (hu : MemLp u 2 volume) {a : ℝ}
    (hz : ∀ x ∉ closedCube3 a, u x = 0) : Integrable u := by
  have hK := isCompact_closedCube3 a
  have : IsFiniteMeasure (volume.restrict (closedCube3 a)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((hu.restrict (closedCube3 a)).integrable (by norm_num)) hz

/-- **Shrink and smooth (`AH79B` rung 4c-2).** A symmetric `L²` matrix field `S` on `ℝ³` that
vanishes off the closed cube `Q̄_{L'}` and has the Fourier gauge form is, for every `δ > 0`,
`δ`-close in `L²` (entrywise) to a field `T` that is `C^∞`, compactly supported, symmetric,
vanishes off a strictly smaller closed cube `Q̄_s` (`0 < s < L'`), and has the Fourier gauge
form. `T = ρ_r ⋆ S(·/c)`. -/
theorem exists_smooth_shrink_approx {L' : ℝ} (hL' : 0 < L') {S : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hS2 : ∀ i j, MemLp (fun x => S x i j) 2 volume) (hsymm : ∀ x, (S x)ᵀ = S x)
    (hsupp : ∀ x ∉ closedCube3 L', S x = 0) (hF : FourierGaugeSym fun i j x => S x i j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s < L' ∧ ∃ T : R3 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun x => T x i j) ∧
      (∀ i j, HasCompactSupport fun x => T x i j) ∧
      (∀ x, (T x)ᵀ = T x) ∧
      (∀ x ∉ closedCube3 s, T x = 0) ∧
      FourierGaugeSym (fun i j x => T x i j) ∧
      ∀ i j, eLpNorm (fun x => S x i j - T x i j) 2 volume ≤ ENNReal.ofReal δ := by
  set f : Fin 3 → Fin 3 → R3 → ℝ := fun i j x => S x i j with hf
  have hδ2 : 0 < δ / 2 := by positivity
  have hfz : ∀ i j, ∀ x ∉ closedCube3 L', f i j x = 0 := fun i j x hx => by
    simp [f, hsupp x hx]
  have hfint : ∀ i j, Integrable (f i j) := fun i j =>
    integrable_of_memLp_closedCube3 (hS2 i j) (hfz i j)
  -- the dilation factor `c`
  have hc_ev : ∀ i j, ∀ᶠ c in 𝓝[<] (1 : ℝ),
      eLpNorm (dil c (f i j) - f i j) 2 volume ≤ ENNReal.ofReal (δ / 2) := by
    intro i j
    obtain ⟨c₀, hc₀, hcl⟩ := exists_dil_close (hS2 i j) hδ2
    filter_upwards [Ioo_mem_nhdsLT hc₀.2] with c hc using hcl c ⟨hc.1.le, hc.2.le⟩
  have hpos : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c ∧ c < 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨c, hcS, hc0, hc1⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (hc_ev i)).and hpos).exists
  set g : Fin 3 → Fin 3 → R3 → ℝ := fun i j => dil c (f i j) with hg
  have hg2 : ∀ i j, MemLp (g i j) 2 volume := fun i j => memLp_dil (hS2 i j) hc0 hc1.le
  have hgint : ∀ i j, Integrable (g i j) := fun i j =>
    (hfint i j).comp_smul (inv_ne_zero hc0.ne')
  -- the mollifier radius `r`
  have hr_ev : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ φ : ContDiffBump (0 : R3), φ.rOut ≤ r →
      eLpNorm (moll φ (g i j) - g i j) 2 volume ≤ ENNReal.ofReal (δ / 2) := by
    intro i j
    obtain ⟨r₀, hr₀, hrl⟩ := exists_moll_close (hg2 i j) hδ2
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr φ hφ using hrl φ (hφ.trans hr.2)
  have hgap : 0 < (1 - c) * L' / 2 := by
    have : 0 < 1 - c := by linarith
    positivity
  have hrpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < (1 - c) * L' / 2 := Ioo_mem_nhdsGT hgap
  obtain ⟨r, hrS, hr0, hr1⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (hr_ev i)).and hrpos).exists
  let φ : ContDiffBump (0 : R3) := ⟨r / 2, r, by positivity, by linarith⟩
  have hφr : φ.rOut = r := rfl
  set T : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun x => Matrix.of fun i j => moll φ (g i j) x
    with hT
  set s := c * L' + 2 * r
  have hmem : ∀ i j x, moll φ (g i j) x ≠ 0 → x ∈ closedCube3 s := by
    intro i j x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (f := φ.normed volume) (g := g i j) (μ := volume) hx
    rw [φ.support_normed_eq, mem_ball, dist_zero_right, hφr] at ha
    have hb' : c⁻¹ • b ∈ closedCube3 L' := by
      by_contra hcon
      exact hb (by simp [g, dil, f, hsupp _ hcon])
    intro k
    have hak : |a k| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a k
    have hbk := hb' k
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc] at hbk
    have hbeq : b k = c * (c⁻¹ * b k) := by field_simp
    have h1 : c * (-L' / 2) ≤ c * (c⁻¹ * b k) := mul_le_mul_of_nonneg_left hbk.1 hc0.le
    have h2 : c * (c⁻¹ * b k) ≤ c * (L' / 2) := mul_le_mul_of_nonneg_left hbk.2 hc0.le
    have hak' := abs_le.1 hak
    simp only [PiLp.add_apply, mem_Icc]
    constructor <;> nlinarith
  have hTz : ∀ x ∉ closedCube3 s, T x = 0 := fun x hx => by
    ext i j
    by_contra h
    exact hx (hmem i j x h)
  have hfs : ∀ i j, f i j = f j i := fun i j => funext fun x => by
    have := congrFun (congrFun (hsymm x) j) i
    simpa [f, Matrix.transpose_apply] using this
  refine ⟨s, by positivity, by nlinarith, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- smooth
  · intro i j
    exact (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (μ := volume))
      ((hg2 i j).locallyIntegrable (by norm_num))
  · intro i j
    exact HasCompactSupport.intro (isCompact_closedCube3 s) fun x hx => by simp [hTz x hx]
  · intro x
    ext i j
    simp [T, Matrix.transpose_apply, g, hfs i j]
  · exact hTz
  · exact (hF.dil hc0).moll hgint φ
  · intro i j
    have hsplit : (fun x => S x i j - T x i j) = (f i j - g i j) + (g i j - moll φ (g i j)) := by
      funext x
      simp [T, f]
    rw [hsplit]
    refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
    rw [eLpNorm_sub_comm (f i j) (g i j), eLpNorm_sub_comm (g i j) (moll φ (g i j))]
    calc eLpNorm (g i j - f i j) 2 volume + eLpNorm (moll φ (g i j) - g i j) 2 volume
        ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          add_le_add (hcS i j) (hrS i j φ hφr.le)
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2.le hδ2.le]; ring_nf

end MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D
