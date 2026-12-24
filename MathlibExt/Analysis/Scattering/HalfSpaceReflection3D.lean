/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# `C²` extension across a coordinate plane by higher-order reflection (`AH79B` rung 5, part 1)

Fix a coordinate `j`, a level `c` and a side `σ`. The dilated reflections
`refl j c k x = x - (k + 2)(xⱼ - c) eⱼ` (`k = 0, …, 3`, so `xⱼ - c ↦ -(k+1)(xⱼ - c)`) fix the plane
`xⱼ = c` and swap its sides. For weights `w` with moments `Σ w = 1`, `Σ (k+2) w = 0`,
`Σ (k+2)² w = 0` (`IsMom`), `extR j c σ w f` equals `f` on `{0 ≤ σ (xⱼ - c)}` and
`Σₖ wₖ f ∘ refl k` on the other side. Then

* `contDiff_extR`: `f ∈ C²` implies `extR … f ∈ C²` (gluing along the plane);
* `fderiv_extR`: the derivative is the piecewise one;
* `eLpNorm_extR_le`, `eLpNorm_fderiv_extR_le`: the `L²(ℝ³)` norms of the extension and of its
  derivative are bounded by those of `f` on the half-space alone.

The reflection formula is classical (Hestenes, Nitsche).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace MathlibExt.Analysis.Scattering.HalfSpaceReflection3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eⱼ`. -/
abbrev ej (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

/-- The coordinate functional `x ↦ xⱼ`. -/
abbrev pj (j : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj j

/-- `refl j c k x = x - (k + 2)(xⱼ - c) eⱼ`. -/
def refl (j : Fin 3) (c : ℝ) (k : Fin 4) (x : R3) : R3 := x - (((k : ℝ) + 2) * (x j - c)) • ej j

/-- The linear part of `refl`. -/
def reflL (j : Fin 3) (k : Fin 4) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 - ((k : ℝ) + 2) • (pj j).smulRight (ej j)

theorem reflL_apply (j : Fin 3) (k : Fin 4) (v : R3) :
    reflL j k v = v - (((k : ℝ) + 2) * v j) • ej j := by
  simp [reflL, smul_smul]

theorem refl_eq (j : Fin 3) (c : ℝ) (k : Fin 4) (x : R3) :
    refl j c k x = reflL j k x + (((k : ℝ) + 2) * c) • ej j := by
  rw [refl, reflL_apply, mul_sub, sub_smul]
  abel

theorem hasFDerivAt_refl (j : Fin 3) (c : ℝ) (k : Fin 4) (x : R3) :
    HasFDerivAt (refl j c k) (reflL j k) x := by
  have : refl j c k = fun x => reflL j k x + (((k : ℝ) + 2) * c) • ej j :=
    funext fun x => refl_eq j c k x
  rw [this]
  exact (reflL j k).hasFDerivAt.add_const _

theorem contDiff_refl (j : Fin 3) (c : ℝ) (k : Fin 4) {n : WithTop ℕ∞} :
    ContDiff ℝ n (refl j c k) := by
  have : refl j c k = fun x => reflL j k x + (((k : ℝ) + 2) * c) • ej j :=
    funext fun x => refl_eq j c k x
  rw [this]
  exact (reflL j k).contDiff.add contDiff_const

theorem refl_apply_self (j : Fin 3) (c : ℝ) (k : Fin 4) (x : R3) :
    refl j c k x j - c = -((k : ℝ) + 1) * (x j - c) := by
  simp [refl]
  ring

theorem refl_apply_ne {i j : Fin 3} (h : i ≠ j) (c : ℝ) (k : Fin 4) (x : R3) :
    refl j c k x i = x i := by
  simp [refl, h]

theorem refl_of_eq {j : Fin 3} {c : ℝ} (k : Fin 4) {x : R3} (h : x j = c) : refl j c k x = x := by
  simp [refl, h]

theorem reflL_det (j : Fin 3) (k : Fin 4) :
    LinearMap.det (reflL j k : R3 →ₗ[ℝ] R3) = -((k : ℝ) + 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases j <;> simp [LinearMap.toMatrix_apply, reflL_apply] <;> ring

theorem norm_reflL_le (j : Fin 3) (k : Fin 4) : ‖reflL j k‖ ≤ 6 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [reflL_apply]
  have h1 : ‖v j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
  have hk : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk0 : (0 : ℝ) ≤ k := by positivity
  calc ‖v - (((k : ℝ) + 2) * v j) • ej j‖ ≤ ‖v‖ + ‖(((k : ℝ) + 2) * v j) • ej j‖ := norm_sub_le _ _
    _ = ‖v‖ + ((k : ℝ) + 2) * ‖v j‖ := by
        rw [norm_smul, norm_mul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
    _ ≤ ‖v‖ + 5 * ‖v‖ := by gcongr; linarith
    _ = 6 * ‖v‖ := by ring

/-! ## Change of variables -/

/-- The closed side `{0 ≤ σ (xⱼ - c)}`. -/
def side (j : Fin 3) (c σ : ℝ) : Set R3 := {x | 0 ≤ σ * (x j - c)}

theorem isClosed_side (j : Fin 3) (c σ : ℝ) : IsClosed (side j c σ) :=
  isClosed_le continuous_const (continuous_const.mul ((pj j).continuous.sub continuous_const))

theorem measurableSet_side (j : Fin 3) (c σ : ℝ) : MeasurableSet (side j c σ) :=
  (isClosed_side j c σ).measurableSet

theorem refl_mem_side {j : Fin 3} {c σ : ℝ} (k : Fin 4) {x : R3} (hx : x ∉ side j c σ) :
    refl j c k x ∈ side j c σ := by
  simp only [side, mem_ofPred_eq, not_le] at hx ⊢
  rw [refl_apply_self]
  have : σ * (-((k : ℝ) + 1) * (x j - c)) = ((k : ℝ) + 1) * -(σ * (x j - c)) := by ring
  rw [this]
  exact mul_nonneg (by positivity) (by linarith)

theorem map_refl_le (j : Fin 3) (c : ℝ) (k : Fin 4) :
    Measure.map (refl j c k) (volume : Measure R3) ≤ volume := by
  have he : refl j c k = (fun y => y + (((k : ℝ) + 2) * c) • ej j) ∘ (reflL j k : R3 →ₗ[ℝ] R3) :=
    funext fun x => refl_eq j c k x
  have hdet : LinearMap.det (reflL j k : R3 →ₗ[ℝ] R3) ≠ 0 := by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [reflL_det]
    exact (neg_neg_of_pos h1).ne
  have hmL : Measurable (reflL j k : R3 →ₗ[ℝ] R3) := (reflL j k).continuous.measurable
  rw [he, ← Measure.map_map (measurable_add_const _) hmL,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, Measure.map_smul,
    (measurePreserving_add_right volume _).map_eq, reflL_det]
  · refine (Measure.le_iff.2 fun s _ => ?_)
    rw [_root_.smul_apply, smul_eq_mul]
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
    rw [abs_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))])
  · exact (measurable_add_const _).aemeasurable

/-- The reflected function off the side is controlled by the function on the side. -/
theorem eLpNorm_comp_refl_le {F : Type*} [NormedAddCommGroup F] {g : R3 → F}
    (hg : Continuous g) (j : Fin 3) (c : ℝ) (k : Fin 4) (A B : Set R3)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, refl j c k x ∈ B) :
    eLpNorm (g ∘ refl j c k) 2 (volume.restrict A) ≤ eLpNorm g 2 (volume.restrict B) := by
  have hm : Measurable (refl j c k) := (contDiff_refl j c k (n := 0)).continuous.measurable
  calc eLpNorm (g ∘ refl j c k) 2 (volume.restrict A)
      ≤ eLpNorm (g ∘ refl j c k) 2 (volume.restrict (refl j c k ⁻¹' B)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => hAB x hx) le_rfl)
    _ = eLpNorm g 2 ((Measure.map (refl j c k) volume).restrict B) := by
        rw [Measure.restrict_map hm hB,
          eLpNorm_map_measure hg.aestronglyMeasurable hm.aemeasurable]
    _ ≤ eLpNorm g 2 (volume.restrict B) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_measure (map_refl_le j c k) B)

/-! ## Gluing along the plane -/

section Glue

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem frontier_side_subset (j : Fin 3) (c σ : ℝ) (hσ : σ ≠ 0) :
    frontier (side j c σ) ⊆ {x | x j = c} := by
  intro x hx
  have h := frontier_le_subset_eq (continuous_const (y := (0 : ℝ)))
    (continuous_const.mul ((pj j).continuous.sub continuous_const)) hx
  have h' : 0 = σ * (x j - c) := h
  rcases mul_eq_zero.1 h'.symm with h1 | h1
  · exact absurd h1 hσ
  · exact sub_eq_zero.1 h1

omit [NormedSpace ℝ F] in
theorem continuous_indicator_side {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {G : R3 → F}
    (hG : Continuous G) (h0 : ∀ x : R3, x j = c → G x = 0) :
    Continuous ((side j c σ).indicator G) :=
  continuous_indicator (fun x hx => h0 x (frontier_side_subset j c σ hσ hx)) hG.continuousOn

theorem hasFDerivAt_indicator_side {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {G : R3 → F}
    (hG : Differentiable ℝ G) (h0 : ∀ x : R3, x j = c → G x = 0)
    (h1 : ∀ x : R3, x j = c → fderiv ℝ G x = 0) (x : R3) :
    HasFDerivAt ((side j c σ).indicator G) ((side j c σ).indicator (fderiv ℝ G) x) x := by
  by_cases hf : x ∈ frontier (side j c σ)
  · have hxc := frontier_side_subset j c σ hσ hf
    have hz : (side j c σ).indicator (fderiv ℝ G) x = 0 := by
      by_cases hx : x ∈ side j c σ
      · rw [indicator_of_mem hx, h1 x hxc]
      · rw [indicator_of_notMem hx]
    have hGx : (side j c σ).indicator G x = 0 := by
      by_cases hx : x ∈ side j c σ
      · rw [indicator_of_mem hx, h0 x hxc]
      · rw [indicator_of_notMem hx]
    have hd := (hG x).hasFDerivAt
    rw [h1 x hxc] at hd
    rw [hz]
    rw [hasFDerivAt_iff_isLittleO] at hd ⊢
    refine Asymptotics.IsLittleO.of_norm_left (Asymptotics.IsBigO.trans_isLittleO ?_ hd)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    rw [hGx, h0 x hxc]
    simp only [sub_zero, _root_.zero_apply, norm_norm, one_mul]
    exact norm_indicator_le_norm_self _ _
  · have hx := (mem_compl hf)
    rw [compl_frontier_eq_union_interior] at hx
    rcases hx with hx | hx
    · rw [indicator_of_mem (interior_subset hx)]
      refine (hG x).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
      exact indicator_of_mem hy _
    · rw [indicator_of_notMem (interior_subset hx)]
      refine (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
      exact indicator_of_notMem hy _

/-- A `C²` function vanishing to second order on the plane stays `C²` when cut off to one side. -/
theorem contDiff_indicator_side {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {G : R3 → F}
    (hG : ContDiff ℝ 2 G) (h0 : ∀ x : R3, x j = c → G x = 0)
    (h1 : ∀ x : R3, x j = c → fderiv ℝ G x = 0)
    (h2 : ∀ x : R3, x j = c → fderiv ℝ (fderiv ℝ G) x = 0) :
    ContDiff ℝ 2 ((side j c σ).indicator G) := by
  have hdG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD1 := hasFDerivAt_indicator_side hσ (hG.differentiable (by norm_num)) h0 h1
  have hD2 := hasFDerivAt_indicator_side hσ (hdG.differentiable (by norm_num)) h1 h2
  have hf1 : fderiv ℝ ((side j c σ).indicator G) = (side j c σ).indicator (fderiv ℝ G) :=
    funext fun x => (hD1 x).fderiv
  have hf2 : fderiv ℝ ((side j c σ).indicator (fderiv ℝ G)) =
      (side j c σ).indicator (fderiv ℝ (fderiv ℝ G)) := funext fun x => (hD2 x).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hD1 x).differentiableAt, by simp, ?_⟩
  rw [hf1, contDiff_one_iff_fderiv, hf2]
  exact ⟨fun x => (hD2 x).differentiableAt,
    continuous_indicator_side hσ (hdG.continuous_fderiv (by norm_num)) h2⟩

end Glue

/-! ## The extension operator -/

/-- Moment conditions making the reflected sum match `f` to second order on the plane. -/
structure IsMom (w : Fin 4 → ℝ) : Prop where
  m0 : ∑ k, w k = 1
  m1 : ∑ k : Fin 4, w k * ((k : ℝ) + 2) = 0
  m2 : ∑ k : Fin 4, w k * ((k : ℝ) + 2) ^ 2 = 0

/-- `Σₖ wₖ f (refl k x)`. -/
def rsum (j : Fin 3) (c : ℝ) (w : Fin 4 → ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k, w k * f (refl j c k x)

open Classical in
/-- The extension of `f` from the side `{0 ≤ σ (xⱼ - c)}` by reflection. -/
def extR (j : Fin 3) (c σ : ℝ) (w : Fin 4 → ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  if x ∈ side j c σ then f x else rsum j c w f x

theorem contDiff_rsum (j : Fin 3) (c : ℝ) (w : Fin 4 → ℝ) {f : R3 → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (rsum j c w f) :=
  ContDiff.sum fun k _ => contDiff_const.mul (hf.comp (contDiff_refl j c k))

theorem hasFDerivAt_rsum (j : Fin 3) (c : ℝ) (w : Fin 4 → ℝ) {f : R3 → ℝ}
    (hf : Differentiable ℝ f) (x : R3) : HasFDerivAt (rsum j c w f)
      (∑ k, w k • (fderiv ℝ f (refl j c k x)).comp (reflL j k)) x := by
  refine HasFDerivAt.fun_sum fun k _ => ?_
  exact ((hf (refl j c k x)).hasFDerivAt.comp x (hasFDerivAt_refl j c k x)).const_mul (w k)

theorem fderiv_rsum_apply (j : Fin 3) (c : ℝ) (w : Fin 4 → ℝ) {f : R3 → ℝ}
    (hf : Differentiable ℝ f) (x v : R3) : fderiv ℝ (rsum j c w f) x v =
      ∑ k, w k * fderiv ℝ f (refl j c k x) (reflL j k v) := by
  rw [(hasFDerivAt_rsum j c w hf x).fderiv]
  simp

variable {w : Fin 4 → ℝ}

theorem extR_eq (j : Fin 3) (c σ : ℝ) (w : Fin 4 → ℝ) (f : R3 → ℝ) :
    extR j c σ w f = fun x => rsum j c w f x +
      (side j c σ).indicator (fun y => f y - rsum j c w f y) x := by
  funext x
  by_cases hx : x ∈ side j c σ
  · simp [extR, hx]
  · simp [extR, hx]

theorem jet_match (hw : IsMom w) {j : Fin 3} {c : ℝ} {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x : R3, x j = c → f x - rsum j c w f x = 0) ∧
    (∀ x : R3, x j = c → fderiv ℝ (fun y => f y - rsum j c w f y) x = 0) ∧
    ∀ x : R3, x j = c → fderiv ℝ (fderiv ℝ (fun y => f y - rsum j c w f y)) x = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ f) := hdf.differentiable (by norm_num)
  have m0 := hw.m0
  have m1 := hw.m1
  have m2 := hw.m2
  have hD : ∀ x, HasFDerivAt (fun y => f y - rsum j c w f y)
      (fderiv ℝ f x - ∑ k, w k • (fderiv ℝ f (refl j c k x)).comp (reflL j k)) x := fun x =>
    (hd x).hasFDerivAt.sub (hasFDerivAt_rsum j c w hd x)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [rsum, refl_of_eq _ hx, ← Finset.sum_mul, m0]; ring
  · rw [(hD x).fderiv]
    ext v
    simp only [refl_of_eq _ hx, _root_.sub_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, reflL_apply, map_sub,
      map_smul, smul_eq_mul, _root_.zero_apply]
    have : ∀ k : Fin 4, w k * (fderiv ℝ f x v - ((k : ℝ) + 2) * v j * fderiv ℝ f x (ej j)) =
        w k * fderiv ℝ f x v - (w k * ((k : ℝ) + 2)) * (v j * fderiv ℝ f x (ej j)) :=
      fun k => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, m0, m1]
    ring
  · have hfun : fderiv ℝ (fun y => f y - rsum j c w f y) = fun x =>
        fderiv ℝ f x - ∑ k, w k • (fderiv ℝ f (refl j c k x)).comp (reflL j k) :=
      funext fun x => (hD x).fderiv
    have hD2 : HasFDerivAt (fun x =>
        fderiv ℝ f x - ∑ k, w k • (fderiv ℝ f (refl j c k x)).comp (reflL j k))
        (fderiv ℝ (fderiv ℝ f) x - ∑ k,
          (w k • (ContinuousLinearMap.compL ℝ R3 R3 ℝ).flip (reflL j k)).comp
            ((fderiv ℝ (fderiv ℝ f) (refl j c k x)).comp (reflL j k))) x := by
      refine (hdd x).hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ => ?_)
      exact (w k • (ContinuousLinearMap.compL ℝ R3 R3 ℝ).flip (reflL j k)).hasFDerivAt.comp x
        ((hdd (refl j c k x)).hasFDerivAt.comp x (hasFDerivAt_refl j c k x))
    rw [hfun, hD2.fderiv]
    ext u v
    simp only [refl_of_eq _ hx, _root_.sub_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, reflL_apply, map_sub,
      map_smul, smul_eq_mul, _root_.zero_apply]
    set B := fderiv ℝ (fderiv ℝ f) x
    simp only [Fin.sum_univ_four] at m0 m1 m2 ⊢
    linear_combination (-(B u v)) * m0 + (u j * B (ej j) v + v j * B u (ej j)) * m1 -
      (v j * u j * B (ej j) (ej j)) * m2

/-- **The reflection extension of a `C²` function is `C²`.** -/
theorem contDiff_extR (hw : IsMom w) {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (extR j c σ w f) := by
  obtain ⟨h0, h1, h2⟩ := jet_match hw (j := j) (c := c) hf
  rw [extR_eq]
  exact (contDiff_rsum j c w hf).add
    (contDiff_indicator_side hσ (hf.sub (contDiff_rsum j c w hf)) h0 h1 h2)

theorem fderiv_extR (hw : IsMom w) {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : R3) :
    (x ∈ side j c σ → fderiv ℝ (extR j c σ w f) x = fderiv ℝ f x) ∧
    (x ∉ side j c σ → fderiv ℝ (extR j c σ w f) x = fderiv ℝ (rsum j c w f) x) := by
  obtain ⟨h0, h1, -⟩ := jet_match hw (j := j) (c := c) hf
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hr : Differentiable ℝ (rsum j c w f) :=
    (contDiff_rsum j c w hf).differentiable (by norm_num)
  have h := (hr x).hasFDerivAt.add (hasFDerivAt_indicator_side hσ (hd.sub hr) h0 h1 x)
  have h' : fderiv ℝ (extR j c σ w f) x = fderiv ℝ (rsum j c w f) x +
      (side j c σ).indicator (fderiv ℝ (f - rsum j c w f)) x := by
    rw [extR_eq]; exact h.fderiv
  constructor <;> intro hx <;> rw [h']
  · rw [indicator_of_mem hx, fderiv_sub (hd x) (hr x)]; abel
  · rw [indicator_of_notMem hx, add_zero]

theorem extR_of_mem {j : Fin 3} {c σ : ℝ} {f : R3 → ℝ} {x : R3} (hx : x ∈ side j c σ) :
    extR j c σ w f x = f x := ite_eq_left hx

theorem extR_of_notMem {j : Fin 3} {c σ : ℝ} {f : R3 → ℝ} {x : R3} (hx : x ∉ side j c σ) :
    extR j c σ w f x = rsum j c w f x := ite_eq_right hx

/-! ## `L²` bounds -/

/-- Total weight `1 + 6 Σ |wₖ|`. -/
def wtot (w : Fin 4 → ℝ) : ℝ≥0∞ := 1 + 6 * ∑ k, ENNReal.ofReal |w k|

theorem wtot_ne_top (w : Fin 4 → ℝ) : wtot w ≠ ⊤ := by
  simp [wtot, ENNReal.mul_eq_top]

/-- Splitting an `L²(ℝ³)` norm along a measurable set. -/
theorem eLpNorm_le_add_compl {F : Type*} [NormedAddCommGroup F] (g : R3 → F)
    {A : Set R3} (hA : MeasurableSet A) :
    eLpNorm g 2 volume ≤ eLpNorm g 2 (volume.restrict A) + eLpNorm g 2 (volume.restrict Aᶜ) := by
  have h : g = A.indicator g + Aᶜ.indicator g := (indicator_self_add_compl A g).symm
  conv_lhs => rw [h]
  refine (eLpNorm_add_le (p := 2) one_le_two).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hA.compl.nullMeasurableSet]

theorem eLpNorm_extR_le {j : Fin 3} {c σ : ℝ} {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) : eLpNorm (extR j c σ w f) 2 volume ≤
      wtot w * eLpNorm f 2 (volume.restrict (side j c σ)) := by
  have hS := measurableSet_side j c σ
  set N := eLpNorm f 2 (volume.restrict (side j c σ))
  refine (eLpNorm_le_add_compl _ hS).trans ?_
  have h1 : eLpNorm (extR j c σ w f) 2 (volume.restrict (side j c σ)) = N :=
    eLpNorm_congr_ae ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => extR_of_mem hx))
  have h2 : eLpNorm (extR j c σ w f) 2 (volume.restrict (side j c σ)ᶜ) ≤
      ∑ k, ENNReal.ofReal |w k| * N := by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' hS.compl).2
      (Eventually.of_forall fun x hx => extR_of_notMem hx))]
    have he : rsum j c w f = ∑ k, fun x => w k * f (refl j c k x) := by
      funext x; simp [rsum]
    rw [he]
    refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_const_smul_le (c := w k) (f := f ∘ refl j c k)).trans ?_
    rw [Real.eNorm_eq_ofReal_abs]
    gcongr
    exact eLpNorm_comp_refl_le hf.continuous j c k _ _ hS fun x hx =>
      refl_mem_side k hx
  rw [h1, wtot, add_mul, one_mul]
  gcongr
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  gcongr
  exact le_mul_of_one_le_left' (by norm_num)

theorem eLpNorm_smul_comp_reflL_le {g : R3 → R3 →L[ℝ] ℝ} (hg : Continuous g) (j : Fin 3)
    (c a : ℝ) (k : Fin 4) {A B : Set R3} (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, refl j c k x ∈ B) :
    eLpNorm (fun x => a • (g (refl j c k x)).comp (reflL j k)) 2 (volume.restrict A) ≤
      ENNReal.ofReal |a| * (6 * eLpNorm g 2 (volume.restrict B)) := by
  have hm : Continuous fun x => g (refl j c k x) :=
    hg.comp (contDiff_refl j c k (n := 0)).continuous
  have hpt : ∀ x, ‖a • (g (refl j c k x)).comp (reflL j k)‖ ≤
      (|a| * 6) * ‖(g ∘ refl j c k) x‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (abs_nonneg _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_reflL_le j k) (norm_nonneg _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hm.clm_comp continuous_const).const_smul a).aestronglyMeasurable
    (Eventually.of_forall hpt) 2).trans ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), mul_assoc, show ENNReal.ofReal 6 = 6 by simp]
  exact mul_le_mul_right (mul_le_mul_right (eLpNorm_comp_refl_le hg j c k A B hB hAB) _) _

/-- `eLpNorm_sum_le` with the codomain abstract (fast unification for operator-valued maps). -/
theorem eLpNorm_sum_four_le {F : Type*} [NormedAddCommGroup F] (h : Fin 4 → R3 → F)
    (μ : Measure R3) : eLpNorm (∑ k, h k) 2 μ ≤ ∑ k, eLpNorm (h k) 2 μ :=
  eLpNorm_sum_le (p := 2) one_le_two

theorem eLpNorm_fderiv_extR_le (hw : IsMom w) {j : Fin 3} {c σ : ℝ} (hσ : σ ≠ 0) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) : eLpNorm (fderiv ℝ (extR j c σ w f)) 2 volume ≤
      wtot w * eLpNorm (fderiv ℝ f) 2 (volume.restrict (side j c σ)) := by
  have hS := measurableSet_side j c σ
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set N := eLpNorm (fderiv ℝ f) 2 (volume.restrict (side j c σ))
  refine (eLpNorm_le_add_compl _ hS).trans ?_
  have h1 : eLpNorm (fderiv ℝ (extR j c σ w f)) 2 (volume.restrict (side j c σ)) = N :=
    eLpNorm_congr_ae ((ae_restrict_iff' hS).2
      (Eventually.of_forall fun x hx => (fderiv_extR hw hσ hf x).1 hx))
  have h2 : eLpNorm (fderiv ℝ (extR j c σ w f)) 2 (volume.restrict (side j c σ)ᶜ) ≤
      ∑ k, ENNReal.ofReal |w k| * (6 * N) := by
    let h : Fin 4 → R3 → R3 →L[ℝ] ℝ :=
      fun k x => w k • (fderiv ℝ f (refl j c k x)).comp (reflL j k)
    have he : ∀ x, fderiv ℝ (rsum j c w f) x = (∑ k, h k) x := fun x => by
      rw [(hasFDerivAt_rsum j c w hd x).fderiv, Finset.sum_apply]
    have hc : eLpNorm (fderiv ℝ (extR j c σ w f)) 2 (volume.restrict (side j c σ)ᶜ) =
        eLpNorm (∑ k, h k) 2 (volume.restrict (side j c σ)ᶜ) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hS.compl).2
        (Eventually.of_forall fun x hx => ((fderiv_extR hw hσ hf x).2 hx).trans (he x)))
    have hs : eLpNorm (∑ k, h k) 2 (volume.restrict (side j c σ)ᶜ) ≤
        ∑ k, eLpNorm (h k) 2 (volume.restrict (side j c σ)ᶜ) :=
      eLpNorm_sum_four_le h _
    exact hc.trans_le (hs.trans (Finset.sum_le_sum fun k _ =>
      eLpNorm_smul_comp_reflL_le hfc j c (w k) k hS.compl hS fun x hx => refl_mem_side k hx))
  rw [h1, wtot, add_mul, one_mul]
  gcongr
  refine h2.trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

/-! ## The weights -/

/-- The Nitsche weights `(10, -20, 15, -4)`. -/
def wN : Fin 4 → ℝ := ![10, -20, 15, -4]

/-- The weights for the normal component, `-(k+1) wN k`. -/
def wNn (k : Fin 4) : ℝ := -((k : ℝ) + 1) * wN k

theorem isMom_wN : IsMom wN := by
  constructor <;> simp [wN, Fin.sum_univ_four] <;> norm_num

theorem isMom_wNn : IsMom wNn := by
  constructor <;> simp [wNn, wN, Fin.sum_univ_four] <;> norm_num

end MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
