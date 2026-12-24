/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HalfSpaceKorn3D

/-!
# Correcting a field to vanish off a cube, controlled by its exterior strain
(`AH79B` rung 5, part 3)

`outer a = {x | ∃ j, a ≤ |xⱼ|}` is the closed exterior of the open cube `(-a, a)³`.

* `cutT j a₀ a f = f - κ₊ · ext₊ f - κ₋ · ext₋ f`: subtract from `f` the `C²` reflections of its
  restrictions to `{xⱼ ≥ a}` and `{xⱼ ≤ -a}`, cut off so that the two do not interact. The result
  is `C²`, vanishes for `|xⱼ| ≥ a`, keeps the zeros of `f` in the other coordinates, and differs
  from `f` in `H¹(ℝ³)` by at most `C ‖f‖_{H¹(outer a)}`, `C` depending only on `a₀ ≤ a`.
* `exists_cube_correction` (**capstone**): for `0 < a₀` and `R` there is `C < ∞` such that for
  every `a ≥ a₀` and every `C²` field `V` with `Vᵢ ∈ L²(ℝ³)` there is a `C²` field `V⁰` that
  vanishes on `outer a` with `‖D(Vᵢ - V⁰ᵢ)‖_{L²(B_R)} ≤ C Σ ‖∂ₘVᵢ + ∂ᵢVₘ‖_{L²(outer a)}`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff NNReal

namespace MathlibExt.Analysis.Scattering.CubeKornCorrection3D

open MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
open MathlibExt.Analysis.Scattering.HalfSpaceKorn3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The closed exterior of the open cube of half-side `a`. -/
def outer (a : ℝ) : Set R3 := {x | ∃ j, a ≤ |x j|}

theorem outer_eq (a : ℝ) : outer a = ⋃ j : Fin 3, (side j a 1 ∪ side j (-a) (-1)) := by
  ext x
  simp only [outer, side, mem_ofPred_eq, mem_iUnion, mem_union, le_abs]
  refine exists_congr fun j => or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

theorem side_pos_subset (j : Fin 3) (a : ℝ) : side j a 1 ⊆ outer a := by
  rw [outer_eq]; exact fun x hx => mem_iUnion.2 ⟨j, Or.inl hx⟩

theorem side_neg_subset (j : Fin 3) (a : ℝ) : side j (-a) (-1) ⊆ outer a := by
  rw [outer_eq]; exact fun x hx => mem_iUnion.2 ⟨j, Or.inr hx⟩

theorem measurableSet_outer (a : ℝ) : MeasurableSet (outer a) := by
  rw [outer_eq]
  exact MeasurableSet.iUnion fun j => (measurableSet_side _ _ _).union (measurableSet_side _ _ _)

/-- `‖f‖_{L²(A)} + ‖Df‖_{L²(A)}`. -/
def hN (f : R3 → ℝ) (A : Set R3) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict A) + eLpNorm (fderiv ℝ f) 2 (volume.restrict A)

theorem hN_mono (f : R3 → ℝ) {A B : Set R3} (h : A ⊆ B) : hN f A ≤ hN f B :=
  add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

theorem eLpNorm_two_add_le {F : Type*} [NormedAddCommGroup F] (g h : R3 → F) (μ : Measure R3) :
    eLpNorm (g + h) 2 μ ≤ eLpNorm g 2 μ + eLpNorm h 2 μ := eLpNorm_add_le (p := 2) one_le_two

theorem hN_add_le {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (A : Set R3) : hN (fun x => f x + g x) A ≤ hN f A + hN g A := by
  have h : fderiv ℝ (fun x => f x + g x) = fderiv ℝ f + fderiv ℝ g := by
    funext x; exact fderiv_fun_add (hf x) (hg x)
  have h1 : eLpNorm (fun x => f x + g x) 2 (volume.restrict A) ≤
      eLpNorm f 2 (volume.restrict A) + eLpNorm g 2 (volume.restrict A) :=
    eLpNorm_two_add_le f g _
  unfold hN
  rw [h]
  refine (add_le_add h1 (eLpNorm_two_add_le (fderiv ℝ f) (fderiv ℝ g) _)).trans (le_of_eq ?_)
  ring

theorem hN_sub_comm (f g : R3 → ℝ) (A : Set R3) :
    hN (fun x => f x - g x) A = hN (fun x => g x - f x) A := by
  have h1 : (fun x => f x - g x) = -(fun x => g x - f x) := by funext x; simp
  have h2 : fderiv ℝ (fun x => f x - g x) = -fderiv ℝ (fun x => g x - f x) := by
    have h3 : (fun x => f x - g x) = fun x => -(g x - f x) := by funext x; simp
    funext x
    rw [h3]
    exact fderiv_fun_neg
  unfold hN
  rw [h2, eLpNorm_neg, h1, eLpNorm_neg]

/-- Product rule bound: `‖θ f‖_{H¹(A)} ≤ (1 + B) ‖f‖_{H¹(A)}` for `|θ| ≤ 1`, `|Dθ| ≤ B`. -/
theorem hN_mul_le {θ f : R3 → ℝ} (hθ : ContDiff ℝ 1 θ) (hf : ContDiff ℝ 1 f) {B : ℝ}
    (h1 : ∀ x, |θ x| ≤ 1) (hB : ∀ x, ‖fderiv ℝ θ x‖ ≤ B) (A : Set R3) :
    hN (fun x => θ x * f x) A ≤ (1 + ENNReal.ofReal B) * hN f A := by
  have hd : fderiv ℝ (fun x => θ x * f x) =
      (fun x => θ x • fderiv ℝ f x) + fun x => f x • fderiv ℝ θ x := by
    funext x
    exact fderiv_fun_mul (hθ.differentiable (by norm_num) x) (hf.differentiable (by norm_num) x)
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcθ : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by norm_num)
  have e1 : eLpNorm (fun x => θ x * f x) 2 (volume.restrict A) ≤
      eLpNorm f 2 (volume.restrict A) :=
    eLpNorm_mono (hθ.continuous.mul hf.continuous).aestronglyMeasurable fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  have e2 : eLpNorm (fun x => θ x • fderiv ℝ f x) 2 (volume.restrict A) ≤
      eLpNorm (fderiv ℝ f) 2 (volume.restrict A) :=
    eLpNorm_mono (hθ.continuous.smul hc).aestronglyMeasurable fun x => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  have e3 : eLpNorm (fun x => f x • fderiv ℝ θ x) 2 (volume.restrict A) ≤
      ENNReal.ofReal B * eLpNorm f 2 (volume.restrict A) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f)
      (hf.continuous.smul hcθ).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        change ‖f x • fderiv ℝ θ x‖ ≤ _
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)) 2
  unfold hN
  rw [hd]
  refine (add_le_add e1 ((eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add e2 e3))).trans ?_
  set N := eLpNorm f 2 (volume.restrict A)
  set M := eLpNorm (fderiv ℝ f) 2 (volume.restrict A)
  calc N + (M + ENNReal.ofReal B * N) ≤ N + (M + ENNReal.ofReal B * N) + ENNReal.ofReal B * M :=
        le_self_add
    _ = _ := by ring

/-! ## The one-coordinate correction -/

/-- `κ₊ = smoothTransition(σ xⱼ / a₀)`. -/
def kap (j : Fin 3) (a₀ σ : ℝ) (x : R3) : ℝ := Real.smoothTransition (σ * a₀⁻¹ * x j)

theorem contDiff_kap (j : Fin 3) (a₀ σ : ℝ) {n : ℕ∞} : ContDiff ℝ n (kap j a₀ σ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (pj j).contDiff)

theorem abs_kap_le (j : Fin 3) (a₀ σ : ℝ) (x : R3) : |kap j a₀ σ x| ≤ 1 := by
  rw [kap, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem exists_bound_deriv_transition :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ B := by
  have hc : Continuous (fderiv ℝ Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 0 (by simp)), fun t => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  rcases lt_or_ge t 0 with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.fderiv_eq]; simpa using hB0
  rcases lt_or_ge 1 t with h' | h'
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.fderiv_eq]; simpa using hB0
  exact hB t ⟨h, h'⟩

theorem exists_bound_fderiv_kap (a₀ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin 3) (σ : ℝ), |σ| ≤ 1 →
    ∀ x, ‖fderiv ℝ (kap j a₀ σ) x‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_transition
  refine ⟨B * |a₀⁻¹|, by positivity, fun j σ hσ x => ?_⟩
  have hd : HasFDerivAt (fun x : R3 => σ * a₀⁻¹ * x j) ((σ * a₀⁻¹) • pj j) x :=
    ((pj j).hasFDerivAt (x := x)).const_mul (σ * a₀⁻¹)
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (σ * a₀⁻¹ * x j)).hasFDerivAt.comp x hd
  have h' : fderiv ℝ (kap j a₀ σ) x = _ := h.fderiv
  rw [h']
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul (hB _) ?_ (norm_nonneg _) hB0
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
  have hv : (pj j) v = v j := rfl
  rw [_root_.smul_apply, smul_eq_mul, hv, norm_mul, Real.norm_eq_abs, abs_mul]
  calc |σ| * |a₀⁻¹| * ‖v j‖ ≤ 1 * |a₀⁻¹| * ‖v‖ := by
        gcongr; exact PiLp.norm_apply_le v j
    _ = _ := by ring

/-- Subtract the reflections of `f` from the two outer slabs in direction `j`. -/
def cutT (j : Fin 3) (a₀ a : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  f x - (kap j a₀ 1 x * extR j a 1 wN f x + kap j a₀ (-1) x * extR j (-a) (-1) wN f x)

variable {a₀ a : ℝ} {f : R3 → ℝ}

theorem contDiff_cutT (j : Fin 3) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (cutT j a₀ a f) :=
  hf.sub (((contDiff_kap j a₀ 1 (n := 2)).mul (contDiff_extR isMom_wN one_ne_zero hf)).add
    ((contDiff_kap j a₀ (-1) (n := 2)).mul (contDiff_extR isMom_wN (by norm_num) hf)))

theorem cutT_eq_zero (j : Fin 3) (h0 : 0 < a₀) (ha : a₀ ≤ a) {x : R3} (hx : a ≤ |x j|) :
    cutT j a₀ a f x = 0 := by
  rcases le_abs.1 hx with h | h
  · have h1 : kap j a₀ 1 x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_mul, ← div_eq_inv_mul, le_div_iff₀ h0]; linarith)
    have h2 : kap j a₀ (-1) x = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 0 ≤ a₀⁻¹ * x j := mul_nonneg (by positivity) (by linarith)
      linarith)
    have h3 : x ∈ side j a 1 := by simp only [side, mem_ofPred_eq]; linarith
    simp [cutT, h1, h2, extR_of_mem h3]
  · have h1 : kap j a₀ (-1) x = 1 := Real.smoothTransition.one_of_one_le (by
      have : 1 ≤ a₀⁻¹ * (-x j) := by rw [← div_eq_inv_mul, le_div_iff₀ h0]; linarith
      linarith)
    have h2 : kap j a₀ 1 x = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 0 ≤ a₀⁻¹ * (-x j) := mul_nonneg (by positivity) (by linarith)
      linarith)
    have h3 : x ∈ side j (-a) (-1) := by simp only [side, mem_ofPred_eq]; linarith
    simp [cutT, h1, h2, extR_of_mem h3]

theorem extR_eq_zero {i j : Fin 3} (hij : i ≠ j) {c σ : ℝ} {w : Fin 4 → ℝ}
    (hf : ∀ x : R3, a ≤ |x i| → f x = 0) {x : R3} (hx : a ≤ |x i|) : extR j c σ w f x = 0 := by
  by_cases h : x ∈ side j c σ
  · rw [extR_of_mem h, hf x hx]
  · rw [extR_of_notMem h, rsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hf _ (by rwa [refl_apply_ne hij]), mul_zero]

theorem cutT_eq_zero_of_ne {i j : Fin 3} (hij : i ≠ j)
    (hf : ∀ x : R3, a ≤ |x i| → f x = 0) {x : R3} (hx : a ≤ |x i|) : cutT j a₀ a f x = 0 := by
  simp [cutT, hf x hx, extR_eq_zero hij hf hx]

theorem hN_kap_extR_le {B : ℝ} (hB : ∀ (j : Fin 3) (σ : ℝ), |σ| ≤ 1 →
    ∀ x, ‖fderiv ℝ (kap j a₀ σ) x‖ ≤ B) (j : Fin 3) (c σ τ : ℝ) (hσ : σ ≠ 0) (hτ : |τ| ≤ 1)
    (hf : ContDiff ℝ 2 f) (hs : side j c σ ⊆ outer a) :
    hN (fun x => kap j a₀ τ x * extR j c σ wN f x) univ ≤
      (1 + ENNReal.ofReal B) * wtot wN * hN f (outer a) := by
  refine (hN_mul_le (contDiff_kap j a₀ τ (n := 1))
    ((contDiff_extR isMom_wN hσ hf).of_le (by norm_num)) (abs_kap_le j a₀ τ) (hB j τ hτ)
    univ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (mul_le_mul_right (hN_mono f hs) _)
  unfold hN
  rw [Measure.restrict_univ, mul_add]
  exact add_le_add (eLpNorm_extR_le hf) (eLpNorm_fderiv_extR_le isMom_wN hσ hf)

theorem hN_cutT_sub_le {B : ℝ} (hB : ∀ (j : Fin 3) (σ : ℝ), |σ| ≤ 1 →
    ∀ x, ‖fderiv ℝ (kap j a₀ σ) x‖ ≤ B) (j : Fin 3) (hf : ContDiff ℝ 2 f) :
    hN (fun x => cutT j a₀ a f x - f x) univ ≤
      2 * ((1 + ENNReal.ofReal B) * wtot wN) * hN f (outer a) := by
  have h : hN (fun x => cutT j a₀ a f x - f x) univ =
      hN (fun x => kap j a₀ 1 x * extR j a 1 wN f x +
        kap j a₀ (-1) x * extR j (-a) (-1) wN f x) univ := by
    rw [hN_sub_comm]
    congr 1
    funext x
    simp only [cutT]; ring
  have d1 : Differentiable ℝ fun x => kap j a₀ 1 x * extR j a 1 wN f x :=
    ((contDiff_kap j a₀ 1 (n := 2)).mul (contDiff_extR isMom_wN one_ne_zero hf)).differentiable
      (by norm_num)
  have d2 : Differentiable ℝ fun x => kap j a₀ (-1) x * extR j (-a) (-1) wN f x :=
    ((contDiff_kap j a₀ (-1) (n := 2)).mul (contDiff_extR isMom_wN (by norm_num) hf)).differentiable
      (by norm_num)
  rw [h]
  refine (hN_add_le d1 d2 univ).trans ((add_le_add
    (hN_kap_extR_le hB j a 1 1 one_ne_zero (by simp) hf (side_pos_subset j a))
    (hN_kap_extR_le hB j (-a) (-1) (-1) (by norm_num) (by simp) hf
      (side_neg_subset j a))).trans (le_of_eq ?_))
  ring

/-- The three-direction correction. -/
def cutAll (a₀ a : ℝ) (f : R3 → ℝ) : R3 → ℝ := cutT 2 a₀ a (cutT 1 a₀ a (cutT 0 a₀ a f))

theorem contDiff_cutAll (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (cutAll a₀ a f) :=
  contDiff_cutT 2 (contDiff_cutT 1 (contDiff_cutT 0 hf))

theorem cutAll_eq_zero (h0 : 0 < a₀) (ha : a₀ ≤ a) {x : R3} (hx : x ∈ outer a) :
    cutAll a₀ a f x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have z0 : ∀ y : R3, a ≤ |y 0| → cutT 0 a₀ a f y = 0 := fun y hy => cutT_eq_zero 0 h0 ha hy
  have z1 : ∀ y : R3, a ≤ |y 0| → cutT 1 a₀ a (cutT 0 a₀ a f) y = 0 := fun y hy =>
    cutT_eq_zero_of_ne (by decide) z0 hy
  have z2 : ∀ y : R3, a ≤ |y 1| → cutT 1 a₀ a (cutT 0 a₀ a f) y = 0 := fun y hy =>
    cutT_eq_zero 1 h0 ha hy
  fin_cases j
  · exact cutT_eq_zero_of_ne (by decide) z1 hj
  · exact cutT_eq_zero_of_ne (by decide) z2 hj
  · exact cutT_eq_zero 2 h0 ha hj

theorem hN_cutAll_sub_le {B : ℝ} (hB : ∀ (j : Fin 3) (σ : ℝ), |σ| ≤ 1 →
    ∀ x, ‖fderiv ℝ (kap j a₀ σ) x‖ ≤ B) (hf : ContDiff ℝ 2 f) :
    hN (fun x => cutAll a₀ a f x - f x) univ ≤
      (1 + 2 * ((1 + ENNReal.ofReal B) * wtot wN)) ^ 3 * hN f (outer a) := by
  set D := 2 * ((1 + ENNReal.ofReal B) * wtot wN) with hD
  have dd : ∀ {g : R3 → ℝ}, ContDiff ℝ 2 g → Differentiable ℝ g := fun h =>
    h.differentiable (by norm_num)
  have step : ∀ (j : Fin 3) {g : R3 → ℝ}, ContDiff ℝ 2 g →
      hN (cutT j a₀ a g) (outer a) ≤ (1 + D) * hN g (outer a) := fun j g hg => by
    have h := hN_add_le (f := g) (g := fun x => cutT j a₀ a g x - g x) (dd hg)
      ((dd (contDiff_cutT j hg)).sub (dd hg)) (outer a)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl ((hN_mono _ (subset_univ _)).trans (hN_cutT_sub_le hB j hg))
  have h0 := hf
  have h1 := contDiff_cutT (a₀ := a₀) (a := a) 0 hf
  have h2 := contDiff_cutT (a₀ := a₀) (a := a) 1 h1
  have h3 := contDiff_cutT (a₀ := a₀) (a := a) 2 h2
  set g1 := cutT 0 a₀ a f
  set g2 := cutT 1 a₀ a g1
  set X := hN f (outer a)
  have e1 : hN g1 (outer a) ≤ (1 + D) * X := step 0 h0
  have e2 : hN g2 (outer a) ≤ (1 + D) * ((1 + D) * X) :=
    (step 1 h1).trans (mul_le_mul_right e1 _)
  have hs : (fun x => cutAll a₀ a f x - f x) = fun x =>
      (cutT 2 a₀ a g2 x - g2 x) + ((g2 x - g1 x) + (g1 x - f x)) := by
    funext x; simp only [cutAll]; ring
  rw [hs]
  refine (hN_add_le ((dd h3).sub (dd h2)) (((dd h2).sub (dd h1)).add ((dd h1).sub (dd h0)))
    univ).trans ?_
  refine (add_le_add (hN_cutT_sub_le hB 2 h2) ((hN_add_le ((dd h2).sub (dd h1))
    ((dd h1).sub (dd h0)) univ).trans
    (add_le_add (hN_cutT_sub_le hB 1 h1) (hN_cutT_sub_le hB 0 h0)))).trans ?_
  calc D * hN g2 (outer a) + (D * hN g1 (outer a) + D * X)
      ≤ D * ((1 + D) * ((1 + D) * X)) + (D * ((1 + D) * X) + D * X) :=
        add_le_add (mul_le_mul_right e2 _) (add_le_add (mul_le_mul_right e1 _) le_rfl)
    _ ≤ D * ((1 + D) * ((1 + D) * X)) + (D * ((1 + D) * X) + D * X) + X := le_self_add
    _ = _ := by ring

/-! ## The capstone -/

theorem hN_outer_le (f : R3 → ℝ) (a : ℝ) :
    hN f (outer a) ≤ ∑ j : Fin 3, (hN f (side j a 1) + hN f (side j (-a) (-1))) := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] (g : R3 → F),
      eLpNorm g 2 (volume.restrict (outer a)) ≤ ∑ j : Fin 3,
        (eLpNorm g 2 (volume.restrict (side j a 1)) +
          eLpNorm g 2 (volume.restrict (side j (-a) (-1)))) := by
    intro F _ g
    have hu : ∀ {A B : Set R3}, MeasurableSet A → MeasurableSet B →
        eLpNorm g 2 (volume.restrict (A ∪ B)) ≤
        eLpNorm g 2 (volume.restrict A) + eLpNorm g 2 (volume.restrict B) := fun {A B} hA hB => by
      have h : (A ∪ B).indicator g = A.indicator g + (B \ A).indicator g := by
        rw [← union_sdiff_self, indicator_union_of_disjoint disjoint_sdiff_right]
        rfl
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hA.union hB).nullMeasurableSet, h]
      refine (eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict (hB.diff hA).nullMeasurableSet]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono sdiff_subset le_rfl)
    have hm := measurableSet_side
    have ho : outer a = (side 0 a 1 ∪ side 0 (-a) (-1)) ∪ ((side 1 a 1 ∪ side 1 (-a) (-1)) ∪
        (side 2 a 1 ∪ side 2 (-a) (-1))) := by
      rw [outer_eq]; ext x; simp [Fin.exists_fin_succ]
    rw [ho, Fin.sum_univ_three, add_assoc]
    exact (hu ((hm _ _ _).union (hm _ _ _)) (((hm _ _ _).union (hm _ _ _)).union
      ((hm _ _ _).union (hm _ _ _)))).trans (add_le_add (hu (hm _ _ _) (hm _ _ _))
        ((hu ((hm _ _ _).union (hm _ _ _)) ((hm _ _ _).union (hm _ _ _))).trans
          (add_le_add (hu (hm _ _ _) (hm _ _ _)) (hu (hm _ _ _) (hm _ _ _)))))
  refine (add_le_add (key f) (key (fderiv ℝ f))).trans (le_of_eq ?_)
  simp only [hN, Finset.sum_add_distrib]
  ring

theorem strN_mono (V : Fin 3 → R3 → ℝ) {A B : Set R3} (h : A ⊆ B) : strN V A ≤ strN V B :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

/-- **Correction to a field that vanishes off the cube**, with error controlled by the strain
outside the cube. -/
theorem exists_cube_correction {a₀ R : ℝ} (h0 : 0 < a₀) (hR : 0 < R) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ a, a₀ ≤ a → ∀ V : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 2 (V i)) →
    (∀ i, eLpNorm (V i) 2 volume ≠ ⊤) →
    ∃ V0 : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 2 (V0 i)) ∧ (∀ i, ∀ x ∈ outer a, V0 i x = 0) ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ (V i) x - fderiv ℝ (V0 i) x) 2
        (volume.restrict (Metric.ball 0 R)) ≤ C * strN V (outer a) := by
  let θ : ContDiffBump (0 : R3) := ⟨R, R + 1, hR, by linarith⟩
  have hθ1 : ContDiff ℝ 1 θ := θ.contDiff
  have hθ2 : ContDiff ℝ 2 θ := θ.contDiff
  obtain ⟨Bθ, hBθ⟩ := (θ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hθ1.continuous_fderiv (by norm_num))
  have hθa : ∀ x, |θ x| ≤ 1 := fun x => by rw [abs_of_nonneg θ.nonneg]; exact θ.le_one
  obtain ⟨B, -, hB⟩ := exists_bound_fderiv_kap a₀
  obtain ⟨K, hK, hKorn⟩ := korn_halfSpace (R + 1)
  set D := (1 + 2 * ((1 + ENNReal.ofReal B) * wtot wN)) ^ 3 with hD
  have hDt : D ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top
    (by simp) (ENNReal.mul_ne_top (by simp) (wtot_ne_top _))⟩)
  refine ⟨D * (6 * ((1 + ENNReal.ofReal Bθ) * (2 * K))), ENNReal.mul_ne_top hDt
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hK))),
    fun a ha V hV hV2 => ?_⟩
  let f : Fin 3 → R3 → ℝ := fun i x => θ x * V i x
  have hf : ∀ i, ContDiff ℝ 2 (f i) := fun i => hθ2.mul (hV i)
  have hfd : ∀ i, Differentiable ℝ (f i) := fun i => (hf i).differentiable (by norm_num)
  have hV1 : ∀ i, ContDiff ℝ 1 (V i) := fun i => (hV i).of_le (by norm_num)
  refine ⟨fun i => cutAll a₀ a (f i), fun i => contDiff_cutAll (hf i),
    fun i x hx => cutAll_eq_zero h0 ha hx, fun i => ?_⟩
  -- `f` on one side
  have hside : ∀ (j : Fin 3) (c σ : ℝ), σ ≠ 0 → side j c σ ⊆ outer a →
      hN (f i) (side j c σ) ≤ (1 + ENNReal.ofReal Bθ) * (2 * K) * strN V (outer a) := by
    intro j c σ hσ hs
    have hz : ∀ x, x ∉ Metric.closedBall (0 : R3) (R + 1) → f i x = 0 ∧ fderiv ℝ (f i) x = 0 := by
      intro x hx
      have hev : f i =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have : θ y = 0 := θ.zero_of_le_dist (by
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
          exact hy.le)
        simp [f, this]
      exact ⟨hev.self_of_nhds, by rw [hev.fderiv_eq]; simp⟩
    have hloc : hN (f i) (side j c σ) = hN (f i) (side j c σ ∩ Metric.closedBall 0 (R + 1)) := by
      have hBm : MeasurableSet (Metric.closedBall (0 : R3) (R + 1)) :=
        Metric.isClosed_closedBall.measurableSet
      have key : ∀ {F : Type} [NormedAddCommGroup F] (g : R3 → F),
          (∀ x, x ∉ Metric.closedBall (0 : R3) (R + 1) → g x = 0) →
          eLpNorm g 2 (volume.restrict (side j c σ)) =
            eLpNorm g 2 (volume.restrict (side j c σ ∩ Metric.closedBall 0 (R + 1))) := by
        intro F _ g hg
        have : g = (Metric.closedBall (0 : R3) (R + 1)).indicator g := by
          funext x
          by_cases hx : x ∈ Metric.closedBall (0 : R3) (R + 1)
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, hg x hx]
        conv_lhs => rw [this]
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet,
          Measure.restrict_restrict hBm, inter_comm]
      unfold hN
      rw [key (f i) fun x hx => (hz x hx).1, key (fderiv ℝ (f i)) fun x hx => (hz x hx).2]
    rw [hloc]
    refine (hN_mul_le hθ1 (hV1 i) hθa hBθ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    obtain ⟨k1, k2⟩ := hKorn j c σ hσ V hV hV2 i
    refine (add_le_add k1 k2).trans ?_
    calc K * strN V (side j c σ) + K * strN V (side j c σ) = 2 * K * strN V (side j c σ) := by ring
      _ ≤ _ := mul_le_mul_right (strN_mono V hs) _
  have hout : hN (f i) (outer a) ≤
      6 * ((1 + ENNReal.ofReal Bθ) * (2 * K)) * strN V (outer a) := by
    refine (hN_outer_le _ _).trans ((Finset.sum_le_sum fun j _ => add_le_add
      (hside j a 1 one_ne_zero (side_pos_subset j a))
      (hside j (-a) (-1) (by norm_num) (side_neg_subset j a))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hloc : eLpNorm (fun x => fderiv ℝ (V i) x - fderiv ℝ (cutAll a₀ a (f i)) x) 2
      (volume.restrict (Metric.ball 0 R)) =
      eLpNorm (fderiv ℝ fun x => f i x - cutAll a₀ a (f i) x) 2
        (volume.restrict (Metric.ball 0 R)) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    have hev : f i =ᶠ[𝓝 x] V i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      have : θ y = 1 := θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [f, this]
    beta_reduce
    rw [fderiv_fun_sub (hfd i x)
      ((contDiff_cutAll (hf i)).differentiable (by norm_num) x), hev.fderiv_eq]
  rw [hloc]
  calc _ ≤ hN (fun x => f i x - cutAll a₀ a (f i) x) univ := by
        refine le_trans ?_ (hN_mono _ (subset_univ (Metric.ball 0 R)))
        exact le_add_self
    _ ≤ D * hN (f i) (outer a) := by rw [hN_sub_comm]; exact hN_cutAll_sub_le hB (hf i)
    _ ≤ D * (6 * ((1 + ENNReal.ofReal Bθ) * (2 * K)) * strN V (outer a)) :=
        mul_le_mul_right hout _
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.CubeKornCorrection3D
