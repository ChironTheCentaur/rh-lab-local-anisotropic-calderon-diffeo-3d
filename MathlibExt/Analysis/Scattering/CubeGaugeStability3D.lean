/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
public import MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-!
# Quantitative stability at the constant background, `L²` form (`AH79B` rung 5, part 5)

`exists_gauge_approx` (**capstone**): for every `L' > 0` and `R` with `Q̄_{L'} ⊆ B_R` there is
`C < ∞` such that for every `L²` matrix field `S` that vanishes off `Q̄_{L'}` and every `δ > 0` some
`C²` field `V`, zero off a strictly smaller closed cube, satisfies

* `‖Sᵢⱼ - Φ(DV)ᵢⱼ‖_{L²(B_R)} ≤ C (Σ ‖defect S‖_{L²(ℝ³)} + δ)`,
* `‖Vᵢ‖_{L²(ℝ³)} + ‖DVᵢ‖_{L²(ℝ³)} ≤ C (Σ ‖S‖_{L²(ℝ³)} + δ)`.

So the distance from `S` to the gauge directions of the constant background is at most a constant
times the `L²` size of its Fourier defect. `defect S = 0` recovers the exact statement of rung 4.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric Convolution
open scoped FourierTransform InnerProductSpace Real ContDiff ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.CubeGaugeStability3D

open MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
open MathlibExt.Analysis.Scattering.HalfSpaceKorn3D
open MathlibExt.Analysis.Scattering.CubeKornCorrection3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Shrink and smooth**: the argument of rung 4c-2 (`exists_smooth_shrink_approx`) without the
Fourier gauge hypothesis. Dilate by `c < 1`, then mollify. -/
theorem exists_smooth_shrink {L' : ℝ} (hL' : 0 < L') {S : Fin 3 → Fin 3 → R3 → ℝ}
    (hS2 : ∀ i j, MemLp (S i j) 2 volume) (hsupp : ∀ i j, ∀ x ∉ closedCube3 L', S i j x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s < L' ∧ ∃ T : Fin 3 → Fin 3 → R3 → ℝ,
      (∀ i j, ContDiff ℝ ∞ (T i j)) ∧ (∀ i j, HasCompactSupport (T i j)) ∧
      (∀ i j, ∀ x ∉ closedCube3 s, T i j x = 0) ∧
      ∀ i j, eLpNorm (S i j - T i j) 2 volume ≤ ENNReal.ofReal δ := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hfint : ∀ i j, Integrable (S i j) := fun i j =>
    integrable_of_memLp_closedCube3 (hS2 i j) (hsupp i j)
  -- the dilation factor `c`
  have hc_ev : ∀ i j, ∀ᶠ c in 𝓝[<] (1 : ℝ),
      eLpNorm (dil c (S i j) - S i j) 2 volume ≤ ENNReal.ofReal (δ / 2) := by
    intro i j
    obtain ⟨c₀, hc₀, hcl⟩ := exists_dil_close (hS2 i j) hδ2
    filter_upwards [Ioo_mem_nhdsLT hc₀.2] with c hc using hcl c ⟨hc.1.le, hc.2.le⟩
  have hpos : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c ∧ c < 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨c, hcS, hc0, hc1⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (hc_ev i)).and hpos).exists
  set g : Fin 3 → Fin 3 → R3 → ℝ := fun i j => dil c (S i j) with hg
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
  set s := c * L' + 2 * r
  have hmem : ∀ i j x, moll φ (g i j) x ≠ 0 → x ∈ closedCube3 s := by
    intro i j x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (f := φ.normed volume) (g := g i j) (μ := volume) hx
    rw [φ.support_normed_eq, mem_ball, dist_zero_right, hφr] at ha
    have hb' : c⁻¹ • b ∈ closedCube3 L' := by
      by_contra hcon
      exact hb (by simp [g, dil, hsupp i j _ hcon])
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
  have hTz : ∀ i j, ∀ x ∉ closedCube3 s, moll φ (g i j) x = 0 := fun i j x hx => by
    by_contra h
    exact hx (hmem i j x h)
  refine ⟨s, by positivity, by nlinarith, fun i j => moll φ (g i j), ?_, ?_, hTz, ?_⟩
  · intro i j
    exact (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (μ := volume))
      ((hg2 i j).locallyIntegrable (by norm_num))
  · intro i j
    exact HasCompactSupport.intro (isCompact_closedCube3 s) (hTz i j)
  · intro i j
    have hsplit : S i j - moll φ (g i j) = (S i j - g i j) + (g i j - moll φ (g i j)) := by
      simp
    rw [hsplit]
    refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
    rw [eLpNorm_sub_comm (S i j) (g i j), eLpNorm_sub_comm (g i j) (moll φ (g i j))]
    calc eLpNorm (g i j - S i j) 2 volume + eLpNorm (moll φ (g i j) - g i j) 2 volume
        ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          add_le_add (hcS i j) (hrS i j φ hφr.le)
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2.le hδ2.le]; ring_nf

/-! ## Bounds for a field supported in the cube -/

/-- `Σᵢⱼ ‖fᵢⱼ‖_{L²(ℝ³)}` for real fields. -/
def rN (f : Fin 3 → Fin 3 → R3 → ℝ) : ℝ≥0∞ := ∑ a, ∑ b, eLpNorm (f a b) 2 volume

theorem le_rN (f : Fin 3 → Fin 3 → R3 → ℝ) (i j : Fin 3) : eLpNorm (f i j) 2 volume ≤ rN f :=
  (Finset.single_le_sum (f := fun b => eLpNorm (f i b) 2 volume) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, eLpNorm (f a b) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ i))

theorem eLpNorm_cast3 {T : Fin 3 → Fin 3 → R3 → ℝ} (hT : ∀ i j, MemLp (T i j) 2) (i j : Fin 3) :
    eLpNorm (cast3 T i j) 2 volume = eLpNorm (T i j) 2 volume :=
  eLpNorm_congr_norm_ae
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hT i j).aestronglyMeasurable)
    (hT i j).aestronglyMeasurable (Eventually.of_forall fun _ => Complex.norm_real _)

/-- `Σ ‖defect S‖ ≤ 46 · 9 · max ‖Sᵢⱼ‖`. -/
theorem eN_defect_le {T : Fin 3 → Fin 3 → R3 → ℝ} (hT1 : ∀ i j, Integrable (T i j))
    (hT : ∀ i j, MemLp (T i j) 2) {M : ℝ≥0∞} (hM : ∀ i j, eLpNorm (T i j) 2 volume ≤ M) :
    eN (defect (cast3 T)) ≤ 414 * M := by
  have h1 : ∀ i j, Integrable (cast3 T i j) := fun i j => (hT1 i j).ofReal
  have h2 : ∀ i j, MemLp (cast3 T i j) 2 := fun i j => (hT i j).ofReal
  have h : ∀ i j, eLpNorm (defect (cast3 T) i j) 2 volume ≤ 46 * M := fun i j => by
    refine (eLpNorm_defect_le h1 h2 i j).trans ?_
    simp only [eLpNorm_cast3 hT]
    refine (add_le_add (hM i j) (mul_le_mul_right (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => hM a b) _)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem eLpNorm_str_le_phi {V : Fin 3 → R3 → ℝ} {M : ℝ≥0∞} {μ : Measure R3}
    (hph : ∀ i j, eLpNorm (phi V i j) 2 μ ≤ M) (i j : Fin 3) :
    eLpNorm (str V i j) 2 μ ≤ 4 * M := by
  have e : str V i j = phi V i j - fun x => if i = j then ∑ m, phi V m m x else 0 := by
    funext x; exact str_eq_phi V i j x
  rw [e]
  refine (eLpNorm_sub_le (p := 2) one_le_two).trans ?_
  have h2 : eLpNorm (fun x => if i = j then ∑ m, phi V m m x else 0) 2 μ ≤ 3 * M := by
    split_ifs
    · rw [← Finset.sum_fn]
      refine (eLpNorm_sum_le (p := 2) one_le_two).trans
        ((Finset.sum_le_sum fun m _ => hph m m).trans (le_of_eq ?_))
      simp
    · simp
  refine (add_le_add (hph i j) h2).trans (le_of_eq ?_)
  ring

theorem eLpNorm_eq_restrict {F : Type*} [NormedAddCommGroup F] {g : R3 → F} {A : Set R3}
    (hA : MeasurableSet A) (hg : ∀ x ∉ A, g x = 0) :
    eLpNorm g 2 volume = eLpNorm g 2 (volume.restrict A) := by
  have : g = A.indicator g := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]
  conv_lhs => rw [this]
  exact eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet

theorem fderiv_eq_zero_of_closed {f : R3 → ℝ} {A : Set R3} (hA : IsClosed A)
    (hf : ∀ x ∉ A, f x = 0) {x : R3} (hx : x ∉ A) : fderiv ℝ f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy using hf y hy
  rw [this.fderiv_eq]; simp

/-- `H¹(ℝ³)` bound of a compactly supported field by `Φ(DV)` on a ball containing its support. -/
theorem exists_H1_bound (R : ℝ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ V : Fin 3 → R3 → ℝ,
    (∀ i, ContDiff ℝ 2 (V i)) → ∀ A : Set R3, IsCompact A → A ⊆ ball 0 R →
    (∀ i, ∀ x ∉ A, V i x = 0) → ∀ M : ℝ≥0∞,
    (∀ i j, eLpNorm (phi V i j) 2 (volume.restrict (ball 0 R)) ≤ M) →
    ∀ i, eLpNorm (V i) 2 volume ≤ K * M ∧ eLpNorm (fderiv ℝ (V i)) 2 volume ≤ K * M := by
  set K₁ : ℝ≥0∞ := volume (closedBall (0 : R3) R) ^ (1 / 2 - 1 / 6 : ℝ) *
        (3 * SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2) with hK₁
  have hK₁t : K₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  refine ⟨(K₁ + 3) * 36, ENNReal.mul_ne_top (by simp [hK₁t]) (by simp),
    fun V hV A hA hAR hVz M hM i => ?_⟩
  have hBm : MeasurableSet (ball (0 : R3) R) := isOpen_ball.measurableSet
  have hz : ∀ i, ∀ x ∉ ball (0 : R3) R, V i x = 0 := fun i x hx => hVz i x fun h => hx (hAR h)
  have hdz : ∀ i, ∀ x ∉ ball (0 : R3) R, fderiv ℝ (V i) x = 0 := fun i x hx =>
    fderiv_eq_zero_of_closed hA.isClosed (hVz i) fun h => hx (hAR h)
  have hV1 : ∀ i, ContDiff ℝ 1 (V i) := fun i => (hV i).of_le (by norm_num)
  have hV2 : ∀ i, eLpNorm (V i) 2 volume ≠ ⊤ := fun i =>
    ((hV i).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro hA (hVz i))).eLpNorm_ne_top
  have hE : ∑ a, ∑ b, eLpNorm (str V a b) 2 volume ≤ 36 * M := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      (?_ : eLpNorm (str V a b) 2 volume ≤ 4 * M)).trans (le_of_eq ?_)
    · rw [eLpNorm_eq_restrict hBm fun x hx => by simp [str, pdv, hdz _ x hx]]
      exact eLpNorm_str_le_phi hM a b
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hk := fun m => korn_L2 hV hV2 R i m
  have hr : ∀ {F : Type} [NormedAddCommGroup F] (g : R3 → F), (∀ x ∉ ball (0 : R3) R, g x = 0) →
      eLpNorm g 2 volume ≤ eLpNorm g 2 (volume.restrict (closedBall 0 R)) := fun g hg => by
    rw [eLpNorm_eq_restrict isClosed_closedBall.measurableSet
      fun x hx => hg x fun h => hx (ball_subset_closedBall h)]
  constructor
  · calc _ ≤ K₁ * ∑ a, ∑ b, eLpNorm (str V a b) 2 volume := (hr _ (hz i)).trans (hk 0).2
      _ ≤ (K₁ + 3) * (36 * M) := mul_le_mul' le_self_add hE
      _ = _ := by ring
  · calc _ ≤ ∑ m, eLpNorm (pdv (V i) m) 2 volume := eLpNorm_fderiv_le_sum (hV1 i) _
      _ ≤ ∑ _m : Fin 3, ∑ a, ∑ b, eLpNorm (str V a b) 2 volume := Finset.sum_le_sum fun m _ =>
          (hr _ fun x hx => by simp [pdv, hdz i x hx]).trans (hk m).1
      _ = 3 * ∑ a, ∑ b, eLpNorm (str V a b) 2 volume := by simp
      _ ≤ (K₁ + 3) * (36 * M) := mul_le_mul' le_add_self hE
      _ = _ := by ring

theorem not_mem_closedCube3_iff {s : ℝ} {x : R3} :
    x ∉ closedCube3 s ↔ ∃ j, s / 2 < |x j| := by
  simp only [closedCube3, mem_ofPred_eq, not_forall, mem_Icc]
  refine exists_congr fun j => ?_
  rw [← not_le, abs_le, neg_div]

/-- **Quantitative stability at the constant background.** -/
theorem exists_gauge_approx {L' R : ℝ} (hL' : 0 < L') (hR : 0 < R)
    (hLR : closedCube3 L' ⊆ ball 0 R) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ S : Fin 3 → Fin 3 → R3 → ℝ, (∀ i j, MemLp (S i j) 2) →
      (∀ i j, ∀ x ∉ closedCube3 L', S i j x = 0) → ∀ δ : ℝ, 0 < δ →
      ∃ (s : ℝ) (V : Fin 3 → R3 → ℝ), s < L' ∧ (∀ i, ContDiff ℝ 2 (V i)) ∧
        (∀ i, ∀ x ∉ closedCube3 s, V i x = 0) ∧
        (∀ i j, eLpNorm (fun x => S i j x - phi V i j x) 2 (volume.restrict (ball 0 R)) ≤
          C * (eN (defect (cast3 S)) + ENNReal.ofReal δ)) ∧
        ∀ i, eLpNorm (V i) 2 volume ≤ C * (rN S + ENNReal.ofReal δ) ∧
          eLpNorm (fderiv ℝ (V i)) 2 volume ≤ C * (rN S + ENNReal.ofReal δ) := by
  obtain ⟨C, hC, hst⟩ := exists_gauge_approx_smooth (a₀ := L' / 4) (R := R) (by positivity) hR
  obtain ⟨K, hK, hH1⟩ := exists_H1_bound R
  set C₁ : ℝ≥0∞ := 1 + 414 * C with hC₁
  have hC₁t : C₁ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) hC⟩
  set C₂ : ℝ≥0∞ := C₁ + K * (1 + 414 * C₁) with hC₂
  have hC₂t : C₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC₁t, ENNReal.mul_ne_top hK
    (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) hC₁t⟩)⟩
  refine ⟨C₂, hC₂t, fun S hS hSz δ hδ => ?_⟩
  obtain ⟨s₀, hs₀, hs₀L, T, hT, hTc, hTz, hTS⟩ := exists_smooth_shrink hL' hS hSz hδ
  set s := (max s₀ (L' / 2) + L') / 2 with hs
  have hms : max s₀ (L' / 2) < L' := max_lt hs₀L (by linarith)
  have hsL : s < L' := by linarith
  have hs₀s : s₀ < s := by have := le_max_left s₀ (L' / 2); linarith
  have hsL2 : L' / 2 ≤ s := by have := le_max_right s₀ (L' / 2); linarith
  obtain ⟨V, hV, hVz, hVT⟩ := hst (s / 2) (by linarith) T hT hTc fun i j x hx => by
    obtain ⟨m, hm⟩ := hx
    exact hTz i j x (not_mem_closedCube3_iff.2 ⟨m, by linarith⟩)
  have hVz' : ∀ i, ∀ x ∉ closedCube3 s, V i x = 0 := fun i x hx => by
    obtain ⟨m, hm⟩ := not_mem_closedCube3_iff.1 hx
    exact hVz i x ⟨m, hm.le⟩
  have hT2 : ∀ i j, MemLp (T i j) 2 := fun i j =>
    (hT i j).continuous.memLp_of_hasCompactSupport (hTc i j)
  have hT1 : ∀ i j, Integrable (T i j) := fun i j =>
    (hT i j).continuous.integrable_of_hasCompactSupport (hTc i j)
  have hS1 : ∀ i j, Integrable (S i j) := fun i j =>
    integrable_of_memLp_closedCube3 (hS i j) (hSz i j)
  -- the defect of `T`
  have hdT : eN (defect (cast3 T)) ≤ eN (defect (cast3 S)) + 414 * ENNReal.ofReal δ := by
    have hD := eN_defect_le (T := fun i j => S i j - T i j) (fun i j => (hS1 i j).sub (hT1 i j))
      (fun i j => (hS i j).sub (hT2 i j)) hTS
    refine le_trans ?_ (add_le_add le_rfl hD)
    have e : ∀ i j, defect (cast3 T) i j =
        defect (cast3 S) i j - defect (cast3 fun i j => S i j - T i j) i j := fun i j => by
      have hs1 : ∀ i j, Integrable (cast3 S i j) := fun i j => (hS1 i j).ofReal
      have hs2 : ∀ i j, Integrable (cast3 (fun i j => S i j - T i j) i j) := fun i j =>
        ((hS1 i j).sub (hT1 i j)).ofReal
      rw [← defect_sub hs1 hs2]
      congr 1
      funext a b x
      simp [cast3]
    simp only [eN, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [e]; exact eLpNorm_sub_le (p := 2) one_le_two
  have hmain : ∀ i j, eLpNorm (fun x => S i j x - phi V i j x) 2 (volume.restrict (ball 0 R)) ≤
      C₁ * (eN (defect (cast3 S)) + ENNReal.ofReal δ) := fun i j => by
    have e : (fun x => S i j x - phi V i j x) =
        (S i j - T i j) + fun x => T i j x - phi V i j x := by
      funext x; simp
    rw [e]
    refine (eLpNorm_add_le (p := 2) one_le_two).trans ((add_le_add
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hTS i j))
      ((hVT i j).trans (mul_le_mul_right hdT _))).trans ?_)
    set D := eN (defect (cast3 S))
    set d := ENNReal.ofReal δ
    calc d + C * (D + 414 * d) ≤ d + C * (D + 414 * d) + (D + 413 * C * D) := le_self_add
      _ = C₁ * (D + d) := by rw [hC₁]; ring
  have hdS : eN (defect (cast3 S)) ≤ 414 * rN S := eN_defect_le hS1 hS fun i j => le_rN S i j
  refine ⟨s, V, hsL, hV, hVz', fun i j => (hmain i j).trans (mul_le_mul_left le_self_add _), ?_⟩
  have hsub : closedCube3 s ⊆ ball 0 R := fun x hx => hLR fun j => by
    have := hx j
    simp only [mem_Icc] at this ⊢
    constructor <;> linarith
  have hph : ∀ i j, eLpNorm (phi V i j) 2 (volume.restrict (ball 0 R)) ≤
      (1 + 414 * C₁) * (rN S + ENNReal.ofReal δ) := fun i j => by
    have e : phi V i j = S i j - fun x => S i j x - phi V i j x := by
      funext x; simp
    rw [e]
    refine (eLpNorm_sub_le (p := 2) one_le_two).trans ((add_le_add
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_rN S i j))
      ((hmain i j).trans (mul_le_mul_right (add_le_add hdS le_rfl) _))).trans ?_)
    set N := rN S
    set d := ENNReal.ofReal δ
    calc N + C₁ * (414 * N + d) ≤ N + C₁ * (414 * N + d) + (d + 413 * C₁ * d) := le_self_add
      _ = _ := by ring
  intro i
  obtain ⟨h1, h2⟩ := hH1 V hV (closedCube3 s) (isCompact_closedCube3 s) hsub hVz' _ hph i
  have hle : K * ((1 + 414 * C₁) * (rN S + ENNReal.ofReal δ)) ≤
      C₂ * (rN S + ENNReal.ofReal δ) := by
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _
  exact ⟨h1.trans hle, h2.trans hle⟩

end MathlibExt.Analysis.Scattering.CubeGaugeStability3D
