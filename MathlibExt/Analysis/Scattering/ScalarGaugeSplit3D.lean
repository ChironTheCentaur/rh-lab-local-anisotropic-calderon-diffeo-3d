/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D

/-!
# Splitting off the scalar part of a square-integrable field (`AH79B` rung 6)

`exists_scalar_part_L2`: the support statement of `exists_scalar_part` for an `L²` field `S` that
vanishes off the closed cube: the scalar part of its Fourier transform is the transform of a real
`p ∈ L²` that vanishes off the cube. Proof: mollify `S`; the scalar parts of the mollified fields
form a Cauchy sequence in `L²` by Plancherel, and their supports shrink to the cube.

`exists_gauge_split` (**capstone**): then `S = r · 1 + T` with `r ∈ L²` real, `r = 0` off the cube,
and `T` in the Fourier gauge form `FourierGaugeSym`, for which the rung 4 and 5 results give
potentials.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D

open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D
open MathlibExt.Analysis.Scattering.CubeGaugeStability3D
open MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Fourier transforms of differences and limits -/

theorem fourier_sub_apply {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : R3) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- `L²` convergence with supports in one compact set gives pointwise convergence of the Fourier
transforms. -/
theorem tendsto_fourier {f : ℕ → R3 → ℝ} {g : R3 → ℝ} {K : Set R3} (hK : IsCompact K)
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (hfz : ∀ n, ∀ x ∉ K, f n x = 0) (hgz : ∀ x ∉ K, g x = 0)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) (ξ : R3) :
    Tendsto (fun n => 𝓕 (fun x => (f n x : ℂ)) ξ) atTop (𝓝 (𝓕 (fun x => (g x : ℂ)) ξ)) := by
  set V : ℝ≥0∞ := volume K ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hV
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have h1 : ∀ {u : R3 → ℝ}, MemLp u 2 volume → (∀ x ∉ K, u x = 0) →
      eLpNorm u 1 volume ≤ eLpNorm u 2 volume * V := fun {u} hu hz => by
    have e : u = K.indicator u := by
      funext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hz x hx]
    have e1 : eLpNorm u 1 volume = eLpNorm u 1 (volume.restrict K) := by
      conv_lhs => rw [e]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet
    rw [e1]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
      hu.aestronglyMeasurable.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  have hi : ∀ {u : R3 → ℝ}, MemLp u 2 volume → (∀ x ∉ K, u x = 0) → Integrable u :=
    fun {u} hu hz => memLp_one_iff_integrable.1
      ((h1 hu hz).trans_lt (ENNReal.mul_lt_top hu.eLpNorm_lt_top hVt.lt_top))
  have hlim : Tendsto (fun n => eLpNorm (f n - g) 2 volume * V) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hVt)
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have hd : MemLp (f n - g) 2 volume := (hf n).sub hg
  have hz : ∀ x ∉ K, (f n - g) x = 0 := fun x hx => by simp [hfz n x hx, hgz x hx]
  refine le_trans ?_ (h1 hd hz)
  rw [eDist_eq_eNorm_sub, ← fourier_sub_apply (f := fun x => (f n x : ℂ))
    (g := fun x => (g x : ℂ)) (hi (hf n) (hfz n)).ofReal (hi hg hgz).ofReal,
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hi hd hz), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((Real.norm_fourier_le_integral_norm _ ξ).trans (le_of_eq ?_))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  rw [← Complex.ofReal_sub, Complex.norm_real]

/-! ## `L²` bound for the scalar part -/

theorem scl_sub {S T : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i j, Integrable (S i j))
    (hT : ∀ i j, Integrable (T i j)) (ξ : R3) :
    scl (fun i j x => S i j x - T i j x) ξ = scl S ξ - scl T ξ := by
  simp only [scl, fun i j => fourier_sub_apply (hS i j) (hT i j) ξ, mul_sub,
    Finset.sum_sub_distrib, sub_div]
  ring

/-- Plancherel bound for functions whose transform is the scalar part. -/
theorem eLpNorm_le_of_fourier_eq_scl {S : Fin 3 → Fin 3 → R3 → ℂ} (h1 : ∀ i j, Integrable (S i j))
    (h2 : ∀ i j, MemLp (S i j) 2) {p : R3 → ℂ} (hp1 : Integrable p) (hp2 : MemLp p 2)
    (h : ∀ ξ : R3, ξ ≠ 0 → 𝓕 p ξ = scl S ξ) :
    eLpNorm p 2 volume ≤ ∑ i, ∑ j, eLpNorm (S i j) 2 volume := by
  rw [← eLpNorm_two_fourier hp1 hp2]
  have hc := fun i j => continuous_fourier (h1 i j)
  have hae : 𝓕 p =ᵐ[volume] scl S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with ξ hξ using h ξ hξ
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_mono_real (g := fun ξ => ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖)
    (aestronglyMeasurable_scl hc) fun ξ => norm_scl_le S ξ).trans ?_
  have e : (fun ξ => ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖) = ∑ a, ∑ b, fun ξ => ‖𝓕 (S a b) ξ‖ := by
    funext ξ; simp
  rw [e]
  refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun a _ =>
    (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [eLpNorm_norm _ (hc a b).aestronglyMeasurable, eLpNorm_two_fourier (h1 a b) (h2 a b)]

/-! ## The `L²` statement -/

theorem scalarGaugeSym_moll {S : Fin 3 → Fin 3 → R3 → ℝ} (h : ScalarGaugeSym (cast3 S))
    (hint : ∀ i j, Integrable (S i j)) (φ : ContDiffBump (0 : R3)) :
    ScalarGaugeSym (cast3 fun i j => moll φ (S i j)) := by
  intro ξ hξ
  obtain ⟨a, w, hw⟩ := h ξ hξ
  set m := 𝓕 (fun x => (φ.normed volume x : ℂ)) ξ
  refine ⟨m * a, fun k => m * w k, fun i j => ?_⟩
  have e : 𝓕 (cast3 (fun i j => moll φ (S i j)) i j) ξ = m * 𝓕 (cast3 S i j) ξ :=
    fourier_moll φ (hint i j) ξ
  rw [e, hw]
  split_ifs <;> ring

/-- **The scalar part of an `L²` field in the cube.** -/
theorem exists_scalar_part_L2 {L' : ℝ} {S : Fin 3 → Fin 3 → R3 → ℝ}
    (hS2 : ∀ i j, MemLp (S i j) 2 volume) (hSz : ∀ i j, ∀ x ∉ closedCube3 L', S i j x = 0)
    (hG : ScalarGaugeSym (cast3 S)) :
    ∃ p : R3 → ℝ, MemLp p 2 volume ∧ (∀ x ∉ closedCube3 L', p x = 0) ∧
      ∀ ξ : R3, ξ ≠ 0 → 𝓕 (fun x => (p x : ℂ)) ξ = scl (cast3 S) ξ := by
  have hS1 : ∀ i j, Integrable (S i j) := fun i j =>
    integrable_of_memLp_closedCube3 (hS2 i j) (hSz i j)
  set η : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hη
  have hη0 : ∀ n, 0 < η n := fun n => by positivity
  -- mollifiers
  have hφ : ∀ n : ℕ, ∃ φ : ContDiffBump (0 : R3), φ.rOut ≤ η n ∧
      ∀ i j, eLpNorm (moll φ (S i j) - S i j) 2 volume ≤ ENNReal.ofReal (η n) := fun n => by
    have hr_ev : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ φ : ContDiffBump (0 : R3), φ.rOut ≤ r →
        eLpNorm (moll φ (S i j) - S i j) 2 volume ≤ ENNReal.ofReal (η n) := fun i j => by
      obtain ⟨r₀, hr₀, hrl⟩ := exists_moll_close (hS2 i j) (hη0 n)
      filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr φ hφ using hrl φ (hφ.trans hr.2)
    have hrpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < η n := Ioo_mem_nhdsGT (hη0 n)
    obtain ⟨r, hrS, hr0, hr1⟩ :=
      ((eventually_all.2 fun i => eventually_all.2 (hr_ev i)).and hrpos).exists
    exact ⟨⟨r / 2, r, by positivity, by linarith⟩, hr1.le, fun i j => hrS i j _ le_rfl⟩
  choose φ hφr hφS using hφ
  set s : ℕ → Fin 3 → Fin 3 → R3 → ℝ := fun n i j => moll (φ n) (S i j) with hs
  have hsz : ∀ n, ∀ x : R3, (∃ j, L' / 2 + η n < |x j|) → ∀ i j, s n i j x = 0 := by
    rintro n x ⟨k, hk⟩ i j
    by_contra hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (f := (φ n).normed volume) (g := S i j) (μ := volume) hx
    rw [(φ n).support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
    have hb' : b ∈ closedCube3 L' := by
      by_contra hcon; exact hb (hSz i j b hcon)
    have h1 : |a k| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a k
    have h2 : |b k| ≤ L' / 2 := by
      have := hb' k; rw [mem_Icc] at this; exact abs_le.2 ⟨by linarith [this.1], this.2⟩
    have h3 : |(a + b) k| ≤ |a k| + |b k| := by
      rw [PiLp.add_apply]; exact abs_add_le _ _
    linarith [hφr n]
  have hη1 : ∀ n, η n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  set K := closedCube3 (L' + 2) with hK
  have hKc : IsCompact K := isCompact_closedCube3 _
  have hout : ∀ n, ∀ x ∉ K, ∃ j, L' / 2 + η n < |x j| := fun n x hx => by
    obtain ⟨j, hj⟩ := not_mem_closedCube3_iff.1 hx
    exact ⟨j, by linarith [hη1 n]⟩
  have hLK : ∀ x ∉ K, x ∉ closedCube3 L' := fun x hx => by
    obtain ⟨j, hj⟩ := not_mem_closedCube3_iff.1 hx
    exact not_mem_closedCube3_iff.2 ⟨j, by linarith⟩
  have hsK : ∀ n i j, ∀ x ∉ K, s n i j x = 0 := fun n i j x hx => hsz n x (hout n x hx) i j
  have hsm : ∀ n i j, ContDiff ℝ ∞ (s n i j) := fun n i j =>
    ((φ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (μ := volume))
      ((hS2 i j).locallyIntegrable (by norm_num))
  have hsc : ∀ n i j, HasCompactSupport (s n i j) := fun n i j =>
    HasCompactSupport.intro hKc (hsK n i j)
  have hs2 : ∀ n i j, MemLp (s n i j) 2 volume := fun n i j =>
    (hsm n i j).continuous.memLp_of_hasCompactSupport (hsc n i j)
  have hs1 : ∀ n i j, Integrable (s n i j) := fun n i j =>
    (hsm n i j).continuous.integrable_of_hasCompactSupport (hsc n i j)
  -- scalar parts of the mollified fields
  have hp : ∀ n, ∃ p : R3 → ℝ, Continuous p ∧ (∀ x : R3, (∃ j, L' / 2 + η n < |x j|) → p x = 0) ∧
      ∀ ξ : R3, ξ ≠ 0 → 𝓕 (fun x => (p x : ℂ)) ξ = scl (cast3 (s n)) ξ := fun n =>
    exists_scalar_part (hsm n) (hsc n) (hsz n) (scalarGaugeSym_moll hG hS1 (φ n))
  choose p hpc hpz hpF using hp
  have hpK : ∀ n, ∀ x ∉ K, p n x = 0 := fun n x hx => hpz n x (hout n x hx)
  have hpcs : ∀ n, HasCompactSupport (p n) := fun n => HasCompactSupport.intro hKc (hpK n)
  have hp2 : ∀ n, MemLp (p n) 2 volume := fun n => (hpc n).memLp_of_hasCompactSupport (hpcs n)
  have hp1 : ∀ n, Integrable (p n) := fun n => (hpc n).integrable_of_hasCompactSupport (hpcs n)
  have hsS : ∀ i j, Tendsto (fun n => eLpNorm (s n i j - S i j) 2 volume) atTop (𝓝 0) :=
    fun i j => by
      have h0 : Tendsto (fun n => ENNReal.ofReal (η n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun n => hφS n i j
  -- Cauchy in `L²`
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (p n - p m) 2 volume < ENNReal.ofReal (19 * η N) := fun N n m hn hm => by
    have hanti : ∀ {a b : ℕ}, a ≤ b → η b ≤ η a := fun h =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    have hb : ∀ i j, eLpNorm (fun x => cast3 (s n) i j x - cast3 (s m) i j x) 2 volume ≤
        ENNReal.ofReal (2 * η N) := fun i j => by
      have e : (s n i j - s m i j) = (s n i j - S i j) + (S i j - s m i j) := by abel
      have h1 : eLpNorm (s n i j - s m i j) 2 volume ≤ ENNReal.ofReal (2 * η N) := by
        rw [e, two_mul, ENNReal.ofReal_add (hη0 N).le (hη0 N).le]
        refine (eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add
          ((hφS n i j).trans (ENNReal.ofReal_le_ofReal (hanti hn))) ?_)
        rw [eLpNorm_sub_comm]
        exact (hφS m i j).trans (ENNReal.ofReal_le_ofReal (hanti hm))
      refine le_trans (le_of_eq ?_) h1
      refine eLpNorm_congr_norm_ae ((hs2 n i j).ofReal.sub (hs2 m i j).ofReal).aestronglyMeasurable
        ((hs2 n i j).sub (hs2 m i j)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [cast3, Pi.sub_apply]
      rw [← Complex.ofReal_sub, Complex.norm_real]
    have h2 := eLpNorm_le_of_fourier_eq_scl
      (S := fun i j x => cast3 (s n) i j x - cast3 (s m) i j x)
      (fun i j => (hs1 n i j).ofReal.sub (hs1 m i j).ofReal)
      (fun i j => (hs2 n i j).ofReal.sub (hs2 m i j).ofReal)
      (p := fun x => (p n x : ℂ) - (p m x : ℂ)) ((hp1 n).ofReal.sub (hp1 m).ofReal)
      ((hp2 n).ofReal.sub (hp2 m).ofReal) (fun ξ hξ => by
        rw [fourier_sub_apply (f := fun x => (p n x : ℂ)) (g := fun x => (p m x : ℂ))
          (hp1 n).ofReal (hp1 m).ofReal, hpF n ξ hξ, hpF m ξ hξ,
          scl_sub (S := cast3 (s n)) (T := cast3 (s m))
            (fun i j => (hs1 n i j).ofReal) (fun i j => (hs1 m i j).ofReal)])
    have h3 : eLpNorm (p n - p m) 2 volume =
        eLpNorm (fun x => (p n x : ℂ) - (p m x : ℂ)) 2 volume := by
      refine eLpNorm_congr_norm_ae ((hp2 n).sub (hp2 m)).aestronglyMeasurable
        ((hp2 n).ofReal.sub (hp2 m).ofReal).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      rw [← Complex.ofReal_sub, Complex.norm_real]
    rw [h3]
    refine (h2.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hb i j)).trans_lt ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (((3 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hη0 N])).2 (by linarith [hη0 N])
  have hsumB : ∑' n, ENNReal.ofReal (19 * η n) ≠ ⊤ := by
    have hsum : Summable fun n => 19 * η n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 19
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by linarith [hη0 n]) hsum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨P, hP2, hPlim⟩ := Lp.cauchy_complete_eLpNorm one_le_two hp2 hsumB hcau
  -- the limit vanishes off the cube
  have hPz : ∀ᵐ x ∂(volume : Measure R3), x ∉ closedCube3 L' → P x = 0 := by
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hPlim).exists_seq_tendsto_ae
    filter_upwards [hae] with x hx hxc
    obtain ⟨j, hj⟩ := not_mem_closedCube3_iff.1 hxc
    have hη' : Tendsto η atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ n in atTop, η (ns n) < |x j| - L' / 2 :=
      (hη'.comp hns.tendsto_atTop).eventually (gt_mem_nhds (by linarith))
    refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with n hn
    exact (hpz (ns n) x ⟨j, by linarith⟩).symm
  have hKm : MeasurableSet (closedCube3 L') := (isCompact_closedCube3 L').measurableSet
  set P' := (closedCube3 L').indicator P with hP'
  have hae : P =ᵐ[volume] P' := by
    filter_upwards [hPz] with x hx
    by_cases hxc : x ∈ closedCube3 L'
    · rw [hP', indicator_of_mem hxc]
    · rw [hP', indicator_of_notMem hxc, hx hxc]
  have hP'2 : MemLp P' 2 volume := (memLp_congr_ae hae).1 hP2
  have hP'z : ∀ x ∉ closedCube3 L', P' x = 0 := fun x hx => indicator_of_notMem hx _
  have hlim' : Tendsto (fun n => eLpNorm (p n - P') 2 volume) atTop (𝓝 0) := by
    refine hPlim.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  refine ⟨P', hP'2, hP'z, fun ξ hξ => ?_⟩
  have t1 := tendsto_fourier hKc hp2 hP'2 hpK (fun x hx => hP'z x (hLK x hx)) hlim' ξ
  have t2 : ∀ i j, Tendsto (fun n => 𝓕 (cast3 (s n) i j) ξ) atTop (𝓝 (𝓕 (cast3 S i j) ξ)) :=
    fun i j => tendsto_fourier hKc (fun n => hs2 n i j) (hS2 i j) (fun n => hsK n i j)
      (fun x hx => hSz i j x (hLK x hx)) (hsS i j) ξ
  have t3 : Tendsto (fun n => scl (cast3 (s n)) ξ) atTop (𝓝 (scl (cast3 S) ξ)) := by
    unfold scl
    exact ((tendsto_finsetSum _ fun i _ => t2 i i).sub
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (t2 i j).const_mul _).div_const _)).div_const _
  refine tendsto_nhds_unique t1 (t3.congr fun n => (hpF n ξ hξ).symm)

/-- **Scalar part plus Fourier gauge field.** -/
theorem exists_gauge_split {L' : ℝ} {S : Fin 3 → Fin 3 → R3 → ℝ}
    (hS2 : ∀ i j, MemLp (S i j) 2 volume) (hSz : ∀ i j, ∀ x ∉ closedCube3 L', S i j x = 0)
    (hG : ScalarGaugeSym (cast3 S)) :
    ∃ r : R3 → ℝ, MemLp r 2 volume ∧ (∀ x ∉ closedCube3 L', r x = 0) ∧
      FourierGaugeSym fun i j x => S i j x - if i = j then r x else 0 := by
  obtain ⟨p, hp2, hpz, hpF⟩ := exists_scalar_part_L2 hS2 hSz hG
  have hS1 : ∀ i j, Integrable (S i j) := fun i j =>
    integrable_of_memLp_closedCube3 (hS2 i j) (hSz i j)
  have hp1 : Integrable p := integrable_of_memLp_closedCube3 hp2 hpz
  set r : R3 → ℝ := fun x => 1 / 2 * (∑ k, S k k x - p x) with hr
  have hr2 : MemLp r 2 volume :=
    ((memLp_finsetSum _ fun k _ => hS2 k k).sub hp2).const_mul (1 / 2 : ℝ)
  have hrz : ∀ x ∉ closedCube3 L', r x = 0 := fun x hx => by
    simp [hr, hpz x hx, fun k => hSz k k x hx]
  have hr1 : Integrable r := integrable_of_memLp_closedCube3 hr2 hrz
  refine ⟨r, hr2, hrz, fun ξ hξ => ?_⟩
  obtain ⟨a, w, hw⟩ := hG ξ hξ
  have hpa : 𝓕 (fun x => (p x : ℂ)) ξ = a := (hpF ξ hξ).trans (scl_eq hξ hw)
  have hrF : 𝓕 (fun x => (r x : ℂ)) ξ = a + ∑ k, (ξ k : ℂ) * w k := by
    have e : (fun x => (r x : ℂ)) = fun x =>
        ((1 / 2 : ℝ) : ℂ) • ((∑ k, cast3 S k k x) - (p x : ℂ)) := by
      funext x; simp [hr, cast3]
    have hsum : 𝓕 (fun x => ∑ k, cast3 S k k x) ξ = ∑ k, 𝓕 (cast3 S k k) ξ := by
      simp only [Real.fourier_eq, Finset.smul_sum]
      exact integral_finsetSum _ fun k _ =>
        (Real.fourierIntegral_convergent_iff ξ).2 (hS1 k k).ofReal
    have hc : 𝓕 (fun x => ((1 / 2 : ℝ) : ℂ) • ((∑ k, cast3 S k k x) - (p x : ℂ))) ξ =
        ((1 / 2 : ℝ) : ℂ) * 𝓕 (fun x => (∑ k, cast3 S k k x) - (p x : ℂ)) ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [e, hc, fourier_sub_apply (f := fun x => ∑ k, cast3 S k k x) (g := fun x => (p x : ℂ))
      (integrable_finsetSum _ fun k _ => (hS1 k k).ofReal) hp1.ofReal,
      hsum, hpa]
    simp only [hw, Fin.sum_univ_three]
    push_cast
    simp
    ring
  refine ⟨w, fun i j => ?_⟩
  have e : (fun x => ((S i j x - if i = j then r x else 0 : ℝ) : ℂ)) =
      fun x => cast3 S i j x - if i = j then (r x : ℂ) else 0 := by
    funext x; simp only [cast3]; split_ifs <;> push_cast <;> ring
  rw [e]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    rw [fourier_sub_apply (f := cast3 S j j) (g := fun x => (r x : ℂ))
      (hS1 j j).ofReal hr1.ofReal, hrF, hw]
    simp; ring
  · simp only [hij, ite_false, sub_zero]
    exact (hw i j).trans (by simp [hij])

end MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D
