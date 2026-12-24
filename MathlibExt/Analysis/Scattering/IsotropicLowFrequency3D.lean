/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D

/-!
# A small unseen perturbation lives at low frequencies

Let `H` be a symmetric perturbation of `γ² · 1`, supported in a ball, that the boundary data do not
see and that is normalised by `div (H ∇y_l) = 0`. If `M = γ⁻² H` is small in the norm
`∑ ∫ (1 + |κ|⁵) |M̂(κ)|² dκ`, then a fixed ball of frequencies carries a fixed part of `∫ |H|²`.

The frequencies `K ≤ |κ| ≤ ρ` are controlled by `exists_high_frequency`, those above `ρ` by the
norm, with `ρ⁵ = η² / ∫ |H|²`. The condition `ρ sup |H| ≤ c` of the former follows by interpolation.

## Main results

* `Unseen`: the standing hypotheses on `H`.
* `low_frequencies`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff

namespace MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicPairing3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- A continuous symmetric field supported in the ball of radius `R`, for which every background
solution has a corrector supported in the ball. -/
structure Unseen (γ : R3 → ℝ) (R R' : ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  cont : Continuous H
  zero_off : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0
  symm : ∀ x, (H x).IsSymm
  correctors : HasCorrectors γ H R R'

/-- The weighted norm of `γ⁻² H` is at most `ε` (its square, to be precise). -/
def SmallNorm (γ : R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ) : Prop :=
  (∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH (divSq γ H) κ i j‖ ^ 2) ∧
    ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH (divSq γ H) κ i j‖ ^ 2 ≤ ε

theorem SmallNorm.mono {γ : R3 → ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {ε ε' : ℝ}
    (h : SmallNorm γ H ε) (hε : ε ≤ ε') : SmallNorm γ H ε' := ⟨h.1, h.2.trans hε⟩

/-- Three ranges of frequencies. -/
theorem integral_split_three {F : R3 → ℂ} (hF2 : Integrable fun κ => ‖F κ‖ ^ 2)
    (hF5 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) {K ρ : ℝ} (hρ : 0 < ρ) :
    ∫ κ, ‖F κ‖ ^ 2 ≤ (∫ κ in Metric.closedBall (0 : R3) K, ‖F κ‖ ^ 2) +
      (∫ κ in {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}, ‖F κ‖ ^ 2) +
        (∫ κ, ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5 := by
  have hm1 : MeasurableSet (Metric.closedBall (0 : R3) K) := measurableSet_closedBall
  have hm2 : MeasurableSet {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have i12 : Integrable fun κ => (Metric.closedBall (0 : R3) K).indicator (fun κ => ‖F κ‖ ^ 2) κ +
      {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}.indicator (fun κ => ‖F κ‖ ^ 2) κ :=
    (hF2.indicator hm1).add (hF2.indicator hm2)
  rw [← integral_indicator hm1, ← integral_indicator hm2, ← integral_div,
    ← integral_add (hF2.indicator hm1) (hF2.indicator hm2),
    ← integral_add i12 (hF5.div_const _)]
  refine integral_mono hF2 (i12.add (hF5.div_const _)) fun κ => ?_
  have h0 : 0 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by positivity
  have h1 : 0 ≤ (Metric.closedBall (0 : R3) K).indicator (fun κ => ‖F κ‖ ^ 2) κ :=
    indicator_nonneg (fun _ _ => by positivity) _
  have h2 : 0 ≤ {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}.indicator (fun κ => ‖F κ‖ ^ 2) κ :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases hk : ‖κ‖ ≤ K
  · have : κ ∈ Metric.closedBall (0 : R3) K := by simpa using hk
    rw [indicator_of_mem this] at h1 ⊢
    linarith
  · by_cases hk' : ‖κ‖ ≤ ρ
    · have : κ ∈ {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ} := ⟨(not_le.1 hk).le, hk'⟩
      rw [indicator_of_mem this] at h2 ⊢
      linarith
    · have : ‖F κ‖ ^ 2 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        gcongr
        exact (not_le.1 hk').le
      linarith

/-- Bounds for `γ²` and `γ⁻²` on the ball. -/
theorem exists_sq_bounds {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (R : ℝ) :
    ∃ g : ℝ, 1 ≤ g ∧ ∀ x ∈ Metric.closedBall (0 : R3) R, γ x ^ 2 ≤ g ∧ (γ x ^ 2)⁻¹ ≤ g := by
  obtain ⟨a, ha⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hγ.continuous.pow 2).continuousOn
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (f := fun x => (γ x ^ 2)⁻¹)
    ((hγ.continuous.pow 2).inv₀ fun x => (pow_pos (hpos x) 2).ne').continuousOn
  exact ⟨max 1 (max a b), le_max_left _ _, fun x hx =>
    ⟨((le_abs_self _).trans (ha x hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      ((le_abs_self _).trans (hb x hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem entry_le {γ : R3 → ℝ} (hpos : ∀ x, 0 < γ x) {R g : ℝ}
    (hg : ∀ x ∈ Metric.closedBall (0 : R3) R, γ x ^ 2 ≤ g ∧ (γ x ^ 2)⁻¹ ≤ g)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0)
    (i j : Fin 3) (x : R3) :
    |H x i j| ≤ g * |divSq γ H x i j| ∧ |divSq γ H x i j| ≤ g * |H x i j| := by
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · have hp := pow_pos (hpos x) 2
    have e : |divSq γ H x i j| = (γ x ^ 2)⁻¹ * |H x i j| := by
      rw [divSq, Matrix.of_apply, abs_div, abs_of_pos hp]; ring
    rw [e]
    refine ⟨?_, mul_le_mul_of_nonneg_right (hg x hx).2 (abs_nonneg _)⟩
    calc |H x i j| = γ x ^ 2 * ((γ x ^ 2)⁻¹ * |H x i j|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hg x hx).1 (by positivity)
  · simp [divSq, hHs x hx]

/-- **Low frequencies.** There are `K` and `c > 0` such that for every unseen perturbation of small
norm the frequencies `|κ| ≤ K` carry at least `c ∫ |H|²`. -/
theorem low_frequencies {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {E₂ : (Fin 3 → ℤ) → ℝ} (hE2 : ∀ k, 0 ≤ E₂ k)
    (sE2 : Summable E₂) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ ε K c s₀ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < s₀ ∧ ∀ H : R3 → Matrix (Fin 3) (Fin 3) ℝ,
      Unseen γ R R' H → ∀ (N : R3 → ℝ) (s : ℝ), s ≤ s₀ →
      DivDefect (1 / (2 * R')) E₂ Λ s (divSq γ H) (∫ x, frobSq (H x)) N →
      SmallNorm γ H ε → c * ∫ x, frobSq (H x) ≤
        ∑ i, ∑ j, ∫ κ in Metric.closedBall (0 : R3) K, ‖hatH (divSq γ H) κ i j‖ ^ 2 := by
  obtain ⟨C, hC, hhf⟩ := exists_high_frequency hR hRR hγ hpos hE2 sE2 hΛ
  obtain ⟨g, hg1, hg⟩ := exists_sq_bounds hγ hpos R
  have hg0 : 0 < g := by linarith
  set T : ℝ := (2 * Real.pi) ^ 3
  have hT : 0 < T := by positivity
  have hc0 := c0_nonneg
  set b := T / (4 * g ^ 2)
  have hb : 0 < b := by positivity
  set c1 := (T * g ^ 2 + 1 + c0) / 2
  have hc1 : 0 < c1 := by positivity
  set B := C / b + 9 * C * g ^ 2 * c1 ^ 2
  have hB : 0 < B := by positivity
  set η := (1 + B)⁻¹
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hηB : B * η ^ 2 ≤ 1 := by
    have h1 : η * (1 + B) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [mul_pos hB hη]
  have hηC : C * η ^ 2 ≤ b := by
    have h1 : C / b * η ^ 2 ≤ 1 := by
      refine le_trans ?_ hηB
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    calc C * η ^ 2 = b * (C / b * η ^ 2) := by field_simp
      _ ≤ b * 1 := by gcongr
      _ = b := mul_one b
  have hηs : 9 * C * g ^ 2 * c1 ^ 2 * η ^ 2 ≤ 1 := by
    refine le_trans ?_ hηB
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨K, s₀, hK, hs₀, hhf⟩ := hhf (min 1 b) (lt_min one_pos hb) (min_le_left _ _)
  refine ⟨η ^ 2 * min 1 b, K, b, s₀, by positivity, hb, hs₀, fun H hH N s hss hN hsm => ?_⟩
  obtain ⟨hint, hsmall⟩ := hsm
  set M := divSq γ H
  set f : Fin 3 → Fin 3 → R3 → ℂ := fun i j x => (M x i j : ℂ)
  have hHe : ∀ i j, Continuous fun x => H x i j := fun i j => hH.cont.matrix_elem i j
  have hent := entry_le hpos hg hH.zero_off
  have hMe : ∀ i j, Continuous fun x => M x i j := fun i j => by
    simp only [M, divSq, Matrix.of_apply]
    exact (hHe i j).div (hγ.continuous.pow 2) fun x => (pow_pos (hpos x) 2).ne'
  have hfc : ∀ i j, Continuous (f i j) := fun i j => continuous_ofReal.comp (hMe i j)
  have hfs : ∀ i j, HasCompactSupport (f i j) := fun i j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
      simp [f, M, divSq, hH.zero_off x hx]
  have hf1 : ∀ i j, Integrable (f i j) := fun i j =>
    (hfc i j).integrable_of_hasCompactSupport (hfs i j)
  have hf2 : ∀ i j, MemLp (f i j) 2 := fun i j => (hfc i j).memLp_of_hasCompactSupport (hfs i j)
  have hhat : ∀ i j κ, hatH M κ i j = hat (f i j) κ := fun i j κ => rfl
  simp only [hhat] at hint hsmall hhf ⊢
  have hFc : ∀ i j, Continuous (hat (f i j)) := fun i j => continuous_hat (hf1 i j)
  have hF2 : ∀ i j, Integrable fun κ => ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((hFc i j).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun κ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by linarith [pow_nonneg (norm_nonneg κ) 5]))
  have hF5 : ∀ i j, Integrable fun κ => ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((continuous_norm.pow 5).mul ((hFc i j).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr; linarith)
  set P : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖hat (f i j) κ‖ ^ 2
  set Q : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => integral_nonneg fun κ => by positivity
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => integral_nonneg fun κ => by positivity
  have hPQ : ∑ i, ∑ j, (P i j + Q i j) ≤ η ^ 2 * min 1 b := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      hsmall
    simp only [P, Q, add_mul, one_mul]
    rw [integral_add (hF2 i j) (hF5 i j)]
  have hsingle : ∀ (a : Fin 3 → Fin 3 → ℝ), (∀ i j, 0 ≤ a i j) → ∀ i j, a i j ≤ ∑ i, ∑ j, a i j :=
    fun a ha i j => (Finset.single_le_sum (f := fun j => a i j) (fun _ _ => ha _ _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, a i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ha _ _) (Finset.mem_univ i))
  set Y := ∫ x, frobSq (H x)
  set W := ∫ x, frobSq (M x)
  have hfrob : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ frobSq A := fun A => by
    unfold frobSq; positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun x => hfrob _
  have hfi : ∀ {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}, (∀ i j, Continuous fun x => A x i j) →
      (∀ x, x ∉ Metric.closedBall (0 : R3) R → A x = 0) → Integrable fun x => frobSq (A x) :=
    fun hA h0 => Continuous.integrable_of_hasCompactSupport
      (by unfold frobSq; exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            (hA i j).pow 2)
      (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        simp [frobSq, h0 x hx])
  have hiH := hfi hHe hH.zero_off
  have hiM := hfi hMe fun x hx => by ext i j; simp [M, divSq, hH.zero_off x hx]
  have hcmp : ∀ {A B : Matrix (Fin 3) (Fin 3) ℝ}, (∀ i j, |A i j| ≤ g * |B i j|) →
      frobSq A ≤ g ^ 2 * frobSq B := fun {A B} h => by
    simp only [frobSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs, ← sq_abs (B i j), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  have hYW : Y ≤ g ^ 2 * W := by
    rw [← integral_const_mul]
    exact integral_mono hiH (hiM.const_mul _) fun x => hcmp fun i j => (hent i j x).1
  have hWY : W ≤ g ^ 2 * Y := by
    rw [← integral_const_mul]
    exact integral_mono hiM (hiH.const_mul _) fun x => hcmp fun i j => (hent i j x).2
  have hPW : ∑ i, ∑ j, P i j = T * W := by
    have h2 : ∀ i j, Integrable fun x => ‖f i j x‖ ^ 2 := fun i j =>
      (hf2 i j).norm.integrable_sq
    have h3 : ∀ x, frobSq (M x) = ∑ i, ∑ j, ‖f i j x‖ ^ 2 := fun x => by
      simp only [frobSq, f, norm_real, Real.norm_eq_abs, sq_abs]
    have hWe : W = ∑ i, ∑ j, ∫ x, ‖f i j x‖ ^ 2 := by
      simp only [W, h3]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h2 i j
    rw [hWe]
    simp only [P, integral_norm_sq_hat (hf1 _ _) (hf2 _ _), Finset.mul_sum, T]
  have hlow0 : 0 ≤ ∑ i, ∑ j, ∫ κ in Metric.closedBall (0 : R3) K, ‖hat (f i j) κ‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun κ => by
      positivity
  rcases hY0.eq_or_lt with hY | hY
  · rw [← hY, mul_zero]; exact hlow0
  have hPs : 0 ≤ ∑ i, ∑ j, P i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP0 i j
  have hQs : ∑ i, ∑ j, Q i j ≤ η ^ 2 * min 1 b := by
    simp only [Finset.sum_add_distrib] at hPQ
    linarith
  set ρ := (η ^ 2 / Y) ^ ((1 : ℝ) / 5)
  have hρ5 : ρ ^ 5 = η ^ 2 / Y := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hρ : 0 < ρ := by positivity
  have hρY : ρ ^ 5 * Y = η ^ 2 := by rw [hρ5]; field_simp
  have hhigh : (∑ i, ∑ j, Q i j) / ρ ^ 5 ≤ min 1 b * Y := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ η ^ 2 * min 1 b := hQs
      _ = _ := by rw [← hρY]; ring
  -- the sup bound
  set δ := g * (3 * (c1 * η / ρ))
  have hMs : ∀ i j x, |M x i j| ≤ c1 * η / ρ := fun i j x => by
    set s := ρ ^ 4 / η
    have hs : 0 < s := by positivity
    obtain ⟨hi, hb'⟩ := integral_norm_le (hFc i j) (hF2 i j) (hF5 i j) hρ hs
    have h1 := (norm_le_integral_hat (hfc i j) (hf1 i j) hi x).trans hb'
    have h2 : P i j + Q i j / ρ ^ 5 ≤ (T * g ^ 2 + 1) * Y := by
      have a1 := (hsingle P hP0 i j).trans_eq hPW
      have a2 := div_le_div_of_nonneg_right (hsingle Q hQ0 i j) (pow_pos hρ 5).le
      have a3 : T * W ≤ T * (g ^ 2 * Y) := by gcongr
      have a4 : min 1 b * Y ≤ 1 * Y := by gcongr; exact min_le_left _ _
      linarith
    have h3 : ‖f i j x‖ = |M x i j| := by simp [f]
    rw [← h3]
    refine h1.trans ?_
    calc (s * (P i j + Q i j / ρ ^ 5) + s⁻¹ * (ρ ^ 3 * c0)) / 2
        ≤ (s * ((T * g ^ 2 + 1) * Y) + s⁻¹ * (ρ ^ 3 * c0)) / 2 := by gcongr
      _ = c1 * η / ρ := by
          have hYρ : Y = η ^ 2 / ρ ^ 5 := by rw [← hρY]; field_simp
          rw [hYρ]
          simp only [s, c1]
          field_simp
  have hδ : 0 ≤ δ := by positivity
  have hHb : ∀ x, frobSq (H x) ≤ δ ^ 2 := fun x => by
    refine (hcmp fun i j => (hent i j x).1).trans ?_
    calc g ^ 2 * frobSq (M x)
        ≤ g ^ 2 * ∑ _i : Fin 3, ∑ _j : Fin 3, (c1 * η / ρ) ^ 2 := by
          unfold frobSq
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => ?_) (by positivity)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMs i j x) 2
      _ = δ ^ 2 := by simp [δ]; ring
  have hmid : ∑ i, ∑ j, ∫ κ in {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}, ‖hat (f i j) κ‖ ^ 2 ≤
      min 1 b * Y + C * ρ ^ 5 * Y ^ 2 :=
    hhf ρ hρ.le H δ (fun i j => (hHe i j).measurable) hH.zero_off hHb hδ (by
    calc C * ρ ^ 2 * δ ^ 2 = 9 * C * g ^ 2 * c1 ^ 2 * η ^ 2 := by
          simp only [δ]; field_simp; ring
      _ ≤ 1 := hηs) hH.symm N s hss hN hH.correctors
  have hsum : T * W ≤ (∑ i, ∑ j, ∫ κ in Metric.closedBall (0 : R3) K, ‖hat (f i j) κ‖ ^ 2) +
      (∑ i, ∑ j, ∫ κ in {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}, ‖hat (f i j) κ‖ ^ 2) +
        (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
    rw [← hPW]
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      integral_split_three (hF2 i j) (hF5 i j) hρ
  have hmid' : C * ρ ^ 5 * Y ^ 2 ≤ b * Y := by
    calc C * ρ ^ 5 * Y ^ 2 = C * (ρ ^ 5 * Y) * Y := by ring
      _ = C * η ^ 2 * Y := by rw [hρY]
      _ ≤ b * Y := by gcongr
  have hmin : min 1 b * Y ≤ b * Y := by gcongr; exact min_le_right _ _
  have h4 : 4 * (b * Y) ≤ T * W := by
    calc 4 * (b * Y) ≤ 4 * (b * (g ^ 2 * W)) := by gcongr
      _ = T * W := by simp only [b]; field_simp
  linarith

end MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D
