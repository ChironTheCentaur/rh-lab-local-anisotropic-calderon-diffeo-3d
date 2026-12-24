/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WienerCGO3D
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A lattice shift with a symbol bound that grows with the frequency (`AH79B` rung 6)

`exists_shift_growth` (**capstone**): for `θ > 0` there is `c > 0` such that for every pair
`σ ⊥ τ` with `|σ| = |τ| > 0` some shift `t ∈ [0,1)³` satisfies
`c √|σ| ≤ |sym θ σ τ κ|` for every `κ ∈ ℤ³ + t`, where `sym` is the symbol of `Δ + 2(σ + iτ)·∇`.

The bad set `{|2θ σ·κ| < δ, |θ²|κ|² + 2θ τ·κ| < δ}` lies in a slab of width `δ/(θ|σ|)` over an
annulus of area `2πδ/θ²`, so its volume is at most `2πδ²/(θ³|σ|)`, which is below one for
`δ = c √|σ|`. The rung 5 lemma `exists_shift` bounds the volume by a function of `δ` alone and gives
a constant lower bound only.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.WienerCGO3D (sym le_norm_sym)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The area of the annulus `| |v|² - m | < d` is at most `2πd`. -/
theorem volume_annulus_le (m : ℝ) {d : ℝ} (hd : 0 < d) :
    volume {v : EuclideanSpace ℝ (Fin 2) | |‖v‖ ^ 2 - m| < d} ≤ ENNReal.ofReal (2 * π * d) := by
  rcases lt_or_ge (m + d) 0 with h0 | h0
  · refine (measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty).trans_le zero_le
    rw [mem_ofPred_eq, abs_lt] at hv
    have := hv.2
    nlinarith [sq_nonneg ‖v‖]
  have hsub : {v : EuclideanSpace ℝ (Fin 2) | |‖v‖ ^ 2 - m| < d} ⊆
      Metric.closedBall 0 √(m + d) \ Metric.ball 0 √(m - d) := fun v hv => by
    rw [mem_ofPred_eq] at hv
    have hv' := abs_lt.1 hv
    constructor
    · rw [mem_closedBall_zero_iff]; exact Real.le_sqrt_of_sq_le (by linarith [hv'.2])
    · rw [mem_ball_zero_iff, not_lt]
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, by linarith [hv'.1]⟩
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff ((Metric.ball_subset_ball (Real.sqrt_le_sqrt (by linarith))).trans
    Metric.ball_subset_closedBall) Metric.isOpen_ball.measurableSet.nullMeasurableSet
    Metric.isBounded_ball.measure_lt_top.ne, EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_ball_fin_two, tsub_le_iff_right,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt h0, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : m - d ≤ √(m - d) ^ 2 := by
    rcases le_total (m - d) 0 with h | h
    · exact h.trans (sq_nonneg _)
    · rw [Real.sq_sqrt h]
  nlinarith [Real.pi_pos]

/-- The bad set in coordinates lies in a slab over an annulus. -/
theorem volume_shell_le_sharp (a w : ℝ) {d : ℝ} (hd : 0 < d) :
    volume {y : Fin 3 → ℝ | |y 0| < w ∧ |y 0 ^ 2 + (y 1 + a) ^ 2 + y 2 ^ 2 - a ^ 2| < d} ≤
      ENNReal.ofReal (2 * w * (2 * π * d)) := by
  set B := {y : Fin 3 → ℝ | |y 0| < w ∧ |y 0 ^ 2 + (y 1 + a) ^ 2 + y 2 ^ 2 - a ^ 2| < d}
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter (s₁ := {y : Fin 3 → ℝ | |y 0| < _})
      (s₂ := {y : Fin 3 → ℝ | |_| < _}) ?_ ?_
    · exact measurableSet_lt (measurable_pi_apply 0).abs measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hE : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have h1 : volume B = volume (E.symm ⁻¹' B) :=
    (hE.symm.measure_preimage hBm.nullMeasurableSet).symm
  have hm' : MeasurableSet (E.symm ⁻¹' B) := E.symm.measurable hBm
  have hy : ∀ (u : ℝ) (v : Fin 2 → ℝ), E.symm (u, v) 0 = u ∧ E.symm (u, v) 1 = v 0 ∧
      E.symm (u, v) 2 = v 1 := fun u v => ⟨rfl, rfl, rfl⟩
  have hslice : ∀ u : ℝ, volume (Prod.mk u ⁻¹' (E.symm ⁻¹' B)) ≤
      (Ioo (-w) w).indicator (fun _ => ENNReal.ofReal (2 * π * d)) u := by
    intro u
    by_cases hu : u ∈ Ioo (-w) w
    · rw [indicator_of_mem hu]
      set T := {v : EuclideanSpace ℝ (Fin 2) | |‖v‖ ^ 2 - (a ^ 2 - u ^ 2)| < d} with hT
      have hTm : MeasurableSet T :=
        (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 2) => |‖v‖ ^ 2 - (a ^ 2 - u ^ 2)|)
          (by fun_prop) continuous_const).measurableSet
      have hG : MeasurePreserving
          (fun v : Fin 2 → ℝ => (WithLp.toLp 2 (v + ![a, 0]) : EuclideanSpace ℝ (Fin 2)))
          volume volume :=
        (PiLp.volume_preserving_toLp (Fin 2)).comp (measurePreserving_add_right volume ![a, 0])
      refine (measure_mono fun v hv => ?_).trans
        ((hG.measure_preimage hTm.nullMeasurableSet).trans_le (volume_annulus_le _ hd))
      obtain ⟨-, h⟩ := hv
      obtain ⟨e0, e1, e2⟩ := hy u v
      rw [e0, e1, e2] at h
      rw [mem_preimage, hT, mem_ofPred_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero, Real.norm_eq_abs, sq_abs]
      convert h using 2; ring
    · rw [indicator_of_notMem hu]
      refine le_of_eq (measure_mono_null (t := ∅) (fun v hv => hu ?_) measure_empty)
      have h0 := hv.1
      rw [(hy u v).1] at h0
      exact abs_lt.1 h0
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply hm']
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The volume of the bad set is at most `2πc²/(θ³n)`. -/
theorem volume_Bad_le_sharp {θ c n : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hn : 0 < n) {σ τ : R3}
    (hσ : ‖σ‖ = n) (hτ : ‖τ‖ = n) (hστ : ⟪σ, τ⟫_ℝ = 0) :
    volume (Bad θ c σ τ) ≤ ENNReal.ofReal (2 * (c / (2 * θ * n)) * (2 * π * (c / θ ^ 2))) := by
  -- an orthonormal basis starting with `σ/n, τ/n`
  let v : Fin 3 → R3 := ![n⁻¹ • σ, n⁻¹ • τ, 0]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict v) := by
    have h0 : ‖v 0‖ = 1 := by simp [v, norm_smul, hσ, abs_of_pos hn, hn.ne']
    have h1 : ‖v 1‖ = 1 := by simp [v, norm_smul, hτ, abs_of_pos hn, hn.ne']
    have h01 : ⟪v 0, v 1⟫_ℝ = 0 := by simp [v, inner_smul_left, inner_smul_right, hστ]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact h0
      · exact h1
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · exact h01
      · change ⟪v 1, v 0⟫_ℝ = 0
        rw [real_inner_comm]; exact h01
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = n⁻¹ • σ := hb 0 (by simp)
  have hb1 : b 1 = n⁻¹ • τ := hb 1 (by simp)
  have hσ' : σ = n • b 0 := by rw [hb0, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hτ' : τ = n • b 1 := by rw [hb1, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set B := {y : Fin 3 → ℝ | |y 0| < c / (2 * θ * n) ∧
    |y 0 ^ 2 + (y 1 + n / θ) ^ 2 + y 2 ^ 2 - (n / θ) ^ 2| < c / θ ^ 2}
  let F : R3 → (Fin 3 → ℝ) := fun κ => (b.repr κ).ofLp
  have hF : MeasurePreserving F volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
  have hsub : Bad θ c σ τ ⊆ F ⁻¹' B := by
    intro κ hκ
    obtain ⟨h1, h2⟩ := hκ
    have e0 : F κ 0 = ⟪b 0, κ⟫_ℝ := b.repr_apply_apply κ 0
    have e1 : F κ 1 = ⟪b 1, κ⟫_ℝ := b.repr_apply_apply κ 1
    have hN : ‖κ‖ ^ 2 = F κ 0 ^ 2 + F κ 1 ^ 2 + F κ 2 ^ 2 := by
      rw [← b.repr.norm_map κ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [F]
    rw [hτ', inner_smul_left, ← e1, hN] at h1
    rw [hσ', inner_smul_left, ← e0] at h2
    simp only [conj_trivial] at h1 h2
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      have : |2 * θ * (n * F κ 0)| = |F κ 0| * (2 * θ * n) := by
        rw [show 2 * θ * (n * F κ 0) = F κ 0 * (2 * θ * n) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * θ * n)]
      rwa [this] at h2
    · rw [lt_div_iff₀ (by positivity)]
      have : θ ^ 2 * (F κ 0 ^ 2 + F κ 1 ^ 2 + F κ 2 ^ 2) + 2 * θ * (n * F κ 1) =
          (F κ 0 ^ 2 + (F κ 1 + n / θ) ^ 2 + F κ 2 ^ 2 - (n / θ) ^ 2) * θ ^ 2 := by
        field_simp; ring
      rwa [this, abs_mul, abs_of_pos (by positivity : 0 < θ ^ 2)] at h1
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter (s₁ := {y : Fin 3 → ℝ | |y 0| < _})
      (s₂ := {y : Fin 3 → ℝ | |_| < _}) ?_ ?_
    · exact measurableSet_lt (measurable_pi_apply 0).abs measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  calc volume (Bad θ c σ τ) ≤ volume (F ⁻¹' B) := measure_mono hsub
    _ = volume B := hF.measure_preimage hBm.nullMeasurableSet
    _ ≤ _ := volume_shell_le_sharp (n / θ) _ (by positivity)

/-- **The shift lemma with growth.** -/
theorem exists_shift_growth {θ : ℝ} (hθ : 0 < θ) : ∃ c : ℝ, 0 < c ∧
    ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → 0 < ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ t : Fin 3 → ℝ, (∀ i, t i ∈ Ico (0 : ℝ) 1) ∧ ∀ k : Fin 3 → ℤ,
        c * √‖σ‖ ≤ ‖sym θ σ τ (lat k t)‖ := by
  set c : ℝ := √(θ ^ 3 / (4 * π)) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = θ ^ 3 / (4 * π) := Real.sq_sqrt (by positivity)
  refine ⟨c, hc0, fun σ τ hστn hn hort => ?_⟩
  set n := ‖σ‖
  have hd : 0 < c * √n := mul_pos hc0 (Real.sqrt_pos.2 hn)
  have hvol : volume (Bad θ (c * √n) σ τ) < 1 := by
    refine (volume_Bad_le_sharp hθ hd hn rfl hστn.symm hort).trans_lt ?_
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (lt_of_eq_of_lt (b := (1 / 2 : ℝ)) ?_
      (by norm_num))
    have e : 2 * (c * √n / (2 * θ * n)) * (2 * π * (c * √n / θ ^ 2)) =
        c ^ 2 * √n ^ 2 * (2 * π) / (θ ^ 3 * n) := by field_simp
    rw [e, hc2, Real.sq_sqrt hn.le]
    have := Real.pi_pos
    field_simp; norm_num
  let G : (Fin 3 → ℝ) → R3 := fun y => WithLp.toLp 2 y
  have hG : MeasurePreserving G volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hBm := (isOpen_Bad θ (c * √n) σ τ).measurableSet
  obtain ⟨t, ht, hk⟩ := exists_shift_of_volume_lt_one (B := G ⁻¹' Bad θ (c * √n) σ τ)
    (hG.measurable hBm) (by rwa [hG.measure_preimage hBm.nullMeasurableSet])
  refine ⟨t, ht, fun k => le_norm_sym ?_⟩
  have h : lat k t ∉ Bad θ (c * √n) σ τ := hk k
  by_contra hcon
  push Not at hcon
  exact h hcon

end MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D
