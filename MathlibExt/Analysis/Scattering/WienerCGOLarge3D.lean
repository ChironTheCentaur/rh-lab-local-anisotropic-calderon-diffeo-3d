/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D

/-!
# Large-frequency exponential solutions for a potential of any size (`AH79B` rung 6)

Let `Q = ser θ 0 q` with `wn q < ∞` (no smallness).

* `exists_large_solver`: for every null vector `ζ = σ + iτ` with `|σ|` large there is a shift `t`
  such that `Δψ + 2ζ·∇ψ - Qψ = ser θ t b` is solvable for every source `b` with `wn b < ∞`, with
  `ψ = ser θ t a` and `wn a ≤ K |σ|^{-1/2} wn b`.
* `exists_cgo_large` (**capstone**): with `θ ℓ < π`, for every `δ > 0` and every null `ζ` with `|σ|`
  large there is `ψ` with `Δψ + 2ζ·∇ψ = Q(1 + ψ)` on `|xᵢ| ≤ ℓ` and `|ψ|, |∂ᵢψ|, |∂ⱼ∂ᵢψ| ≤ δ`
  everywhere. Rung 5's `exists_cgo` holds for all frequencies `|σ| ≥ r` but needs `wn q` small.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.WienerCGOLarge3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ## Uniform bounds of a lattice series and its derivatives -/

theorem hasSum_wt_mul {a : K3 → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : wn a ≤ ENNReal.ofReal M) :
    Summable (fun k => wt k * ‖a k‖) ∧ ∑' k, wt k * ‖a k‖ ≤ M := by
  have h0 : ∀ k, 0 ≤ wt k * ‖a k‖ := fun k => mul_nonneg (wt_pos k).le (norm_nonneg _)
  have e : wn a = ∑' k, ENNReal.ofReal (wt k * ‖a k‖) := tsum_congr fun k => by
    rw [ENNReal.ofReal_mul (wt_pos k).le, ofReal_norm]
  have hs : Summable fun k => wt k * ‖a k‖ := by
    have h := ENNReal.summable_toReal (e ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha)
    exact h.congr fun k => ENNReal.toReal_ofReal (h0 k)
  refine ⟨hs, ?_⟩
  rw [e, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.ofReal_le_ofReal_iff hM] at ha
  exact ha

theorem norm_ser_le {b : K3 → ℂ} {f : K3 → ℝ} (hf : Summable f) (h : ∀ k, ‖b k‖ ≤ f k)
    (θ : ℝ) (t : Fin 3 → ℝ) (x : R3) : ‖ser θ t b x‖ ≤ ∑' k, f k :=
  tsum_of_norm_bounded hf.hasSum fun k => by rw [norm_mul, norm_ex, mul_one]; exact h k

/-- **Uniform `C²` bound of a lattice series by its weighted Wiener norm.** -/
theorem ser_C2_bound {θ : ℝ} (hθ : 0 < θ) {a : K3 → ℂ} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (ha : wn a ≤ ENNReal.ofReal M) (x : R3) :
    ‖ser θ t a x‖ ≤ (1 + 3 * θ) ^ 2 * M ∧
      (∀ i, ‖fderiv ℝ (ser θ t a) x 𝐞(i)‖ ≤ (1 + 3 * θ) ^ 2 * M) ∧
      ∀ i j, ‖fderiv ℝ (fun y => fderiv ℝ (ser θ t a) y 𝐞(i)) x 𝐞(j)‖ ≤ (1 + 3 * θ) ^ 2 * M := by
  obtain ⟨hs, hle⟩ := hasSum_wt_mul hM ha
  obtain ⟨s0, s1, s2⟩ := summable_of_wn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha) ht
  have hw : ∀ k : K3, 1 ≤ w1 k := one_le_w1
  have hdc : ∀ (v : R3) (b : K3 → ℂ) k, ‖dco θ t v b k‖ ≤ θ * ‖v‖ * (‖b k‖ * ‖lat k t‖) :=
    fun v b k => by have := norm_dco_le θ t v b k; rwa [abs_of_pos hθ] at this
  have h1 : ∀ i k, ‖dco θ t 𝐞(i) a k‖ ≤ θ * (‖a k‖ * ‖lat k t‖) := fun i k => by
    simpa using hdc 𝐞(i) a k
  have h2 : ∀ i j k, ‖dco θ t 𝐞(j) (dco θ t 𝐞(i) a) k‖ ≤ θ ^ 2 * (‖a k‖ * ‖lat k t‖ ^ 2) :=
    fun i j k => by
      have h := hdc 𝐞(j) (dco θ t 𝐞(i) a) k
      rw [PiLp.norm_single, norm_one, mul_one] at h
      refine h.trans ?_
      calc θ * (‖dco θ t 𝐞(i) a k‖ * ‖lat k t‖)
          ≤ θ * (θ * (‖a k‖ * ‖lat k t‖) * ‖lat k t‖) := by gcongr; exact h1 i k
        _ = _ := by ring
  have g1 : ∀ k, ‖a k‖ * ‖lat k t‖ ≤ 3 * (wt k * ‖a k‖) := fun k => by
    have hl := norm_lat_le (k := k) ht
    have hp : w1 k ≤ wt k := by rw [wt_eq]; exact le_self_pow₀ (hw k) (by norm_num)
    calc ‖a k‖ * ‖lat k t‖ ≤ ‖a k‖ * (3 * wt k) := by gcongr; linarith
      _ = _ := by ring
  have g2 : ∀ k, ‖a k‖ * ‖lat k t‖ ^ 2 ≤ 9 * (wt k * ‖a k‖) := fun k => by
    have hl := norm_lat_le (k := k) ht
    have hp : w1 k ^ 2 ≤ wt k := by rw [wt_eq]; exact pow_le_pow_right₀ (hw k) (by norm_num)
    calc ‖a k‖ * ‖lat k t‖ ^ 2 ≤ ‖a k‖ * (3 * w1 k) ^ 2 := by gcongr
      _ = ‖a k‖ * (9 * w1 k ^ 2) := by ring
      _ ≤ ‖a k‖ * (9 * wt k) := by gcongr
      _ = _ := by ring
  have key : ∀ (b : K3 → ℂ) (C : ℝ), 0 ≤ C → C ≤ (1 + 3 * θ) ^ 2 →
      (∀ k, ‖b k‖ ≤ C * (wt k * ‖a k‖)) → ‖ser θ t b x‖ ≤ (1 + 3 * θ) ^ 2 * M :=
    fun b C hC0 hC hb => by
      refine (norm_ser_le (hs.mul_left C) hb θ t x).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul hC hle (tsum_nonneg fun k => mul_nonneg (wt_pos k).le (norm_nonneg _))
        (by positivity)
  have e1 : ∀ i, (fun y => fderiv ℝ (ser θ t a) y 𝐞(i)) = ser θ t (dco θ t 𝐞(i) a) := fun i =>
    funext fun y => fderiv_ser_apply s0 s1 y 𝐞(i)
  refine ⟨key a 1 zero_le_one (by nlinarith) fun k => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_wt k)
  · rw [fderiv_ser_apply s0 s1]
    refine key _ (θ * 3) (by positivity) (by nlinarith) fun k => (h1 i k).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (g1 k) hθ.le
  · have t0 : Summable fun k => ‖dco θ t 𝐞(i) a k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h1 i) (s1.mul_left _)
    have t1 : Summable fun k => ‖dco θ t 𝐞(i) a k‖ * ‖lat k t‖ := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (s2.mul_left θ)
      calc ‖dco θ t 𝐞(i) a k‖ * ‖lat k t‖ ≤ θ * (‖a k‖ * ‖lat k t‖) * ‖lat k t‖ :=
            mul_le_mul_of_nonneg_right (h1 i k) (norm_nonneg _)
        _ = _ := by ring
    rw [e1, fderiv_ser_apply t0 t1]
    refine key _ (θ ^ 2 * 9) (by positivity) (by nlinarith) fun k => (h2 i j k).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (g2 k) (by positivity)

/-! ## The solver -/

/-- **Solvability at large null frequencies, for a potential of any size.** -/
theorem exists_large_solver {θ : ℝ} (hθ : 0 < θ) : ∃ K : ℝ, 0 < K ∧ ∀ q : K3 → ℂ, wn q ≠ ⊤ →
    ∃ N : ℝ, 0 < N ∧ ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → N ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) ∧ ∀ b : K3 → ℂ, wn b ≠ ⊤ → ∃ a : K3 → ℂ,
        wn a ≤ ENNReal.ofReal (K / √‖σ‖) * wn b ∧ ContDiff ℝ 2 (ser θ t a) ∧
        ∀ x : R3, ∑ i, fderiv ℝ (fun y => fderiv ℝ (ser θ t a) y 𝐞(i)) x 𝐞(i) +
          2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ (ser θ t a) x 𝐞(i) =
            ser θ 0 q x * ser θ t a x + ser θ t b x := by
  obtain ⟨c, hc, hshift⟩ := exists_shift_growth hθ
  refine ⟨2 * c⁻¹, by positivity, fun q hq => ?_⟩
  set W : ℝ := (wn q).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hWq : wn q = ENNReal.ofReal W := (ENNReal.ofReal_toReal hq).symm
  refine ⟨(2 * W / c) ^ 2 + 1, by positivity, fun σ τ hστ hN hort => ?_⟩
  have hn : 0 < ‖σ‖ := lt_of_lt_of_le (by positivity) hN
  have hs : 0 < √‖σ‖ := Real.sqrt_pos.2 hn
  have hsW : 2 * W / c ≤ √‖σ‖ := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨t, ht, hsym⟩ := hshift σ τ hστ hn hort
  have ht1 : ∀ i, |t i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (ht i).1]; exact (ht i).2.le
  set c₀ : ℝ := c * √‖σ‖ with hc₀
  have hc₀p : 0 < c₀ := mul_pos hc hs
  have hsym0 : ∀ k, sym θ σ τ (lat k t) ≠ 0 := fun k =>
    norm_pos_iff.1 (hc₀p.trans_le (hsym k))
  refine ⟨t, ht1, fun b hb => ?_⟩
  set m : K3 → ℂ := fun k => (sym θ σ τ (lat k t))⁻¹ with hm
  have hmb : ∀ k, ‖m k‖ₑ ≤ ENNReal.ofReal c₀⁻¹ := fun k => by
    rw [← ofReal_norm, hm, norm_inv]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc₀p (hsym k))
  have hMq : ENNReal.ofReal c₀⁻¹ * wn q ≤ 2⁻¹ := by
    rw [hWq, ← ENNReal.ofReal_mul (by positivity),
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hc] at hsW
    rw [inv_mul_le_iff₀ hc₀p, hc₀]; linarith
  have hwb : wn (fun k => m k * b k) ≤ ENNReal.ofReal c₀⁻¹ * wn b := wn_mul_le hmb b
  obtain ⟨a, haw, hae⟩ := exists_solution hmb hq hMq
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hwb)
  have haw' : wn a ≤ ENNReal.ofReal (2 * c⁻¹ / √‖σ‖) * wn b := by
    have e : ENNReal.ofReal (2 * c⁻¹ / √‖σ‖) = 2 * ENNReal.ofReal c₀⁻¹ := by
      rw [show 2 * c⁻¹ / √‖σ‖ = 2 * c₀⁻¹ by rw [hc₀]; field_simp,
        ENNReal.ofReal_mul two_pos.le]
      simp
    rw [e, mul_assoc]
    exact haw.trans (mul_le_mul_right hwb 2)
  have hat : wn a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) haw'
  obtain ⟨ha, ha1, ha2⟩ := summable_of_wn hat ht1
  refine ⟨a, haw', contDiff_two_ser ha ha1 ha2, fun x => ?_⟩
  rw [op_ser ha ha1 ha2]
  have hqs := summable_norm_of_wn hq
  have hqa := summable_norm_of_wn (ne_top_of_le_ne_top (ENNReal.mul_ne_top hq hat)
    (wn_conv_le q a))
  have hbs := summable_norm_of_wn hb
  have e1 : (fun k => sym θ σ τ (lat k t) * a k) = fun k => conv q a k + b k := by
    funext k
    have h0 := hsym0 k
    calc sym θ σ τ (lat k t) * a k
        = sym θ σ τ (lat k t) * (m k * b k + m k * conv q a k) := by rw [← hae k]
      _ = sym θ σ τ (lat k t) * m k * (conv q a k + b k) := by ring
      _ = _ := by rw [hm]; simp only; rw [mul_inv_cancel₀ h0, one_mul]
  rw [e1, ← ser_conv hqs ha, ser, ser, ser,
    ← (summable_ser hqa θ t x).tsum_add (summable_ser hbs θ t x)]
  exact tsum_congr fun k => add_mul _ _ _

/-- The shifted expansion of `1`, with a finite weighted Wiener norm. -/
theorem exists_shifted_unit_wn {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → ∃ c : K3 → ℂ,
      wn c ≤ ENNReal.ofReal B ∧ ∀ x : R3, (∀ i, |x i| ≤ ℓ) → ser θ t c x = 1 := by
  obtain ⟨β, hβ0, hβs, hβ⟩ := exists_shifted_unit hθ h
  refine ⟨∑' k, wt k * β k, tsum_nonneg fun k => mul_nonneg (wt_pos k).le (hβ0 k),
    fun t ht => ?_⟩
  obtain ⟨c, hcβ, hc1⟩ := hβ t ht
  refine ⟨c, ?_, fun x hx => (hc1 x hx).tsum_eq⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (wt_pos k).le (hβ0 k)) hβs]
  refine _root_.tsum_le_tsum fun k => ?_
  rw [ENNReal.ofReal_mul (wt_pos k).le, ← ofReal_norm]
  gcongr; exact hcβ k

/-- **Exponential solutions with small `C²` remainder at large frequency.** -/
theorem exists_cgo_large {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) {q : K3 → ℂ} (hq : wn q ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℝ, 0 < N ∧ ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → N ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧
        (∀ x : R3, (∀ i, |x i| ≤ ℓ) →
          ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) +
            2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ ψ x 𝐞(i) =
              ser θ 0 q x * (1 + ψ x)) ∧
        ∀ x, ‖ψ x‖ ≤ δ ∧ (∀ i, ‖fderiv ℝ ψ x 𝐞(i)‖ ≤ δ) ∧
          ∀ i j, ‖fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(j)‖ ≤ δ := by
  obtain ⟨K, hK, hsol⟩ := exists_large_solver hθ
  obtain ⟨N, hN, hsol⟩ := hsol q hq
  obtain ⟨B, hB, hunit⟩ := exists_shifted_unit_wn hθ h
  set W : ℝ := (wn q).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hWq : wn q = ENNReal.ofReal W := (ENNReal.ofReal_toReal hq).symm
  set P : ℝ := (1 + 3 * θ) ^ 2 * (K * (W * B)) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨max N ((P / δ) ^ 2), lt_max_of_lt_left hN, fun σ τ hστ hNσ hort => ?_⟩
  have hn : 0 < ‖σ‖ := hN.trans_le ((le_max_left _ _).trans hNσ)
  have hs : 0 < √‖σ‖ := Real.sqrt_pos.2 hn
  have hPs : P / δ ≤ √‖σ‖ := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hNσ)
  obtain ⟨t, ht, hsol⟩ := hsol σ τ hστ ((le_max_left _ _).trans hNσ) hort
  obtain ⟨c, hcw, hc1⟩ := hunit t ht
  have hct : wn c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcw
  obtain ⟨a, haw, hC, heq⟩ := hsol (conv q c)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hq hct) (wn_conv_le q c))
  have haw' : wn a ≤ ENNReal.ofReal (K / √‖σ‖ * (W * B)) := by
    refine haw.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hW0, ← hWq]
    gcongr
    exact (wn_conv_le q c).trans (mul_le_mul_right hcw _)
  refine ⟨ser θ t a, hC, fun x hx => ?_, fun x => ?_⟩
  · rw [heq x, ser_conv (summable_norm_of_wn hq) (summable_norm_of_wn hct), hc1 x hx]; ring
  · have hb := ser_C2_bound hθ ht (by positivity) haw' x
    have hle : (1 + 3 * θ) ^ 2 * (K / √‖σ‖ * (W * B)) ≤ δ := by
      have e : (1 + 3 * θ) ^ 2 * (K / √‖σ‖ * (W * B)) = P / √‖σ‖ := by rw [hP]; ring
      rw [e, div_le_iff₀ hs]
      rwa [div_le_iff₀ hδ, mul_comm] at hPs
    exact ⟨hb.1.trans hle, fun i => (hb.2.1 i).trans hle, fun i j => (hb.2.2 i j).trans hle⟩

end MathlibExt.Analysis.Scattering.WienerCGOLarge3D
