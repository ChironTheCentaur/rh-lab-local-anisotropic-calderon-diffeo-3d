/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D

/-!
# Exponential solutions with a frequency-independent Fourier majorant (`AH79B` rung 5)

`wn a = Σ_k wt(k) |a_k|` is a weighted Wiener norm on coefficient families over `ℤ³`, and
`ser θ t a x = Σ_k a_k e^{iθ(k+t)·x}`.

`exists_cgo` (**capstone**): let `θ ℓ < π` and `r > 0`. There are `ε₀ > 0` and a summable
`D : ℤ³ → [0,∞)` such that for every potential `Q = ser θ 0 q` with `wn q ≤ ε ≤ ε₀` and every null
vector `ζ = σ + iτ` (`|σ| = |τ| ≥ r`, `σ ⊥ τ`) there is a `C²` function `ψ` with
`Δψ + 2 ζ·∇ψ = Q (1 + ψ)` on the box `|xᵢ| ≤ ℓ`; on the box `ψ` and each `∂ᵢψ` are given by
**unshifted** lattice series whose coefficients are at most `ε D(k)`. Hence `e^{ζ·x}(1 + ψ)`
solves `Δv = Q v` there. The majorant `D` does not depend on `ζ`; this is what the `L²` bound of the
Fourier defect needs, and what `L²` or `H^s` remainder bounds do not give directly.

Proof: the shift lemma bounds the symbol below on `ℤ³ + t`; the right side `Q` is written on the
shifted lattice by `exists_shifted_unit`; the coefficient equation is solved by a Neumann series in
the weighted Wiener algebra; finally `e^{iθ t·x}` is expanded on the unshifted lattice.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.WienerCGO3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-! ## The weighted Wiener algebra -/

/-- `Σ_k wt(k) |a_k|`. -/
def wn (a : K3 → ℂ) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (wt k) * ‖a k‖ₑ

/-- Discrete convolution. -/
def conv (q a : K3 → ℂ) (k : K3) : ℂ := ∑' j, q (k - j) * a j

theorem one_le_ofReal_wt (k : K3) : 1 ≤ ENNReal.ofReal (wt k) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_wt k)

theorem eNorm_le_wn (a : K3 → ℂ) (k : K3) : ENNReal.ofReal (wt k) * ‖a k‖ₑ ≤ wn a :=
  le_tsum (fun k => ENNReal.ofReal (wt k) * ‖a k‖ₑ) k

theorem tsum_eNorm_le_wn (a : K3 → ℂ) : ∑' k, ‖a k‖ₑ ≤ wn a :=
  _root_.tsum_le_tsum fun k => le_mul_of_one_le_left (zero_le) (one_le_ofReal_wt k)

theorem summable_norm_of_wn {a : K3 → ℂ} (ha : wn a ≠ ⊤) : Summable fun k => ‖a k‖ :=
  tsum_eNorm_ne_top_iff_summable_norm.1 (ne_top_of_le_ne_top ha (tsum_eNorm_le_wn a))

theorem norm_le_of_wn {a : K3 → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : wn a ≤ ENNReal.ofReal M) (k : K3) :
    ‖a k‖ ≤ M * (wt k)⁻¹ := by
  have h := (eNorm_le_wn a k).trans ha
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (wt_pos k).le, ENNReal.ofReal_le_ofReal_iff hM] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (wt_pos k), mul_comm]
  exact h

theorem wn_conv_le (q a : K3 → ℂ) : wn (conv q a) ≤ wn q * wn a := by
  have h1 : ∀ k, ENNReal.ofReal (wt k) * ‖conv q a k‖ₑ ≤
      ∑' j, (ENNReal.ofReal (wt (k - j)) * ‖q (k - j)‖ₑ) * (ENNReal.ofReal (wt j) * ‖a j‖ₑ) := by
    intro k
    refine (mul_le_mul_right (eNorm_tsum_le_tsum_eNorm) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun j => ?_
    have hw : ENNReal.ofReal (wt k) ≤ ENNReal.ofReal (wt (k - j)) * ENNReal.ofReal (wt j) := by
      rw [← ENNReal.ofReal_mul (wt_pos _).le]
      have := wt_add_le (k - j) j
      rw [sub_add_cancel] at this
      exact ENNReal.ofReal_le_ofReal this
    rw [eNorm_mul]
    calc ENNReal.ofReal (wt k) * (‖q (k - j)‖ₑ * ‖a j‖ₑ)
        ≤ ENNReal.ofReal (wt (k - j)) * ENNReal.ofReal (wt j) * (‖q (k - j)‖ₑ * ‖a j‖ₑ) :=
          mul_le_mul_left hw _
      _ = _ := by ring
  calc wn (conv q a) ≤ ∑' k, ∑' j, (ENNReal.ofReal (wt (k - j)) * ‖q (k - j)‖ₑ) *
        (ENNReal.ofReal (wt j) * ‖a j‖ₑ) := _root_.tsum_le_tsum h1
    _ = ∑' j, ∑' k, (ENNReal.ofReal (wt (k - j)) * ‖q (k - j)‖ₑ) *
        (ENNReal.ofReal (wt j) * ‖a j‖ₑ) := _root_.tsum_comm
    _ = ∑' j, wn q * (ENNReal.ofReal (wt j) * ‖a j‖ₑ) := by
        congr 1; funext j
        rw [ENNReal.tsum_mul_right]
        congr 1
        exact (Equiv.subRight j).tsum_eq fun k => ENNReal.ofReal (wt k) * ‖q k‖ₑ
    _ = wn q * wn a := ENNReal.tsum_mul_left

theorem wn_mul_le {m : K3 → ℂ} {M : ℝ≥0∞} (hm : ∀ k, ‖m k‖ₑ ≤ M) (a : K3 → ℂ) :
    wn (fun k => m k * a k) ≤ M * wn a := by
  rw [wn, wn, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun k => ?_
  rw [eNorm_mul]
  calc ENNReal.ofReal (wt k) * (‖m k‖ₑ * ‖a k‖ₑ) ≤ ENNReal.ofReal (wt k) * (M * ‖a k‖ₑ) := by
        gcongr; exact hm k
    _ = _ := by ring

/-! ## The Neumann series -/

/-- Iterates `s₀ = b`, `sₙ₊₁ = m (q * sₙ)`. -/
def iter (q m b : K3 → ℂ) : ℕ → K3 → ℂ
  | 0 => b
  | n + 1 => fun k => m k * conv q (iter q m b n) k

theorem exists_solution {q m b : K3 → ℂ} {M : ℝ≥0∞} (hm : ∀ k, ‖m k‖ₑ ≤ M)
    (hq : wn q ≠ ⊤) (hMq : M * wn q ≤ 2⁻¹) (hb : wn b ≠ ⊤) :
    ∃ a : K3 → ℂ, wn a ≤ 2 * wn b ∧ ∀ k, a k = b k + m k * conv q a k := by
  set s := iter q m b with hs
  have hW : ∀ n, wn (s n) ≤ 2⁻¹ ^ n * wn b := fun n => by
    induction n with
    | zero => simp [hs, iter]
    | succ n ih =>
      calc wn (s (n + 1)) ≤ M * wn (conv q (s n)) := wn_mul_le hm _
        _ ≤ M * (wn q * wn (s n)) := mul_le_mul_right (wn_conv_le _ _) _
        _ = M * wn q * wn (s n) := (mul_assoc _ _ _).symm
        _ ≤ 2⁻¹ * (2⁻¹ ^ n * wn b) := mul_le_mul' hMq ih
        _ = _ := by rw [pow_succ]; ring
  have hWs : ∑' n, wn (s n) ≤ 2 * wn b := by
    refine (_root_.tsum_le_tsum hW).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hWt : ∑' n, wn (s n) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hb) hWs
  have hsum : ∑' j, ∑' n, ‖s n j‖ₑ ≠ ⊤ := by
    rw [_root_.tsum_comm]
    exact ne_top_of_le_ne_top hWt (_root_.tsum_le_tsum fun n => tsum_eNorm_le_wn _)
  have hsj : ∀ j, Summable fun n => s n j := fun j =>
    Summable.of_eNorm (_root_.ne_top_of_tsum_ne_top hsum j)
  refine ⟨fun k => ∑' n, s n k, ?_, fun k => ?_⟩
  · refine le_trans ?_ hWs
    calc wn (fun k => ∑' n, s n k) ≤ ∑' k, ∑' n, ENNReal.ofReal (wt k) * ‖s n k‖ₑ :=
          _root_.tsum_le_tsum fun k => by
            rw [ENNReal.tsum_mul_left]
            exact mul_le_mul_right eNorm_tsum_le_tsum_eNorm _
      _ = _ := _root_.tsum_comm
  · have hprod : Summable (Function.uncurry fun (n : ℕ) (j : K3) => q (k - j) * s n j) := by
      refine Summable.of_eNorm ?_
      rw [_root_.tsum_prod', _root_.tsum_comm]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hq hsum) ?_
      rw [← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun j => ?_
      rw [← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun n => ?_
      simp only [Function.uncurry]
      rw [eNorm_mul]
      exact mul_le_mul_left ((le_tsum (fun j => ‖q j‖ₑ) (k - j)).trans
        (tsum_eNorm_le_wn q)) _
    have hconv : conv q (fun j => ∑' n, s n j) k = ∑' n, conv q (s n) k := by
      simp only [conv]
      rw [← hprod.tsum_comm]
      exact tsum_congr fun j => tsum_mul_left.symm
    have h0 := (hsj k).tsum_eq_zero_add
    rw [hconv, ← tsum_mul_left]
    exact h0

/-! ## Series -/

/-- `Σ_k a_k e^{iθ(k+t)·x}`. -/
def ser (θ : ℝ) (t : Fin 3 → ℝ) (a : K3 → ℂ) (x : R3) : ℂ := ∑' k, a k * ex θ (lat k t) x

theorem summable_ser {a : K3 → ℂ} (ha : Summable fun k => ‖a k‖) (θ : ℝ) (t : Fin 3 → ℝ) (x : R3) :
    Summable fun k => a k * ex θ (lat k t) x :=
  Summable.of_norm_bounded ha fun k => by rw [norm_mul, norm_ex, mul_one]

theorem lat_add (k l : K3) (t s : Fin 3 → ℝ) : lat (k + l) (t + s) = lat k t + lat l s := by
  ext i
  simp only [lat_apply, Pi.add_apply, Int.cast_add, PiLp.add_apply]
  ring

/-- Multiplication of series is convolution of coefficients. -/
theorem ser_conv {q a : K3 → ℂ} (hq : Summable fun k => ‖q k‖) (ha : Summable fun k => ‖a k‖)
    (θ : ℝ) (t : Fin 3 → ℝ) (x : R3) : ser θ t (conv q a) x = ser θ 0 q x * ser θ t a x := by
  have hF : Summable fun p : K3 × K3 => q p.1 * ex θ (lat p.1 0) x * (a p.2 * ex θ (lat p.2 t) x) :=
    summable_mul_of_summable_norm (summable_ser hq θ 0 x).norm (summable_ser ha θ t x).norm
  let E : K3 × K3 ≃ K3 × K3 :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hG : Summable fun p : K3 × K3 => q (p.1 - p.2) * a p.2 * ex θ (lat p.1 t) x := by
    refine (E.summable_iff.2 hF).congr fun p => ?_
    have : lat p.1 t = lat (p.1 - p.2) 0 + lat p.2 t := by
      rw [← lat_add]; simp
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk]
    rw [this, ex_add]; ring
  rw [ser, ser, ser, tsum_mul_tsum_of_summable_norm (summable_ser hq θ 0 x).norm
    (summable_ser ha θ t x).norm, ← E.tsum_eq]
  have hc : ∀ k, conv q a k * ex θ (lat k t) x = ∑' j, q (k - j) * a j * ex θ (lat k t) x :=
    fun k => tsum_mul_right.symm
  rw [tsum_congr hc, ← hG.tsum_prod]
  refine tsum_congr fun p => ?_
  have : lat p.1 t = lat (p.1 - p.2) 0 + lat p.2 t := by
    rw [← lat_add]; simp
  simp only [E, Equiv.coe_fn_mk]
  rw [this, ex_add]; ring

/-! ## Derivatives of series -/

/-- The derivative of `ex` as a real-linear map. -/
def dex (θ : ℝ) (κ x : R3) : R3 →L[ℝ] ℂ :=
  (ex θ κ x * (θ * Complex.I)) • (Complex.ofRealCLM.comp (innerSL ℝ κ))

theorem hasFDerivAt_ex (θ : ℝ) (κ x : R3) : HasFDerivAt (ex θ κ) (dex θ κ x) x := by
  have h1 : HasFDerivAt (fun x : R3 => ⟪κ, x⟫_ℝ) (innerSL ℝ κ) x := (innerSL ℝ κ).hasFDerivAt
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul ((θ : ℂ) * Complex.I)
  have h3 := h2.cexp
  have e : (fun y : R3 => Complex.exp ((θ : ℂ) * Complex.I *
      (⇑Complex.ofRealCLM ∘ fun x => ⟪κ, x⟫_ℝ) y)) = ex θ κ := by
    funext y
    simp only [ex, Function.comp_apply, Complex.ofRealCLM_apply]
    congr 1; push_cast; ring
  rw [e] at h3
  refine h3.congr_fderiv ?_
  have e' := congrFun e x
  rw [e', smul_smul, dex]

theorem dex_apply (θ : ℝ) (κ x v : R3) :
    dex θ κ x v = ex θ κ x * (θ * Complex.I * (⟪κ, v⟫_ℝ : ℂ)) := by
  simp only [dex, _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem norm_dex_le (θ : ℝ) (κ x : R3) : ‖dex θ κ x‖ ≤ |θ| * ‖κ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dex_apply, norm_mul, norm_ex, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm κ v) (abs_nonneg _)

/-- **Termwise differentiation.** -/
theorem hasFDerivAt_ser {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖)
    (ha1 : Summable fun k => ‖a k‖ * ‖lat k t‖) (x : R3) :
    HasFDerivAt (ser θ t a) (∑' k, a k • dex θ (lat k t) x) x := by
  refine hasFDerivAt_tsum (u := fun k => |θ| * (‖a k‖ * ‖lat k t‖)) (ha1.mul_left _)
    (fun k y => (hasFDerivAt_ex θ (lat k t) y).const_mul (a k)) (fun k y => ?_)
    (summable_ser ha θ t 0) x
  rw [norm_smul]
  calc ‖a k‖ * ‖dex θ (lat k t) y‖ ≤ ‖a k‖ * (|θ| * ‖lat k t‖) :=
        mul_le_mul_of_nonneg_left (norm_dex_le _ _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Coefficients of the derivative in direction `v`. -/
def dco (θ : ℝ) (t : Fin 3 → ℝ) (v : R3) (a : K3 → ℂ) (k : K3) : ℂ :=
  a k * (θ * Complex.I * (⟪lat k t, v⟫_ℝ : ℂ))

theorem fderiv_ser_apply {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖)
    (ha1 : Summable fun k => ‖a k‖ * ‖lat k t‖) (x v : R3) :
    fderiv ℝ (ser θ t a) x v = ser θ t (dco θ t v a) x := by
  rw [(hasFDerivAt_ser ha ha1 x).fderiv]
  have hs : Summable fun k => a k • dex θ (lat k t) x := by
    refine Summable.of_norm_bounded (ha1.mul_left |θ|) fun k => ?_
    rw [norm_smul]
    calc ‖a k‖ * ‖dex θ (lat k t) x‖ ≤ ‖a k‖ * (|θ| * ‖lat k t‖) :=
          mul_le_mul_of_nonneg_left (norm_dex_le _ _ _) (norm_nonneg _)
      _ = _ := by ring
  have h := ((ContinuousLinearMap.apply ℝ ℂ v).hasSum hs.hasSum).tsum_eq
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [← h, ser]
  refine tsum_congr fun k => ?_
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [dex_apply, dco]; ring

theorem norm_dco_le (θ : ℝ) (t : Fin 3 → ℝ) (v : R3) (a : K3 → ℂ) (k : K3) :
    ‖dco θ t v a k‖ ≤ |θ| * ‖v‖ * (‖a k‖ * ‖lat k t‖) := by
  rw [dco, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real]
  calc ‖a k‖ * (‖θ‖ * ‖⟪lat k t, v⟫_ℝ‖) ≤ ‖a k‖ * (‖θ‖ * (‖lat k t‖ * ‖v‖)) := by
        gcongr; exact norm_inner_le_norm _ _
    _ = _ := by rw [Real.norm_eq_abs]; ring

theorem continuous_ser {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖) :
    Continuous (ser θ t a) := by
  refine continuous_tsum (fun k => ?_) ha fun k x => by rw [norm_mul, norm_ex, mul_one]
  unfold ex
  fun_prop

theorem contDiff_one_ser {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖)
    (ha1 : Summable fun k => ‖a k‖ * ‖lat k t‖) : ContDiff ℝ 1 (ser θ t a) := by
  have h := (contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := 0) (f := ser θ t a)).2
    ⟨fun x => (hasFDerivAt_ser ha ha1 x).differentiableAt, fun h => by simp at h, fun v => ?_⟩
  · simpa using h
  · have : (fun x => fderiv ℝ (ser θ t a) x v) = ser θ t (dco θ t v a) :=
      funext fun x => fderiv_ser_apply ha ha1 x v
    rw [this]
    refine contDiff_zero.2 (continuous_ser ?_)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dco_le θ t v a)
      (ha1.mul_left _)

theorem contDiff_two_ser {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖)
    (ha1 : Summable fun k => ‖a k‖ * ‖lat k t‖) (ha2 : Summable fun k => ‖a k‖ * ‖lat k t‖ ^ 2) :
    ContDiff ℝ 2 (ser θ t a) := by
  have h := (contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := 1) (f := ser θ t a)).2
    ⟨fun x => (hasFDerivAt_ser ha ha1 x).differentiableAt, fun h => by simp at h, fun v => ?_⟩
  · have e : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    rwa [e] at h
  · have : (fun x => fderiv ℝ (ser θ t a) x v) = ser θ t (dco θ t v a) :=
      funext fun x => fderiv_ser_apply ha ha1 x v
    rw [this]
    refine contDiff_one_ser ?_ ?_
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dco_le θ t v a)
        (ha1.mul_left _)
    · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (ha2.mul_left (|θ| * ‖v‖))
      calc ‖dco θ t v a k‖ * ‖lat k t‖ ≤ |θ| * ‖v‖ * (‖a k‖ * ‖lat k t‖) * ‖lat k t‖ :=
            mul_le_mul_of_nonneg_right (norm_dco_le θ t v a k) (norm_nonneg _)
        _ = _ := by ring

/-! ## Weights and shifted lattice points -/

/-- `∏ᵢ (1 + |kᵢ|)`. -/
def w1 (k : K3) : ℝ := ∏ i, (1 + |(k i : ℝ)|)

theorem wt_eq (k : K3) : wt k = w1 k ^ 3 := by rw [wt, w1, Finset.prod_pow]

theorem one_le_w1 (k : K3) : 1 ≤ w1 k :=
  Finset.one_le_prod₀ fun i _ => by linarith [abs_nonneg (k i : ℝ)]

theorem abs_lat_le {k : K3} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (i : Fin 3) :
    |lat k t i| ≤ w1 k := by
  have h1 : |lat k t i| ≤ 1 + |(k i : ℝ)| := by
    rw [lat_apply]; linarith [abs_add_le (k i : ℝ) (t i), ht i]
  refine h1.trans ?_
  have := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun j => if j = i then 1 + |(k i : ℝ)| else 1)
    (g := fun j => 1 + |(k j : ℝ)|) (fun j _ => by split_ifs <;> positivity) (fun j _ => by
      split_ifs with h
      · rw [h]
      · linarith [abs_nonneg (k j : ℝ)])
  simpa [w1] using this

theorem norm_lat_le {k : K3} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ‖lat k t‖ ≤ 3 * w1 k := by
  have h : lat k t = ∑ i, lat k t i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (lat k t)]
    simp
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ w1 k)).trans
    (le_of_eq (by simp)))
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  exact abs_lat_le ht i

theorem summable_of_wn {a : K3 → ℂ} (ha : wn a ≠ ⊤) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    (Summable fun k => ‖a k‖) ∧ (Summable fun k => ‖a k‖ * ‖lat k t‖) ∧
      Summable fun k => ‖a k‖ * ‖lat k t‖ ^ 2 := by
  have hw : Summable fun k => wt k * ‖a k‖ := by
    have h : ∑' k, ‖((wt k : ℝ) : ℂ) * a k‖ₑ ≠ ⊤ := by
      refine ne_of_eq_of_ne (tsum_congr fun k => ?_) ha
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (wt_pos k).le]
    refine (tsum_eNorm_ne_top_iff_summable_norm.1 h).congr fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos k).le]
  have h1 : ∀ k, 1 ≤ w1 k := one_le_w1
  refine ⟨summable_norm_of_wn ha, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hw.mul_left 3)
    calc ‖a k‖ * ‖lat k t‖ ≤ ‖a k‖ * (3 * w1 k ^ 3) := by
          gcongr
          exact (norm_lat_le ht).trans (by gcongr; exact le_self_pow₀ (h1 k) (by norm_num))
      _ = _ := by rw [wt_eq]; ring
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hw.mul_left 9)
    calc ‖a k‖ * ‖lat k t‖ ^ 2 ≤ ‖a k‖ * (9 * w1 k ^ 3) := by
          gcongr
          calc ‖lat k t‖ ^ 2 ≤ (3 * w1 k) ^ 2 := by gcongr; exact norm_lat_le ht
            _ = 9 * w1 k ^ 2 := by ring
            _ ≤ 9 * w1 k ^ 3 := by
              gcongr
              · exact h1 k
              · norm_num
      _ = _ := by rw [wt_eq]; ring

/-! ## Absorbing the shift -/

theorem w1_pos (k : K3) : 0 < w1 k := one_pos.trans_le (one_le_w1 k)

/-- `∏ᵢ (1 + |kᵢ|)⁻²` is summable. -/
theorem summable_w1_inv_sq : Summable fun k : K3 => (w1 k ^ 2)⁻¹ := by
  refine (summable_prod_three (f := fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹)
    summable_inv_sq).congr fun k => ?_
  rw [w1, ← Finset.prod_pow, Finset.prod_inv_distrib]

/-- Real convolution of two summable nonnegative families is summable. -/
theorem summable_real_conv {f g : K3 → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Summable f) (hg : Summable g) :
    (∀ k, Summable fun j => f (k - j) * g j) ∧ Summable fun k => ∑' j, f (k - j) * g j := by
  have hF : Summable fun p : K3 × K3 => f p.1 * g p.2 := hf.mul_of_nonneg hg hf0 hg0
  let E : K3 × K3 ≃ K3 × K3 :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hG : Summable fun p : K3 × K3 => f (p.1 - p.2) * g p.2 := E.summable_iff.2 hF
  exact ⟨fun k => hG.prod_factor k, hG.prod⟩

/-- A shifted series is, on the box, an unshifted one: multiply by `1 = Σ cₖ e^{iθ(k-t)·x}`. -/
theorem hasSum_unshift {θ : ℝ} {t : Fin 3 → ℝ} {a c : K3 → ℂ} (ha : Summable fun k => ‖a k‖)
    (hc : Summable fun k => ‖c k‖) {x : R3}
    (h1 : HasSum (fun k => c k * ex θ (lat k (-t)) x) 1) :
    HasSum (fun k => conv c a k * ex θ (lat k 0) x) (ser θ t a x) := by
  have hF : Summable fun p : K3 × K3 =>
      c p.1 * ex θ (lat p.1 (-t)) x * (a p.2 * ex θ (lat p.2 t) x) :=
    summable_mul_of_summable_norm (summable_ser hc θ (-t) x).norm (summable_ser ha θ t x).norm
  let E : K3 × K3 ≃ K3 × K3 :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hl : ∀ p : K3 × K3, lat p.1 0 = lat (p.1 - p.2) (-t) + lat p.2 t := fun p => by
    rw [← lat_add]; simp
  have hG : HasSum (fun p : K3 × K3 => c (p.1 - p.2) * a p.2 * ex θ (lat p.1 0) x)
      (1 * ser θ t a x) := by
    have h2 := h1.mul (summable_ser ha θ t x).hasSum hF
    refine ((E.hasSum_iff).2 h2).congr_fun fun p => ?_
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk]
    rw [hl p, ex_add]; ring
  rw [one_mul] at hG
  refine (hG.prod_fiberwise fun k => (hG.summable.prod_factor k).hasSum).congr_fun fun k => ?_
  simp only [conv]
  rw [tsum_mul_right]

/-! ## The symbol -/

/-- The symbol of `Δ + 2ζ·∇` on `e^{iθκ·x}`, `ζ = σ + iτ`. -/
def sym (θ : ℝ) (σ τ κ : R3) : ℂ :=
  ((-(θ ^ 2 * ‖κ‖ ^ 2 + 2 * θ * ⟪τ, κ⟫_ℝ) : ℝ) : ℂ) + ((2 * θ * ⟪σ, κ⟫_ℝ : ℝ) : ℂ) * Complex.I

theorem le_norm_sym {θ c : ℝ} {σ τ κ : R3}
    (h : c ≤ |θ ^ 2 * ‖κ‖ ^ 2 + 2 * θ * ⟪τ, κ⟫_ℝ| ∨ c ≤ |2 * θ * ⟪σ, κ⟫_ℝ|) :
    c ≤ ‖sym θ σ τ κ‖ := by
  have hre : (sym θ σ τ κ).re = -(θ ^ 2 * ‖κ‖ ^ 2 + 2 * θ * ⟪τ, κ⟫_ℝ) := by
    rw [sym, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have him : (sym θ σ τ κ).im = 2 * θ * ⟪σ, κ⟫_ℝ := by
    rw [sym, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  rcases h with h | h
  · refine h.trans ?_
    rw [← abs_neg, ← hre]; exact Complex.abs_re_le_norm _
  · refine h.trans ?_
    rw [← him]; exact Complex.abs_im_le_norm _

/-- The unit vectors. -/
local notation "𝐞" i:max => (EuclideanSpace.single (i : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

theorem inner_single' (κ : R3) (i : Fin 3) : ⟪κ, 𝐞 i⟫_ℝ = κ i := by
  simp [EuclideanSpace.inner_single_right]

theorem sum_sym (θ : ℝ) (σ τ κ : R3) :
    ∑ i, (θ * Complex.I * (κ i : ℂ)) * (θ * Complex.I * (κ i : ℂ)) +
      2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * (θ * Complex.I * (κ i : ℂ)) = sym θ σ τ κ := by
  have h1 : ‖κ‖ ^ 2 = κ 0 * κ 0 + κ 1 * κ 1 + κ 2 * κ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq]
  have h2 : ∀ v : R3, ⟪v, κ⟫_ℝ = v 0 * κ 0 + v 1 * κ 1 + v 2 * κ 2 := fun v => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [sym, h1, h2, h2]
  simp only [Fin.sum_univ_three]
  push_cast
  linear_combination (θ ^ 2 * ((κ 0 : ℂ) * κ 0 + κ 1 * κ 1 + κ 2 * κ 2) +
    2 * θ * ((τ 0 : ℂ) * κ 0 + τ 1 * κ 1 + τ 2 * κ 2)) * Complex.I_sq

/-- **The operator acts through the symbol.** -/
theorem op_ser {a : K3 → ℂ} {θ : ℝ} {t : Fin 3 → ℝ} (ha : Summable fun k => ‖a k‖)
    (ha1 : Summable fun k => ‖a k‖ * ‖lat k t‖) (ha2 : Summable fun k => ‖a k‖ * ‖lat k t‖ ^ 2)
    (σ τ x : R3) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (ser θ t a) y (𝐞 i)) x (𝐞 i) +
      2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ (ser θ t a) x (𝐞 i) =
      ser θ t (fun k => sym θ σ τ (lat k t) * a k) x := by
  have hd : ∀ v, Summable fun k => ‖dco θ t v a k‖ := fun v =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dco_le θ t v a) (ha1.mul_left _)
  have hd1 : ∀ v, Summable fun k => ‖dco θ t v a k‖ * ‖lat k t‖ := fun v => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (ha2.mul_left (|θ| * ‖v‖))
    calc ‖dco θ t v a k‖ * ‖lat k t‖ ≤ |θ| * ‖v‖ * (‖a k‖ * ‖lat k t‖) * ‖lat k t‖ :=
          mul_le_mul_of_nonneg_right (norm_dco_le θ t v a k) (norm_nonneg _)
      _ = _ := by ring
  have hdd : ∀ v, Summable fun k => ‖dco θ t v (dco θ t v a) k‖ := fun v =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dco_le θ t v _) ((hd1 v).mul_left _)
  have h1 : ∀ i, fderiv ℝ (fun y => fderiv ℝ (ser θ t a) y (𝐞 i)) x (𝐞 i) =
      ser θ t (dco θ t (𝐞 i) (dco θ t (𝐞 i) a)) x := fun i => by
    have : (fun y => fderiv ℝ (ser θ t a) y (𝐞 i)) = ser θ t (dco θ t (𝐞 i) a) :=
      funext fun y => fderiv_ser_apply ha ha1 y (𝐞 i)
    rw [this, fderiv_ser_apply (hd _) (hd1 _)]
  have h2 : ∀ i, fderiv ℝ (ser θ t a) x (𝐞 i) = ser θ t (dco θ t (𝐞 i) a) x :=
    fun i => fderiv_ser_apply ha ha1 x (𝐞 i)
  have s1 := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (summable_ser (hdd (𝐞 i)) θ t x).hasSum
  have s2 := (hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (summable_ser (hd (𝐞 i)) θ t x).hasSum.mul_left ((σ i : ℂ) + τ i * Complex.I)).mul_left 2
  simp only [h1, h2]
  refine ((s1.add s2).tsum_eq.symm.trans ?_)
  refine tsum_congr fun k => ?_
  beta_reduce
  rw [← sum_sym]
  simp only [dco, inner_single', Fin.sum_univ_three]
  ring

/-! ## The capstone -/

/-- **Exponential solutions with a frequency-independent majorant.** See the module docstring. -/
theorem exists_cgo {θ ℓ r : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ q : K3 → ℂ, wn q ≤ ENNReal.ofReal ε →
      ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → r ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧
        (∀ x : R3, (∀ i, |x i| ≤ ℓ) →
          ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)
            + 2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ ψ x (EuclideanSpace.single i 1)
            = ser θ 0 q x * (1 + ψ x)) ∧
        ∃ d : K3 → ℂ, ∃ d' : Fin 3 → K3 → ℂ,
          (∀ k, ‖d k‖ ≤ ε * D k) ∧ (∀ i k, ‖d' i k‖ ≤ ε * D k) ∧
          ∀ x : R3, (∀ i, |x i| ≤ ℓ) →
            HasSum (fun k => d k * ex θ (lat k 0) x) (ψ x) ∧
            ∀ i, HasSum (fun k => d' i k * ex θ (lat k 0) x)
              (fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
  obtain ⟨c₀, hc₀, hshift⟩ := exists_shift hθ hr
  obtain ⟨β, hβ0, hβs, hβ⟩ := exists_shifted_unit hθ h
  set B : ℝ := ∑' k, wt k * β k with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun k => mul_nonneg (wt_pos k).le (hβ0 k)
  have hβs' : Summable β := Summable.of_nonneg_of_le hβ0
    (fun k => le_mul_of_one_le_left (hβ0 k) (one_le_wt k)) hβs
  have hu0 : ∀ k : K3, 0 ≤ (w1 k ^ 2)⁻¹ := fun k => by have := w1_pos k; positivity
  obtain ⟨hD1, hD2⟩ := summable_real_conv hβ0 hu0 hβs' summable_w1_inv_sq
  set K : ℝ := 2 * (c₀⁻¹ * B) with hK
  have hK0 : 0 ≤ K := by positivity
  set A : ℝ := K * (1 + 3 * θ) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨c₀ / 2, by positivity, fun k => A * ∑' j, β (k - j) * (w1 j ^ 2)⁻¹,
    fun k => mul_nonneg hA0 (tsum_nonneg fun j => mul_nonneg (hβ0 _) (hu0 _)),
    hD2.mul_left A, fun ε hε hεε q hq σ τ hστ hrσ hort => ?_⟩
  obtain ⟨t, ht, hsym⟩ := hshift σ τ hστ hrσ hort
  have ht1 : ∀ i, |t i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (ht i).1]; exact (ht i).2.le
  have ht1' : ∀ i, |(-t) i| ≤ 1 := fun i => by rw [Pi.neg_apply, abs_neg]; exact ht1 i
  have hsymb : ∀ k, c₀ ≤ ‖sym θ σ τ (lat k t)‖ := fun k => le_norm_sym (hsym k)
  have hsym0 : ∀ k, sym θ σ τ (lat k t) ≠ 0 := fun k =>
    norm_pos_iff.1 (hc₀.trans_le (hsymb k))
  -- the unit on the lattice shifted by `t`, and by `-t`
  obtain ⟨c, hcβ, hc1⟩ := hβ t ht1
  obtain ⟨c', hcβ', hc1'⟩ := hβ (-t) ht1'
  have hwc : wn c ≤ ENNReal.ofReal B := by
    rw [hB, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (wt_pos k).le (hβ0 k)) hβs]
    refine _root_.tsum_le_tsum fun k => ?_
    simp only
    rw [ENNReal.ofReal_mul (wt_pos k).le, ← ofReal_norm]
    gcongr; exact hcβ k
  have hcs : Summable fun k => ‖c k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcβ hβs'
  have hcs' : Summable fun k => ‖c' k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcβ' hβs'
  have hqt : wn q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
  have hqs := summable_norm_of_wn hqt
  -- the Neumann series
  set m : K3 → ℂ := fun k => (sym θ σ τ (lat k t))⁻¹ with hm
  have hmb : ∀ k, ‖m k‖ₑ ≤ ENNReal.ofReal c₀⁻¹ := fun k => by
    rw [← ofReal_norm, hm, norm_inv]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc₀ (hsymb k))
  have hMq : ENNReal.ofReal c₀⁻¹ * wn q ≤ 2⁻¹ := by
    calc ENNReal.ofReal c₀⁻¹ * wn q ≤ ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal (c₀ / 2) := by
          gcongr; exact hq.trans (ENNReal.ofReal_le_ofReal hεε)
      _ = ENNReal.ofReal (2⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hwb : wn (fun k => m k * conv q c k) ≤ ENNReal.ofReal (c₀⁻¹ * (ε * B)) := by
    refine (wn_mul_le hmb _).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε]
    gcongr
    exact (wn_conv_le _ _).trans (mul_le_mul' hq hwc)
  obtain ⟨a, haw, hae⟩ := exists_solution hmb hqt hMq
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwb)
  have haw' : wn a ≤ ENNReal.ofReal (ε * K) := by
    refine haw.trans ((mul_le_mul_right hwb 2).trans (le_of_eq ?_))
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]
    congr 1; rw [hK]; ring
  have hat : wn a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top haw'
  obtain ⟨ha, ha1, ha2⟩ := summable_of_wn hat ht1
  have hεK : 0 ≤ ε * K := by positivity
  have hak : ∀ k, ‖a k‖ ≤ ε * K * (wt k)⁻¹ := norm_le_of_wn hεK haw'
  have hle : ∀ k, (wt k)⁻¹ ≤ (w1 k ^ 2)⁻¹ := fun k => by
    rw [wt_eq]
    exact inv_anti₀ (pow_pos (w1_pos k) 2) (pow_le_pow_right₀ (one_le_w1 k) (by norm_num))
  have ha' : ∀ k, ‖a k‖ ≤ ε * A * (w1 k ^ 2)⁻¹ := fun k => by
    refine (hak k).trans ?_
    have : ε * K ≤ ε * A := by
      rw [hA]; nlinarith [mul_nonneg hεK hθ.le]
    exact mul_le_mul this (hle k) (inv_nonneg.2 (wt_pos k).le) (by positivity)
  have hd' : ∀ i k, ‖dco θ t (EuclideanSpace.single i 1) a k‖ ≤ ε * A * (w1 k ^ 2)⁻¹ :=
    fun i k => by
    have hw := w1_pos k
    refine (norm_dco_le θ t _ a k).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, abs_of_pos hθ]
    calc θ * (‖a k‖ * ‖lat k t‖) ≤ θ * (ε * K * (wt k)⁻¹ * (3 * w1 k)) := by
          have := (norm_nonneg _).trans (hak k)
          gcongr
          · exact hak k
          · exact norm_lat_le ht1
      _ = ε * K * (3 * θ) * (w1 k ^ 2)⁻¹ := by rw [wt_eq]; field_simp
      _ ≤ ε * A * (w1 k ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (hu0 k)
          rw [hA]; nlinarith
  -- the majorant of a convolution with `c'`
  have hmaj : ∀ b : K3 → ℂ, (∀ k, ‖b k‖ ≤ ε * A * (w1 k ^ 2)⁻¹) →
      ∀ k, ‖conv c' b k‖ ≤ ε * (A * ∑' j, β (k - j) * (w1 j ^ 2)⁻¹) := by
    intro b hb k
    have hle : ∀ j, ‖c' (k - j) * b j‖ ≤ ε * A * (β (k - j) * (w1 j ^ 2)⁻¹) := fun j => by
      rw [norm_mul]
      calc ‖c' (k - j)‖ * ‖b j‖ ≤ β (k - j) * (ε * A * (w1 j ^ 2)⁻¹) :=
            mul_le_mul (hcβ' _) (hb j) (norm_nonneg _) (hβ0 _)
        _ = _ := by ring
    have := tsum_of_norm_bounded ((hD1 k).hasSum.mul_left (ε * A)) hle
    rw [conv, ← mul_assoc]; exact this
  refine ⟨ser θ t a, contDiff_two_ser ha ha1 ha2, fun x hx => ?_, conv c' a,
    fun i => conv c' (dco θ t (EuclideanSpace.single i 1) a), hmaj a ha',
    fun i => hmaj _ (hd' i), fun x hx => ⟨hasSum_unshift ha hcs' (hc1' x hx), fun i => ?_⟩⟩
  · rw [op_ser ha ha1 ha2]
    have hqa := summable_norm_of_wn (ne_top_of_le_ne_top (ENNReal.mul_ne_top hqt hat)
      (wn_conv_le q a))
    have hqc := summable_norm_of_wn (ne_top_of_le_ne_top (ENNReal.mul_ne_top hqt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwc)) (wn_conv_le q c))
    have e1 : (fun k => sym θ σ τ (lat k t) * a k) = fun k => conv q c k + conv q a k := by
      funext k
      have h0 := hsym0 k
      calc sym θ σ τ (lat k t) * a k
          = sym θ σ τ (lat k t) * (m k * conv q c k + m k * conv q a k) := by rw [← hae k]
        _ = sym θ σ τ (lat k t) * m k * (conv q c k + conv q a k) := by ring
        _ = _ := by rw [hm]; simp only; rw [mul_inv_cancel₀ h0, one_mul]
    have e2 : ser θ t (fun k => conv q c k + conv q a k) x =
        ser θ t (conv q c) x + ser θ t (conv q a) x := by
      rw [ser, ser, ser, ← (summable_ser hqc θ t x).tsum_add (summable_ser hqa θ t x)]
      exact tsum_congr fun k => add_mul _ _ _
    have e3 : ser θ t c x = 1 := (hc1 x hx).tsum_eq
    rw [e1, e2, ser_conv hqs hcs, ser_conv hqs ha, e3]; ring
  · rw [fderiv_ser_apply ha ha1]
    refine hasSum_unshift ?_ hcs' (hc1' x hx)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_dco_le θ t _ a)
      (ha1.mul_left _)

end MathlibExt.Analysis.Scattering.WienerCGO3D
