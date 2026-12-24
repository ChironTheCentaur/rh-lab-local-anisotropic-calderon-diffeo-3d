/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicPairing3D
public import MathlibExt.Analysis.Scattering.NearConstantVanishing3D

/-!
# The pairing of two exponential solutions at an isotropic background

Let `ζ + η = iκ` with `ζ`, `η` null of size `τ`, and let `M = γ⁻² H`. Pairing the exponential
solutions for `ζ` and `η` gives `η · M̂(κ) ζ` up to two errors. The amplitudes of the solutions are
not constant; they are lattice series on the cube, so this error is a sum of values of `M̂` at the
frequencies `κ + θ k`, with weights `ε E k` that do not depend on `κ`. The corrector contributes a
term quadratic in `H`.

## Main results

* `Maj`: lattice series on a set with a given majorant, closed under sums and products.
* `exists_solutions`: exponential solutions with the size of their correctors.
* `exists_pairing_bound`: the estimate of `η · M̂(κ) ζ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff InnerProductSpace

namespace MathlibExt.Analysis.Scattering.IsotropicAmplitude3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicExponentials3D
open MathlibExt.Analysis.Scattering.IsotropicPairing3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Lattice series with a majorant -/

/-- On `S` the function `f` is a lattice series with coefficients at most `D`. -/
def Maj (θ : ℝ) (S : Set R3) (D : K3 → ℝ) (f : R3 → ℂ) : Prop :=
  ∃ d : K3 → ℂ, (∀ k, ‖d k‖ ≤ D k) ∧ ∀ x ∈ S, HasSum (fun k => d k * ex θ (lat k 0) x) (f x)

/-- The majorant of a product. -/
def cv (D D' : K3 → ℝ) (k : K3) : ℝ := ∑' j, D (k - j) * D' j

section Maj

variable {θ : ℝ} {S : Set R3} {D D' : K3 → ℝ} {f f' : R3 → ℂ}

theorem Maj.mono (h : Maj θ S D f) (hD : ∀ k, D k ≤ D' k) : Maj θ S D' f := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, fun k => (h1 k).trans (hD k), h2⟩

theorem Maj.congr (h : Maj θ S D f) (hf : ∀ x ∈ S, f x = f' x) : Maj θ S D f' := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1, fun x hx => by rw [← hf x hx]; exact h2 x hx⟩

theorem Maj.add (h : Maj θ S D f) (h' : Maj θ S D' f') :
    Maj θ S (fun k => D k + D' k) fun x => f x + f' x := by
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨d', h1', h2'⟩ := h'
  refine ⟨fun k => d k + d' k, fun k => (norm_add_le _ _).trans (add_le_add (h1 k) (h1' k)),
    fun x hx => ?_⟩
  simpa only [add_mul] using (h2 x hx).add (h2' x hx)

theorem Maj.const_mul (h : Maj θ S D f) (c : ℂ) :
    Maj θ S (fun k => ‖c‖ * D k) fun x => c * f x := by
  obtain ⟨d, h1, h2⟩ := h
  refine ⟨fun k => c * d k, fun k => ?_, fun x hx => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 k) (norm_nonneg _)
  · simpa only [mul_assoc] using (h2 x hx).mul_left c

theorem Maj.nonneg (h : Maj θ S D f) (k : K3) : 0 ≤ D k := by
  obtain ⟨d, h1, _⟩ := h
  exact (norm_nonneg _).trans (h1 k)

theorem cv_nonneg (h : ∀ k, 0 ≤ D k) (h' : ∀ k, 0 ≤ D' k) (k : K3) : 0 ≤ cv D D' k :=
  tsum_nonneg fun _ => mul_nonneg (h _) (h' _)

theorem summable_cv (h : ∀ k, 0 ≤ D k) (h' : ∀ k, 0 ≤ D' k) (hs : Summable D) (hs' : Summable D') :
    Summable (cv D D') := (summable_real_conv h h' hs hs').2

theorem Maj.mul (h : Maj θ S D f) (h' : Maj θ S D' f') (hs : Summable D) (hs' : Summable D') :
    Maj θ S (cv D D') fun x => f x * f' x := by
  have h0 := h.nonneg
  have h0' := h'.nonneg
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨d', h1', h2'⟩ := h'
  have sd : Summable fun k => ‖d k‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hs
  have sd' : Summable fun k => ‖d' k‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1' hs'
  have hc := summable_real_conv h0 h0' hs hs'
  have hle : ∀ k, ‖conv d d' k‖ ≤ cv D D' k := fun k =>
    tsum_of_norm_bounded (hc.1 k).hasSum fun j => by
      rw [norm_mul]; exact mul_le_mul (h1 _) (h1' _) (norm_nonneg _) (h0 _)
  refine ⟨conv d d', hle, fun x hx => ?_⟩
  have sc : Summable fun k => ‖conv d d' k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hc.2
  have e := ser_conv sd sd' θ 0 x
  have e1 : ser θ 0 d x = f x := (h2 x hx).tsum_eq
  have e2 : ser θ 0 d' x = f' x := (h2' x hx).tsum_eq
  rw [e1, e2] at e
  change HasSum _ (f x * f' x)
  rw [← e]
  exact (summable_ser sc θ 0 x).hasSum

end Maj

/-- A smooth function is a lattice series on the cube. -/
theorem exists_maj_smooth {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧ Maj (1 / L) (bigBox L) D f := by
  have hθL : 1 / L * (L / 2) < Real.pi := by
    have : 1 / L * (L / 2) = 1 / 2 := by field_simp
    rw [this]; linarith [Real.pi_gt_three]
  obtain ⟨q, hq, h⟩ := exists_smooth_series (by positivity : 0 < 1 / L) hθL hf
  have hs := summable_norm_of_wn hq
  exact ⟨fun k => ‖q k‖, fun _ => norm_nonneg _, hs, q, fun _ => le_rfl, fun x hx => by
    rw [← h x hx]; exact (summable_ser hs _ 0 x).hasSum⟩

/-- `x ↦ e^{iκ·x} e^{iθ k·x}` is the exponential of the shifted frequency. -/
theorem ew_mul_ex (θ : ℝ) (κ y x : R3) :
    ew (cvec 0 (-κ)) x * ex θ y x = ew (cvec 0 (-(κ + θ • y))) x := by
  rw [ew_eq, ew_eq, ex, ← Complex.exp_add, inner_add_right, inner_smul_right, real_inner_comm x y]
  congr 1; push_cast; ring

/-- **Multiplication by a lattice series shifts the frequency.** -/
theorem norm_integral_maj_le {θ : ℝ} {S : Set R3} {D : K3 → ℝ} {f e : R3 → ℂ} (hf : Integrable f)
    (hfs : ∀ x, x ∉ S → f x = 0) (hs : Summable D) (h : Maj θ S D e) (κ : R3) :
    ‖∫ x, f x * ew (cvec 0 (-κ)) x * e x‖ ≤ ∑' k, D k * ‖hat f (κ + θ • lat k 0)‖ := by
  have h0 := h.nonneg
  obtain ⟨d, h1, h2⟩ := h
  have cw : ∀ z, Continuous (ew z) := fun z => (contDiff_ew z).continuous
  have hF : ∀ k, Integrable fun x => d k * (f x * ew (cvec 0 (-(κ + θ • lat k 0))) x) := fun k =>
    (hf.mul_bdd (c := 1) (cw _).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_ew_imag _ x).le)).const_mul _
  have hn : ∀ k x, ‖d k * (f x * ew (cvec 0 (-(κ + θ • lat k 0))) x)‖ = ‖d k‖ * ‖f x‖ :=
    fun k x => by rw [norm_mul, norm_mul, norm_ew_imag, mul_one]
  have sd : Summable fun k => ‖d k‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hs
  have hsum := hasSum_integral_of_summable_integral_norm hF (by
    simp only [hn, integral_const_mul]; exact sd.mul_right _)
  have e1 : ∀ x, ∑' k, d k * (f x * ew (cvec 0 (-(κ + θ • lat k 0))) x) =
      f x * ew (cvec 0 (-κ)) x * e x := fun x => by
    by_cases hx : x ∈ S
    · rw [← (h2 x hx).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [← ew_mul_ex]; ring
    · simp [hfs x hx]
  simp only [e1] at hsum
  have hb : ∀ k, ‖∫ x, d k * (f x * ew (cvec 0 (-(κ + θ • lat k 0))) x)‖ ≤
      D k * ‖hat f (κ + θ • lat k 0)‖ := fun k => by
    rw [integral_const_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h1 k) (norm_nonneg _)
  have hB : ∀ k, ‖hat f (κ + θ • lat k 0)‖ ≤ ∫ x, ‖f x‖ := fun k =>
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => by
      simp only [norm_mul, norm_ew_imag, mul_one]))
  have hS : Summable fun k => D k * ‖hat f (κ + θ • lat k 0)‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (h0 k) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (hB k) (h0 k)) (hs.mul_right _)
  rw [← hsum.tsum_eq]
  exact tsum_of_norm_bounded hS.hasSum hb

/-! ### The amplitudes -/

/-- The amplitude of an exponential solution is `ζ` up to `ε τ` times a fixed majorant. -/
theorem exists_amp_maj {L : ℝ} (hL : 0 < L) {D : K3 → ℝ} (hD0 : ∀ k, 0 ≤ D k) (hD : Summable D)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ E : K3 → ℝ, (∀ k, 0 ≤ E k) ∧ Summable E ∧ ∀ (ε τ : ℝ) (ζ : Fin 3 → ℂ) (ψ : R3 → ℂ),
      0 < ε → 1 ≤ τ → 1 ≤ ε * τ → (∀ i, ‖ζ i‖ ≤ 2 * τ) →
      Maj (1 / L) (bigBox L) (fun k => ε * D k) ψ →
      (∀ i, Maj (1 / L) (bigBox L) (fun k => ε * D k) fun x => fderiv ℝ ψ x (𝐞 i)) → ∀ i,
        Maj (1 / L) (bigBox L) (fun k => ε * E k) fun x => (amp γ ζ ψ i x - ζ i) / τ := by
  have clg : ∀ i, ContDiff ℝ ∞ (lg γ i) := fun i => ofRealCLM.contDiff.comp
    (((hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).div hγ
      fun x => (hpos x).ne')
  choose Λ hΛ0 hΛ hΛm using fun i => exists_maj_smooth hL (clg i)
  set Λ' : K3 → ℝ := fun k => ∑ i, Λ i k
  have hΛ0' : ∀ k, 0 ≤ Λ' k := fun k => Finset.sum_nonneg fun i _ => hΛ0 i k
  have hΛ' : Summable Λ' := summable_sum fun i _ => hΛ i
  have hΛm' : ∀ i, Maj (1 / L) (bigBox L) Λ' (lg γ i) := fun i => (hΛm i).mono fun k =>
    Finset.single_le_sum (f := fun i => Λ i k) (fun i _ => hΛ0 i k) (Finset.mem_univ i)
  refine ⟨fun k => 2 * D k + D k + (Λ' k + cv Λ' D k), fun k => ?_, ?_,
    fun ε τ ζ ψ hε hτ1 hετ hζ hψ hdψ i => ?_⟩
  · have := hD0 k; have := hΛ0' k; have := cv_nonneg hΛ0' hD0 k; positivity
  · exact ((hD.mul_left 2).add hD).add (hΛ'.add (summable_cv hΛ0' hD0 hΛ' hD))
  have hτ : 0 < τ := by linarith
  have hτi : ‖(τ : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hτ.le]; exact inv_le_one_of_one_le₀ hτ1
  have hτi' : ‖(τ : ℂ)⁻¹‖ ≤ ε := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hτ.le, inv_le_iff_one_le_mul₀ hτ]; exact hετ
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have a1 := (hψ.const_mul (ζ i * (τ : ℂ)⁻¹)).add ((hdψ i).const_mul (τ : ℂ)⁻¹)
  have a2 := ((hΛm' i).const_mul (-(τ : ℂ)⁻¹)).add
    (((hΛm' i).mul hψ hΛ' (hD.mul_left ε)).const_mul (-(τ : ℂ)⁻¹))
  refine ((a1.add a2).mono fun k => ?_).congr fun x _ => ?_
  · have e : cv Λ' (fun k => ε * D k) k = ε * cv Λ' D k := by
      simp only [cv, mul_left_comm _ ε, tsum_mul_left]
    have h1 : ‖ζ i * (τ : ℂ)⁻¹‖ ≤ 2 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hτ.le, ← div_eq_mul_inv,
        div_le_iff₀ hτ]
      exact hζ i
    have h2 := hD0 k
    have h3 := hΛ0' k
    have h4 := cv_nonneg hΛ0' hD0 k
    simp only [e, norm_neg]
    calc _ ≤ 2 * (ε * D k) + 1 * (ε * D k) + (ε * Λ' k + 1 * (ε * cv Λ' D k)) := by gcongr
      _ = _ := by ring
  · rw [amp]; field_simp; ring

/-- The product of two amplitudes is `ζ η` up to `ε τ²` times a fixed majorant. -/
theorem maj_product {θ : ℝ} {S : Set R3} {E : K3 → ℝ} (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E)
    {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) {z z' : ℂ} (hz : ‖z‖ ≤ 2 * τ)
    (hz' : ‖z'‖ ≤ 2 * τ) {a a' : R3 → ℂ} (h : Maj θ S (fun k => ε * E k) fun x => (a x - z) / τ)
    (h' : Maj θ S (fun k => ε * E k) fun x => (a' x - z') / τ) :
    Maj θ S (fun k => ε * (4 * E k + cv E E k)) fun x => (a x * a' x - z * z') / τ ^ 2 := by
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hd : ∀ {z : ℂ}, ‖z‖ ≤ 2 * τ → ‖z / τ‖ ≤ 2 := fun h => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hτ.le, div_le_iff₀ hτ]; exact h
  refine ((((h'.const_mul (z / τ)).add (h.const_mul (z' / τ))).add
    (h.mul h' (hE.mul_left ε) (hE.mul_left ε))).mono fun k => ?_).congr fun x _ => ?_
  · have e : cv (fun k => ε * E k) (fun k => ε * E k) k = ε * (ε * cv E E k) := by
      simp only [cv, ← tsum_mul_left]
      exact tsum_congr fun j => by ring
    have h2 := hE0 k
    have h4 := cv_nonneg hE0 hE0 k
    simp only [e]
    calc _ ≤ 2 * (ε * E k) + 2 * (ε * E k) + ε * (1 * cv E E k) := by
          gcongr
          · exact hd hz
          · exact hd hz'
      _ = _ := by ring
  · field_simp; ring

/-! ### Solutions with their correctors -/

/-- The exponential solutions, in the form used below. -/
theorem exists_solutions {R R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L) :
    ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧
    ∀ γ : R3 → ℝ, ContDiff ℝ ∞ γ → (∀ x, 0 < γ x) → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧ ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), τ₀ ≤ τ →
        ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧
          Maj (1 / L) (bigBox L) (fun k => ε * D k) ψ ∧
          (∀ i, Maj (1 / L) (bigBox L) (fun k => ε * D k) fun x => fderiv ℝ ψ x (𝐞 i)) ∧
          IsBackground γ R' (isoGrad γ (nullVec b τ) ψ) ∧
          (∀ x ∈ Metric.closedBall (0 : R3) R,
            ∑ i, ‖isoGrad γ (nullVec b τ) ψ i x * ew (nullVec b τ) x‖ ^ 2 ≤ C * τ ^ 2) ∧
          ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ),
            (∀ i j, Measurable fun x => H x i j) →
            (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
            0 ≤ δ → C * τ ^ 2 * δ ^ 2 ≤ 1 →
            IsCorrector γ H R R' (isoGrad γ (nullVec b τ) ψ) w g →
            ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤ C * τ ^ 4 * ∫ x, frobSq (H x) := by
  have hball := ball_subset_boxSetND hRL
  obtain ⟨D, hD0, hD, hexp⟩ := exists_exponentials (L := L) (by linarith)
  refine ⟨D, hD0, hD, fun γ hγ hpos => ?_⟩
  obtain ⟨M, hM, hexp⟩ := hexp γ hγ hpos
  obtain ⟨C, τ₁, hC, hτ₁, hest⟩ := exists_corrector_estimate hγ hpos hR
  refine ⟨4 * C * (M ^ 2 + 1) + M ^ 2, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨τ₂, hτ₂, hexp⟩ := hexp ε hε hε1
  refine ⟨max τ₁ τ₂, hτ₁.trans (le_max_left _ _), fun b τ hτ => ?_⟩
  obtain ⟨ψ, cψ, -, ⟨d, d', hd, hd', hs⟩, hsize, hweak⟩ := hexp b τ ((le_max_right _ _).trans hτ)
  have hin : ∀ x ∈ Metric.closedBall (0 : R3) R, x ∈ bigBox L := fun x hx =>
    mem_bigBox le_rfl (hball (Metric.closedBall_subset_ball hRR hx))
  have hback : IsBackground γ R' (isoGrad γ (nullVec b τ) ψ) :=
    fun φ hφ hφc hφs => hweak φ hφ hφc (hφs.trans hball)
  refine ⟨ψ, cψ, ⟨d, hd, fun x hx => (hs x hx).1⟩,
    fun i => ⟨d' i, hd' i, fun x hx => (hs x hx).2 i⟩,
    hback, fun x hx => (hsize x (hin x hx)).trans ?_,
    fun H δ w g hHm hHs hHb hδ hsmall h => ?_⟩
  · have : 0 ≤ 4 * C * (M ^ 2 + 1) * τ ^ 2 := by positivity
    linarith
  have cU : ∀ i, Continuous (isoGrad γ (nullVec b τ) ψ i) := fun i =>
    ((contDiff_isoSol (hγ.of_le (by simp)) hpos _ cψ).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  have hA : 0 ≤ ∫ x, frobSq (H x) := integral_nonneg fun x => by unfold frobSq; positivity
  have hs' : 4 * C * τ ^ 2 * δ ^ 2 ≤ 1 := by
    have : 0 ≤ (4 * C * M ^ 2 + M ^ 2) * τ ^ 2 * δ ^ 2 := by positivity
    linarith
  refine (hest b τ ((le_max_left _ _).trans hτ) H δ M (isoGrad γ (nullVec b τ) ψ) w g
    hHm hHs hHb hδ hs' cU (fun x hx => hsize x (hin x hx)) h.memLp h.memLp_grad h.zero_off
    h.grad_zero_off h.grad (isWeakDivFree_of_local hγ hR hRR hHm hHs hHb hδ cU h.memLp_grad
      h.grad_zero_off hback h.eqn)).1.trans (mul_le_mul_of_nonneg_right ?_ hA)
  have : 0 ≤ (4 * C + M ^ 2) * τ ^ 4 := by positivity
  linarith

/-! ### The pairing -/

/-- `γ⁻² H`. -/
def divSq (γ : R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => H x i j / γ x ^ 2

/-- The corrector term of the pairing is quadratic in `H`. -/
theorem corrector_term_le {R δ C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    {g V : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) {ζ η : Fin 3 → ℂ}
    (hn : ∀ x, ‖ew ζ x‖ * ‖ew η x‖ = 1)
    (hV : ∀ x ∈ Metric.closedBall (0 : R3) R, ∑ i, ‖V i x * ew η x‖ ^ 2 ≤ C * τ ^ 2)
    (hG : ∑ i, ∫ x, ‖g i x * ew ζ x‖ ^ 2 ≤ C * τ ^ 4 * ∫ x, frobSq (H x)) :
    ‖∫ x, ∑ i, fluxOf H 0 g i x * V i x‖ ≤ 2 * C * τ ^ 3 * ∫ x, frobSq (H x) := by
  set F := fun x => frobSq (H x)
  set G := fun x => ∑ i, ‖g i x * ew ζ x‖ ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by simp only [F, frobSq]; positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [G]; positivity
  have hDi : ∀ i, Integrable fun x => ‖g i x * ew ζ x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hg i) (hgs i) ζ).norm.integrable_sq
  have hFi : Integrable F := integrable_frobSq hHm hHs hHb
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => hDi i
  set s := 2 * C * τ ^ 3
  have hs : 0 < s := by positivity
  have hpt : ∀ x, ‖∑ i, fluxOf H 0 g i x * V i x‖ ≤
      1 / 2 * (s * F x + s⁻¹ * (2 * C * τ ^ 2) * G x) :=
    fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have hsq : ‖∑ i, fluxOf H 0 g i x * V i x‖ ^ 2 ≤ 2 * C * τ ^ 2 * (F x * G x) := by
        calc _ ≤ (∑ i, ‖fluxOf H 0 g i x * ew ζ x‖ * ‖V i x * ew η x‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun i _ => le_of_eq ?_)) 2
              rw [norm_mul, norm_mul, norm_mul]
              linear_combination (-(‖fluxOf H 0 g i x‖ * ‖V i x‖)) * hn x
          _ ≤ (∑ i, ‖fluxOf H 0 g i x * ew ζ x‖ ^ 2) * ∑ i, ‖V i x * ew η x‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (F x * (2 * G x)) * (C * τ ^ 2) := by
              refine mul_le_mul ?_ (hV x hx) (by positivity)
                (mul_nonneg (hF0 x) (mul_nonneg zero_le_two (hG0 x)))
              simpa [F, G] using sum_norm_sq_fluxOf_le H 0 g ζ x
          _ = _ := by ring
      refine le_of_sq_le_sq ?_ (by have := hF0 x; have := hG0 x; positivity)
      refine hsq.trans ?_
      have h5 : 2 * C * τ ^ 2 * (F x * G x) = (s * F x) * (s⁻¹ * (2 * C * τ ^ 2) * G x) := by
        field_simp
      rw [h5]
      nlinarith [sq_nonneg (s * F x - s⁻¹ * (2 * C * τ ^ 2) * G x)]
    · have : ∀ i, fluxOf H 0 g i x = 0 := fun i => by simp [fluxOf, hHs x hx]
      simp only [this, zero_mul, Finset.sum_const_zero, norm_zero]
      have := hF0 x; have := hG0 x; positivity
  refine (norm_integral_le_of_norm_le (((hFi.const_mul s).add
    (hGi.const_mul (s⁻¹ * (2 * C * τ ^ 2)))).const_mul (1 / 2)) (Eventually.of_forall hpt)).trans ?_
  have hIF : 0 ≤ ∫ x, F x := integral_nonneg hF0
  have hIG : ∫ x, G x ≤ C * τ ^ 4 * ∫ x, F x := by
    simp only [G]
    rw [integral_finsetSum _ fun i _ => hDi i]
    exact hG
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hFi.const_mul s) (hGi.const_mul _), integral_const_mul,
    integral_const_mul]
  have h6 : s⁻¹ * (2 * C * τ ^ 2) * ∫ x, G x ≤ s * ∫ x, F x := by
    calc _ ≤ s⁻¹ * (2 * C * τ ^ 2) * (C * τ ^ 4 * ∫ x, F x) := by gcongr
      _ = C * τ ^ 3 * ∫ x, F x := by simp only [s]; field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hIF
        simp only [s]; have : 0 ≤ C * τ ^ 3 := by positivity
        linarith
  linarith

theorem ez_mul_ez_eq {ζ η : Fin 3 → ℂ} {κ : R3} (h : ∀ j, ζ j + η j = (κ j : ℂ) * I) (x : R3) :
    ez ζ x * ez η x = ew (cvec 0 (-κ)) x := by
  rw [ez, ez, ew, ← Complex.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cvec, PiLp.zero_apply, PiLp.neg_apply, ofReal_zero, ofReal_neg]
  linear_combination (x j : ℂ) * h j

theorem norm_ew_mul_ew {ζ η : Fin 3 → ℂ} {κ : R3} (h : ∀ j, ζ j + η j = (κ j : ℂ) * I) (x : R3) :
    ‖ew ζ x‖ * ‖ew η x‖ = 1 := by
  have h1 : ‖ez ζ x‖ * ‖ez η x‖ = 1 := by rw [← norm_mul, ez_mul_ez_eq h, norm_ew_imag]
  have h2 : ‖ez ζ x‖ * ‖ew ζ x‖ = 1 := by rw [← norm_mul, ez_mul_ew, norm_one]
  have h3 : ‖ez η x‖ * ‖ew η x‖ = 1 := by rw [← norm_mul, ez_mul_ew, norm_one]
  linear_combination ‖ez η x‖ * ‖ew η x‖ * h2 + h3 - ‖ew ζ x‖ * ‖ew η x‖ * h1

/-- **The estimate of `η · M̂(κ) ζ`**, `M = γ⁻² H`, for null `ζ + η = iκ` of size `τ`. The weights
`E` and the constant `C` depend on `γ` and the balls only. -/
theorem exists_pairing_bound {R R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ (E : K3 → ℝ) (C : ℝ), (∀ k, 0 ≤ E k) ∧ Summable E ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧ ∀ (b b' : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) (κ : R3), τ₀ ≤ τ →
        (∀ j, nullVec b τ j + nullVec b' τ j = (κ j : ℂ) * I) →
        ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ), (∀ i j, Measurable fun x => H x i j) →
          (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
          0 ≤ δ → C * τ ^ 2 * δ ^ 2 ≤ 1 → HasCorrectors γ H R R' →
          ‖∑ i, ∑ j, nullVec b' τ i * hatH (divSq γ H) κ i j * nullVec b τ j‖ ≤
            ε * τ ^ 2 * (∑ i, ∑ j, ∑' k,
              E k * ‖hatH (divSq γ H) (κ + (1 / L) • lat k 0) i j‖) +
              C * τ ^ 3 * ∫ x, frobSq (H x) := by
  have hL : 0 < L := by linarith
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by simp)
  obtain ⟨D, hD0, hD, hsol⟩ := exists_solutions hR hRR hRL
  obtain ⟨C, hC, hsol⟩ := hsol γ hγ hpos
  obtain ⟨E₁, hE0, hE, hamp⟩ := exists_amp_maj hL hD0 hD hγ hpos
  set E : K3 → ℝ := fun k => 4 * E₁ k + cv E₁ E₁ k
  have hE0' : ∀ k, 0 ≤ E k := fun k => by
    have := hE0 k; have := cv_nonneg hE0 hE0 k; simp only [E]; positivity
  have hE' : Summable E := (hE.mul_left 4).add (summable_cv hE0 hE0 hE hE)
  refine ⟨E, 2 * C, hE0', hE', by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨τ₀, hτ₀, hsol⟩ := hsol ε hε hε1
  refine ⟨max τ₀ ε⁻¹, hτ₀.trans (le_max_left _ _), fun b b' τ κ hτ hsum H δ hHm hHs hHb hδ hsmall
    hcor => ?_⟩
  have hτ0 : τ₀ ≤ τ := (le_max_left _ _).trans hτ
  have hτ1 : 1 ≤ τ := hτ₀.trans hτ0
  have hτp : 0 < τ := by linarith
  have hετ : 1 ≤ ε * τ := by
    rw [← inv_le_iff_one_le_mul₀' hε]; exact (le_max_right _ _).trans hτ
  have hsm : C * τ ^ 2 * δ ^ 2 ≤ 1 := by
    have : 0 ≤ C * τ ^ 2 * δ ^ 2 := by positivity
    linarith
  obtain ⟨ψ, cψ, m1, m2, hb, -, hest⟩ := hsol b τ hτ0
  obtain ⟨ψ', cψ', m1', m2', hb', hsize', -⟩ := hsol b' τ hτ0
  set ζ := nullVec b τ
  set η := nullVec b' τ
  have cu : ContDiff ℝ 2 (isoExp γ ζ ψ) := contDiff_isoSol hγ2 hpos _ cψ
  have cv' : ContDiff ℝ 2 (isoExp γ η ψ') := contDiff_isoSol hγ2 hpos _ cψ'
  have cU : ∀ i, Continuous (isoGrad γ ζ ψ i) := fun i =>
    (cu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cV : ∀ i, Continuous (isoGrad γ η ψ' i) := fun i =>
    (cv'.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨w, g, hc⟩ := hcor _ cu hb
  have hpair := pairing_zero hγ hR hRR hHm hHs hHb hδ cU hb cv' hb' hc
  have hG := hest H δ w g hHm hHs hHb hδ hsm hc
  have hT := corrector_term_le hC hτp hHm hHs hHb hc.memLp_grad hc.grad_zero_off
    (norm_ew_mul_ew hsum) hsize' hG
  -- the matrix `M` and its entries
  set M := divSq γ H
  have cγi : Continuous fun x => (((γ x ^ 2)⁻¹ : ℝ) : ℂ) := continuous_ofReal.comp
    ((hγ.continuous.pow 2).inv₀ fun x => (pow_pos (hpos x) 2).ne')
  have hMe : ∀ i j x, (M x i j : ℂ) = (H x i j : ℂ) * (((γ x ^ 2)⁻¹ : ℝ) : ℂ) := fun i j x => by
    simp only [M, divSq, Matrix.of_apply]; push_cast; ring
  have hH2 := memLp_entry hHm hHs hHb
  have hH0 : ∀ i j x, x ∉ Metric.closedBall (0 : R3) R → (H x i j : ℂ) = 0 := fun i j x hx => by
    simp [hHs x hx]
  have cosc : Continuous (ew (cvec 0 (-κ))) := (contDiff_ew _).continuous
  set A := amp γ ζ ψ
  set B := amp γ η ψ'
  have cγ0 : ∀ x, (γ x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hpos x).ne'
  have eU : ∀ i x, isoGrad γ ζ ψ i x = ez ζ x * A i x / γ x := fun i x => by
    rw [isoGrad, show isoExp γ ζ ψ = fun y => ez ζ y * (1 + ψ y) / (γ y : ℂ) from rfl,
      fderiv_isoSol hγ2 hpos ζ cψ]
  have eV : ∀ i x, isoGrad γ η ψ' i x = ez η x * B i x / γ x := fun i x => by
    rw [isoGrad, show isoExp γ η ψ' = fun y => ez η y * (1 + ψ' y) / (γ y : ℂ) from rfl,
      fderiv_isoSol hγ2 hpos η cψ']
  have camp : ∀ {ζ : Fin 3 → ℂ} {ψ : R3 → ℂ}, ContDiff ℝ 2 ψ → ∀ i, Continuous (amp γ ζ ψ i) :=
    fun {ζ ψ} h i => by
      have c1 : Continuous (lg γ i) := continuous_ofReal.comp
        (((hγ.continuous_fderiv (by simp)).clm_apply continuous_const).div hγ.continuous
          fun x => (hpos x).ne')
      have c2 : Continuous fun x => fderiv ℝ ψ x (𝐞 i) :=
        (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact ((continuous_const.mul (continuous_const.add h.continuous)).add c2).sub
        (c1.mul (continuous_const.add h.continuous))
  set e : Fin 3 → Fin 3 → R3 → ℂ := fun i j x => (A j x * B i x - ζ j * η i) / (τ : ℂ) ^ 2
  have ce : ∀ i j, Continuous (e i j) := fun i j =>
    (((camp cψ j).mul (camp cψ' i)).sub continuous_const).div_const _
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτp.ne'
  have i1 : ∀ i j, Integrable fun x => (M x i j : ℂ) := fun i j => by
    simp only [hMe]; exact integrable_ball_mul (hH2 i j) (hH0 i j) cγi
  have i2 : ∀ i j, Integrable fun x => (M x i j : ℂ) * ew (cvec 0 (-κ)) x := fun i j => by
    simp only [hMe, mul_assoc]
    exact integrable_ball_mul (hH2 i j) (hH0 i j) (cγi.mul cosc)
  have i3 : ∀ i j, Integrable fun x => (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x :=
    fun i j => by
      simp only [hMe, mul_assoc]
      exact integrable_ball_mul (hH2 i j) (hH0 i j) (cγi.mul (cosc.mul (ce i j)))
  have hgfl : ∀ i, MemLp (fluxOf H 0 g i) 2 := fun i =>
    memLp_fluxOf hHm hHs hHb hδ (fun _ => continuous_const) hc.memLp_grad i
  have i4 : ∀ i, Integrable fun x => fluxOf H 0 g i x * isoGrad γ η ψ' i x := fun i =>
    integrable_ball_mul (R := R) (hgfl i) (fun x hx => by simp [fluxOf, hHs x hx]) (cV i)
  have hexp : ∀ i, ∫ x, fluxOf H (isoGrad γ ζ ψ) g i x * isoGrad γ η ψ' i x =
      (∑ j, η i * hatH M κ i j * ζ j) +
        ((τ : ℂ) ^ 2 * ∑ j, ∫ x, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x) +
          ∫ x, fluxOf H 0 g i x * isoGrad γ η ψ' i x := fun i => by
    have h1 : ∀ x, fluxOf H (isoGrad γ ζ ψ) g i x * isoGrad γ η ψ' i x =
        ((∑ j, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * (η i * ζ j)) +
          ∑ j, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x * (τ : ℂ) ^ 2) +
            fluxOf H 0 g i x * isoGrad γ η ψ' i x := fun x => by
      simp only [fluxOf, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : (e i j x) * (τ : ℂ) ^ 2 = A j x * B i x - ζ j * η i := by
        simp only [e]; field_simp
      rw [mul_assoc _ (e i j x), h2, eU, eV, hMe, ← ez_mul_ez_eq hsum]
      have := cγ0 x
      simp only [Pi.zero_apply]
      push_cast
      field_simp
      ring
    simp only [h1]
    have k1 : Integrable fun x => ∑ j, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * (η i * ζ j) :=
      integrable_finsetSum _ fun j _ => (i2 i j).mul_const _
    have k2 : Integrable fun x => ∑ j, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x *
        (τ : ℂ) ^ 2 := integrable_finsetSum _ fun j _ => (i3 i j).mul_const _
    rw [integral_add (integrable_add' k1 k2) (i4 i), integral_add k1 k2,
      integral_finsetSum _ fun j _ => (i2 i j).mul_const _,
      integral_finsetSum _ fun j _ => (i3 i j).mul_const _]
    simp only [integral_mul_const, ← Finset.sum_mul]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hatH, Matrix.of_apply]; ring
    · ring
  have hp0 : ∑ i, ∫ x, fluxOf H (isoGrad γ ζ ψ) g i x * isoGrad γ η ψ' i x = 0 := hpair
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum (a := (τ : ℂ) ^ 2)] at hp0
  rw [← integral_finsetSum _ fun i _ => i4 i] at hp0
  have hmain : ∑ i, ∑ j, η i * hatH M κ i j * ζ j =
      -((τ : ℂ) ^ 2 * ∑ i, ∑ j, ∫ x, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x) -
        ∫ x, ∑ i, fluxOf H 0 g i x * isoGrad γ η ψ' i x := by
    linear_combination hp0
  have hz : ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) i, ‖nullVec b τ i‖ ≤ 2 * τ := fun b i => by
    have h1 := Finset.single_le_sum (f := fun i => ‖nullVec b τ i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [sum_norm_sq_nullVec] at h1
    exact le_of_sq_le_sq (by nlinarith) (by linarith)
  have hin : ∀ i j x, x ∉ bigBox L → (M x i j : ℂ) = 0 := fun i j x hx => by
    rw [hMe, hH0 i j x fun h => hx (mem_bigBox le_rfl
      (ball_subset_boxSetND hRL (Metric.closedBall_subset_ball hRR h))), zero_mul]
  have hs : ∀ i j, ‖∫ x, (M x i j : ℂ) * ew (cvec 0 (-κ)) x * e i j x‖ ≤
      ε * ∑' k, E k * ‖hatH M (κ + (1 / L) • lat k 0) i j‖ := fun i j => by
    have hm := maj_product hE0 hE hε hε1 hτp (hz b j) (hz b' i)
      (hamp ε τ ζ ψ hε hτ1 hετ (hz b) m1 m2 j) (hamp ε τ η ψ' hε hτ1 hετ (hz b') m1' m2' i)
    have := norm_integral_maj_le (i1 i j) (hin i j) (hE'.mul_left ε) hm κ
    refine this.trans_eq ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by simp only [E, mul_assoc]; rfl
  rw [hmain]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hT)
  rw [norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hτp.le]
  calc _ ≤ τ ^ 2 * ∑ i, ∑ j, ε * ∑' k, E k * ‖hatH M (κ + (1 / L) • lat k 0) i j‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hs i j)
    _ = _ := by simp only [← Finset.mul_sum]; ring

end MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
