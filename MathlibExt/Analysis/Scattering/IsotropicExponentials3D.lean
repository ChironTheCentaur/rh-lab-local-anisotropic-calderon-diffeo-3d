/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicCorrector3D
public import MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D

/-!
# Exponential solutions at an isotropic background, with uniform majorants

For `γ` smooth and positive and `ζ = τ (b₀ + i b₁)` with `τ` large the equation `div (γ² ∇u) = 0`
has a solution `u = e^{ζ·x} γ⁻¹ (1 + ψ)` on a given cube. The remainder `ψ` and its gradient are
lattice Fourier series on the cube whose coefficients are at most `ε D k`, where the summable `D`
does not depend on `ζ`, `ε` or `γ`. Such a uniform majorant is what makes the remainders harmless
in an `L²` estimate over all frequencies, where every frequency has its own `ψ`.

## Main results

* `exists_cgo_large_majorant`: large frequencies, a potential of any size, uniform majorant.
* `exists_exponentials`: the solutions `u`, in weak form, with the size of `e^{-ζ·x} ∇u`.
* `exists_solution_estimate`: the error estimate for `u + w` solving the equation of `γ² · 1 + H`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace Real Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicExponentials3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.WienerCGOLarge3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
open MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### A majorant that does not depend on the frequency -/

/-- A shifted lattice series with small weighted Wiener norm is, on the cube, an unshifted lattice
series with a uniform majorant. The same holds for its first derivatives. -/
theorem exists_majorant {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) :
    ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧
      ∀ (t : Fin 3 → ℝ), (∀ i, |t i| ≤ 1) → ∀ (a : K3 → ℂ) (ε : ℝ), 0 ≤ ε →
        wn a ≤ ENNReal.ofReal ε → ∃ (d : K3 → ℂ) (d' : Fin 3 → K3 → ℂ),
          (∀ k, ‖d k‖ ≤ ε * D k) ∧ (∀ i k, ‖d' i k‖ ≤ ε * D k) ∧
          ∀ x : R3, (∀ i, |x i| ≤ ℓ) →
            HasSum (fun k => d k * ex θ (lat k 0) x) (ser θ t a x) ∧
            ∀ i, HasSum (fun k => d' i k * ex θ (lat k 0) x) (fderiv ℝ (ser θ t a) x 𝐞(i)) := by
  obtain ⟨β, hβ0, hβs, hβ⟩ := exists_shifted_unit hθ h
  have hβs' : Summable β := Summable.of_nonneg_of_le hβ0
    (fun k => le_mul_of_one_le_left (hβ0 k) (one_le_wt k)) hβs
  have hu0 : ∀ k : K3, 0 ≤ (w1 k ^ 2)⁻¹ := fun k => by have := w1_pos k; positivity
  obtain ⟨hD1, hD2⟩ := summable_real_conv hβ0 hu0 hβs' summable_w1_inv_sq
  set A : ℝ := 1 + 3 * θ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨fun k => A * ∑' j, β (k - j) * (w1 j ^ 2)⁻¹,
    fun k => mul_nonneg hA0 (tsum_nonneg fun j => mul_nonneg (hβ0 _) (hu0 _)), hD2.mul_left A,
    fun t ht1 a ε hε haw => ?_⟩
  have ht1' : ∀ i, |(-t) i| ≤ 1 := fun i => by rw [Pi.neg_apply, abs_neg]; exact ht1 i
  obtain ⟨c', hcβ', hc1'⟩ := hβ (-t) ht1'
  have hcs' : Summable fun k => ‖c' k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcβ' hβs'
  obtain ⟨ha, ha1, ha2⟩ := summable_of_wn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top haw) ht1
  have hak : ∀ k, ‖a k‖ ≤ ε * (wt k)⁻¹ := norm_le_of_wn hε haw
  have hle : ∀ k, (wt k)⁻¹ ≤ (w1 k ^ 2)⁻¹ := fun k => by
    rw [wt_eq]
    exact inv_anti₀ (pow_pos (w1_pos k) 2) (pow_le_pow_right₀ (one_le_w1 k) (by norm_num))
  have ha' : ∀ k, ‖a k‖ ≤ ε * A * (w1 k ^ 2)⁻¹ := fun k => by
    refine (hak k).trans ?_
    have : ε ≤ ε * A := le_mul_of_one_le_right hε (by rw [hA]; linarith)
    exact mul_le_mul this (hle k) (inv_nonneg.2 (wt_pos k).le) (by positivity)
  have hd' : ∀ i k, ‖dco θ t 𝐞(i) a k‖ ≤ ε * A * (w1 k ^ 2)⁻¹ := fun i k => by
    have hw := w1_pos k
    refine (norm_dco_le θ t _ a k).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, abs_of_pos hθ]
    calc θ * (‖a k‖ * ‖lat k t‖) ≤ θ * (ε * (wt k)⁻¹ * (3 * w1 k)) := by
          have := (norm_nonneg _).trans (hak k)
          gcongr
          · exact hak k
          · exact norm_lat_le ht1
      _ = ε * (3 * θ) * (w1 k ^ 2)⁻¹ := by rw [wt_eq]; field_simp
      _ ≤ ε * A * (w1 k ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (hu0 k)
          rw [hA]; nlinarith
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
  refine ⟨conv c' a, fun i => conv c' (dco θ t 𝐞(i) a), hmaj a ha', fun i => hmaj _ (hd' i),
    fun x hx => ⟨hasSum_unshift ha hcs' (hc1' x hx), fun i => ?_⟩⟩
  rw [fderiv_ser_apply ha ha1]
  refine hasSum_unshift ?_ hcs' (hc1' x hx)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hd' i) (summable_w1_inv_sq.mul_left _)

/-- **Exponential solutions at large frequency with a frequency independent majorant.** -/
theorem exists_cgo_large_majorant {θ ℓ : ℝ} (hθ : 0 < θ) (h : θ * ℓ < π) :
    ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧ ∀ q : K3 → ℂ, wn q ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℝ, 0 < N ∧ ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → N ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧
        (∀ x : R3, (∀ i, |x i| ≤ ℓ) →
          ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) +
            2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ ψ x 𝐞(i) =
              ser θ 0 q x * (1 + ψ x)) ∧ C2Small ε ψ ∧
        ∃ (d : K3 → ℂ) (d' : Fin 3 → K3 → ℂ),
          (∀ k, ‖d k‖ ≤ ε * D k) ∧ (∀ i k, ‖d' i k‖ ≤ ε * D k) ∧
          ∀ x : R3, (∀ i, |x i| ≤ ℓ) →
            HasSum (fun k => d k * ex θ (lat k 0) x) (ψ x) ∧
            ∀ i, HasSum (fun k => d' i k * ex θ (lat k 0) x) (fderiv ℝ ψ x 𝐞(i)) := by
  obtain ⟨D, hD0, hD, hmaj⟩ := exists_majorant hθ h
  refine ⟨D, hD0, hD, fun q hq ε hε => ?_⟩
  obtain ⟨K, hK, hsol⟩ := exists_large_solver hθ
  obtain ⟨N, hN, hsol⟩ := hsol q hq
  obtain ⟨B, hB, hunit⟩ := exists_shifted_unit_wn hθ h
  set W : ℝ := (wn q).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hWq : wn q = ENNReal.ofReal W := (ENNReal.ofReal_toReal hq).symm
  set P : ℝ := (1 + 3 * θ) ^ 2 * (K * (W * B)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hone : 1 ≤ (1 + 3 * θ) ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨max N ((P / ε) ^ 2), lt_max_of_lt_left hN, fun σ τ hστ hNσ hort => ?_⟩
  have hn : 0 < ‖σ‖ := hN.trans_le ((le_max_left _ _).trans hNσ)
  have hs : 0 < √‖σ‖ := Real.sqrt_pos.2 hn
  have hPs : P / ε ≤ √‖σ‖ := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hNσ)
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
  have hle : (1 + 3 * θ) ^ 2 * (K / √‖σ‖ * (W * B)) ≤ ε := by
    have e : (1 + 3 * θ) ^ 2 * (K / √‖σ‖ * (W * B)) = P / √‖σ‖ := by rw [hP]; ring
    rw [e, div_le_iff₀ hs]
    rwa [div_le_iff₀ hε, mul_comm] at hPs
  have hle' : K / √‖σ‖ * (W * B) ≤ ε :=
    (le_mul_of_one_le_left (by positivity) hone).trans hle
  refine ⟨ser θ t a, hC, fun x hx => ?_, fun x => ?_,
    hmaj t ht a ε hε.le (haw'.trans (ENNReal.ofReal_le_ofReal hle'))⟩
  · rw [heq x, ser_conv (summable_norm_of_wn hq) (summable_norm_of_wn hct), hc1 x hx]; ring
  · have hb := ser_C2_bound hθ ht (by positivity) haw' x
    exact ⟨hb.1.trans hle, fun i => (hb.2.1 i).trans hle, fun i j => (hb.2.2 i j).trans hle⟩

/-! ### The solutions in weak form -/

/-- A classical solution in an open set is a weak solution there, tested with complex functions. -/
theorem weak_of_classical {γ v : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hv : ContDiff ℝ 2 v) {Ω : Set R3}
    (h : ∀ x ∈ Ω, divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3)) v x = 0) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    ∑ i, ∫ x, ((γ x ^ 2 * fderiv ℝ v x 𝐞(i) : ℝ) : ℂ) * fderiv ℝ φ x 𝐞(i) = 0 := by
  set q : Fin 3 → R3 → ℝ := fun i x => γ x ^ 2 * fderiv ℝ v x 𝐞(i)
  have hq : ∀ i, ContDiff ℝ 1 (q i) := fun i => ((hγ.of_le (by norm_num)).pow 2).mul
    ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hdq : ∀ i x, HasFDerivAt (fun y => (q i y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (q i) x)) x := fun i x =>
    Complex.ofRealCLM.hasFDerivAt.comp x ((hq i).differentiable (by norm_num) x).hasFDerivAt
  have hdq' : ∀ i x, fderiv ℝ (fun y => (q i y : ℂ)) x 𝐞(i) =
      ((fderiv ℝ (q i) x 𝐞(i) : ℝ) : ℂ) := fun i x => by rw [(hdq i x).fderiv]; rfl
  have cq : ∀ i, Continuous fun x => (q i x : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (hq i).continuous
  have cdq : ∀ i, Continuous fun x => ((fderiv ℝ (q i) x 𝐞(i) : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp
      (((hq i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have cφ : ∀ i, Continuous fun x => fderiv ℝ φ x 𝐞(i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : ∀ i, Integrable fun x => ((fderiv ℝ (q i) x 𝐞(i) : ℝ) : ℂ) * φ x := fun i =>
    ((cdq i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have ibp : ∀ i, ∫ x, (q i x : ℂ) * fderiv ℝ φ x 𝐞(i) =
      -∫ x, ((fderiv ℝ (q i) x 𝐞(i) : ℝ) : ℂ) * φ x := fun i => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
      (f := fun x => (q i x : ℂ)) (g := φ) (v := 𝐞(i))
      ((i1 i).congr (Eventually.of_forall fun x => by simp only [hdq']))
      (((cq i).mul (cφ i)).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      (((cq i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hdq i x).differentiableAt) (fun x _ => hφ.differentiable (by simp) x)
    rw [this]; simp only [hdq']
  rw [Finset.sum_congr rfl fun i _ => ibp i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => i1 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ tsupport φ
  · have h1 := h x (hφs hx)
    have h2 : ∑ i, fderiv ℝ (q i) x 𝐞(i) = 0 := by
      rw [← h1, divAnisoOpR]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · congr 2
        funext z
        simp [q, gradVec]
      · intro j _ hj
        have : (fun z => ((γ z) ^ 2 • (1 : M3)) i j * gradVec v z j) = fun _ => 0 :=
          funext fun z => by simp [Ne.symm hj]
        rw [this]; simp
      · simp
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h2, Complex.ofReal_zero, zero_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The exponential `e^{ζ·x} γ⁻¹ (1 + ψ)`. -/
def isoExp (γ : R3 → ℝ) (ζ : Fin 3 → ℂ) (ψ : R3 → ℂ) (x : R3) : ℂ := ez ζ x * (1 + ψ x) / (γ x : ℂ)

/-- Its gradient. -/
def isoGrad (γ : R3 → ℝ) (ζ : Fin 3 → ℂ) (ψ : R3 → ℂ) (i : Fin 3) (x : R3) : ℂ :=
  fderiv ℝ (isoExp γ ζ ψ) x 𝐞(i)

theorem ez_mul_ew (ζ : Fin 3 → ℂ) (x : R3) : ez ζ x * ew ζ x = 1 := by
  rw [ez, ew, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- The gradient without its exponential factor is the amplitude over `γ`. -/
theorem isoGrad_mul_ew {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (ζ : Fin 3 → ℂ)
    {ψ : R3 → ℂ} (h : ContDiff ℝ 2 ψ) (i : Fin 3) (x : R3) :
    isoGrad γ ζ ψ i x * ew ζ x = amp γ ζ ψ i x / (γ x : ℂ) := by
  rw [isoGrad, show isoExp γ ζ ψ = fun y => ez ζ y * (1 + ψ y) / (γ y : ℂ) from rfl,
    fderiv_isoSol hγ hpos ζ h]
  calc _ = (ez ζ x * ew ζ x) * (amp γ ζ ψ i x / (γ x : ℂ)) := by ring
    _ = _ := by rw [ez_mul_ew, one_mul]

/-- **Exponential solutions at a smooth isotropic background.** See the module docstring. -/
theorem exists_exponentials {L : ℝ} (hL : 0 < L) : ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧
    ∀ γ : R3 → ℝ, ContDiff ℝ ∞ γ → (∀ x, 0 < γ x) → ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧ ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), τ₀ ≤ τ →
        ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧ C2Small ε ψ ∧
          (∃ (d : K3 → ℂ) (d' : Fin 3 → K3 → ℂ),
            (∀ k, ‖d k‖ ≤ ε * D k) ∧ (∀ i k, ‖d' i k‖ ≤ ε * D k) ∧
            ∀ x ∈ bigBox L, HasSum (fun k => d k * ex (1 / L) (lat k 0) x) (ψ x) ∧
              ∀ i, HasSum (fun k => d' i k * ex (1 / L) (lat k 0) x) (fderiv ℝ ψ x 𝐞(i))) ∧
          (∀ x ∈ bigBox L, ∑ i, ‖isoGrad γ (nullVec b τ) ψ i x * ew (nullVec b τ) x‖ ^ 2 ≤
            M ^ 2 * τ ^ 2) ∧
          ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ boxSetND b3 L →
            ∑ i, ∫ x, ((γ x ^ 2 : ℝ) : ℂ) * isoGrad γ (nullVec b τ) ψ i x *
              fderiv ℝ φ x 𝐞(i) = 0 := by
  have hθ : 0 < 1 / L := by positivity
  have hθL : 1 / L * (L / 2) < π := by
    have : 1 / L * (L / 2) = 1 / 2 := by field_simp
    rw [this]; linarith [Real.pi_gt_three]
  obtain ⟨D, hD0, hD, hcgo⟩ := exists_cgo_large_majorant hθ hθL
  refine ⟨D, hD0, hD, fun γ hγ hpos => ?_⟩
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨q, hq, hγq⟩ := exists_potential_series hθ hθL hγ hpos
  have hbox : IsCompact (bigBox L) := by
    have : bigBox L = ShrinkSmoothFourierGauge3D.closedCube3 L := by
      ext x
      simp only [bigBox, ShrinkSmoothFourierGauge3D.closedCube3, mem_ofPred_eq, mem_Icc, abs_le,
        neg_div]
    rw [this]; exact ShrinkSmoothFourierGauge3D.isCompact_closedCube3 L
  -- one bound for the coefficients
  obtain ⟨G, hG⟩ := hbox.exists_bound_of_continuousOn
    (f := fun x => (γ x)⁻¹ + ∑ i, ‖lg γ i x‖) (by
      have h1 : Continuous fun x => (γ x)⁻¹ := hγ.continuous.inv₀ fun x => (hpos x).ne'
      have h2 : ∀ i, Continuous (lg γ i) := fun i => Complex.continuous_ofReal.comp
        (((hγ.continuous_fderiv (by simp)).clm_apply continuous_const).div hγ.continuous
          fun x => (hpos x).ne')
      exact (h1.add (continuous_finsetSum _ fun i _ => (h2 i).norm)).continuousOn)
  set G' := max G 0
  have hG0 : 0 ≤ G' := le_max_right _ _
  have hGi : ∀ x ∈ bigBox L, (γ x)⁻¹ ≤ G' ∧ ∀ i, ‖lg γ i x‖ ≤ G' := fun x hx => by
    have h1 := ((le_abs_self _).trans (hG x hx)).trans (le_max_left G 0)
    have h2 : 0 ≤ (γ x)⁻¹ := (inv_pos.2 (hpos x)).le
    have h3 : ∀ i, ‖lg γ i x‖ ≤ ∑ i, ‖lg γ i x‖ := fun i =>
      Finset.single_le_sum (f := fun i => ‖lg γ i x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have h4 : 0 ≤ ∑ i, ‖lg γ i x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact ⟨by linarith, fun i => by linarith [h3 i]⟩
  refine ⟨3 * (G' * (5 + 2 * G')) + 1, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨N, hN, hcgo⟩ := hcgo q hq ε hε
  refine ⟨max N 1, le_max_right _ _, fun b τ hτ => ?_⟩
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  have n0 : ‖τ • b 0‖ = τ := by
    rw [norm_smul, b.orthonormal.1 0, mul_one, Real.norm_of_nonneg (by linarith)]
  have n1 : ‖τ • b 1‖ = τ := by
    rw [norm_smul, b.orthonormal.1 1, mul_one, Real.norm_of_nonneg (by linarith)]
  have h01 : ⟪τ • b 0, τ • b 1⟫_ℝ = 0 := by
    have : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
    rw [inner_smul_left, inner_smul_right, this]; simp
  obtain ⟨ψ, cψ, eψ, sψ, hser⟩ := hcgo (τ • b 0) (τ • b 1) (n0.trans n1.symm)
    (((le_max_left N 1).trans hτ).trans_eq n0.symm) h01
  refine ⟨ψ, cψ, sψ, hser, fun x hx => ?_, fun φ hφ hφc hφs => ?_⟩
  · obtain ⟨g1, g2⟩ := hGi x hx
    have hζ : ∀ i, ‖nullVec b τ i‖ ≤ 2 * τ := fun i => by
      have h1 := Finset.single_le_sum (f := fun i => ‖nullVec b τ i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [sum_norm_sq_nullVec] at h1
      exact le_of_sq_le_sq (by nlinarith) (by linarith)
    have h1ψ : ‖1 + ψ x‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_one]; linarith [(sψ x).1])
    have hamp : ∀ i, ‖isoGrad γ (nullVec b τ) ψ i x * ew (nullVec b τ) x‖ ≤
        G' * (5 + 2 * G') * τ := fun i => by
      rw [isoGrad_mul_ew hγ2 hpos _ cψ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hpos x).le, div_eq_inv_mul]
      have : ‖amp γ (nullVec b τ) ψ i x‖ ≤ (5 + 2 * G') * τ := by
        rw [amp]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_mul, norm_mul]
        have a1 : ‖nullVec b τ i‖ * ‖1 + ψ x‖ ≤ 2 * τ * 2 :=
          mul_le_mul (hζ i) h1ψ (norm_nonneg _) (by linarith)
        have a2 := (sψ x).2.1 i
        have a3 : ‖lg γ i x‖ * ‖1 + ψ x‖ ≤ G' * 2 := mul_le_mul (g2 i) h1ψ (norm_nonneg _) hG0
        nlinarith
      calc _ ≤ G' * ((5 + 2 * G') * τ) :=
            mul_le_mul g1 this (norm_nonneg _) hG0
        _ = _ := by ring
    have h0 : 0 ≤ G' * (5 + 2 * G') := by positivity
    calc _ ≤ ∑ _i : Fin 3, (G' * (5 + 2 * G') * τ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hamp i) 2
      _ = 3 * (G' * (5 + 2 * G')) ^ 2 * τ ^ 2 := by simp; ring
      _ ≤ _ := by gcongr; nlinarith
  · set ζ := nullVec b τ
    have hv : ContDiff ℝ 2 fun y => ez ζ y * (1 + ψ y) :=
      (contDiff_ez _).mul (contDiff_const.add cψ)
    have hcl := fun x (hx : x ∈ boxSetND b3 L) =>
      divAnisoOpR_iso_complex hγ2 hpos hv (hγq x (mem_bigBox le_rfl hx))
        (laplace_ez_mul (ζ := ζ) (sum_sq_nullVec b τ) cψ (eψ x (mem_bigBox le_rfl hx)))
    have hu : ContDiff ℝ 2 (isoExp γ ζ ψ) := contDiff_isoSol hγ2 hpos ζ cψ
    have w1 := weak_of_classical hγ2 (Complex.reCLM.contDiff.comp hu)
      (fun x hx => (hcl x hx).1) hφ hφc hφs
    have w2 := weak_of_classical hγ2 (Complex.imCLM.contDiff.comp hu)
      (fun x hx => (hcl x hx).2) hφ hφc hφs
    have d1 : ∀ i x, fderiv ℝ (Complex.reCLM ∘ isoExp γ ζ ψ) x 𝐞(i) = (isoGrad γ ζ ψ i x).re :=
      fun i x => by
        rw [(Complex.reCLM.hasFDerivAt.comp x
          (hu.differentiable (by norm_num) x).hasFDerivAt).fderiv]; rfl
    have d2 : ∀ i x, fderiv ℝ (Complex.imCLM ∘ isoExp γ ζ ψ) x 𝐞(i) = (isoGrad γ ζ ψ i x).im :=
      fun i x => by
        rw [(Complex.imCLM.hasFDerivAt.comp x
          (hu.differentiable (by norm_num) x).hasFDerivAt).fderiv]; rfl
    simp only [d1] at w1
    simp only [d2] at w2
    have cU : ∀ i, Continuous (isoGrad γ ζ ψ i) := fun i =>
      (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have cφ : ∀ i, Continuous fun x => fderiv ℝ φ x 𝐞(i) := fun i =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have cs : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x 𝐞(i) := fun i =>
      hφc.fderiv_apply (𝕜 := ℝ) _
    have j1 : ∀ i, Integrable fun x =>
        ((γ x ^ 2 * (isoGrad γ ζ ψ i x).re : ℝ) : ℂ) * fderiv ℝ φ x 𝐞(i) := fun i =>
      ((Complex.continuous_ofReal.comp ((hγ.continuous.pow 2).mul
        (Complex.continuous_re.comp (cU i)))).mul (cφ i)).integrable_of_hasCompactSupport
          (cs i).mul_left
    have j2 : ∀ i, Integrable fun x =>
        ((γ x ^ 2 * (isoGrad γ ζ ψ i x).im : ℝ) : ℂ) * fderiv ℝ φ x 𝐞(i) := fun i =>
      ((Complex.continuous_ofReal.comp ((hγ.continuous.pow 2).mul
        (Complex.continuous_im.comp (cU i)))).mul (cφ i)).integrable_of_hasCompactSupport
          (cs i).mul_left
    have e : ∀ i, ∫ x, ((γ x ^ 2 : ℝ) : ℂ) * isoGrad γ ζ ψ i x * fderiv ℝ φ x 𝐞(i) =
        (∫ x, ((γ x ^ 2 * (isoGrad γ ζ ψ i x).re : ℝ) : ℂ) * fderiv ℝ φ x 𝐞(i)) +
          Complex.I * ∫ x, ((γ x ^ 2 * (isoGrad γ ζ ψ i x).im : ℝ) : ℂ) *
            fderiv ℝ φ x 𝐞(i) := fun i => by
      rw [← integral_const_mul, ← integral_add (j1 i) ((j2 i).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := Complex.re_add_im (isoGrad γ ζ ψ i x)
      simp only
      push_cast
      linear_combination (-((γ x : ℂ) ^ 2) * fderiv ℝ φ x 𝐞(i)) * this
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum, w1, w2]
    simp

/-! ### The error estimate -/

theorem ball_subset_boxSetND {R' L : ℝ} (h : 2 * R' ≤ L) :
    Metric.ball (0 : R3) R' ⊆ boxSetND b3 L := fun x hx j => by
  have h1 : |x j| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x j
  have h2 : ‖x‖ < R' := by simpa using hx
  have h3 := abs_lt.1 (h1.trans_lt h2)
  rw [InteriorGradientL4DtN3D.inner_b3, mem_Ioc]
  constructor <;> linarith [h3.1, h3.2]

/-- **Exponential solutions and the size of their correctors.** Let `0 ≤ R < R'` and `2 R' ≤ L`.
For a smooth background `γ² · 1` and `τ ≥ τ₀` there is a remainder `ψ`, as in
`exists_exponentials`, such that for every perturbation `H`, supported in the ball of radius `R`,
with `|H| ≤ δ` and `C τ² δ² ≤ 1`: if `w`, with weak gradient `g`, vanishes off that ball and `u =
e^{ζ·x} γ⁻¹ (1 + ψ) + w` solves `div ((γ² + H) ∇u) = 0` in the ball of radius `R'`, then `‖e^{-ζ·x}
∇w‖² ≤ C τ⁴ ‖H‖²` and `‖e^{-ζ·x} w‖² ≤ C τ² ‖H‖²`. -/
theorem exists_solution_estimate {R R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L) :
    ∃ D : K3 → ℝ, (∀ k, 0 ≤ D k) ∧ Summable D ∧
    ∀ γ : R3 → ℝ, ContDiff ℝ ∞ γ → (∀ x, 0 < γ x) → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧ ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), τ₀ ≤ τ →
        ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧ C2Small ε ψ ∧
          (∃ (d : K3 → ℂ) (d' : Fin 3 → K3 → ℂ),
            (∀ k, ‖d k‖ ≤ ε * D k) ∧ (∀ i k, ‖d' i k‖ ≤ ε * D k) ∧
            ∀ x ∈ bigBox L, HasSum (fun k => d k * ex (1 / L) (lat k 0) x) (ψ x) ∧
              ∀ i, HasSum (fun k => d' i k * ex (1 / L) (lat k 0) x) (fderiv ℝ ψ x 𝐞(i))) ∧
          ∀ (H : R3 → M3) (δ : ℝ) (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ),
            (∀ i j, Measurable fun x => H x i j) →
            (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
            0 ≤ δ → C * τ ^ 2 * δ ^ 2 ≤ 1 → MemLp w 2 → (∀ i, MemLp (g i) 2) →
            (∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0) →
            (∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) → IsWeakGrad w g →
            (∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
              tsupport φ ⊆ Metric.ball (0 : R3) R' →
              ∑ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * (isoGrad γ (nullVec b τ) ψ i x + g i x) +
                fluxOf H (isoGrad γ (nullVec b τ) ψ) g i x) * fderiv ℝ φ x 𝐞(i) = 0) →
            ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤ C * τ ^ 4 * ∫ x, frobSq (H x) ∧
              ∫ x, ‖w x * ew (nullVec b τ) x‖ ^ 2 ≤ C * τ ^ 2 * ∫ x, frobSq (H x) := by
  have hball := ball_subset_boxSetND hRL
  obtain ⟨D, hD0, hD, hexp⟩ := exists_exponentials (L := L) (by linarith)
  refine ⟨D, hD0, hD, fun γ hγ hpos => ?_⟩
  obtain ⟨M, hM, hexp⟩ := hexp γ hγ hpos
  obtain ⟨C, τ₁, hC, hτ₁, hest⟩ := exists_corrector_estimate hγ hpos hR
  refine ⟨4 * C * (M ^ 2 + 1), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨τ₂, hτ₂, hexp⟩ := hexp ε hε hε1
  refine ⟨max τ₁ τ₂, hτ₁.trans (le_max_left _ _), fun b τ hτ => ?_⟩
  obtain ⟨ψ, cψ, sψ, hser, hsize, hweak⟩ := hexp b τ ((le_max_right _ _).trans hτ)
  refine ⟨ψ, cψ, sψ, hser, fun H δ w g hHm hHs hHb hδ hsmall hw hg hws hgs hgrad hsol => ?_⟩
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (WithTop.coe_le_coe.2 le_top)
  have cU : ∀ i, Continuous (isoGrad γ (nullVec b τ) ψ i) := fun i =>
    ((contDiff_isoSol hγ2 hpos _ cψ).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hA : 0 ≤ ∫ x, frobSq (H x) := integral_nonneg fun x => by unfold frobSq; positivity
  have hτ0 : 0 ≤ τ := by linarith [(le_max_left τ₁ τ₂).trans hτ]
  have hs' : 4 * C * τ ^ 2 * δ ^ 2 ≤ 1 := by
    have : 0 ≤ 4 * C * M ^ 2 * τ ^ 2 * δ ^ 2 := by positivity
    linarith
  obtain ⟨e1, e2⟩ := hest b τ ((le_max_left _ _).trans hτ) H δ M (isoGrad γ (nullVec b τ) ψ) w g
    hHm hHs hHb hδ hs' cU
    (fun x hx => hsize x (mem_bigBox le_rfl (hball (Metric.closedBall_subset_ball hRR hx))))
    hw hg hws hgs hgrad
    (isWeakDivFree_of_local hγ hR hRR hHm hHs hHb hδ cU hg hgs
      (fun φ hφ hφc hφs => hweak φ hφ hφc (hφs.trans hball)) hsol)
  constructor
  · refine e1.trans (mul_le_mul_of_nonneg_right ?_ hA)
    have : 0 ≤ 4 * C * τ ^ 4 := by positivity
    linarith
  · refine e2.trans (mul_le_mul_of_nonneg_right ?_ hA)
    have : 0 ≤ 4 * C * τ ^ 2 := by positivity
    linarith

end MathlibExt.Analysis.Scattering.IsotropicExponentials3D
