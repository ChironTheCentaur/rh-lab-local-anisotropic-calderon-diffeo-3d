/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSmallCube3D

/-!
# Four solutions with spanning gradients

For every smooth `γ > 0` and every ball there are four smooth functions that solve
`div (γ² ∇y) = 0` in the ball and whose gradients span `ℝ³` at every point of it: the real and
imaginary parts of two exponential solutions with large frequencies. With three functions this is
not known for a general `γ`.

## Main results

* `exists_spanning_solutions`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal ContDiff Topology Matrix

namespace MathlibExt.Analysis.Scattering.SpanningSolutions3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D
open MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D
open MathlibExt.Analysis.Scattering.IsotropicCoordinates3D
open MathlibExt.Analysis.Scattering.IsotropicPush3D
open MathlibExt.Analysis.Scattering.IsotropicLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D (lg bigBox)
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D (ez)
open MathlibExt.Analysis.Scattering.IsotropicInjectiveGeneral3D (exists_potential_series)
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.EllipticSmoothness3D (exists_smooth_eq)
open MathlibExt.Analysis.Scattering.LocalDiffeo3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
/-- Real `3 × 3` matrices. -/
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-- The standard basis vector `eᵢ`. -/
local notation "𝐞" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

open MathlibExt.Analysis.Scattering.IsotropicSmallCube3D

/-- **Four solutions with spanning gradients.** -/
theorem exists_spanning_solutions {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    {R : ℝ} (hR : 0 < R) : ∃ u : Fin 4 → R3 → ℝ, (∀ l, ContDiff ℝ ∞ (u l)) ∧
      (∀ l, ∀ x ∈ Metric.ball (0 : R3) R,
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec (u l) z i) x i = 0) ∧
      ∀ x ∈ Metric.ball (0 : R3) R, ∀ v : R3, (∀ l, ∑ j, v j * gradVec (u l) x j = 0) → v = 0 := by
  have hγ2 : ContDiff ℝ 2 γ := contDiff_infty.mp hγ 2
  set L := 4 * R
  have hL : 0 < L := by positivity
  have hθL : L⁻¹ * (L / 2) < Real.pi := by
    rw [show L⁻¹ * (L / 2) = 1 / 2 by field_simp]; linarith [Real.pi_gt_three]
  obtain ⟨q, hq, hγq⟩ := exists_potential_series (L := L) (θ := L⁻¹) (inv_pos.2 hL) hθL hγ hpos
  have hlg : ∀ a, Continuous (lg γ a) := fun a => Complex.continuous_ofReal.comp
    (((hγ.continuous_fderiv (by simp)).clm_apply continuous_const).div hγ.continuous
      fun x => (hpos x).ne')
  obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ => (hlg a).norm).continuousOn
  set B : ℝ := max B' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ a, ∀ x ∈ Metric.ball (0 : R3) R, ‖lg γ a x‖ ≤ B := fun a x hx =>
    (Finset.single_le_sum (f := fun a => ‖lg γ a x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)).trans (((Real.le_norm_self _).trans
        (hB' x (Metric.ball_subset_closedBall hx))).trans (le_max_left _ _))
  set ε : ℝ := (10 * (5 + 2 * B))⁻¹
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hεB : (5 + 2 * B) * ε = 1 / 10 := by simp only [ε]; field_simp
  obtain ⟨N, hN, hsol⟩ := exists_isoSol (inv_pos.2 hL) hθL hγ2 hpos hq hγq hε
  set ρ : ℝ := max N ε⁻¹
  have hρ : 0 < ρ := lt_max_of_lt_left hN
  have hρε : ρ⁻¹ ≤ ε := inv_le_of_inv_le₀ hε (le_max_right _ _)
  -- one exponential solution for each pair of coordinate vectors
  have pair : ∀ a b : Fin 3, a ≠ b → ∃ u v : R3 → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x ∈ Metric.ball (0 : R3) R,
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec u z i) x i = 0) ∧
      (∀ x ∈ Metric.ball (0 : R3) R,
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec v z i) x i = 0) ∧
      ∀ x ∈ Metric.ball (0 : R3) R, ∀ t : R3, ∑ j, t j * gradVec u x j = 0 →
        ∑ j, t j * gradVec v x j = 0 →
          |t a| ≤ 1 / 10 * ∑ j, |t j| ∧ |t b| ≤ 1 / 10 * ∑ j, |t j| := by
    intro a b hab
    have hn : ∀ c : Fin 3, ‖ρ • (𝐞 c)‖ = ρ := fun c => by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]; simp
    obtain ⟨ψ, hψ, hs⟩ := hsol (ρ • 𝐞 a) (ρ • 𝐞 b) ((hn a).trans (hn b).symm)
      ((le_max_left _ _).trans_eq (hn a).symm) (by
        rw [inner_smul_left, inner_smul_right]; simp [EuclideanSpace.inner_single_left, hab])
    set ζ : Fin 3 → ℂ := fun c => (((ρ • 𝐞 a : R3) c : ℝ) : ℂ) +
      (((ρ • 𝐞 b : R3) c : ℝ) : ℂ) * Complex.I
    set w : R3 → ℂ := fun y => ez ζ y * (1 + ψ y) / (γ y : ℂ)
    have hw : ContDiff ℝ 2 w := contDiff_isoSol hγ2 hpos ζ hs.smooth
    have hRL : 2 * R < L := by simp only [L]; linarith
    obtain ⟨u, hu, hue, hus⟩ := exists_smooth_solution hR hRL hγ hpos
      (Complex.reCLM.contDiff.comp hw) hs.re
    obtain ⟨v, hv, hve, hvs⟩ := exists_smooth_solution hR hRL hγ hpos
      (Complex.imCLM.contDiff.comp hw) hs.im
    refine ⟨u, v, hu, hv, hus, hvs, fun x hx t htu htv => ?_⟩
    have hd := (hw.differentiable (by norm_num) x).hasFDerivAt
    have gu : ∀ j, gradVec u x j = (fderiv ℝ w x (𝐞 j)).re := fun j => by
      rw [gradVec, (hue x hx).fderiv_eq, (Complex.reCLM.hasFDerivAt.comp x hd).fderiv]; rfl
    have gv : ∀ j, gradVec v x j = (fderiv ℝ w x (𝐞 j)).im := fun j => by
      rw [gradVec, (hve x hx).fderiv_eq, (Complex.imCLM.hasFDerivAt.comp x hd).fderiv]; rfl
    set z : Fin 3 → ℂ := fun j => ((if a = j then (1 : ℝ) else 0 : ℝ) : ℂ) +
      ((if b = j then (1 : ℝ) else 0 : ℝ) : ℂ) * Complex.I
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hγ' : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
    have key : ∀ j, ‖amp γ ζ ψ j x / ρ - z j‖ ≤ 1 / 10 := fun j => by
      have e1 : ζ j = ρ * z j := by
        simp only [ζ, z, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm (a := j)]
        push_cast; ring
      rw [← hεB]
      refine norm_amp_div_sub_le hρ hρε hε1 hB0 ?_ ?_ hψ (hB j x hx)
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        split_ifs <;> norm_num
      · rw [e1, mul_div_cancel_left₀ _ hρ', sub_self, norm_zero]; exact hε.le
    -- the relation for `t`
    have h1 : ∑ j, (t j : ℂ) * fderiv ℝ w x (𝐞 j) = 0 := by
      apply Complex.ext
      · simpa [gu] using htu
      · simpa [gv] using htv
    have h2 : ∑ j, (t j : ℂ) * (amp γ ζ ψ j x / ρ) = 0 := by
      have e : ∀ j, (t j : ℂ) * fderiv ℝ w x (𝐞 j) =
          ez ζ x * ρ / γ x * ((t j : ℂ) * (amp γ ζ ψ j x / ρ)) := fun j => by
        rw [fderiv_isoSol hγ2 hpos ζ hs.smooth x j]; field_simp
      simp only [e, ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero (mul_ne_zero
        (IsotropicExponentialData3D.ez_ne_zero _ _) hρ') hγ')
    have h3 : (t a : ℂ) + t b * Complex.I = -∑ j, (t j : ℂ) * (amp γ ζ ψ j x / ρ - z j) := by
      have e : ∑ j, (t j : ℂ) * z j = t a + t b * Complex.I := by
        have hi : ∀ a j : Fin 3, ((if a = j then (1 : ℝ) else 0 : ℝ) : ℂ) =
            if a = j then 1 else 0 :=
          fun a j => by split_ifs <;> simp
        simp only [z, hi, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        simp
      simp only [mul_sub, Finset.sum_sub_distrib, h2, e]
      ring
    have h4 : ‖(t a : ℂ) + t b * Complex.I‖ ≤ 1 / 10 * ∑ j, |t j| := by
      rw [h3, norm_neg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (key j) (abs_nonneg _)
    have h5 := (Complex.abs_re_le_norm _).trans h4
    have h6 := (Complex.abs_im_le_norm _).trans h4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at h5 h6
    exact ⟨h5, h6⟩
  obtain ⟨u₀, u₁, a0, a1, s0, s1, g0⟩ := pair 0 1 (by decide)
  obtain ⟨u₂, u₃, a2, a3, s2, s3, g2⟩ := pair 2 0 (by decide)
  refine ⟨![u₀, u₁, u₂, u₃], fun l => ?_, fun l => ?_, fun x hx v hv => ?_⟩
  · fin_cases l
    exacts [a0, a1, a2, a3]
  · fin_cases l
    exacts [s0, s1, s2, s3]
  · obtain ⟨e0, e1⟩ := g0 x hx v (hv 0) (hv 1)
    obtain ⟨e2, -⟩ := g2 x hx v (hv 2) (hv 3)
    rw [Fin.sum_univ_three] at e0 e1 e2
    have p0 := abs_nonneg (v 0)
    have p1 := abs_nonneg (v 1)
    have p2 := abs_nonneg (v 2)
    ext j
    fin_cases j
    · exact abs_eq_zero.1 (by linarith : |v 0| = 0)
    · exact abs_eq_zero.1 (by linarith : |v 1| = 0)
    · exact abs_eq_zero.1 (by linarith : |v 2| = 0)

end MathlibExt.Analysis.Scattering.SpanningSolutions3D
