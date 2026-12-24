/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Sobolev bound for a.e. limits of smooth functions (`AH79B` rung 3c, part 1)

Part of the interior-regularity step of the AH79B interior route (`HANDOFF_R3.md`). Mathlib's
Gagliardo–Nirenberg–Sobolev inequality `eLpNorm_le_eLpNorm_fderiv_of_eq` holds for `C¹` compactly
supported functions. Here it is passed to an almost-everywhere limit by Fatou
(`eLpNorm_lim_le_liminf_eLpNorm`): if `C¹` compactly supported `u k` converge a.e. to `f` and
`‖D u k‖_{Lᵖ} ≤ C` uniformly, then `‖f‖_{Lᵖ'} ≤ C_GNS · C` with `1/p' = 1/p - 1/n`. In `ℝ³` with
`p = 2` this is `L⁶`, and on a set of finite measure Hölder gives `L⁴`
(`eLpNorm_four_restrict_le`).

The functions to which this will be applied are `ζ ∂_j (ρ_ε * u)` for the weak solution `u`; the
uniform bound comes from `AnisoCaccioppoliH2Smooth.caccioppoli_h2_dir`. That application is not
in this file. `SolenoidalInjective` and `HasGaugeSolenoidalSplit` remain open.
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.Scattering.SobolevFatouLimit

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **GNS passes to a.e. limits.** -/
theorem eLpNorm_le_of_ae_tendsto (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → F} (hu : ∀ k, ContDiff ℝ 1 (u k)) (hc : ∀ k, HasCompactSupport (u k))
    {p p' : ℝ≥0} (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹)
    {C : ℝ≥0∞} (hb : ∀ k, eLpNorm (fderiv ℝ (u k)) p μ ≤ C)
    {f : E → F} (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => u k x) atTop (𝓝 (f x))) :
    eLpNorm f p' μ ≤ SNormLESNormFDerivOfEqConst F μ p * C := by
  have hmeas : ∀ k, AEStronglyMeasurable (u k) μ := fun k => (hu k).continuous.aestronglyMeasurable
  calc eLpNorm f p' μ ≤ atTop.liminf fun k => eLpNorm (u k) p' μ :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas f hf hlim
    _ ≤ SNormLESNormFDerivOfEqConst F μ p * C := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        calc eLpNorm (u k) p' μ
            ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (fderiv ℝ (u k)) p μ :=
              eLpNorm_le_eLpNorm_fderiv_of_eq μ (hu k) (hc k) hp hn hp'
          _ ≤ SNormLESNormFDerivOfEqConst F μ p * C := by gcongr; exact hb k

/-- The three-dimensional `L² → L⁶` instance. -/
theorem eLpNorm_six_le_of_ae_tendsto (μ : Measure E) [μ.IsAddHaarMeasure]
    (h3 : finrank ℝ E = 3)
    {u : ℕ → E → F} (hu : ∀ k, ContDiff ℝ 1 (u k)) (hc : ∀ k, HasCompactSupport (u k))
    {C : ℝ≥0∞} (hb : ∀ k, eLpNorm (fderiv ℝ (u k)) 2 μ ≤ C)
    {f : E → F} (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => u k x) atTop (𝓝 (f x))) :
    eLpNorm f 6 μ ≤ SNormLESNormFDerivOfEqConst F μ 2 * C := by
  have := eLpNorm_le_of_ae_tendsto μ hu hc (p := 2) (p' := 6) (by norm_num) (by rw [h3]; norm_num)
    (by rw [h3]; norm_num) (C := C) (fun k => by simpa using hb k) hf hlim
  simpa using this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Hölder on a set of finite measure: `‖f‖_{L⁴(S)} ≤ ‖f‖_{L⁶} · μ(S)^{1/12}`. -/
theorem eLpNorm_four_restrict_le {μ : Measure E} {f : E → F} (hf : AEStronglyMeasurable f μ)
    (S : Set E) :
    eLpNorm f 4 (μ.restrict S) ≤ eLpNorm f 6 μ * μ S ^ (1 / (4 : ℝ) - 1 / 6) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (μ := μ.restrict S)
    (by norm_num) hf.restrict
  rw [Measure.restrict_apply_univ] at h
  have e : (1 / ENNReal.toReal 4 - 1 / ENNReal.toReal 6 : ℝ) = 1 / 4 - 1 / 6 := by norm_num
  rw [e] at h
  exact h.trans (mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _)

end

end MathlibExt.Analysis.Scattering.SobolevFatouLimit
