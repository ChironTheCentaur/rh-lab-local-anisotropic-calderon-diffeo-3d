/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D
public import MathlibExt.Analysis.Scattering.SobolevFatouLimit

/-!
# Interior `L⁶` / `L⁴` integrability of the gradient of a weak anisotropic solution on `ℝ³`

AH79B rung 3c, part 3 (assembly). In the setting of `MollifiedAnisoWeakSol3D` (`ub ∈ L²` with
weak gradient `G ∈ L²` on an open `V`, `G` solving `∫ Σ A_ij Gᵢ ∂ⱼφ = 0`, `Aᵀ` `c`-elliptic,
`‖Aᵀ‖ ≤ Λ`, entries `C¹` and `K_A`-Lipschitz), let `ζ ∈ C²_c` with `tsupport ζ ⊆ K`,
`cthickening δ K ⊆ V`, `|ζ| ≤ Z`, `‖∇ζ‖ ≤ D`. Then for every direction `j`:

* `integral_norm_sq_fderiv_cutoff_le`: `u_ε = ζ · ∂ⱼ(ρ_ε ⋆ ub)` has
  `∫ ‖Du_ε‖² ≤ cutoffBound` for every `0 < ε < δ`, with `cutoffBound` free of `ε`
  (from `mollified_caccioppoli_h2`, `fderiv_rmoll_eq_rmoll` and Young);
* `exists_seq_tendsto_ae_rmoll`: along `ε_k → 0`, `ρ_{ε_k} ⋆ Gⱼ → Gⱼ` a.e.;
* `eLpNorm_six_cutoff_mul_le`: **`ζ Gⱼ ∈ L⁶(ℝ³)`**, with
  `‖ζ Gⱼ‖_{L⁶} ≤ C_GNS · √cutoffBound` (Gagliardo–Nirenberg–Sobolev through a.e. limits,
  `SobolevFatouLimit.eLpNorm_six_le_of_ae_tendsto`);
* `eLpNorm_four_restrict_le_of_cutoff_eq_one`: **`Gⱼ ∈ L⁴(S)`** on every measurable `S` where
  `ζ = 1`, `‖Gⱼ‖_{L⁴(S)} ≤ ‖ζ Gⱼ‖_{L⁶} · |S|^{1/12}`.

## Honest scope

Standard interior regularity (`H²_loc` plus Sobolev embedding), not new mathematics. The cutoff
`ζ` and its bounds are hypotheses; the instance for the Dirichlet lifts of `BoxSobolevH1DtN3D`
(rung 3d) is not in this file. Nothing here concerns `SolenoidalInjective` or
`HasGaugeSolenoidalSplit` (both remain open).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D

open MeasureTheory Metric Real Set Topology Filter InnerProductSpace Module
open scoped Gradient RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D
open MathlibExt.Analysis.Scattering.SobolevFatouLimit
open MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

lemma norm_gradient_eq (f : R3 → ℝ) (x : R3) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient]
  exact (InnerProductSpace.toDual ℝ R3).symm.norm_map _

lemma eLpNorm_two_eq_sqrt {F : Type*} [NormedAddCommGroup F] {f : R3 → F}
    (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
    ENNReal.toReal_ofNat, one_div]
  simp only [Real.rpow_two]

/-- The `ε`-free bound on `∫ ‖D(ζ ∂ⱼ w_ε)‖²`. -/
noncomputable def cutoffBound (c Λ Z D : ℝ) (KA : ℝ≥0) (G : Fin 3 → R3 → ℝ) (j : Fin 3) : ℝ :=
  2 * (2 / c) * ((4 * Λ ^ 2 / c + 1) * (D ^ 2 * ∫ x, G j x ^ 2) + (1 / c + 1) *
      (Z ^ 2 * (9 * ((KA : ℝ) * friedConst 3 (ev3 j)) ^ 2 * ∑ i : Fin 3, ∫ x, G i x ^ 2)))
    + 2 * (D ^ 2 * ∫ x, G j x ^ 2)

/-- **Uniform `H¹` bound for `u_ε = ζ ∂ⱼ w_ε`.** -/
theorem integral_norm_sq_fderiv_cutoff_le {V K : Set R3} {δ ε : ℝ}
    (hKV : cthickening δ K ⊆ V) (hε : 0 < ε) (hεδ : ε < δ) {ub : R3 → ℝ}
    (hub : MemLp ub 2 volume) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hG : ∀ i, MemLp (G i) 2 volume) (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) (hwe : IsWeakAnisoSolOn V A G) {c Λ : ℝ} (hc : 0 < c)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ ⟪anisoOp A x ξ, ξ⟫) (hΛ : ∀ x, ‖anisoOp A x‖ ≤ Λ)
    {ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) (hζK : tsupport ζ ⊆ K)
    {Z D : ℝ} (hZ : ∀ x, |ζ x| ≤ Z) (hD : ∀ x, ‖∇ ζ x‖ ≤ D) (j : Fin 3) :
    ∫ x, ‖fderiv ℝ (fun y => ζ y * fderiv ℝ (rmoll ε ub) y (ev3 j)) x‖ ^ 2 ≤
      cutoffBound c Λ Z D KA G j := by
  set g : R3 → ℝ := fun y => fderiv ℝ (rmoll ε ub) y (ev3 j) with hg_def
  have hw : ContDiff ℝ 3 (rmoll ε ub) := contDiff_rmoll hε hub
  have hg : ContDiff ℝ 2 g := (hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- continuity of the pieces
  have hcζ' : Continuous fun x => ‖∇ ζ x‖ := by
    simp_rw [norm_gradient_eq]; exact (hζ1.continuous_fderiv one_ne_zero).norm
  have hcg' : Continuous fun x => ‖∇ g x‖ := by
    simp_rw [norm_gradient_eq]; exact (hg1.continuous_fderiv one_ne_zero).norm
  have hI1 : Integrable (fun x => g x ^ 2 * ‖∇ ζ x‖ ^ 2) volume :=
    ((hg.continuous.pow 2).mul (hcζ'.pow 2)).integrable_of_hasCompactSupport
      (hζc.mono' fun x hx => by
        by_contra hx'
        have : ∇ ζ x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ hx']; simp
        exact hx (by simp [this]))
  have hI2 : Integrable (fun x => ζ x ^ 2 * ‖∇ g x‖ ^ 2) volume :=
    ((hζ.continuous.pow 2).mul (hcg'.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hζc fun x hx => by simp [hx])
  -- the first-order term: `∫ g² ‖∇ζ‖² ≤ D² ∫ Gⱼ²`
  have hJ1 : ∫ x, g x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ D ^ 2 * ∫ x, G j x ^ 2 := by
    have hR := memLp_rmoll_and_integral_sq_le hε (hG j)
    have hpt : ∀ x, g x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ D ^ 2 * rmoll ε (G j) x ^ 2 := fun x => by
      by_cases hx : x ∈ tsupport ζ
      · have hb : closedBall x ε ⊆ V :=
          (closedBall_subset_cthickening (hζK hx) ε).trans
            ((cthickening_mono hεδ.le K).trans hKV)
        simp only [hg_def]
        rw [fderiv_rmoll_eq_rmoll hub hwg hε hb j, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD x) 2)
          (sq_nonneg _)
      · have : ∇ ζ x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ hx]; simp
        simp only [this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        positivity
    calc ∫ x, g x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ ∫ x, D ^ 2 * rmoll ε (G j) x ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
            (hR.1.integrable_sq.const_mul _) (Eventually.of_forall hpt)
      _ = D ^ 2 * ∫ x, rmoll ε (G j) x ^ 2 := integral_const_mul _ _
      _ ≤ D ^ 2 * ∫ x, G j x ^ 2 := mul_le_mul_of_nonneg_left hR.2 (sq_nonneg _)
  -- the second-order term from the mollified H² estimate
  have hC := mollified_caccioppoli_h2 hKV hε hεδ hub hA hAL hG hAG hwg hwe hc hell hΛ hζ hζc
    hζK hZ (ev3 j)
  have hJ2 : ∫ x, ζ x ^ 2 * ‖∇ g x‖ ^ 2 ≤ (2 / c) * ((4 * Λ ^ 2 / c + 1) *
      (D ^ 2 * ∫ x, G j x ^ 2) + (1 / c + 1) *
      (Z ^ 2 * (9 * ((KA : ℝ) * friedConst 3 (ev3 j)) ^ 2 * ∑ i : Fin 3, ∫ x, G i x ^ 2))) := by
    have h4 : (0 : ℝ) ≤ 4 * Λ ^ 2 / c + 1 := by positivity
    have hb := hC.trans (add_le_add (mul_le_mul_of_nonneg_left hJ1 h4) le_rfl)
    refine ((le_div_iff₀' (by positivity : (0 : ℝ) < c / 2)).mpr hb).trans (le_of_eq ?_)
    field_simp
  -- pointwise product rule
  have hpt : ∀ x, ‖fderiv ℝ (fun y => ζ y * g y) x‖ ^ 2 ≤
      2 * (ζ x ^ 2 * ‖∇ g x‖ ^ 2) + 2 * (g x ^ 2 * ‖∇ ζ x‖ ^ 2) := fun x => by
    have hd : fderiv ℝ (fun y => ζ y * g y) x = ζ x • fderiv ℝ g x + g x • fderiv ℝ ζ x :=
      fderiv_mul ((hζ1.differentiable one_ne_zero) x) ((hg1.differentiable one_ne_zero) x)
    rw [hd, norm_gradient_eq, norm_gradient_eq]
    have h1 := norm_add_le (ζ x • fderiv ℝ g x) (g x • fderiv ℝ ζ x)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : ‖ζ x • fderiv ℝ g x + g x • fderiv ℝ ζ x‖ ^ 2 ≤
        (|ζ x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ ζ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (|ζ x| * ‖fderiv ℝ g x‖ - |g x| * ‖fderiv ℝ ζ x‖), sq_abs (ζ x),
      sq_abs (g x)]
  calc ∫ x, ‖fderiv ℝ (fun y => ζ y * g y) x‖ ^ 2
      ≤ ∫ x, (2 * (ζ x ^ 2 * ‖∇ g x‖ ^ 2) + 2 * (g x ^ 2 * ‖∇ ζ x‖ ^ 2)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((hI2.const_mul 2).add (hI1.const_mul 2)) (Eventually.of_forall hpt)
    _ = 2 * (∫ x, ζ x ^ 2 * ‖∇ g x‖ ^ 2) + 2 * ∫ x, g x ^ 2 * ‖∇ ζ x‖ ^ 2 := by
        rw [integral_add (hI2.const_mul 2) (hI1.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ cutoffBound c Λ Z D KA G j := by
        unfold cutoffBound
        have := mul_le_mul_of_nonneg_left hJ2 (by norm_num : (0 : ℝ) ≤ 2)
        have := mul_le_mul_of_nonneg_left hJ1 (by norm_num : (0 : ℝ) ≤ 2)
        linarith


/-- **A.e. convergence of mollifications along a sequence** `ε_k ∈ (0, δ)`. -/
theorem exists_seq_tendsto_ae_rmoll {f : R3 → ℝ} (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k < δ) ∧
      ∀ᵐ x ∂volume, Tendsto (fun k => rmoll (ε k) f x) atTop (𝓝 (f x)) := by
  set e : ℕ → ℝ := fun n => δ / ((n + 2 : ℕ) : ℝ) with he_def
  have hepos : ∀ n, 0 < e n := fun n => div_pos hδ (by positivity)
  have helt : ∀ n, e n < δ := fun n => by
    rw [he_def, div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have he0 : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hepos⟩
    exact (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
  have hI := (tendsto_integral_sq_rmoll_sub hf).comp he0
  have hmem : ∀ n, MemLp (fun x => rmoll (e n) f x - f x) 2 volume := fun n =>
    (memLp_rmoll_and_integral_sq_le (hepos n) hf).1.sub hf
  have hL : Tendsto (fun n => eLpNorm (rmoll (e n) f - f) 2 volume) atTop (𝓝 0) := by
    have hEq : (fun n => eLpNorm (rmoll (e n) f - f) 2 volume) =
        fun n => ENNReal.ofReal (Real.sqrt (∫ x, (rmoll (e n) f x - f x) ^ 2)) := by
      funext n
      rw [show rmoll (e n) f - f = fun x => rmoll (e n) f x - f x from rfl,
        eLpNorm_two_eq_sqrt (hmem n)]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp hI)
    simpa [Function.comp_def] using this
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL).exists_seq_tendsto_ae
  exact ⟨fun k => e (ns k), fun k => ⟨hepos _, helt _⟩, hns⟩

/-- **Interior `L⁶` bound:** `‖ζ Gⱼ‖_{L⁶(ℝ³)} ≤ C_GNS · √cutoffBound` (AH79B rung 3c part 3). -/
theorem eLpNorm_six_cutoff_mul_le {V K : Set R3} {δ : ℝ} (hKV : cthickening δ K ⊆ V)
    (hδ : 0 < δ) {ub : R3 → ℝ} (hub : MemLp ub 2 volume) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hG : ∀ i, MemLp (G i) 2 volume) (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) (hwe : IsWeakAnisoSolOn V A G) {c Λ : ℝ} (hc : 0 < c)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ ⟪anisoOp A x ξ, ξ⟫) (hΛ : ∀ x, ‖anisoOp A x‖ ≤ Λ)
    {ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) (hζK : tsupport ζ ⊆ K)
    {Z D : ℝ} (hZ : ∀ x, |ζ x| ≤ Z) (hD : ∀ x, ‖∇ ζ x‖ ≤ D) (j : Fin 3) :
    eLpNorm (fun x => ζ x * G j x) 6 volume ≤
      SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2 *
        ENNReal.ofReal (Real.sqrt (cutoffBound c Λ Z D KA G j)) := by
  obtain ⟨ε, hεb, hae⟩ := exists_seq_tendsto_ae_rmoll (hG j) hδ
  set u : ℕ → R3 → ℝ := fun k y => ζ y * fderiv ℝ (rmoll (ε k) ub) y (ev3 j) with hu_def
  have hu : ∀ k, ContDiff ℝ 1 (u k) := fun k =>
    (hζ.of_le (by norm_num)).mul
      (((contDiff_rmoll (hεb k).1 hub (n := 2)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const)
  have hc' : ∀ k, HasCompactSupport (u k) := fun k => hζc.mul_right
  have hb : ∀ k, eLpNorm (fderiv ℝ (u k)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (cutoffBound c Λ Z D KA G j)) := fun k => by
    have hm : MemLp (fderiv ℝ (u k)) 2 volume :=
      ((hu k).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport ((hc' k).fderiv (𝕜 := ℝ))
    rw [eLpNorm_two_eq_sqrt hm]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (integral_norm_sq_fderiv_cutoff_le hKV (hεb k).1 (hεb k).2 hub hA hAL hG hAG hwg hwe hc
        hell hΛ hζ hζc hζK hZ hD j))
  have hf : AEStronglyMeasurable (fun x => ζ x * G j x) volume :=
    hζ.continuous.aestronglyMeasurable.mul (hG j).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k => u k x) atTop (𝓝 (ζ x * G j x)) := by
    filter_upwards [hae] with x hx
    by_cases hxs : x ∈ tsupport ζ
    · refine (hx.const_mul (ζ x)).congr fun k => ?_
      have hbx : closedBall x (ε k) ⊆ V :=
        (closedBall_subset_cthickening (hζK hxs) (ε k)).trans
          ((cthickening_mono (hεb k).2.le K).trans hKV)
      simp only [hu_def]
      rw [fderiv_rmoll_eq_rmoll hub hwg (hεb k).1 hbx j]
    · have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      simp only [hu_def, h0, zero_mul]
      exact tendsto_const_nhds
  exact eLpNorm_six_le_of_ae_tendsto volume (finrank_euclideanSpace_fin) hu hc' hb hf hlim

/-- **Interior `L⁴` integrability of the weak gradient** on any measurable `S` where `ζ = 1`. -/
theorem eLpNorm_four_restrict_le_of_cutoff_eq_one {ζ : R3 → ℝ} (hζ : Continuous ζ)
    {g : R3 → ℝ} (hg : AEStronglyMeasurable g volume) {S : Set R3} (hS : MeasurableSet S)
    (hζ1 : ∀ x ∈ S, ζ x = 1) :
    eLpNorm g 4 (volume.restrict S) ≤
      eLpNorm (fun x => ζ x * g x) 6 volume * volume S ^ (1 / (4 : ℝ) - 1 / 6) := by
  have h := eLpNorm_four_restrict_le (μ := volume)
    (hζ.aestronglyMeasurable.mul hg : AEStronglyMeasurable (fun x => ζ x * g x) volume) S
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) h
  exact (ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx => by simp [hζ1 x hx])

end MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D
