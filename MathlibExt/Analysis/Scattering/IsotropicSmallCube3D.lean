/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.EllipticSmoothness3D
public import MathlibExt.Analysis.Scattering.IsotropicLocalUniqueness3D
public import MathlibExt.Analysis.Scattering.LocalDiffeo3D

/-!
# Local uniqueness near every smooth isotropic background, on small cubes

For every smooth `γ > 0` with `γ² · 1` elliptic and Lipschitz, the conclusion of
`IsotropicLocalUniqueness3D.local_uniqueness` holds on all cubes `Q_ℓ` with `ℓ ≤ ℓ₀(γ)`. There is no
hypothesis on solutions.

## Route

Real and imaginary parts of two exponential solutions with large frequencies have gradients close
to multiples of `e₁`, `e₂`, `e₃` at `0`. They are smooth in the interior by `EllipticSmoothness3D`.
Three linear combinations of them have the identity as their derivative at `0`, and agree near `0`
with a smooth diffeomorphism of `ℝ³` by `LocalDiffeo3D`.

## Main results

* `exists_local_coordinates`: three smooth solutions on a ball whose derivative at `0` is `1`.
* `local_uniqueness_small_cube`: the theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal ContDiff Topology Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicSmallCube3D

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

/-- The operator in terms of partial derivatives. -/
theorem divAnisoOpR_iso (γ u : R3 → ℝ) (x : R3) :
    divAnisoOpR (fun y => γ y ^ 2 • (1 : M3)) u x =
      ∑ i, gradVec (fun z => γ z ^ 2 * gradVec u z i) x i := by
  unfold divAnisoOpR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [gradVec]
  · intro j _ hj; simp [hj.symm]
  · simp

/-- A classical solution solves `Δu = -∇ log γ² · ∇u`. -/
theorem laplace_of_divAnisoOpR {γ u : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hu : ContDiff ℝ 2 u) {x : R3} (h : divAnisoOpR (fun y => γ y ^ 2 • (1 : M3)) u x = 0) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (𝐞 i)) x (𝐞 i) =
      ∑ i, -logGrad γ i x * fderiv ℝ u x (𝐞 i) := by
  have hp : γ x ^ 2 ≠ 0 := pow_ne_zero 2 (hpos x).ne'
  have h1 : ∀ i, gradVec (fun z => γ z ^ 2 * gradVec u z i) x i =
      gradVec (fun y => γ y ^ 2) x i * fderiv ℝ u x (𝐞 i) +
        γ x ^ 2 * fderiv ℝ (fun y => fderiv ℝ u y (𝐞 i)) x (𝐞 i) := fun i =>
    gradVec_mul ((hγ.pow 2).differentiable (by simp) x)
      (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        (by norm_num) x) i
  rw [divAnisoOpR_iso] at h
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have e : ∑ i, -logGrad γ i x * fderiv ℝ u x (𝐞 i) =
      -(γ x ^ 2)⁻¹ * ∑ i, gradVec (fun y => γ y ^ 2) x i * fderiv ℝ u x (𝐞 i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [logGrad]; ring
  rw [e, eq_neg_of_add_eq_zero_left h, neg_mul_neg, inv_mul_cancel_left₀ hp]

/-- A `C²` solution on a cube agrees with a smooth solution on every smaller ball. -/
theorem exists_smooth_solution {R L : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    {γ u : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (hu : ContDiff ℝ 2 u)
    (h : ∀ x ∈ boxSetND b3 L, divAnisoOpR (fun y => γ y ^ 2 • (1 : M3)) u x = 0) :
    ∃ v : R3 → ℝ, ContDiff ℝ ∞ v ∧ (∀ x ∈ Metric.ball (0 : R3) R, v =ᶠ[𝓝 x] u) ∧
      ∀ x ∈ Metric.ball (0 : R3) R,
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec v z i) x i = 0 := by
  have hbox : Metric.ball (0 : R3) (L / 2) ⊆ boxSetND b3 L :=
    IsotropicExponentials3D.ball_subset_boxSetND (by linarith)
  obtain ⟨v, hv, hvu⟩ := exists_smooth_eq (R' := L / 2) hR (by linarith) hu
    (β := fun i x => -logGrad γ i x) (fun i => (contDiff_logGrad hγ hpos i).neg)
    fun x hx => laplace_of_divAnisoOpR hγ hpos hu (h x (hbox hx))
  have he : ∀ x ∈ Metric.ball (0 : R3) R, v =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz using hvu z hz
  refine ⟨v, hv, he, fun x hx => ?_⟩
  have h1 := h x (hbox (Metric.ball_subset_ball (by linarith) hx))
  rw [divAnisoOpR_iso] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun z => γ z ^ 2 * gradVec v z i) =ᶠ[𝓝 x] fun z => γ z ^ 2 * gradVec u z i := by
    filter_upwards [(he x hx).fderiv (𝕜 := ℝ)] with z hz
    simp only [gradVec, hz]
  rw [gradVec, this.fderiv_eq]; rfl

/-- Three smooth solutions on a ball whose gradients at `0` are close to multiples of the coordinate
vectors. -/
theorem exists_three_solutions {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ (s : ℝ) (u : Fin 3 → R3 → ℝ), 0 < s ∧ (∀ l, ContDiff ℝ ∞ (u l)) ∧
      (∀ l, ∀ x ∈ Metric.ball (0 : R3) (1 / 4),
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec (u l) z i) x i = 0) ∧
      ∀ l j, |s * gradVec (u l) 0 j - if l = j then 1 else 0| ≤ 1 / 10 := by
  have hγ2 : ContDiff ℝ 2 γ := contDiff_infty.mp hγ 2
  obtain ⟨q, hq, hγq⟩ := exists_potential_series (L := 1) (θ := 1) one_pos
    (by linarith [Real.pi_gt_three]) hγ hpos
  set B : ℝ := ∑ a, ‖lg γ a 0‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : ∀ a, ‖lg γ a 0‖ ≤ B := fun a =>
    Finset.single_le_sum (f := fun a => ‖lg γ a 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  set ε : ℝ := (10 * (5 + 2 * B))⁻¹
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hεB : (5 + 2 * B) * ε = 1 / 10 := by simp only [ε]; field_simp
  obtain ⟨N, hN, hsol⟩ := exists_isoSol one_pos (by linarith [Real.pi_gt_three]) hγ2 hpos hq hγq hε
  set ρ : ℝ := max N ε⁻¹
  have hρ : 0 < ρ := lt_max_of_lt_left hN
  have hρε : ρ⁻¹ ≤ ε := inv_le_of_inv_le₀ hε (le_max_right _ _)
  -- one exponential solution for each pair of coordinate vectors
  have pair : ∀ a b : Fin 3, a ≠ b → ∃ u v : R3 → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x ∈ Metric.ball (0 : R3) (1 / 4),
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec u z i) x i = 0) ∧
      (∀ x ∈ Metric.ball (0 : R3) (1 / 4),
        ∑ i, gradVec (fun z => γ z ^ 2 * gradVec v z i) x i = 0) ∧
      (∀ j, |γ 0 / ρ * gradVec u 0 j - if a = j then 1 else 0| ≤ 1 / 10) ∧
      ∀ j, |γ 0 / ρ * gradVec v 0 j - if b = j then 1 else 0| ≤ 1 / 10 := by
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
    obtain ⟨u, hu, hue, hus⟩ := exists_smooth_solution (R := 1 / 4) (L := 1)
      (by norm_num) (by norm_num) hγ hpos
      (Complex.reCLM.contDiff.comp hw) hs.re
    obtain ⟨v, hv, hve, hvs⟩ := exists_smooth_solution (R := 1 / 4) (L := 1)
      (by norm_num) (by norm_num) hγ hpos
      (Complex.imCLM.contDiff.comp hw) hs.im
    have h0 : (0 : R3) ∈ Metric.ball (0 : R3) (1 / 4) := Metric.mem_ball_self (by norm_num)
    have hd := (hw.differentiable (by norm_num) 0).hasFDerivAt
    have gu : ∀ j, gradVec u 0 j = (fderiv ℝ w 0 (𝐞 j)).re := fun j => by
      rw [gradVec, (hue 0 h0).fderiv_eq, (Complex.reCLM.hasFDerivAt.comp 0 hd).fderiv]; rfl
    have gv : ∀ j, gradVec v 0 j = (fderiv ℝ w 0 (𝐞 j)).im := fun j => by
      rw [gradVec, (hve 0 h0).fderiv_eq, (Complex.imCLM.hasFDerivAt.comp 0 hd).fderiv]; rfl
    have key : ∀ j, ‖((γ 0 / ρ : ℝ) : ℂ) * fderiv ℝ w 0 (𝐞 j) -
        ((if a = j then (1 : ℝ) else 0 : ℝ) + ((if b = j then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.I)‖ ≤ 1 / 10 := fun j => by
      have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      have hγ' : (γ 0 : ℂ) ≠ 0 := by exact_mod_cast (hpos 0).ne'
      have e1 : ζ j = ρ * ((if a = j then (1 : ℝ) else 0 : ℝ) +
          ((if b = j then (1 : ℝ) else 0 : ℝ) : ℂ) * Complex.I) := by
        simp only [ζ, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm (a := j)]
        push_cast; ring
      have h := norm_amp_div_sub_le (γ := γ) (ζ := ζ) (ψ := ψ) (a := j) (x := 0) (ρ := ρ) (ε := ε)
        (H := B) (z := ((if a = j then (1 : ℝ) else 0 : ℝ) +
          ((if b = j then (1 : ℝ) else 0 : ℝ) : ℂ) * Complex.I)) hρ hρε hε1 hB0 ?_ ?_ hψ (hB j)
      · rw [hεB] at h
        refine le_of_eq_of_le ?_ h
        congr 2
        rw [fderiv_isoSol hγ2 hpos ζ hs.smooth 0 j]
        have : ez ζ 0 = 1 := by simp [ez]
        rw [this]; push_cast; field_simp
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        split_ifs <;> norm_num
      · rw [e1, mul_div_cancel_left₀ _ hρ', sub_self, norm_zero]; exact hε.le
    refine ⟨u, v, hu, hv, hus, hvs, fun j => ?_, fun j => ?_⟩
    · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans (key j))
      rw [gu]; simp
    · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans (key j))
      rw [gv]; simp
  obtain ⟨u₀, u₁, a0, a1, s0, s1, g0, g1⟩ := pair 0 1 (by decide)
  obtain ⟨u₂, -, a2, -, s2, -, g2, -⟩ := pair 2 0 (by decide)
  refine ⟨γ 0 / ρ, ![u₀, u₁, u₂], div_pos (hpos 0) hρ, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · fin_cases l
    exacts [a0, a1, a2]
  · fin_cases l
    exacts [s0, s1, s2]
  · fin_cases l
    exacts [g0, g1, g2]

/-- **Local coordinates.** Near `0` there are three smooth solutions that vanish at `0` and have the
identity as their derivative there. -/
theorem exists_local_coordinates {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ y : R3 → R3, ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ fderiv ℝ y 0 = ContinuousLinearMap.id ℝ R3 ∧
      ∀ l : Fin 3, ∀ x ∈ Metric.ball (0 : R3) (1 / 4),
        ∑ j, gradVec (fun z => γ z ^ 2 * gradVec (fun w => y w l) z j) x j = 0 := by
  obtain ⟨s, u, hs, hu, hsol, hg⟩ := exists_three_solutions hγ hpos
  have hud : ∀ l, Differentiable ℝ (u l) := fun l => (hu l).differentiable (by simp)
  set J : M3 := Matrix.of fun l j => gradVec (u l) 0 j
  have hJ : J.det ≠ 0 := by
    have h1 : (s • J).det ≠ 0 := by
      refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
      have hd : 9 / 10 ≤ ‖(s • J) k k‖ := by
        have := abs_le.1 (hg k k)
        rw [ite_eq_left rfl] at this
        refine le_trans ?_ (le_abs_self _)
        change _ ≤ s * gradVec (u k) 0 k
        linarith [this.1]
      have ho : ∀ j ∈ Finset.univ.erase k, ‖(s • J) k j‖ ≤ 1 / 10 := fun j hj => by
        have := hg k j
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, sub_zero] at this
        exact this
      have := Finset.sum_le_sum ho
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at this
      norm_num only [Nat.cast_ofNat] at this
      linarith
    intro h; exact h1 (by rw [Matrix.det_smul, h, mul_zero])
  have hJJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.2 hJ)
  set y : R3 → R3 := fun x => WithLp.toLp 2 fun l => ∑ m, J⁻¹ l m * (u m x - u m 0)
  have hyl : ∀ l, ContDiff ℝ ∞ fun x => ∑ m, J⁻¹ l m * (u m x - u m 0) := fun l =>
    ContDiff.sum fun m _ => contDiff_const.mul ((hu m).sub contDiff_const)
  have hy : ContDiff ℝ ∞ y := contDiff_euclidean.2 hyl
  have hgl : ∀ l j x, gradVec (fun w => y w l) x j = ∑ m, J⁻¹ l m * gradVec (u m) x j :=
    fun l j x => by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun m x => J⁻¹ l m * (u m x - u m 0))
      fun m _ => (((hud m x).hasFDerivAt.sub_const (u m 0)).const_mul (J⁻¹ l m))
    rw [gradVec, show (fun w => y w l) = fun x => ∑ m, J⁻¹ l m * (u m x - u m 0) from rfl, h.fderiv]
    simp [gradVec]
  refine ⟨y, hy, ?_, ?_, fun l x hx => ?_⟩
  · ext l; simp [y]
  · ext v l
    have hyd := (hy.differentiable (by simp) 0).hasFDerivAt
    have hl := ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).hasFDerivAt.comp 0 hyd).fderiv
    have hv' : v = ∑ j, v j • 𝐞 j := by ext l; fin_cases l <;> simp [Fin.sum_univ_three]
    have h1 : fderiv ℝ y 0 v l = ∑ j, v j * gradVec (fun w => y w l) 0 j := by
      simp only [gradVec]
      rw [show (fun x => y x l) = (EuclideanSpace.proj l : R3 →L[ℝ] ℝ) ∘ y from rfl, hl]
      conv_lhs => rw [hv']
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply]
      simp
    rw [h1]
    have h2 : ∀ j, gradVec (fun w => y w l) 0 j = (1 : M3) l j := fun j => by
      rw [hgl, ← hJJ, Matrix.mul_apply]; rfl
    simp [h2, Matrix.one_apply]
  · have hd : ∀ m j, DifferentiableAt ℝ (fun z => γ z ^ 2 * gradVec (u m) z j) x := fun m j =>
      ((hγ.pow 2).mul (((hu m).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const)).differentiable (by simp) x
    have e : ∀ j, gradVec (fun z => γ z ^ 2 * gradVec (fun w => y w l) z j) x j =
        ∑ m, J⁻¹ l m * gradVec (fun z => γ z ^ 2 * gradVec (u m) z j) x j := fun j => by
      have h := HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun m z => J⁻¹ l m * (γ z ^ 2 * gradVec (u m) z j))
        fun m _ => ((hd m j).hasFDerivAt.const_mul (J⁻¹ l m))
      have e1 : (fun z => γ z ^ 2 * gradVec (fun w => y w l) z j) =
          fun z => ∑ m, J⁻¹ l m * (γ z ^ 2 * gradVec (u m) z j) := by
        funext z; rw [hgl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, gradVec, h.fderiv]
      simp [gradVec]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsol _ x hx, mul_zero, Finset.sum_const_zero]

/-- **Local uniqueness on small cubes, for every smooth isotropic background.** Let `γ > 0` be
smooth, with `γ² · 1` elliptic and Lipschitz. There is `ℓ₀ > 0` such that on every cube `Q_ℓ` with
`ℓ ≤ ℓ₀` the following holds. For `P` of class `C¹⁸`, zero off the cube and small in `C¹⁸`, the
conductivity `γ² · 1 + P` has the same Dirichlet-to-Neumann map as `γ² · 1` if and only if it is the
push-forward of `γ² · 1` by a `C³` diffeomorphism that fixes everything off the open cube. -/
theorem local_uniqueness_small_cube {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) (hE₀ : IsAnisoElliptic c₀ C₀ (isoMat γ)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => isoMat γ x i j) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ ℓ₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
        (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
        (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
        (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x)
        (hE0 : IsAnisoElliptic c C (isoMat γ)),
        MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
        (HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 ↔
          ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
            (fun x => isoMat γ x + P x) = D.push (isoMat γ)) := by
  obtain ⟨y, hy, hy0, hy1, hsol⟩ := exists_local_coordinates hγ hpos
  obtain ⟨r, hr, Y, X, hY, hX, hXY, hYX, hYy⟩ := exists_global_diffeo hy hy0 hy1
  set R₀ := min r (1 / 4)
  have hR₀ : 0 < R₀ := by positivity
  refine ⟨R₀ / 3, by positivity, fun ℓ hℓ hℓ₀ => local_uniqueness hℓ (R₀ := R₀) (by linarith) hc₀ hγ
    hpos hE₀ hAL hY hX hXY hYX fun l x hx => ?_⟩
  have hxr : x ∈ Metric.ball (0 : R3) r := Metric.ball_subset_ball (min_le_left _ _) hx
  have he : (fun w => Y w l) =ᶠ[𝓝 x] fun w => y w l := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with z hz
    rw [hYy z hz]
  rw [← hsol l x (Metric.ball_subset_ball (min_le_right _ _) hx)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (fun z => γ z ^ 2 * gradVec (fun w => Y w l) z j) =ᶠ[𝓝 x]
      fun z => γ z ^ 2 * gradVec (fun w => y w l) z j := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
    simp only [gradVec, hz]
  rw [gradVec, this.fderiv_eq]; rfl

end MathlibExt.Analysis.Scattering.IsotropicSmallCube3D
