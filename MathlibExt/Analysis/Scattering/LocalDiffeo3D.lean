/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global extension of a local diffeomorphism

A smooth map of a finite dimensional space that fixes `0` and has the identity as its derivative
there agrees, near `0`, with a smooth diffeomorphism of the whole space.

## Main results

* `exists_inverse_of_small`: `id + k` is a smooth diffeomorphism when `‖Dk‖ ≤ 1 / 2`.
* `exists_global_diffeo`: the extension, by a cut-off of `y - id`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace MathlibExt.Analysis.Scattering.LocalDiffeo3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `id + k` is a smooth diffeomorphism when `k` is smooth with `‖Dk‖ ≤ 1 / 2`. -/
theorem exists_inverse_of_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : E → E} (hk : ContDiff ℝ ∞ k)
    (hb : ∀ x, ‖fderiv ℝ k x‖ ≤ 1 / 2) :
    ∃ X : E → E, ContDiff ℝ ∞ X ∧ (∀ x, X (x + k x) = x) ∧ ∀ z, X z + k (X z) = z := by
  have hkd := hk.differentiable (by simp)
  have hF : ContDiff ℝ ∞ fun x => x + k x := contDiff_id.add hk
  have happ : ApproximatesLinearOn (fun x => x + k x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := k)
      (fun z _ => hkd z) (fun z _ => hb z) (mem_univ y) (mem_univ x)
    have e : x + k x - (y + k y) -
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) = k x - k y := by
      simp; abel
    rw [e]
    simpa using h
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        ext; exact ContinuousLinearMap.norm_id
      rw [this, inv_one]
      exact NNReal.half_lt_self one_ne_zero
  set e := happ.toHomeomorph _ hc
  have hinj : ∀ x, Function.Injective (ContinuousLinearMap.id ℝ E + fderiv ℝ k x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun w hw0 => ?_
    have h1 : w = -(fderiv ℝ k x w) := by
      rw [eq_neg_iff_add_eq_zero]; simpa using hw0
    have h2 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
      calc ‖w‖ = ‖fderiv ℝ k x w‖ := by conv_lhs => rw [h1, norm_neg]
        _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hb x)
    exact norm_le_zero_iff.1 (by linarith)
  have hG : ContDiff ℝ ∞ e.symm := by
    refine e.contDiff_symm (f₀' := fun x => (LinearEquiv.ofInjectiveEndo
      ((ContinuousLinearMap.id ℝ E + fderiv ℝ k x : E →L[ℝ] E) : E →ₗ[ℝ] E)
      (hinj x)).toContinuousLinearEquiv) (fun x => ?_) hF
    exact (hasFDerivAt_id x).add (hkd x).hasFDerivAt
  exact ⟨e.symm, hG, fun x => e.symm_apply_apply x, fun z => e.apply_symm_apply z⟩

/-- **Global extension.** A smooth map with `y 0 = 0` and `Dy(0) = 1` agrees near `0` with a smooth
diffeomorphism of the whole space. -/
theorem exists_global_diffeo {y : E → E} (hy : ContDiff ℝ ∞ y) (h0 : y 0 = 0)
    (h1 : fderiv ℝ y 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∃ Y X : E → E, ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ X ∧ (∀ x, X (Y x) = x) ∧
      (∀ z, Y (X z) = z) ∧ ∀ x ∈ Metric.ball (0 : E) r, Y x = y x := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨G, hG⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set k₀ : E → E := fun x => y x - x
  have hk₀ : ContDiff ℝ ∞ k₀ := hy.sub contDiff_id
  have hk₀d := hk₀.differentiable (by simp)
  have hk₀0 : fderiv ℝ k₀ 0 = 0 := by
    rw [show k₀ = fun x => y x - id x from rfl, fderiv_fun_sub (hy.differentiable (by simp) 0)
      differentiableAt_id, h1, fderiv_id, sub_self]
  set η : ℝ := (2 * (1 + 2 * G))⁻¹
  have hη : 0 < η := by positivity
  -- `Dk₀` is small near `0`
  have hcont : Continuous fun x => ‖fderiv ℝ k₀ x‖ := (hk₀.continuous_fderiv (by simp)).norm
  have hnear : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ k₀ x‖ < η := by
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [hk₀0] using hη
  obtain ⟨s, hs, hsη⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r : ℝ := s / 3
  have hr : 0 < r := by positivity
  have hd : ∀ x ∈ Metric.ball (0 : E) s, ‖fderiv ℝ k₀ x‖ ≤ η := fun x hx => (hsη x hx).le
  have hval : ∀ x ∈ Metric.ball (0 : E) s, ‖k₀ x‖ ≤ η * ‖x‖ := fun x hx => by
    have h := (convex_ball (0 : E) s).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := k₀)
      (fun z _ => hk₀d z) hd (Metric.mem_ball_self hs) hx
    simpa [k₀, h0] using h
  -- the cut-off
  set k : E → E := fun x => χ (r⁻¹ • x) • k₀ x
  have hscale : ContDiff ℝ ∞ fun x : E => χ (r⁻¹ • x) := hχ.comp (contDiff_const_smul r⁻¹)
  have hk : ContDiff ℝ ∞ k := hscale.smul hk₀
  have hfs : ∀ x, HasFDerivAt (fun x : E => χ (r⁻¹ • x))
      ((fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) x := fun x =>
    (hχ.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r⁻¹)
  have hb : ∀ x, ‖fderiv ℝ k x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : ‖x‖ < s
    · have hx' : x ∈ Metric.ball (0 : E) s := by simpa using hx
      have hD := ((hfs x).smul (hk₀d x).hasFDerivAt).fderiv
      rw [show fderiv ℝ k x = _ from hD]
      have b1 : ‖χ (r⁻¹ • x)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      have b2 : ‖(fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ * ‖k₀ x‖ ≤
          2 * G * η := by
        by_cases hx2 : ‖x‖ ≤ 2 * r
        · have c1 : ‖(fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
              G * r⁻¹ := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            have : ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ r⁻¹ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
            exact mul_le_mul (hG _) this (norm_nonneg _) hG0
          calc _ ≤ G * r⁻¹ * (η * (2 * r)) :=
                mul_le_mul c1 ((hval x hx').trans (by gcongr)) (norm_nonneg _) (by positivity)
            _ = 2 * G * η := by field_simp
        · have hz : r⁻¹ • x ∉ tsupport χ := fun h => hx2 (by
            rw [χ.tsupport_eq] at h
            have h' : ‖r⁻¹ • x‖ ≤ 2 := by simpa using h
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr] at h'
            linarith)
          have hz' : fderiv ℝ χ (r⁻¹ • x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
          rw [hz', ContinuousLinearMap.zero_comp, norm_zero, zero_mul]; positivity
      calc _ ≤ ‖χ (r⁻¹ • x)‖ * ‖fderiv ℝ k₀ x‖ +
            ‖(fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ * ‖k₀ x‖ := by
            refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
            exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
        _ ≤ 1 * η + 2 * G * η := add_le_add (mul_le_mul b1 (hd x hx') (norm_nonneg _) one_pos.le) b2
        _ = 1 / 2 := by simp only [η]; field_simp
    · have hz : k =ᶠ[𝓝 x] fun _ => 0 := by
        have hop : {z : E | 2 * r < ‖z‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds (by
            simp only [mem_ofPred_eq, r]; push Not at hx; linarith)
        filter_upwards [hop] with z hz
        have : χ (r⁻¹ • z) = 0 := χ.zero_of_le_dist (by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hr]
          have : 2 * r < ‖z‖ := hz
          change r * 2 ≤ ‖z‖
          linarith)
        simp [k, this]
      rw [hz.fderiv_eq]; simp
  obtain ⟨X, hX, hX1, hX2⟩ := exists_inverse_of_small hk hb
  refine ⟨r, hr, fun x => x + k x, X, contDiff_id.add hk, hX, hX1, hX2, fun x hx => ?_⟩
  have : χ (r⁻¹ • x) = 1 := χ.one_of_mem_closedBall (by
    have hx' : ‖x‖ < r := by simpa using hx
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hr]
    change ‖x‖ ≤ r * 1
    linarith)
  simp [k, this, k₀]

end MathlibExt.Analysis.Scattering.LocalDiffeo3D
