/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicExponentials3D
public import MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-!
# Pairing two solutions at an isotropic background

Third step towards local uniqueness, up to a change of coordinates, near `γ² · 1`. If `H` has the
boundary data of zero, every solution `u` of the background equation has a corrector `w`, zero off
the ball that carries `H`, such that `u + w` solves the equation of `γ² · 1 + H`
(`HasCorrectors`). Testing with a second background solution `v` leaves `∫ H ∇(u + w) · ∇v = 0`.

The solutions are only `C²`, so the weak equations are first extended to `C¹` test functions.

## Main results

* `IsWeakDivFree.c1`, `IsWeakGrad.c1`: weak equations tested with `C¹` functions.
* `pairing_zero`: the identity `∫ H ∇(u + w) · ∇v = 0`.
* `norm_pairing_le`: its form for two exponential solutions, with a quadratic error.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff InnerProductSpace Convolution

namespace MathlibExt.Analysis.Scattering.IsotropicPairing3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
open MathlibExt.Analysis.Scattering.IsotropicLargeSolutions3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicExponentials3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### `C¹` test functions -/

/-- A compactly supported `C¹` function is a uniform limit, with its gradient, of smooth ones. -/
theorem exists_smooth_approx {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) : ∃ φ' : R3 → ℂ, ContDiff ℝ ∞ φ' ∧ HasCompactSupport φ' ∧
      ∀ x, ‖φ' x - φ x‖ ≤ ε ∧ ‖fderiv ℝ φ' x - fderiv ℝ φ x‖ ≤ ε := by
  have cd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨r₁, h1, u1⟩ := Metric.uniformContinuous_iff.1
    (hφc.uniformContinuous_of_continuous hφ.continuous) ε hε
  obtain ⟨r₂, h2, u2⟩ := Metric.uniformContinuous_iff.1
    ((hφc.fderiv ℝ).uniformContinuous_of_continuous cd) ε hε
  have hr : 0 < min r₁ r₂ := lt_min h1 h2
  let χ : ContDiffBump (0 : R3) := ⟨min r₁ r₂ / 2, min r₁ r₂, by linarith, by linarith⟩
  have hχl : LocallyIntegrable (χ.normed volume) volume :=
    (χ.contDiff_normed (n := 0)).continuous.locallyIntegrable
  refine ⟨χ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · exact χ.hasCompactSupport_normed.contDiff_convolution_left (n := ⊤) _ χ.contDiff_normed
      hφ.continuous.locallyIntegrable
  · exact χ.hasCompactSupport_normed.convolution _ hφc
  · rw [← dist_eq_norm]
    exact χ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy =>
      (u1 ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _))).le
  · have e : fderiv ℝ (χ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
        (χ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ φ) x :=
      (hφc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hχl hφ x).fderiv
    rw [e, ← dist_eq_norm]
    exact χ.dist_normed_convolution_le cd.aestronglyMeasurable fun y hy =>
      (u2 ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))).le

theorem norm_partial_sub_le {φ φ' : R3 → ℂ} {ε : ℝ} {x : R3}
    (h : ‖fderiv ℝ φ' x - fderiv ℝ φ x‖ ≤ ε) (i : Fin 3) :
    ‖fderiv ℝ φ' x (𝐞 i) - fderiv ℝ φ x (𝐞 i)‖ ≤ ε := by
  have := (fderiv ℝ φ' x - fderiv ℝ φ x).le_opNorm (𝐞 i)
  simpa using this.trans (by simpa using h)

/-- A product of an integrable and a bounded continuous function. -/
theorem integrable_mul_cont {f φ : R3 → ℂ} (hf : Integrable f) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : Integrable fun x => f x * φ x := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact hf.mul_bdd hφ.aestronglyMeasurable (Eventually.of_forall hC)

theorem norm_integral_sub_le {f φ φ' : R3 → ℂ} (hf : Integrable f) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ' : Continuous φ') (hφc' : HasCompactSupport φ') {ε : ℝ}
    (h : ∀ x, ‖φ' x - φ x‖ ≤ ε) :
    ‖(∫ x, f x * φ x) - ∫ x, f x * φ' x‖ ≤ ε * ∫ x, ‖f x‖ := by
  rw [← integral_sub (integrable_mul_cont hf hφ hφc) (integrable_mul_cont hf hφ' hφc'),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul ε) (Eventually.of_forall fun x => ?_)
  rw [← mul_sub, norm_mul, mul_comm, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- A number at most `ε C` for every `ε > 0` is zero. -/
theorem eq_zero_of_forall_le {z : ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ‖z‖ ≤ ε * C) :
    z = 0 := by
  by_contra hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := h (‖z‖ / (2 * (C + 1))) (by positivity)
  have h2 : ‖z‖ / (2 * (C + 1)) * C ≤ ‖z‖ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- `div F = 0` tested with `C¹` functions. -/
theorem IsWeakDivFree.c1 {F : Fin 3 → R3 → ℂ} (h : IsWeakDivFree F) (hF : ∀ i, Integrable (F i))
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = 0 := by
  have hc : ∀ {φ : R3 → ℂ}, ContDiff ℝ 1 φ → ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) :=
    fun h i => (h.continuous_fderiv (by simp)).clm_apply continuous_const
  refine eq_zero_of_forall_le (C := ∑ i, ∫ x, ‖F i x‖)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => norm_nonneg _) fun ε hε => ?_
  obtain ⟨φ', h1, h2, h3⟩ := exists_smooth_approx hφ hφc hε
  rw [← sub_zero (∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i)), ← h φ' h1 h2, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact norm_integral_sub_le (hF i) (hc hφ i) (hφc.fderiv_apply (𝕜 := ℝ) _)
    (hc (h1.of_le (by simp)) i) (h2.fderiv_apply (𝕜 := ℝ) _)
    fun x => norm_partial_sub_le (h3 x).2 i

/-- A weak gradient tested with `C¹` functions. -/
theorem IsWeakGrad.c1 {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (h : IsWeakGrad w g) (hw : Integrable w)
    (hg : ∀ i, Integrable (g i)) {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (i : Fin 3) : ∫ x, w x * fderiv ℝ φ x (𝐞 i) = -∫ x, g i x * φ x := by
  have hc : ∀ {φ : R3 → ℂ}, ContDiff ℝ 1 φ → Continuous fun x => fderiv ℝ φ x (𝐞 i) :=
    fun h => (h.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_forall_le (C := (∫ x, ‖w x‖) + ∫ x, ‖g i x‖)
    (add_nonneg (integral_nonneg fun x => norm_nonneg _) (integral_nonneg fun x => norm_nonneg _))
    fun ε hε => ?_
  obtain ⟨φ', h1, h2, h3⟩ := exists_smooth_approx hφ hφc hε
  have h0 := h φ' h1 h2 i
  have e : (∫ x, w x * fderiv ℝ φ x (𝐞 i)) + ∫ x, g i x * φ x =
      ((∫ x, w x * fderiv ℝ φ x (𝐞 i)) - ∫ x, w x * fderiv ℝ φ' x (𝐞 i)) +
        ((∫ x, g i x * φ x) - ∫ x, g i x * φ' x) := by rw [h0]; ring
  rw [e, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_integral_sub_le hw (hc hφ) (hφc.fderiv_apply (𝕜 := ℝ) _)
      (hc (h1.of_le (by simp))) (h2.fderiv_apply (𝕜 := ℝ) _) fun x => norm_partial_sub_le (h3 x).2 i
  · exact norm_integral_sub_le (hg i) hφ.continuous hφc h1.continuous h2 fun x => (h3 x).1

/-- A `C¹` function agrees near a ball with a compactly supported one. -/
theorem exists_cutoff_c1 {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ φ' : R3 → ℂ, ContDiff ℝ 1 φ' ∧ HasCompactSupport φ' ∧ ∀ x ∈ Metric.closedBall (0 : R3) R,
      φ' x = φ x ∧ fderiv ℝ φ' x = fderiv ℝ φ x := by
  let χ : ContDiffBump (0 : R3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hs : HasCompactSupport fun x => ((χ x : ℝ) : ℂ) :=
    χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  refine ⟨fun x => ((χ x : ℝ) : ℂ) * φ x, (ofRealCLM.contDiff.comp χ.contDiff).mul hφ,
    hs.mul_right, fun x hx => ?_⟩
  have h : (fun x => ((χ x : ℝ) : ℂ) * φ x) =ᶠ[nhds x] φ := by
    have : Metric.ball (0 : R3) (R + 1) ∈ nhds x := Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith) hx)
    filter_upwards [this] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]; simp
  exact ⟨h.eq_of_nhds, h.fderiv_eq⟩

/-- An `L²` function supported in a ball is integrable. -/
theorem integrable_of_ball {f : R3 → ℂ} (hf : MemLp f 2) {R : ℝ}
    (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : Integrable f := by
  have h := integrable_mul_ew hf hs 0
  simpa [ew] using h

/-- An `L²` function supported in a ball, times a continuous function, is integrable. -/
theorem integrable_ball_mul {f c : R3 → ℂ} (hf : MemLp f 2) {R : ℝ}
    (hs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) (hc : Continuous c) :
    Integrable fun x => f x * c x := by
  have h : MemLp (fun x => c x * f x) 2 := memLp_mul_ball hc hf hs
  refine (integrable_of_ball (R := R) h fun x hx => ?_).congr
    (Eventually.of_forall fun x => mul_comm _ _)
  rw [hs x hx, mul_zero]

/-! ### Correctors -/

/-- The weak form of `div (γ² V) = 0` in the ball of radius `R'`. -/
def IsBackground (γ : R3 → ℝ) (R' : ℝ) (V : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0 : R3) R' →
    ∑ i, ∫ x, ((γ x ^ 2 : ℝ) : ℂ) * V i x * fderiv ℝ φ x (𝐞 i) = 0

/-- `w`, with weak gradient `g`, vanishes off the ball of radius `R`, and `U + g` satisfies the
equation of `γ² · 1 + H` in the ball of radius `R'`. -/
structure IsCorrector (γ : R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (R R' : ℝ)
    (U : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop where
  memLp : MemLp w 2
  memLp_grad : ∀ i, MemLp (g i) 2
  zero_off : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0
  grad_zero_off : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0
  grad : IsWeakGrad w g
  eqn : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) R' →
      ∑ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * (U i x + g i x) + fluxOf H U g i x) *
        fderiv ℝ φ x (𝐞 i) = 0

/-- Every `C²` solution of the background equation in the ball of radius `R'` has a corrector. -/
def HasCorrectors (γ : R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (R R' : ℝ) : Prop :=
  ∀ u : R3 → ℂ, ContDiff ℝ 2 u → IsBackground γ R' (fun i x => fderiv ℝ u x (𝐞 i)) →
    ∃ (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ), IsCorrector γ H R R' (fun i x => fderiv ℝ u x (𝐞 i)) w g

/-- For `H = 0` the corrector is zero. -/
theorem hasCorrectors_zero (γ : R3 → ℝ) (R R' : ℝ) : HasCorrectors γ (fun _ => 0) R R' :=
  fun u _ hb => ⟨0, fun _ => 0, MemLp.zero, fun _ => MemLp.zero, fun _ _ => rfl, fun _ _ _ => rfl,
    fun φ _ _ i => by simp, fun φ h1 h2 h3 => by simpa [fluxOf] using hb φ h1 h2 h3⟩

/-- **A background solution is orthogonal to correctors.** -/
theorem background_corrector {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) {R R' : ℝ} (hR : 0 ≤ R)
    (hRR : R < R') {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hb : IsBackground γ R' fun i x => fderiv ℝ v x (𝐞 i)) {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hw : MemLp w 2) (hg : ∀ i, MemLp (g i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g) :
    ∑ i, ∫ x, g i x * (((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ v x (𝐞 i)) = 0 := by
  set q : Fin 3 → R3 → ℂ := fun i x => ((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ v x (𝐞 i)
  have cq : ∀ i, ContDiff ℝ 1 (q i) := fun i =>
    (ofRealCLM.contDiff.comp ((hγ.of_le (by simp)).pow 2)).mul
      ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have cdq : ∀ i, Continuous fun x => fderiv ℝ (q i) x (𝐞 i) := fun i =>
    ((cq i).continuous_fderiv (by simp)).clm_apply continuous_const
  have cD : Continuous fun x => ∑ i, fderiv ℝ (q i) x (𝐞 i) :=
    continuous_finsetSum _ fun i _ => cdq i
  -- the equation holds almost everywhere in the ball
  have hae : ∀ᵐ x, x ∈ Metric.ball (0 : R3) R' → ∑ i, fderiv ℝ (q i) x (𝐞 i) = 0 := by
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (cD.locallyIntegrable.locallyIntegrableOn _) fun ρ hρ hρc hρs => ?_
    have cρ : ContDiff ℝ ∞ fun x => (ρ x : ℂ) := ofRealCLM.contDiff.comp hρ
    have sρ : HasCompactSupport fun x => (ρ x : ℂ) := hρc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
    have h0 := hb _ cρ sρ ((tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) ρ).trans hρs)
    have cdρ : ∀ i, Continuous fun x => fderiv ℝ (fun x => (ρ x : ℂ)) x (𝐞 i) := fun i =>
      (cρ.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : ∀ i, Integrable fun x => fderiv ℝ (q i) x (𝐞 i) * (ρ x : ℂ) := fun i =>
      ((cdq i).mul cρ.continuous).integrable_of_hasCompactSupport sρ.mul_left
    have ibp : ∀ i, ∫ x, q i x * fderiv ℝ (fun x => (ρ x : ℂ)) x (𝐞 i) =
        -∫ x, fderiv ℝ (q i) x (𝐞 i) * (ρ x : ℂ) := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume) (i1 i)
        (((cq i).continuous.mul (cdρ i)).integrable_of_hasCompactSupport
          (sρ.fderiv_apply (𝕜 := ℝ) _).mul_left)
        (((cq i).continuous.mul cρ.continuous).integrable_of_hasCompactSupport sρ.mul_left)
        (fun x _ => (cq i).differentiable (by simp) x) (fun x _ => cρ.differentiable (by simp) x)
    rw [Finset.sum_congr rfl fun i _ => ibp i, Finset.sum_neg_distrib, neg_eq_zero,
      ← integral_finsetSum _ fun i _ => i1 i] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_smul, ← Finset.sum_mul]
    ring
  have hw1 := integrable_of_ball hw hws
  have hg1 := fun i => integrable_of_ball (hg i) (hgs i)
  have key : ∀ i, ∫ x, g i x * q i x = -∫ x, w x * fderiv ℝ (q i) x (𝐞 i) := fun i => by
    obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_c1 (cq i) hR
    have h := IsWeakGrad.c1 hgrad hw1 hg1 h1 h2 i
    have e1 : ∫ x, w x * fderiv ℝ φ x (𝐞 i) = ∫ x, w x * fderiv ℝ (q i) x (𝐞 i) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R
        · simp only [(h3 x hx).2]
        · simp [hws x hx])
    have e2 : ∫ x, g i x * φ x = ∫ x, g i x * q i x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : R3) R
        · simp only [(h3 x hx).1]
        · simp [hgs i x hx])
    rw [← e1, ← e2, h, neg_neg]
  have iw : ∀ i, Integrable fun x => w x * fderiv ℝ (q i) x (𝐞 i) := fun i =>
    integrable_ball_mul hw hws (cdq i)
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_neg_distrib, neg_eq_zero,
    ← integral_finsetSum _ fun i _ => iw i]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with x hx
  rw [← Finset.mul_sum]
  by_cases h : x ∈ Metric.closedBall (0 : R3) R
  · rw [hx (Metric.closedBall_subset_ball hRR h), mul_zero]; rfl
  · rw [hws x h, zero_mul]; rfl

/-- **The pairing of two solutions**: `∫ H ∇(u + w) · ∇v = 0`. -/
theorem pairing_zero {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) {R R' δ : ℝ} (hR : 0 ≤ R)
    (hRR : R < R') {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) {U : Fin 3 → R3 → ℂ} (hU : ∀ i, Continuous (U i)) (hUb : IsBackground γ R' U)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (hvb : IsBackground γ R' fun i x => fderiv ℝ v x (𝐞 i))
    {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (h : IsCorrector γ H R R' U w g) :
    ∑ i, ∫ x, fluxOf H U g i x * fderiv ℝ v x (𝐞 i) = 0 := by
  have hdiv := isWeakDivFree_of_local hγ hR hRR hHm hHs hHb hδ hU h.memLp_grad h.grad_zero_off
    hUb h.eqn
  have hfl := memLp_fluxOf hHm hHs hHb hδ hU h.memLp_grad
  have hfs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → fluxOf H U g i x = 0 := fun i x hx => by
    simp [fluxOf, hHs x hx]
  have cγ : Continuous fun x => ((γ x ^ 2 : ℝ) : ℂ) := continuous_ofReal.comp (hγ.continuous.pow 2)
  have cv : ∀ i, Continuous fun x => fderiv ℝ v x (𝐞 i) := fun i =>
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hγg := fun i => memLp_mul_ball cγ (h.memLp_grad i) (h.grad_zero_off i)
  have hγgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → ((γ x ^ 2 : ℝ) : ℂ) * g i x = 0 :=
    fun i x hx => by rw [h.grad_zero_off i x hx, mul_zero]
  obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_c1 (hv.of_le (by norm_num)) hR
  have h4 := IsWeakDivFree.c1 hdiv (fun i => integrable_of_ball ((hγg i).add (hfl i))
    fun x hx => by
      rw [hγgs i x hx, hfs i x hx, add_zero]) h1 h2
  have h5 := background_corrector hγ hR hRR hv hvb h.memLp h.memLp_grad h.zero_off
    h.grad_zero_off h.grad
  have j1 : ∀ i, Integrable fun x => g i x * (((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ v x (𝐞 i)) :=
    fun i => integrable_ball_mul (h.memLp_grad i) (h.grad_zero_off i) (cγ.mul (cv i))
  have j2 : ∀ i, Integrable fun x => fluxOf H U g i x * fderiv ℝ v x (𝐞 i) := fun i =>
    integrable_ball_mul (hfl i) (hfs i) (cv i)
  have e : ∀ i, ∫ x, (((γ x ^ 2 : ℝ) : ℂ) * g i x + fluxOf H U g i x) * fderiv ℝ φ x (𝐞 i) =
      (∫ x, g i x * (((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ v x (𝐞 i))) +
        ∫ x, fluxOf H U g i x * fderiv ℝ v x (𝐞 i) := fun i => by
    rw [← integral_add (j1 i) (j2 i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp only [(h3 x hx).2]; ring
    · simp [h.grad_zero_off i x hx, hfs i x hx]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, h5, zero_add] at h4
  exact h4

end MathlibExt.Analysis.Scattering.IsotropicPairing3D
