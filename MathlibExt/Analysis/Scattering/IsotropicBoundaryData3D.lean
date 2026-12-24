/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicDataBound3D

/-!
# From equal boundary data to correctors near an isotropic background

Let `A₀` be a continuous elliptic matrix field and `A₀ + H` another one, `H = 0` off the cube
`Q_ℓ`. If both have the same Dirichlet-to-Neumann map on `Q_ℓ`, every `C²` solution `G` of
`div (A₀ ∇G) = 0` near the closed cube has a solution `G + U` of `div ((A₀ + H) ∇u) = 0` there,
with `U = 0` off `Q_ℓ`. For `A₀ = γ² · 1` this is `HasCorrectors` of `IsotropicPairing3D`.

## Route

As in `NearConstantBoundaryData3D`: take the solution for `A₀ + H` on `Q_ℓ` with the boundary values
of `G` and extend the difference by zero. The equation holds across the boundary because the two
boundary pairings agree. That `G` is its own solution for `A₀` uses that the extension by zero of
`H¹₀(Q_ℓ)` is a limit of smooth functions supported in a slightly larger cube.

## Main results

* `harmonic_of_weak`: a weak solution near the closed cube is a weak solution on `H¹₀(Q_ℓ)`.
* `exists_real_solution`: the extended solution for a real `G`.
* `hasCorrectors_of_equal_dtn`: equal boundary data give `HasCorrectors`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ContDiff InnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D (openBox3)
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D hiding exists_real_solution
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicPairing3D
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℝ⁴`, the values of `(u, ∇u)`. -/
local notation "R4" => EuclideanSpace ℝ (Fin 4)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

variable {ℓ R' c C : ℝ}

/-- The weak form of `div (A ∇G) = 0` in the ball of radius `R'`, for real functions. -/
def IsRealSol (A : AnisoMatR 3) (R' : ℝ) (G : R3 → ℝ) : Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0 : R3) R' →
    ∑ i, ∫ x, (∑ j, A x i j * gradVec G x j) * gradVec φ x i = 0

theorem integrable_flux0 {A : AnisoMatR 3} (hA : ∀ i j, Continuous fun x => A x i j) {G : R3 → ℝ}
    (hG : ContDiff ℝ 1 G) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (i : Fin 3) : Integrable fun x => (∑ j, A x i j * gradVec G x j) * gradVec φ x i :=
  ((continuous_finsetSum _ fun j _ => (hA i j).mul (continuous_gradVec_coord_h1 hG j)).mul
    (continuous_gradVec_coord_h1 hφ i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).mul_left

theorem bilin_emb {L : ℝ} (hL : 0 < L) {A : AnisoMatR 3} (hS : ∀ x, (A x).IsSymm) {G φ : R3 → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 1 φ) :
    h1AnisoBilin L A (embH1 L hL G hG) (embH1 L hL φ hφ) =
      ∫ x in boxSetND b3 L, ∑ i, (∑ j, A x i j * gradVec G x j) * gradVec φ x i := by
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hG)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp] with x h1 h2
  have h1' : (embH1 L hL G hG).1 x = jet4 G x := h1
  have h2' : (embH1 L hL φ hφ).1 x = jet4 φ x := h2
  have hj : ∀ (f : R3 → ℝ) (j : Fin 3), (jet4 f x) j.succ = gradVec f x j := fun f j => by
    simp [jet4]
  simp only [h1', h2', hj, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(hS x).apply i j]; ring

/-- A weak solution in a ball containing the closed cube is a weak solution on `H¹₀(Q_ℓ)`. -/
theorem harmonic_of_weak (hℓ : 0 < ℓ) (hR : ℓ < R') (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A) {G : R3 → ℝ}
    (hG : ContDiff ℝ 1 G) (hw : IsRealSol A R' G) :
    ∀ e ∈ H10Box3 ℓ hℓ, h1AnisoBilin ℓ A (embH1 ℓ hℓ G hG) e = 0 := fun e he => by
  have hℓL : ℓ < (ℓ + R') / 2 := by linarith
  have hLR : (ℓ + R') / 2 < R' := by linarith
  set L := (ℓ + R') / 2
  have hL : 0 < L := hℓ.trans hℓL
  obtain ⟨F, -, hFe, φ, hφ, hφs, hlim⟩ := exists_extend hℓ hL hℓL he
  have hW : ∀ᵐ x ∂(μBox3 ℓ), ((embH1 ℓ hℓ G hG).1 x : R4) = (embH1 L hL G hG).1 x := by
    have h2 : ∀ᵐ x ∂(μBox3 L), (embH1 L hL G hG).1 x = jet4 G x :=
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hG)).coeFn_toLp
    filter_upwards [(memLp_two_μBox3_of_continuous ℓ (continuous_jet4 hG)).coeFn_toLp,
      ae_mono (Measure.restrict_mono
        (SubCubeFourierGauge3D.boxSetND_b3_mono hℓL.le) le_rfl) h2] with x h1 h3
    rw [h3]; exact h1
  rw [bilin_extend hℓL hW hFe]
  have h1 := (continuous_h1AnisoBilin_right hc hA hE (embH1 L hL G hG)).continuousAt.tendsto.comp
    hlim
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
  have hsub : openBox3 L ⊆ boxSetND b3 L := fun x hx j => by
    rw [InteriorGradientL4DtN3D.inner_b3]; exact ⟨(hx j).1, (hx j).2.le⟩
  have hs : tsupport (φ n) ⊆ Metric.closedBall (0 : R3) L :=
    fun x hx => boxSetND_subset_closedBall hL (hsub (hφs n hx))
  have hφ1 : ContDiff ℝ 1 (φ n) := (hφ n).of_le (by simp)
  have hφc : HasCompactSupport (φ n) := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs
  have h0 := hw (φ n) (hφ n) hφc (hs.trans (Metric.closedBall_subset_ball hLR))
  rw [← integral_finsetSum _ fun i _ => integrable_flux0 hA hG hφ1 hφc i] at h0
  simp only [Function.comp_apply]
  rw [bilin_emb hL (fun x => (hE x).1) hG hφ1, ← h0]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have h2 : ∀ i, gradVec (φ n) x i = 0 := fun i => by
    rw [gradVec, image_eq_zero_of_notMem_tsupport fun h => hx (hsub (hφs n
      (tsupport_fderiv_subset ℝ h)))]
    rfl
  simp [h2]

/-- If `A₀ + H` and `A₀` have the same boundary data on `Q_ℓ` and `H = 0` off `Q_ℓ`, every solution
`G` for `A₀` in a ball containing the closed cube has a solution `G + U` for `A₀ + H` there, with
`U ∈ H¹₀(Q_ℓ)` and `c ‖∇U‖ ≤ ‖H ∇G‖`. -/
theorem exists_real_solution (hℓ : 0 < ℓ) (hR : ℓ < R') (hc : 0 < c) {A₀ : AnisoMatR 3}
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, Continuous fun x => (A₀ x + H x) i j)
    (h0c : ∀ i j : Fin 3, Continuous fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C fun x => A₀ x + H x) (hE0 : IsAnisoElliptic c C A₀)
    (hs : ∀ x, x ∉ boxSetND b3 ℓ → H x = 0) (hdtn : HasEqualWeakH1AnisoDtN hℓ hc hA h0c hE hE0)
    {G : R3 → ℝ} (hG : ContDiff ℝ 2 G) (hw : IsRealSol A₀ R' G) :
    ∃ U ∈ H10Box3 ℓ hℓ, c * √(h1GradNormSq ℓ U) ≤ √(∫ x, ∑ i,
        mulGrad H (embH1 ℓ hℓ G (hG.of_le (by norm_num))) x i ^ 2 ∂(μBox3 ℓ)) ∧
      ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
      ∑ i, ∫ x, (∑ j, (A₀ x + H x) i j * (gradVec G x j + ext0 U j.succ x)) *
        gradVec φ x i = 0 := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  set g := embH1 ℓ hℓ G hG1
  set u := weakAnisoDirichletLift hℓ hc hA hE g
  have hgh := harmonic_of_weak hℓ hR hc h0c hE0 hG1 hw
  have hlift : weakAnisoDirichletLift hℓ hc h0c hE0 g = g :=
    (weakAnisoDirichletLift_unique hℓ hc h0c hE0
      (by rw [sub_self]; exact Submodule.zero_mem _) hgh).symm
  have hHc : ∀ i j, Continuous fun x => H x i j := fun i j =>
    ((hA i j).sub (h0c i j)).congr fun x => by simp
  have hHs : ∀ x, (H x).IsSymm := fun x => by simpa using (hE x).1.sub (hE0 x).1
  refine ⟨u - g, weakAnisoDirichletLift_sub_mem hℓ hc hA hE g,
    lift_sub_grad_le hℓ hc h0c hA hE0 hE hHc hHs hgh, fun φ hφ hφc hφs => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ 2
  have hd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ1
  have hdc : ∀ i, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hφc.fderiv_apply (𝕜 := ℝ) _
  have hfl : ∀ i x, fluxR (fun x => A₀ x + H x - 1) G (u - g) i x =
      ∑ j, (A₀ x + H x) i j * (gradVec G x j + ext0 (u - g) j.succ x) := fun i x => by
    simp [fluxR]
  have iT : ∀ i, Integrable fun x => (∑ j, (A₀ x + H x) i j *
      (gradVec G x j + ext0 (u - g) j.succ x)) * gradVec φ x i := fun i => by
    simp only [← hfl]
    exact integrable_fluxR_mul (by simpa using hA) hG1 (u - g) i (hd i) (hdc i)
  have iS := integrable_flux0 h0c hG1 hφ1 hφc
  -- the boundary data give equal energies against `φ`
  have hB : h1AnisoBilin ℓ (fun x => A₀ x + H x) u (embH1 ℓ hℓ φ hφ1) =
      h1AnisoBilin ℓ A₀ g (embH1 ℓ hℓ φ hφ1) := by
    have h := hdtn G φ hG hφ2
    unfold weakAnisoDtNPairing at h
    rwa [show weakAnisoDirichletLift hℓ hc h0c hE0 (embH1 ℓ hℓ G (hG.of_le (by norm_num))) = g
      from hlift] at h
  have hsub : ∀ᵐ x ∂μBox3 ℓ, ∀ k, ((u - g).1 x : R4) k = (u.1 x : R4) k - jet4 G x k := by
    filter_upwards [Lp.coeFn_sub u.1 g.1,
      (memLp_two_μBox3_of_continuous ℓ (continuous_jet4 hG1)).coeFn_toLp] with x h1 h2 k
    have h1' : (u - g).1 x = u.1 x - g.1 x := h1
    have h2' : g.1 x = jet4 G x := h2
    rw [h1', h2']; rfl
  have hφj : ∀ᵐ x ∂μBox3 ℓ, (embH1 ℓ hℓ φ hφ1).1 x = jet4 φ x :=
    (memLp_two_μBox3_of_continuous ℓ (continuous_jet4 hφ1)).coeFn_toLp
  -- split at the boundary of the cube
  have iT' := integrable_finsetSum Finset.univ fun i _ => iT i
  have iS' := integrable_finsetSum Finset.univ fun i _ => iS i
  have h0 := hw φ hφ hφc hφs
  rw [← integral_finsetSum _ fun i _ => iS i] at h0
  rw [← integral_finsetSum _ fun i _ => iT i]
  have hQ := measurableSet_boxSetND b3 ℓ
  have e1 : ∫ x in boxSetND b3 ℓ, ∑ i, (∑ j, (A₀ x + H x) i j *
      (gradVec G x j + ext0 (u - g) j.succ x)) * gradVec φ x i =
      h1AnisoBilin ℓ (fun x => A₀ x + H x) u (embH1 ℓ hℓ φ hφ1) := by
    refine integral_congr_ae ?_
    filter_upwards [hsub, hφj, ae_restrict_mem hQ] with x h1 h2 hx
    have hs' : ∀ i j, (A₀ x + H x) i j = (A₀ x + H x) j i := fun i j => (hE x).1.apply j i
    simp only [ext0, indicator_of_mem hx, h1, h2, dotProduct, Matrix.mulVec]
    have hj : ∀ (f : R3 → ℝ) (j : Fin 3), (jet4 f x) j.succ = gradVec f x j := fun f j => by
      simp [jet4]
    simp only [hj, add_sub_cancel, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs' j i]; ring
  have e2 := bilin_emb hℓ (fun x => (hE0 x).1) hG1 hφ1
  have e3 : ∫ x in (boxSetND b3 ℓ)ᶜ, ∑ i, (∑ j, (A₀ x + H x) i j *
      (gradVec G x j + ext0 (u - g) j.succ x)) * gradVec φ x i =
      ∫ x in (boxSetND b3 ℓ)ᶜ, ∑ i, (∑ j, A₀ x i j * gradVec G x j) * gradVec φ x i := by
    refine setIntegral_congr_fun hQ.compl fun x hx => ?_
    simp [hs x hx, ext0_of_notMem _ _ hx]
  rw [← integral_add_compl hQ iT', e1, e3, hB, e2, integral_add_compl hQ iS', h0]

/-! ### Correctors -/

theorem gradVec_reC {f : R3 → ℂ} (hf : Differentiable ℝ f) (x : R3) (i : Fin 3) :
    gradVec (fun y => (f y).re) x i = (fderiv ℝ f x (𝐞 i)).re := by
  have h := reCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  rw [gradVec, show (fun y => (f y).re) = reCLM ∘ f from rfl, h.fderiv]; rfl

theorem gradVec_imC {f : R3 → ℂ} (hf : Differentiable ℝ f) (x : R3) (i : Fin 3) :
    gradVec (fun y => (f y).im) x i = (fderiv ℝ f x (𝐞 i)).im := by
  have h := imCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  rw [gradVec, show (fun y => (f y).im) = imCLM ∘ f from rfl, h.fderiv]; rfl

/-- The background `γ² · 1`. -/
def isoMat (γ : R3 → ℝ) : AnisoMatR 3 := fun x => γ x ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem sum_isoMat (γ : R3 → ℝ) (x : R3) (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ j, isoMat γ x i j * f j = γ x ^ 2 * f i := by
  simp [isoMat, Matrix.one_apply]

theorem integrable_background {γ : R3 → ℝ} (hγ : Continuous γ) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (i : Fin 3) :
    Integrable fun x => ((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ u x (𝐞 i) * fderiv ℝ φ x (𝐞 i) :=
  (((continuous_ofReal.comp (hγ.pow 2)).mul
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left

/-- The real and imaginary parts of a background solution are background solutions. -/
theorem isRealSol_parts {γ : R3 → ℝ} (hγ : Continuous γ) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    (hb : IsBackground γ R' fun i x => fderiv ℝ u x (𝐞 i)) :
    IsRealSol (isoMat γ) R' (fun x => (u x).re) ∧ IsRealSol (isoMat γ) R' fun x => (u x).im := by
  have hud := hu.differentiable (by simp)
  have key : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R' →
      ∑ i, ∫ x, ((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ u x (𝐞 i) * (gradVec φ x i : ℂ) = 0 ∧
      ∀ i, Integrable fun x => ((γ x ^ 2 : ℝ) : ℂ) * fderiv ℝ u x (𝐞 i) * (gradVec φ x i : ℂ) := by
    intro φ hφ hφc hφs
    have cφ : ContDiff ℝ ∞ fun x => (φ x : ℂ) := ofRealCLM.contDiff.comp hφ
    have sφ : HasCompactSupport fun x => (φ x : ℂ) := hφc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
    have hd : ∀ x i, fderiv ℝ (fun x => (φ x : ℂ)) x (𝐞 i) = (gradVec φ x i : ℂ) := fun x i => by
      have hd := ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
      rw [show (fun x => (φ x : ℂ)) = ofRealCLM ∘ φ from rfl, hd.fderiv]; rfl
    have h1 := hb _ cφ sφ ((tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) φ).trans hφs)
    have h2 := integrable_background hγ hu (cφ.of_le (by simp)) sφ
    simp only [hd] at h1 h2
    exact ⟨h1, h2⟩
  constructor <;> intro φ hφ hφc hφs <;> obtain ⟨h1, h2⟩ := key φ hφ hφc hφs
  · have h := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← reCLM_apply, ← reCLM.integral_comp_comm (h2 i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [sum_isoMat, gradVec_reC hud, reCLM_apply, re_mul_ofReal, re_ofReal_mul]
  · have h := congrArg Complex.im h1
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← imCLM_apply, ← imCLM.integral_comp_comm (h2 i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [sum_isoMat, gradVec_imC hud, imCLM_apply, im_mul_ofReal, im_ofReal_mul]

/-- The extension of an `H¹₀` function by zero has the extended gradient as weak gradient, for
complex functions and test functions. -/
theorem isWeakGrad_ext (hℓ : 0 < ℓ) {U V : H1Box3 ℓ} (hU : U ∈ H10Box3 ℓ hℓ)
    (hV : V ∈ H10Box3 ℓ hℓ) : IsWeakGrad (fun x => (ext0 U 0 x : ℂ) + ext0 V 0 x * I)
      fun i x => (ext0 U i.succ x : ℂ) + ext0 V i.succ x * I := by
  intro φ hφ hφc i
  have ha : ContDiff ℝ ∞ fun x => (φ x).re := reCLM.contDiff.comp hφ
  have hb : ContDiff ℝ ∞ fun x => (φ x).im := imCLM.contDiff.comp hφ
  have hac : HasCompactSupport fun x => (φ x).re := hφc.comp_left (g := Complex.re) rfl
  have hbc : HasCompactSupport fun x => (φ x).im := hφc.comp_left (g := Complex.im) rfl
  have hd : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      MemLp (fun x => gradVec f x i) 2 := fun hf hfc =>
    (continuous_gradVec_coord_h1 (hf.of_le (by simp)) i).memLp_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) _)
  have hl : ∀ x, fderiv ℝ φ x (𝐞 i) = ((gradVec (fun x => (φ x).re) x i : ℝ) : ℂ) +
      (gradVec (fun x => (φ x).im) x i : ℝ) * I := fun x => by
    rw [gradVec_re hφ, gradVec_im hφ, re_add_im]
  have m1 := ha.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hac
  have m2 := hb.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hbc
  calc _ = ∫ x, ((ext0 U 0 x : ℂ) + ext0 V 0 x * I) *
        (((gradVec (fun x => (φ x).re) x i : ℝ) : ℂ) +
          (gradVec (fun x => (φ x).im) x i : ℝ) * I) := by simp only [hl]
    _ = -∫ x, ((ext0 U i.succ x : ℂ) + ext0 V i.succ x * I) *
        ((((φ x).re : ℝ) : ℂ) + ((φ x).im : ℝ) * I) := by
      rw [integral_mul_complex ((memLp_ext0 U 0).integrable_mul (hd ha hac))
          ((memLp_ext0 V 0).integrable_mul (hd hb hbc))
          ((memLp_ext0 U 0).integrable_mul (hd hb hbc))
          ((memLp_ext0 V 0).integrable_mul (hd ha hac)),
        integral_mul_complex ((memLp_ext0 U _).integrable_mul m1)
          ((memLp_ext0 V _).integrable_mul m2) ((memLp_ext0 U _).integrable_mul m2)
          ((memLp_ext0 V _).integrable_mul m1),
        weakGrad_ext hℓ hU ha hac, weakGrad_ext hℓ hV hb hbc, weakGrad_ext hℓ hU hb hbc,
        weakGrad_ext hℓ hV ha hac]
      push_cast; ring
    _ = _ := by simp only [re_add_im]

/-- **Equal boundary data give correctors.** If `H` is zero off the cube `Q_ℓ` and `γ² · 1 + H` has
the Dirichlet-to-Neumann map of `γ² · 1` on `Q_ℓ`, then every `C²` solution of the background
equation in a ball of radius `R' > ℓ` has a corrector that vanishes off the ball of radius `ℓ`. -/
theorem hasCorrectors_of_equal_dtn (hℓ : 0 < ℓ) (hR : ℓ < R') (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : Continuous γ) {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, Continuous fun x => (isoMat γ x + H x) i j)
    (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
    (hE : IsAnisoElliptic c C fun x => isoMat γ x + H x) (hE0 : IsAnisoElliptic c C (isoMat γ))
    (hs : ∀ x, x ∉ boxSetND b3 ℓ → H x = 0)
    (hdtn : HasEqualWeakH1AnisoDtN hℓ hc hA h0c hE hE0) : HasCorrectors γ H ℓ R' := by
  intro u hu hb
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hud := hu1.differentiable (by simp)
  obtain ⟨hr, hi⟩ := isRealSol_parts hγ hu1 hb
  have cre : ContDiff ℝ 2 fun x => (u x).re := reCLM.contDiff.comp hu
  have cim : ContDiff ℝ 2 fun x => (u x).im := imCLM.contDiff.comp hu
  obtain ⟨U, hU, -, hUs⟩ := exists_real_solution hℓ hR hc hA h0c hE hE0 hs hdtn cre hr
  obtain ⟨V, hV, -, hVs⟩ := exists_real_solution hℓ hR hc hA h0c hE hE0 hs hdtn cim hi
  have hout : ∀ x, x ∉ Metric.closedBall (0 : R3) ℓ → x ∉ boxSetND b3 ℓ :=
    fun x hx h => hx (boxSetND_subset_closedBall hℓ h)
  refine ⟨fun x => (ext0 U 0 x : ℂ) + ext0 V 0 x * I,
    fun i x => (ext0 U i.succ x : ℂ) + ext0 V i.succ x * I, ?_, fun i => ?_, fun x hx => ?_,
    fun i x hx => ?_, isWeakGrad_ext hℓ hU hV, fun φ hφ hφc hφs => ?_⟩
  · exact (memLp_ext0 U _).ofReal.add ((memLp_ext0 V _).ofReal.mul_const I)
  · exact (memLp_ext0 U _).ofReal.add ((memLp_ext0 V _).ofReal.mul_const I)
  · simp [ext0_of_notMem _ _ (hout x hx)]
  · simp [ext0_of_notMem _ _ (hout x hx)]
  have ha : ContDiff ℝ ∞ fun x => (φ x).re := reCLM.contDiff.comp hφ
  have hb' : ContDiff ℝ ∞ fun x => (φ x).im := imCLM.contDiff.comp hφ
  have hac : HasCompactSupport fun x => (φ x).re := hφc.comp_left (g := Complex.re) rfl
  have hbc : HasCompactSupport fun x => (φ x).im := hφc.comp_left (g := Complex.im) rfl
  have has := (tsupport_comp_subset (g := Complex.re) rfl φ).trans hφs
  have hbs := (tsupport_comp_subset (g := Complex.im) rfl φ).trans hφs
  set q : (R3 → ℝ) → H1Box3 ℓ → Fin 3 → R3 → ℝ := fun G W i x =>
    ∑ j, (isoMat γ x + H x) i j * (gradVec G x j + ext0 W j.succ x)
  have hT : ∀ {G : R3 → ℝ}, ContDiff ℝ 2 G → ∀ (W : H1Box3 ℓ) {f : R3 → ℝ}, ContDiff ℝ ∞ f →
      HasCompactSupport f → ∀ i, Integrable fun x => q G W i x * gradVec f x i := by
    intro G hG W f hf hfc i
    have h := integrable_fluxR_mul (H := fun x => isoMat γ x + H x - 1) (by simpa using hA)
      (hG.of_le (by norm_num)) W i (continuous_gradVec_coord_h1 (hf.of_le (by simp)) i)
      (hfc.fderiv_apply (𝕜 := ℝ) _)
    simpa [fluxR, q] using h
  have hF : ∀ i x, (((γ x ^ 2 : ℝ) : ℂ) * (fderiv ℝ u x (𝐞 i) +
      ((ext0 U i.succ x : ℂ) + ext0 V i.succ x * I)) +
      fluxOf H (fun i x => fderiv ℝ u x (𝐞 i))
        (fun i x => (ext0 U i.succ x : ℂ) + ext0 V i.succ x * I) i x) * fderiv ℝ φ x (𝐞 i) =
      ((q (fun y => (u y).re) U i x : ℂ) + q (fun y => (u y).im) V i x * I) *
      (((gradVec (fun x => (φ x).re) x i : ℝ) : ℂ) +
        (gradVec (fun x => (φ x).im) x i : ℝ) * I) := fun i x => by
    rw [gradVec_re hφ, gradVec_im hφ, re_add_im]
    congr 1
    simp only [q, Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_isoMat, fluxOf,
      gradVec_reC hud, gradVec_imC hud]
    push_cast
    have e : ∀ j, (H x i j : ℂ) * (fderiv ℝ u x (𝐞 j) +
        ((ext0 U j.succ x : ℂ) + ext0 V j.succ x * I)) =
        (H x i j : ℂ) * (((fderiv ℝ u x (𝐞 j)).re : ℂ) + ext0 U j.succ x) +
        (H x i j : ℂ) * (((fderiv ℝ u x (𝐞 j)).im : ℂ) + ext0 V j.succ x) * I := fun j => by
      nth_rw 1 [← re_add_im (fderiv ℝ u x (𝐞 j))]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    nth_rw 1 [← re_add_im (fderiv ℝ u x (𝐞 i))]
    ring
  have hI := fun i => integral_mul_complex (hT cre U ha hac i) (hT cim V hb' hbc i)
    (hT cre U hb' hbc i) (hT cim V ha hac i)
  simp only [hF, hI]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hUs _ ha hac has, hUs _ hb' hbc hbs,
    hVs _ ha hac has, hVs _ hb' hbc hbs]
  simp

end MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
