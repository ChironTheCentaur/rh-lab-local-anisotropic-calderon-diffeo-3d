/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.NearConstantVanishing3D

/-!
# From equal boundary data to exponential solutions near a constant background

Let `H` be a continuous symmetric matrix field on `ℝ³`, zero off the cube `Q_L`, with `1 + H`
uniformly elliptic. If `1 + H` and `1` have the same Dirichlet-to-Neumann map on `Q_L`, then every
exponential `e^{ζ·x}`, `ζ·ζ = 0`, has a solution `e^{ζ·x} + w` of `div ((1 + H) ∇u) = 0` on all of
`ℝ³` with `w = 0` off `Q_L` (`HasExpSolutions`). With `NearConstantVanishing3D` this gives `H = 0`
when also `div H = 0` and `H` is small.

## Route

Let `u` be the `H¹(Q_L)` solution for `1 + H` with the boundary values of the exponential, and
extend `w = u - e^{ζ·x} ∈ H¹₀(Q_L)` by zero. The extension has the extension of `∇w` as weak
gradient, because this holds for `C²` functions that vanish on the boundary. For a test function `φ`
on `ℝ³`, the flux of `u` through the boundary paired with `φ` is the pairing of the
Dirichlet-to-Neumann map of `1 + H`, and that of `e^{ζ·x}` is the pairing for `1`. They are equal,
so the equation holds across the boundary. No unique continuation is needed.

## Main results

* `weakGrad_ext`: extension by zero of `H¹₀(Q_L)`.
* `exists_real_solution`: the extended solution for a real harmonic function.
* `hasExpSolutions_of_equal_dtn`: equal boundary data give `HasExpSolutions`.
* `eq_zero_of_equal_dtn`: local uniqueness from boundary data, in divergence-free coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Extension by zero -/

/-- Component `k` of `(u, ∇u)`, extended by zero off the cube. -/
def ext0 {L : ℝ} (U : H1Box3 L) (k : Fin 4) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) k

theorem ext0_of_notMem {L : ℝ} (U : H1Box3 L) (k : Fin 4) {x : R3} (hx : x ∉ boxSetND b3 L) :
    ext0 U k x = 0 := indicator_of_notMem hx _

theorem memLp_ext0 {L : ℝ} (U : H1Box3 L) (k : Fin 4) : MemLp (ext0 U k) 2 := by
  rw [ext0, memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (Lp.memLp U.1)

theorem inner_ibpTestLp {L : ℝ} (U : H1Ambient L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (j : Fin 3) :
    ⟪U, ibpTestLp L φ hφ j⟫ = ∫ x in boxSetND b3 L,
      ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
        (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).coeFn_toLp]
    with x hx
  have hx' : (ibpTestLp L φ hφ j) x = ibpTestVec φ j x := hx
  have h0 : (ibpTestVec φ j x) 0 = gradVec φ x j := by simp [ibpTestVec]
  have h1 : ∀ i : Fin 3, (ibpTestVec φ j x) i.succ = if i = j then φ x else 0 := fun i => by
    simp [ibpTestVec, Fin.succ_ne_zero]
  rw [hx', EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_succ (n := 3), h0, h1]
  simp [mul_comm]

/-- For `U ∈ H¹₀(Q_L)`, the extension of `∇U` by zero is the weak gradient on `ℝ³` of the extension
of `U` by zero. -/
theorem weakGrad_ext {L : ℝ} (hL : 0 < L) {U : H1Box3 L} (hU : U ∈ H10Box3 L hL)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j : Fin 3) :
    ∫ x, ext0 U 0 x * gradVec φ x j = -∫ x, ext0 U j.succ x * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have key : ⟪U.1, ibpTestLp L φ hφ1 j⟫ = 0 := by
    refine H10Box3_closed_prop hL (P := fun U => ⟪U.1, ibpTestLp L φ hφ1 j⟫ = 0)
      (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const) ?_ U hU
    intro e he hb
    have h := (embH1 L hL φ hφ1).2 e he hb j
    rw [inner_ibpTestLp] at h ⊢
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (he.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x h1 h2
    have h1' : (embH1 L hL e (he.of_le (by norm_num))).1 x = jet4 e x := h1
    have h2' : (embH1 L hL φ hφ1).1 x = jet4 φ x := h2
    rw [h1', h2']
    simp [jet4]; ring
  have hc : Continuous fun x => gradVec φ x j := continuous_gradVec_coord_h1 hφ1 j
  have hcc : HasCompactSupport fun x => gradVec φ x j := hφc.fderiv_apply (𝕜 := ℝ) _
  have i1 : Integrable fun x => ext0 U 0 x * gradVec φ x j :=
    (memLp_ext0 U 0).integrable_mul (hc.memLp_of_hasCompactSupport (p := 2) hcc)
  have i2 : Integrable fun x => ext0 U j.succ x * φ x :=
    (memLp_ext0 U _).integrable_mul (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc)
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← key, inner_ibpTestLp,
    ← integral_indicator (measurableSet_boxSetND b3 L)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L <;> simp [ext0, hx]

/-! ### Solutions with the boundary values of a real harmonic function -/

/-- `(1 + H) (∇G + ∇U)`, with `U` extended by zero. -/
def fluxR {L : ℝ} (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : R3 → ℝ) (U : H1Box3 L) (i : Fin 3)
    (x : R3) : ℝ := ∑ j, (1 + H x) i j * (gradVec G x j + ext0 U j.succ x)

theorem integrable_fluxR_mul {L : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => (1 + H x) i j) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (U : H1Box3 L) (i : Fin 3) {ψ : R3 → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable fun x => fluxR H G U i x * ψ x := by
  have h : (fun x => fluxR H G U i x * ψ x) = fun x => ∑ j,
      (gradVec G x j * ((1 + H x) i j * ψ x) + ext0 U j.succ x * ((1 + H x) i j * ψ x)) := by
    funext x; rw [fluxR, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine integrable_finsetSum _ fun j _ => ?_
  have hc : Continuous fun x => (1 + H x) i j * ψ x := (hHc i j).mul hψ
  have hcc : HasCompactSupport fun x => (1 + H x) i j * ψ x := hψc.mul_left
  exact (((continuous_gradVec_coord_h1 hG j).mul hc).integrable_of_hasCompactSupport
    hcc.mul_left).add ((memLp_ext0 U _).integrable_mul (hc.memLp_of_hasCompactSupport (p := 2) hcc))

/-- If `1 + H` and `1` have the same boundary data on `Q_L` and `H = 0` off `Q_L`, every harmonic
`G` on `ℝ³` has a solution `G + U` of `div ((1 + H) ∇u) = 0` on `ℝ³` with `U ∈ H¹₀(Q_L)`. -/
theorem exists_real_solution {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHc : ∀ i j, Continuous fun x => (1 + H x) i j)
    (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    (hE : IsAnisoElliptic c C fun x => 1 + H x) (hE1 : IsAnisoElliptic c C fun _ : R3 => 1)
    (hs : ∀ x, x ∉ boxSetND b3 L → H x = 0) (hdtn : HasEqualWeakH1AnisoDtN hL hc hHc h1c hE hE1)
    {G : R3 → ℝ} (hG : ContDiff ℝ ∞ G) (hΔ : ∀ x, divAnisoOpR (fun _ => 1) G x = 0)
    (hw : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, gradVec G x i * gradVec φ x i = 0) :
    ∃ U ∈ H10Box3 L hL, ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, fluxR H G U i x * gradVec φ x i = 0 := by
  have hG2 : ContDiff ℝ 2 G := by exact_mod_cast contDiff_infty.mp hG 2
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  set g := embH1 L hL G hG1
  set u := weakAnisoDirichletLift hL hc hHc hE g
  have hlift : weakAnisoDirichletLift hL hc h1c hE1 g = g := by
    refine (weakAnisoDirichletLift_unique hL hc h1c hE1 (by simp) fun e he => ?_).symm
    rw [show g = embH1 L hL G (hG2.of_le (by norm_num)) from rfl,
      h1AnisoBilin_embH1_eq_neg_div (A := fun _ => 1) hL hc (fun _ _ => contDiff_const) hE1 hG2 he]
    simp [hΔ]
  refine ⟨u - g, weakAnisoDirichletLift_sub_mem hL hc hHc hE g, fun φ hφ hφc => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ 2
  have hd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ1
  have hdc : ∀ i, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hφc.fderiv_apply (𝕜 := ℝ) _
  have iT := fun i => integrable_fluxR_mul hHc hG1 (u - g) i (hd i) (hdc i)
  have iS : ∀ i, Integrable fun x => gradVec G x i * gradVec φ x i := fun i =>
    ((continuous_gradVec_coord_h1 hG1 i).mul (hd i)).integrable_of_hasCompactSupport
      (hdc i).mul_left
  -- the boundary data give equal energies against `φ`
  have hB : h1AnisoBilin L (fun x => 1 + H x) u (embH1 L hL φ hφ1) =
      h1AnisoBilin L (fun _ => 1) g (embH1 L hL φ hφ1) := by
    have h := hdtn G φ hG2 hφ2
    unfold weakAnisoDtNPairing at h
    rwa [show weakAnisoDirichletLift hL hc h1c hE1 (embH1 L hL G (hG2.of_le (by norm_num))) = g
      from hlift] at h
  have hsub : ∀ᵐ x ∂μBox3 L, ∀ k, ((u - g).1 x : EuclideanSpace ℝ (Fin 4)) k =
      (u.1 x : EuclideanSpace ℝ (Fin 4)) k - jet4 G x k := by
    filter_upwards [Lp.coeFn_sub u.1 g.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hG1)).coeFn_toLp] with x h1 h2 k
    have h1' : (u - g).1 x = u.1 x - g.1 x := h1
    have h2' : g.1 x = jet4 G x := h2
    rw [h1', h2']; rfl
  have hφj : ∀ᵐ x ∂μBox3 L, (embH1 L hL φ hφ1).1 x = jet4 φ x :=
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp
  have hgj : ∀ᵐ x ∂μBox3 L, g.1 x = jet4 G x :=
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hG1)).coeFn_toLp
  -- split at the boundary of the cube
  have iT' := integrable_finsetSum Finset.univ fun i _ => iT i
  have iS' := integrable_finsetSum Finset.univ fun i _ => iS i
  have h0 := hw φ hφ hφc
  rw [← integral_finsetSum _ fun i _ => iS i] at h0
  rw [← integral_finsetSum _ fun i _ => iT i]
  have hQ := measurableSet_boxSetND b3 L
  have e1 : ∫ x in boxSetND b3 L, ∑ i, fluxR H G (u - g) i x * gradVec φ x i =
      h1AnisoBilin L (fun x => 1 + H x) u (embH1 L hL φ hφ1) := by
    refine integral_congr_ae ?_
    filter_upwards [hsub, hφj, ae_restrict_mem hQ] with x h1 h2 hx
    have hS := (hE x).1
    have hs' : ∀ i j, (1 + H x) i j = (1 + H x) j i := fun i j => hS.apply j i
    simp only [fluxR, ext0, indicator_of_mem hx, h1, h2, dotProduct, Matrix.mulVec]
    have hj : ∀ (f : R3 → ℝ) (j : Fin 3), (jet4 f x) j.succ = gradVec f x j := fun f j => by
      simp [jet4]
    simp only [hj, add_sub_cancel, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs' j i]; ring
  have e2 : ∫ x in boxSetND b3 L, ∑ i, gradVec G x i * gradVec φ x i =
      h1AnisoBilin L (fun _ => 1) g (embH1 L hL φ hφ1) := by
    refine integral_congr_ae ?_
    filter_upwards [hgj, hφj] with x h1 h2
    simp [h1, h2, jet4, dotProduct]
  have e3 : ∫ x in (boxSetND b3 L)ᶜ, ∑ i, fluxR H G (u - g) i x * gradVec φ x i =
      ∫ x in (boxSetND b3 L)ᶜ, ∑ i, gradVec G x i * gradVec φ x i := by
    refine setIntegral_congr_fun hQ.compl fun x hx => ?_
    simp [fluxR, hs x hx, ext0_of_notMem _ _ hx, Matrix.one_apply]
  rw [← integral_add_compl hQ iT', e1, e3, hB, ← e2, integral_add_compl hQ iS', h0]

/-! ### Complex exponentials -/

theorem integral_mul_complex {f f' a b : R3 → ℝ} (h1 : Integrable fun x => f x * a x)
    (h2 : Integrable fun x => f' x * b x) (h3 : Integrable fun x => f x * b x)
    (h4 : Integrable fun x => f' x * a x) :
    ∫ x, ((f x : ℂ) + f' x * I) * ((a x : ℂ) + b x * I) =
      (((∫ x, f x * a x) - ∫ x, f' x * b x : ℝ) : ℂ) +
        (((∫ x, f x * b x) + ∫ x, f' x * a x : ℝ) : ℂ) * I := by
  have i1 : Integrable fun x => ((f x * a x - f' x * b x : ℝ) : ℂ) := (h1.sub h2).ofReal
  have i2 : Integrable fun x => ((f x * b x + f' x * a x : ℝ) : ℂ) * I :=
    (h3.add h4).ofReal.mul_const I
  have e : ∀ x, ((f x : ℂ) + f' x * I) * ((a x : ℂ) + b x * I) =
      ((f x * a x - f' x * b x : ℝ) : ℂ) + ((f x * b x + f' x * a x : ℝ) : ℂ) * I := fun x => by
    push_cast
    linear_combination (f' x * b x : ℂ) * I_sq
  simp only [e]
  rw [integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub h1 h2, integral_add h3 h4]

theorem gradVec_re {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (x : R3) (i : Fin 3) :
    gradVec (fun y => (f y).re) x i = (fderiv ℝ f x (𝐞 i)).re := by
  have h := reCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  rw [gradVec, show (fun y => (f y).re) = reCLM ∘ f from rfl, h.fderiv]; rfl

theorem gradVec_im {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (x : R3) (i : Fin 3) :
    gradVec (fun y => (f y).im) x i = (fderiv ℝ f x (𝐞 i)).im := by
  have h := imCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  rw [gradVec, show (fun y => (f y).im) = imCLM ∘ f from rfl, h.fderiv]; rfl

/-- The weak equation for `e^{ζ·x}` against a real test function, before taking parts. -/
theorem exp_weak {z : Fin 3 → ℂ} (hz : ∑ j, z j ^ 2 = 0) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, z i * ew (-z) x * (gradVec φ x i : ℂ) = 0 := by
  have h := isWeakDivFree_exp hz (fun x => (φ x : ℂ)) (ofRealCLM.contDiff.comp hφ)
    (hφc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp))
  simp only [inv_ew] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hd := ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
  simp only
  rw [show (fun x => (φ x : ℂ)) = ofRealCLM ∘ φ from rfl, hd.fderiv]; rfl

theorem fderiv_ew_neg (z : Fin 3 → ℂ) (x : R3) (i : Fin 3) :
    fderiv ℝ (ew (-z)) x (𝐞 i) = z i * ew (-z) x := by rw [fderiv_ew]; simp

theorem fderiv2_ew_neg (z : Fin 3 → ℂ) (x : R3) (i : Fin 3) :
    fderiv ℝ (fun y => z i * ew (-z) y) x (𝐞 i) = z i ^ 2 * ew (-z) x := by
  rw [fderiv_const_mul ((contDiff_ew (-z)).differentiable (by simp) x)]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [fderiv_ew_neg]; ring

theorem divAnisoOpR_one (G : R3 → ℝ) (x : R3) :
    divAnisoOpR (fun _ => 1) G x = ∑ i, gradVec (fun y => gradVec G y i) x i := by
  unfold divAnisoOpR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [gradVec]
  · intro j _ hj; simp [hj.symm]
  · simp

theorem boxSetND_subset_closedBall {L : ℝ} (hL : 0 < L) :
    boxSetND b3 L ⊆ Metric.closedBall (0 : R3) L := by
  intro x hx
  have h : ∀ j : Fin 3, x j ^ 2 ≤ L ^ 2 / 4 := fun j => by
    have := hx j
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul, mem_Ioc] at this
    nlinarith [this.1, this.2]
  rw [mem_closedBall_zero_iff]
  refine abs_le_of_sq_le_sq' ?_ hL.le |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1, h 2]

/-- **Equal boundary data give exponential solutions.** If `H` is continuous and zero off the cube
`Q_L`, and `1 + H` has the same Dirichlet-to-Neumann map on `Q_L` as `1`, then every exponential
`e^{ζ·x}`, `ζ·ζ = 0`, has a solution of `div ((1 + H) ∇u) = 0` equal to it off the ball of
radius `L`. -/
theorem hasExpSolutions_of_equal_dtn {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHc : ∀ i j, Continuous fun x => (1 + H x) i j)
    (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    (hE : IsAnisoElliptic c C fun x => 1 + H x) (hE1 : IsAnisoElliptic c C fun _ : R3 => 1)
    (hs : ∀ x, x ∉ boxSetND b3 L → H x = 0)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc hHc h1c hE hE1) : HasExpSolutions H L := by
  intro b τ _
  set z := nullVec b τ
  have hz : ∑ j, z j ^ 2 = 0 := sum_sq_nullVec b τ
  have hew := contDiff_ew (-z)
  have hout : ∀ x, x ∉ Metric.closedBall (0 : R3) L → x ∉ boxSetND b3 L :=
    fun x hx h => hx (boxSetND_subset_closedBall hL h)
  have gr : ∀ x i, gradVec (fun y => (ew (-z) y).re) x i = (z i * ew (-z) x).re := fun x i => by
    rw [gradVec_re hew, fderiv_ew_neg]
  have gi : ∀ x i, gradVec (fun y => (ew (-z) y).im) x i = (z i * ew (-z) x).im := fun x i => by
    rw [gradVec_im hew, fderiv_ew_neg]
  have hsm : ∀ i, ContDiff ℝ ∞ fun y => z i * ew (-z) y := fun i => contDiff_const.mul hew
  have hint : ∀ {φ : R3 → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i,
      Integrable fun x => z i * ew (-z) x * (gradVec φ x i : ℂ) := fun {φ} hφ hφc i => by
    have h1 : Continuous fun x => gradVec φ x i :=
      continuous_gradVec_coord_h1 (hφ.of_le (by simp)) i
    have h2 : HasCompactSupport fun x => gradVec φ x i := hφc.fderiv_apply (𝕜 := ℝ) _
    exact ((hsm i).continuous.mul (continuous_ofReal.comp h1)).integrable_of_hasCompactSupport
      (h2.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).mul_left
  obtain ⟨U, hU, hUs⟩ := exists_real_solution hL hc hHc h1c hE hE1 hs hdtn
    (G := fun y => (ew (-z) y).re) (reCLM.contDiff.comp hew)
    (fun x => by
      rw [divAnisoOpR_one]
      simp only [gr, gradVec_re (hsm _), fderiv2_ew_neg]
      rw [← Complex.re_sum, ← Finset.sum_mul, hz]; simp)
    (fun φ hφ hφc => by
      have h := congrArg Complex.re (exp_weak hz hφ hφc)
      rw [Complex.re_sum] at h
      simp only [gr]
      rw [← Complex.zero_re, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← reCLM_apply, ← reCLM.integral_comp_comm (hint hφ hφc i)]
      simp [reCLM_apply])
  obtain ⟨V, hV, hVs⟩ := exists_real_solution hL hc hHc h1c hE hE1 hs hdtn
    (G := fun y => (ew (-z) y).im) (imCLM.contDiff.comp hew)
    (fun x => by
      rw [divAnisoOpR_one]
      simp only [gi, gradVec_im (hsm _), fderiv2_ew_neg]
      rw [← Complex.im_sum, ← Finset.sum_mul, hz]; simp)
    (fun φ hφ hφc => by
      have h := congrArg Complex.im (exp_weak hz hφ hφc)
      rw [Complex.im_sum] at h
      simp only [gi]
      rw [← Complex.zero_im, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← imCLM_apply, ← imCLM.integral_comp_comm (hint hφ hφc i)]
      simp [imCLM_apply])
  refine ⟨fun x => (ext0 U 0 x : ℂ) + ext0 V 0 x * I,
    fun i x => (ext0 U i.succ x : ℂ) + ext0 V i.succ x * I, fun i => ?_, fun x hx => ?_,
    fun i x hx => ?_, fun φ hφ hφc i => ?_, fun φ hφ hφc => ?_⟩
  · exact (memLp_ext0 U _).ofReal.add ((memLp_ext0 V _).ofReal.mul_const I)
  · simp [ext0_of_notMem _ _ (hout x hx)]
  · simp [ext0_of_notMem _ _ (hout x hx)]
  · have ha : ContDiff ℝ ∞ fun x => (φ x).re := reCLM.contDiff.comp hφ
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
    have hr : ∀ x, φ x = (((φ x).re : ℝ) : ℂ) + ((φ x).im : ℝ) * I := fun x => (re_add_im _).symm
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
          weakGrad_ext hL hU ha hac, weakGrad_ext hL hV hb hbc, weakGrad_ext hL hU hb hbc,
          weakGrad_ext hL hV ha hac]
        push_cast; ring
      _ = _ := by simp only [re_add_im]
  · have ha : ContDiff ℝ ∞ fun x => (φ x).re := reCLM.contDiff.comp hφ
    have hb : ContDiff ℝ ∞ fun x => (φ x).im := imCLM.contDiff.comp hφ
    have hac : HasCompactSupport fun x => (φ x).re := hφc.comp_left (g := Complex.re) rfl
    have hbc : HasCompactSupport fun x => (φ x).im := hφc.comp_left (g := Complex.im) rfl
    have hGr : ContDiff ℝ 1 fun y => (ew (-z) y).re :=
      (reCLM.contDiff.comp hew).of_le (by simp)
    have hGi : ContDiff ℝ 1 fun y => (ew (-z) y).im :=
      (imCLM.contDiff.comp hew).of_le (by simp)
    have hT : ∀ {G : R3 → ℝ}, ContDiff ℝ 1 G → ∀ (W : H1Box3 L) {f : R3 → ℝ}, ContDiff ℝ ∞ f →
        HasCompactSupport f → ∀ i, Integrable fun x => fluxR H G W i x * gradVec f x i :=
      fun hG W f hf hfc i => integrable_fluxR_mul hHc hG W i
        (continuous_gradVec_coord_h1 (hf.of_le (by simp)) i) (hfc.fderiv_apply (𝕜 := ℝ) _)
    have hF : ∀ i x, (∑ j, ((1 + H x) i j : ℂ) * (z j * (ew z x)⁻¹ +
        ((ext0 U j.succ x : ℂ) + ext0 V j.succ x * I))) * fderiv ℝ φ x (𝐞 i) =
        ((fluxR H (fun y => (ew (-z) y).re) U i x : ℂ) +
          fluxR H (fun y => (ew (-z) y).im) V i x * I) *
        (((gradVec (fun x => (φ x).re) x i : ℝ) : ℂ) +
          (gradVec (fun x => (φ x).im) x i : ℝ) * I) := fun i x => by
      rw [gradVec_re hφ, gradVec_im hφ, re_add_im]
      congr 1
      simp only [fluxR, gr, gi, inv_ew]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      nth_rw 1 [← re_add_im (z j * ew (-z) x)]
      ring
    have hI := fun i => integral_mul_complex (hT hGr U ha hac i) (hT hGi V hb hbc i)
      (hT hGr U hb hbc i) (hT hGi V ha hac i)
    simp only [hF, hI]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hUs _ ha hac, hUs _ hb hbc, hVs _ ha hac,
      hVs _ hb hbc]
    simp

/-! ### Local uniqueness from boundary data -/

/-- **Local uniqueness from boundary data, in divergence-free coordinates.** For every cube `Q_L`
there is `ε > 0` such that a continuous matrix field `H`, zero off `Q_L`, with `div H = 0` and
`∑ ∫ (1 + |κ|⁵) |Ĥ(κ)|² ≤ ε`, vanishes as soon as `1 + H` and `1` are uniformly elliptic with the
same Dirichlet-to-Neumann map on `Q_L`. -/
theorem eq_zero_of_equal_dtn {L : ℝ} (hL : 0 < L) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (c C : ℝ) (hc : 0 < c) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hHc : ∀ i j, Continuous fun x => (1 + H x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic c C fun x => 1 + H x) (hE1 : IsAnisoElliptic c C fun _ : R3 => 1),
      (∀ x, x ∉ boxSetND b3 L → H x = 0) → (∀ j, IsWeakDivFree fun i x => (H x i j : ℂ)) →
      (∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2) →
      ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 ≤ ε →
      HasEqualWeakH1AnisoDtN hL hc hHc h1c hE hE1 → H = 0 := by
  obtain ⟨ε, hε, h⟩ := eq_zero_of_hasExpSolutions hL.le
  refine ⟨ε, hε, fun c C hc H hHc h1c hE hE1 hs hdiv hint hle hdtn => ?_⟩
  refine h H ?_ (fun x hx => hs x fun hx' => hx (boxSetND_subset_closedBall hL hx')) (fun x => ?_)
    hdiv (hasExpSolutions_of_equal_dtn hL hc hHc h1c hE hE1 hs hdtn) hint hle
  · refine continuous_matrix fun i j => ?_
    exact ((hHc i j).sub (h1c i j)).congr fun x => by simp
  · simpa using (hE x).1.sub Matrix.isSymm_one

end MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
