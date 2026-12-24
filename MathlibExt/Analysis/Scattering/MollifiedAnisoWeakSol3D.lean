/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
public import MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Mollified weak solutions of `div(Aᵀ ∇u) = 0` on `ℝ³` and the Friedrichs commutator

AH79B rung 3c, part 2. Let `V ⊆ ℝ³` be open, `ub ∈ L²(ℝ³)` with weak gradient
`G = (G₀, G₁, G₂) ∈ L²` on `V` (`IsWeakGradOn`), and suppose `G` solves the anisotropic
equation `∫ Σᵢⱼ A_ij Gᵢ ∂ⱼφ = 0` for every smooth test `φ` supported in `V`
(`IsWeakAnisoSolOn`). The real mollification `w_ε = ρ_ε ⋆ ub` (`rmoll`, with the radial
mollifier `moll ε` of `BoxMollifierCaccioppoli3D`) is `C^∞`, and on the set of points whose
closed `ε`-ball lies in `V`:

* `fderiv_rmoll_eq_rmoll`: `∂ⱼ w_ε = ρ_ε ⋆ Gⱼ` (derivative falls on the weak gradient);
* `div_mollFlux_eq_zero`: the mollified flux `mⱼ = Σᵢ ρ_ε ⋆ (A_ij Gᵢ)` is divergence free.

Hence `w_ε` satisfies the weak equation of `AnisoCaccioppoliH2Smooth.caccioppoli_h2_dir` with
operator `anisoOp A` (matrix `Aᵀ`) and the explicit `C¹` remainder
`R_ε = Aᵀ ∇w_ε - m` (`mollRem`), on any compact `K` with `cthickening δ K ⊆ V`, `ε < δ`
(`weak_eq_mollRem`). The remainder's derivative is a sum of Friedrichs commutators
`A_ij ∂ₑ(ρ_ε ⋆ Gᵢ) - ∂ₑ(ρ_ε ⋆ (A_ij Gᵢ))` (`commVec_eq`), so by
`FriedrichsCommutator3D.friedrichsComm_L2_bound` it is bounded in `L²` **uniformly in `ε`**
(`integral_sq_commVec_le`). The capstone `mollified_caccioppoli_h2` is the interior `H²`
estimate for `w_ε` with right-hand side independent of `ε`:
`c/2 ∫ ζ² ‖∇∂ₑ w_ε‖² ≤ (4Λ²/c + 1) ∫ (∂ₑ w_ε)² ‖∇ζ‖² + (1/c + 1) Z² · 9 (K_A κₑ)² Σᵢ ∫ Gᵢ²`,
`κₑ = friedConst 3 e`, `K_A` a Lipschitz constant of every entry of `A`, `|ζ| ≤ Z`.
Companion facts for the passage to the limit: `integral_sq_rmoll_le` (Young) and
`tendsto_integral_sq_rmoll_sub` (`ρ_ε ⋆ f → f` in `L²`).

## Honest scope

Standard interior regularity (Friedrichs 1944, Evans 6.3.1), not new mathematics. The data are
global `L²` functions; only the tests are localised to `V`. The coefficient entries are assumed
`C¹`, bounded and globally Lipschitz (a local statement cuts `A` off first). The estimate is for
the mollifications; the limit `ε → 0` (rung 3c part 3) and the instance for the Dirichlet lifts
of `BoxSobolevH1DtN3D` (rung 3d) are not in this file. Nothing here concerns
`SolenoidalInjective` or `HasGaugeSolenoidalSplit` (both remain open).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D

open MeasureTheory Metric Real Set Topology Filter InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Standard basis vector `eⱼ` of `ℝ³`. -/
noncomputable abbrev ev3 (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-! ### 1. Real mollification -/

/-- Real mollification `(ρ_ε ⋆ f)(x) = ∫ moll ε (x - y) f(y) dy`. -/
noncomputable def rmoll (ε : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∫ y, moll ε (x - y) * f y

lemma mollify_ofReal (ε : ℝ) (f : R3 → ℝ) (x : R3) :
    mollify ε (fun y => (f y : ℂ)) x = (rmoll ε f x : ℂ) := by
  rw [mollify_apply, rmoll, ← integral_complex_ofReal]
  congr 1
  funext y
  push_cast
  ring

lemma rmoll_eq_re (ε : ℝ) (f : R3 → ℝ) :
    rmoll ε f = fun x => Complex.reCLM (mollify ε (fun y => (f y : ℂ)) x) := by
  funext x
  rw [mollify_ofReal]
  simp

lemma memLp_ofReal' {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun y => (f y : ℂ)) 2 volume :=
  hf.ofReal

lemma locInt_ofReal {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    LocallyIntegrable (fun y => (f y : ℂ)) volume :=
  (memLp_ofReal' hf).locallyIntegrable (by norm_num)

lemma contDiff_rmoll {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ} (hf : MemLp f 2 volume) {n : ℕ∞} :
    ContDiff ℝ n (rmoll ε f) := by
  rw [rmoll_eq_re]
  exact Complex.reCLM.contDiff.comp (contDiff_mollify hε (locInt_ofReal hf))

/-- Derivative of the real mollification: it falls on the kernel. -/
theorem fderiv_rmoll {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ} (hf : MemLp f 2 volume) (x e : R3) :
    fderiv ℝ (rmoll ε f) x e = ∫ y, fderiv ℝ (moll ε) (x - y) e * f y := by
  have hM : DifferentiableAt ℝ (mollify ε (fun y => (f y : ℂ))) x :=
    ((contDiff_mollify hε (locInt_ofReal hf) (n := 1)).differentiable one_ne_zero) x
  have h := (Complex.reCLM.hasFDerivAt.comp x hM.hasFDerivAt).fderiv
  rw [rmoll_eq_re]
  change fderiv ℝ (Complex.reCLM ∘ mollify ε (fun y => (f y : ℂ))) x e = _
  rw [h]
  change Complex.re (fderiv ℝ (mollify ε fun y => (f y : ℂ)) x e) = _
  rw [fderiv_mollify_apply hε (locInt_ofReal hf)]
  have : (fun y => ((fderiv ℝ (moll ε) (x - y) e : ℝ) : ℂ) * (f y : ℂ)) =
      fun y => ((fderiv ℝ (moll ε) (x - y) e * f y : ℝ) : ℂ) := by
    funext y; push_cast; ring
  rw [this, integral_complex_ofReal, Complex.ofReal_re]

/-- The derivative of the complex mollification of a real function is real. -/
lemma fderiv_mollify_ofReal {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ} (hf : MemLp f 2 volume)
    (x e : R3) :
    fderiv ℝ (mollify ε (fun y => (f y : ℂ))) x e = (fderiv ℝ (rmoll ε f) x e : ℂ) := by
  rw [fderiv_mollify_apply hε (locInt_ofReal hf), fderiv_rmoll hε hf, ← integral_complex_ofReal]
  congr 1
  funext y
  push_cast
  ring

/-- **Young:** `∫ (ρ_ε ⋆ f)² ≤ ∫ f²`, and `ρ_ε ⋆ f ∈ L²`. -/
theorem memLp_rmoll_and_integral_sq_le {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ}
    (hf : MemLp f 2 volume) :
    MemLp (rmoll ε f) 2 volume ∧ (∫ x, rmoll ε f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  obtain ⟨h1, h2⟩ := memLp_mollify_and_integral_sq_le hε (memLp_ofReal' hf)
  refine ⟨?_, ?_⟩
  · rw [rmoll_eq_re]
    exact Complex.reCLM.comp_memLp' h1
  · have e1 : (fun z => ‖mollify ε (fun y => (f y : ℂ)) z‖ ^ 2) = fun z => rmoll ε f z ^ 2 := by
      funext z; rw [mollify_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e2 : (fun z => ‖((f z : ℝ) : ℂ)‖ ^ 2) = fun z => f z ^ 2 := by
      funext z; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [e1, e2] using h2

theorem integral_sq_rmoll_le {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    (∫ x, rmoll ε f x ^ 2) ≤ ∫ x, f x ^ 2 :=
  (memLp_rmoll_and_integral_sq_le hε hf).2

/-- **`L²` convergence:** `∫ (ρ_ε ⋆ f - f)² → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_sq_rmoll_sub {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ => ∫ x, (rmoll ε f x - f x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_norm_sq_mollify_sub (memLp_ofReal' hf)
  have e : (fun ε : ℝ => ∫ z, ‖mollify ε (fun y => (f y : ℂ)) z - (f z : ℂ)‖ ^ 2) =
      fun ε : ℝ => ∫ x, (rmoll ε f x - f x) ^ 2 := by
    funext ε
    congr 1
    funext z
    rw [mollify_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [e] at h

/-! ### 2. Weak gradient and weak equation; the two pointwise identities -/

/-- `G` is the weak gradient of `ub` on `V`: `∫ ub ∂ⱼφ = -∫ Gⱼ φ` for real `C^∞` tests `φ`
with compact support in `V`. -/
def IsWeakGradOn (V : Set R3) (ub : R3 → ℝ) (G : Fin 3 → R3 → ℝ) : Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V → ∀ j : Fin 3,
    ∫ y, ub y * fderiv ℝ φ y (ev3 j) = -∫ y, G j y * φ y

/-- `G` solves `∂ⱼ(A_ij Gᵢ) = 0` weakly on `V`: `∫ Σᵢⱼ A_ij Gᵢ ∂ⱼφ = 0`. -/
def IsWeakAnisoSolOn (V : Set R3) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ) :
    Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∫ y, ∑ i : Fin 3, ∑ j : Fin 3, A y i j * G i y * fderiv ℝ φ y (ev3 j) = 0

/-- The test function `y ↦ moll ε (x - y)` and its derivative. -/
lemma hasFDerivAt_moll_sub (ε : ℝ) (x t : R3) :
    HasFDerivAt (fun s => moll ε (x - s)) (-(fderiv ℝ (moll ε) (x - t))) t := by
  have h := (((contDiff_moll (d := 3) ε).differentiable (by simp)) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  refine h.congr_fderiv ?_
  ext1 v
  simp

lemma fderiv_moll_sub_apply (ε : ℝ) (x t v : R3) :
    fderiv ℝ (fun s => moll ε (x - s)) t v = -fderiv ℝ (moll ε) (x - t) v := by
  rw [(hasFDerivAt_moll_sub ε x t).fderiv]
  rfl

lemma testMoll_props {ε : ℝ} (hε : 0 < ε) (x : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => moll ε (x - y)) ∧
      HasCompactSupport (fun y : R3 => moll ε (x - y)) :=
  ⟨(contDiff_moll ε).comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_moll_sub_subset hε x))⟩

/-- **The derivative falls on the weak gradient:** `∂ⱼ(ρ_ε ⋆ ub)(x) = (ρ_ε ⋆ Gⱼ)(x)` whenever
`closedBall x ε ⊆ V`. -/
theorem fderiv_rmoll_eq_rmoll {V : Set R3} {ub : R3 → ℝ} {G : Fin 3 → R3 → ℝ}
    (hub : MemLp ub 2 volume) (hwg : IsWeakGradOn V ub G) {ε : ℝ} (hε : 0 < ε) {x : R3}
    (hx : closedBall x ε ⊆ V) (j : Fin 3) :
    fderiv ℝ (rmoll ε ub) x (ev3 j) = rmoll ε (G j) x := by
  obtain ⟨h1, h2⟩ := testMoll_props hε x
  have h := hwg _ h1 h2 ((tsupport_moll_sub_subset hε x).trans hx) j
  simp_rw [fderiv_moll_sub_apply] at h
  rw [fderiv_rmoll hε hub, rmoll]
  have e1 : (fun y => ub y * -fderiv ℝ (moll ε) (x - y) (ev3 j)) =
      fun y => -(fderiv ℝ (moll ε) (x - y) (ev3 j) * ub y) := by
    funext y; ring
  rw [e1, integral_neg] at h
  have e2 : (fun y => G j y * moll ε (x - y)) = fun y => moll ε (x - y) * G j y := by
    funext y; ring
  rw [e2] at h
  exact neg_injective h

lemma integrable_kernel_mul {k : R3 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f : R3 → ℝ} (hf : MemLp f 2 volume) : Integrable (fun y => k y * f y) volume := by
  have := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hk hkc
  simpa [smul_eq_mul] using this


lemma memLp_mul_of_bound {a : R3 → ℝ} (ha : Continuous a) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    {g : R3 → ℝ} (hg : MemLp g 2 volume) : MemLp (fun y => a y * g y) 2 volume :=
  hg.of_le_mul (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))

/-- Mollified flux `mⱼ = Σᵢ ρ_ε ⋆ (A_ij Gᵢ)`. -/
noncomputable def mollFlux (ε : ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ)
    (j : Fin 3) (x : R3) : ℝ :=
  ∑ i : Fin 3, rmoll ε (fun y => A y i j * G i y) x

lemma contDiff_mollFlux {ε : ℝ} (hε : 0 < ε) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) (j : Fin 3)
    {n : ℕ∞} : ContDiff ℝ n (mollFlux ε A G j) := by
  unfold mollFlux
  exact ContDiff.sum fun i _ => contDiff_rmoll hε (hAG i j)

lemma fderiv_mollFlux {ε : ℝ} (hε : 0 < ε) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) (j : Fin 3)
    (x e : R3) :
    fderiv ℝ (mollFlux ε A G j) x e =
      ∑ i : Fin 3, fderiv ℝ (rmoll ε (fun y => A y i j * G i y)) x e := by
  unfold mollFlux
  rw [fderiv_fun_sum fun i _ =>
    ((contDiff_rmoll hε (hAG i j) (n := 1)).differentiable one_ne_zero) x]
  simp

/-- **The mollified flux is divergence free** at every `x` with `closedBall x ε ⊆ V`. -/
theorem div_mollFlux_eq_zero {V : Set R3} {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwe : IsWeakAnisoSolOn V A G) {ε : ℝ} (hε : 0 < ε) {x : R3} (hx : closedBall x ε ⊆ V) :
    ∑ j : Fin 3, fderiv ℝ (mollFlux ε A G j) x (ev3 j) = 0 := by
  obtain ⟨h1, h2⟩ := testMoll_props hε x
  have h := hwe _ h1 h2 ((tsupport_moll_sub_subset hε x).trans hx)
  simp_rw [fderiv_moll_sub_apply] at h
  have hI : ∀ i j : Fin 3, Integrable (fun y =>
      fderiv ℝ (moll ε) (x - y) (ev3 j) * (A y i j * G i y)) volume := fun i j =>
    integrable_kernel_mul ((continuous_fderiv_moll_apply ε _).comp
      (continuous_const.sub continuous_id)) (hasCompactSupport_fderiv_moll_sub hε _ x) (hAG i j)
  have e1 : (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
      A y i j * G i y * -fderiv ℝ (moll ε) (x - y) (ev3 j)) =
      fun y => -∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (moll ε) (x - y) (ev3 j) * (A y i j * G i y) := by
    funext y
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j,
    neg_eq_zero] at h
  simp_rw [integral_finsetSum _ fun j _ => hI _ j] at h
  simp_rw [fderiv_mollFlux hε hAG, fderiv_rmoll hε (hAG _ _)]
  rw [Finset.sum_comm]
  exact h

/-! ### 3. The operator `Aᵀ`, the remainder, and the weak equation for `w_ε` -/

/-- Rank-one map `ξ ↦ ξᵢ eⱼ`. -/
noncomputable def eij (i j : Fin 3) : R3 →L[ℝ] R3 :=
  (EuclideanSpace.proj i).smulRight (ev3 j)

/-- The operator with matrix `Aᵀ`: `(anisoOp A x ξ)ⱼ = Σᵢ A_ij ξᵢ`, so
`⟪anisoOp A x ξ, η⟫ = Σᵢⱼ A_ij ξᵢ ηⱼ`. -/
noncomputable def anisoOp (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : R3 →L[ℝ] R3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, A x i j • eij i j

lemma anisoOp_apply (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (x ξ : R3) :
    anisoOp A x ξ = ∑ i : Fin 3, ∑ j : Fin 3, (A x i j * ξ i) • ev3 j := by
  simp [anisoOp, eij, mul_smul]

lemma anisoOp_apply_coord (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (x ξ : R3) (k : Fin 3) :
    anisoOp A x ξ k = ∑ i : Fin 3, A x i k * ξ i := by
  rw [anisoOp_apply]
  simp [Pi.single_apply]

lemma contDiff_anisoOp {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) : ContDiff ℝ 1 (anisoOp A) := by
  unfold anisoOp
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA i j).smul contDiff_const

/-- Vector field of the mollified flux, `Σⱼ mⱼ eⱼ`. -/
noncomputable def fluxVec (ε : ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ)
    (x : R3) : R3 :=
  ∑ j : Fin 3, mollFlux ε A G j x • ev3 j

/-- The remainder `R_ε = Aᵀ ∇w_ε - m` of the weak equation for `w_ε = ρ_ε ⋆ ub`. -/
noncomputable def mollRem (ε : ℝ) (ub : R3 → ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (G : Fin 3 → R3 → ℝ) (x : R3) : R3 :=
  anisoOp A x (∇ (rmoll ε ub) x) - fluxVec ε A G x

lemma contDiff_fluxVec {ε : ℝ} (hε : 0 < ε) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) {n : ℕ∞} :
    ContDiff ℝ n (fluxVec ε A G) := by
  unfold fluxVec
  exact ContDiff.sum fun j _ => (contDiff_mollFlux hε hAG j).smul contDiff_const

lemma contDiff_mollRem {ε : ℝ} (hε : 0 < ε) {ub : R3 → ℝ} (hub : MemLp ub 2 volume)
    {A : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {G : Fin 3 → R3 → ℝ} (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) :
    ContDiff ℝ 1 (mollRem ε ub A G) := by
  have hg : ContDiff ℝ 1 (∇ (rmoll ε ub)) :=
    contDiff_gradient (n := 1) (contDiff_rmoll hε hub)
  exact ((contDiff_anisoOp hA).clm_apply hg).sub (contDiff_fluxVec hε hAG)

lemma inner_fluxVec (ε : ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ)
    (x : R3) (φ : R3 → ℝ) :
    ⟪fluxVec ε A G x, ∇ φ x⟫ = ∑ j : Fin 3, mollFlux ε A G j x * fderiv ℝ φ x (ev3 j) := by
  unfold fluxVec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_comm, inner_gradient]

lemma closedBall_subset_of_mem_thickening {V K : Set R3} {δ ε : ℝ}
    (hKV : cthickening δ K ⊆ V) {x : R3} (hx : x ∈ thickening (δ - ε) K) :
    closedBall x ε ⊆ V := by
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
  refine Subset.trans ?_ ((closedBall_subset_cthickening hz δ).trans hKV)
  exact closedBall_subset_closedBall' (by linarith)

/-- **Weak equation for the mollification:** for `φ ∈ C¹_c` with `tsupport φ ⊆ K`,
`∫ ⟪Aᵀ ∇w_ε - R_ε, ∇φ⟫ = 0`, the hypothesis `hweak` of `caccioppoli_h2_dir`. -/
theorem weak_eq_mollRem {V K : Set R3} {δ ε : ℝ} (hKV : cthickening δ K ⊆ V) (hε : 0 < ε)
    (hεδ : ε ≤ δ) {ub : R3 → ℝ} {A : R3 → Matrix (Fin 3) (Fin 3) ℝ} {G : Fin 3 → R3 → ℝ}
    (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) (hwe : IsWeakAnisoSolOn V A G)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    ∫ x, ⟪anisoOp A x (∇ (rmoll ε ub) x) - mollRem ε ub A G x, ∇ φ x⟫ = 0 := by
  have hsub : ∀ x, anisoOp A x (∇ (rmoll ε ub) x) - mollRem ε ub A G x = fluxVec ε A G x :=
    fun x => by simp [mollRem]
  simp_rw [hsub, inner_fluxVec]
  have hm : ∀ j, ContDiff ℝ 1 (mollFlux ε A G j) := fun j => contDiff_mollFlux hε hAG j
  have hDφ : ∀ j, Continuous fun x => fderiv ℝ φ x (ev3 j) := fun j =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDm : ∀ j, Continuous fun x => fderiv ℝ (mollFlux ε A G j) x (ev3 j) := fun j =>
    ((hm j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : ∀ j, Integrable (fun x => mollFlux ε A G j x * fderiv ℝ φ x (ev3 j)) volume :=
    fun j => ((hm j).continuous.mul (hDφ j)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (ev3 j)).mul_left
  rw [integral_finsetSum _ fun j _ => hI j]
  have hibp : ∀ j, ∫ x, mollFlux ε A G j x * fderiv ℝ φ x (ev3 j) =
      -∫ x, fderiv ℝ (mollFlux ε A G j) x (ev3 j) * φ x := fun j =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hDm j).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left) (hI j)
      (((hm j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => ((hm j).differentiable one_ne_zero) x)
      (fun x _ => (hφ.differentiable one_ne_zero) x)
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, neg_eq_zero,
    ← integral_finsetSum (f := fun j x => fderiv ℝ (mollFlux ε A G j) x (ev3 j) * φ x) _
      fun j _ => ((hDm j).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ tsupport φ
  · have hb : closedBall x ε ⊆ V :=
      (closedBall_subset_cthickening (hφK hx) ε).trans ((cthickening_mono hεδ K).trans hKV)
    rw [← Finset.sum_mul, div_mollFlux_eq_zero hAG hwe hε hb, zero_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]


/-! ### 4. The derivative of the remainder is a sum of Friedrichs commutators -/

/-- Real Friedrichs commutator `A_ik ∂ₑ(ρ_ε ⋆ Gᵢ) - ∂ₑ(ρ_ε ⋆ (A_ik Gᵢ))`. -/
noncomputable def tcomm (ε : ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ)
    (e : R3) (i k : Fin 3) (x : R3) : ℝ :=
  A x i k * fderiv ℝ (rmoll ε (G i)) x e - fderiv ℝ (rmoll ε (fun y => A y i k * G i y)) x e

/-- `|tcomm| = ‖friedrichsComm‖` for the complexified data. -/
lemma abs_tcomm_eq {ε : ℝ} (hε : 0 < ε) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hG : ∀ i, MemLp (G i) 2 volume)
    (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) (e : R3) (i k : Fin 3) (x : R3) :
    |tcomm ε A G e i k x| =
      ‖friedrichsComm ε (fun y => A y i k) e (fun y => (G i y : ℂ)) x‖ := by
  have hfun : (fun y => ((A y i k : ℝ) : ℂ) * (G i y : ℂ)) =
      fun y => ((A y i k * G i y : ℝ) : ℂ) := by
    funext y; push_cast; ring
  have has : LocallyIntegrable (fun y => ((A y i k : ℝ) : ℂ) * (G i y : ℂ)) volume := by
    rw [hfun]; exact locInt_ofReal (hAG i k)
  rw [friedrichsComm_eq hε e (locInt_ofReal (hG i)) has x, hfun,
    fderiv_mollify_ofReal hε (hG i), fderiv_mollify_ofReal hε (hAG i k), ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- **Uniform `L²` bound** for each real commutator, `A_ik` `K_A`-Lipschitz. -/
theorem tcomm_L2_bound {ε : ℝ} (hε : 0 < ε) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin 3 → R3 → ℝ} (hG : ∀ i, MemLp (G i) 2 volume)
    (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (e : R3) (i k : Fin 3) :
    Integrable (fun x => tcomm ε A G e i k x ^ 2) volume ∧
      (∫ x, tcomm ε A G e i k x ^ 2) ≤ ((KA : ℝ) * friedConst 3 e) ^ 2 * ∫ x, G i x ^ 2 := by
  obtain ⟨h1, h2⟩ := friedrichsComm_L2_bound hε (hAL i k) e (memLp_ofReal' (hG i))
  have e1 : (fun x => ‖friedrichsComm ε (fun y => A y i k) e (fun y => (G i y : ℂ)) x‖ ^ 2) =
      fun x => tcomm ε A G e i k x ^ 2 := by
    funext x; rw [← abs_tcomm_eq hε hG hAG, sq_abs]
  have e2 : (fun x => ‖((G i x : ℝ) : ℂ)‖ ^ 2) = fun x => G i x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_⟩
  · rw [← e1]; exact h1.integrable_norm_pow (by norm_num)
  · simpa only [e1, e2] using h2

lemma gradient_coord (f : R3 → ℝ) (x : R3) (i : Fin 3) : (∇ f x) i = fderiv ℝ f x (ev3 i) := by
  rw [← inner_gradient f x (ev3 i), EuclideanSpace.inner_single_right]
  simp

lemma fderiv_coord_apply {F : R3 → R3} {x : R3} (hF : DifferentiableAt ℝ F x) (e : R3) (i : Fin 3) :
    (fderiv ℝ F x e) i = fderiv ℝ (fun y => F y i) x e := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  change _ = fderiv ℝ ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ F) x e
  rw [h]
  rfl

lemma fluxVec_coord (ε : ℝ) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → R3 → ℝ)
    (x : R3) (k : Fin 3) : fluxVec ε A G x k = mollFlux ε A G k x := by
  simp [fluxVec, Pi.single_apply]

/-- **The commutator vector**: on `U = thickening (δ - ε) K`, the `k`-th component of the
`caccioppoli_h2_dir` remainder `(∂ₑ Aᵀ) ∇w_ε - ∂ₑ R_ε` is `-Σᵢ tcomm i k`. -/
theorem commVec_coord {V K : Set R3} {δ ε : ℝ} (hKV : cthickening δ K ⊆ V) (hε : 0 < ε)
    {ub : R3 → ℝ} (hub : MemLp ub 2 volume) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) {x : R3} (hx : x ∈ thickening (δ - ε) K) (e : R3) (k : Fin 3) :
    (fderiv ℝ (anisoOp A) x e (∇ (rmoll ε ub) x) - fderiv ℝ (mollRem ε ub A G) x e) k =
      -∑ i : Fin 3, tcomm ε A G e i k x := by
  set w := rmoll ε ub with hw
  have hwC : ContDiff ℝ 3 w := contDiff_rmoll hε hub
  have hg : ContDiff ℝ 1 (∇ w) := contDiff_gradient (n := 1) (hwC.of_le (by norm_num))
  have hgd : DifferentiableAt ℝ (∇ w) x := (hg.differentiable one_ne_zero) x
  have hOd : DifferentiableAt ℝ (anisoOp A) x :=
    ((contDiff_anisoOp hA).differentiable one_ne_zero) x
  have hFd : DifferentiableAt ℝ (fluxVec ε A G) x :=
    ((contDiff_fluxVec hε hAG (n := 1)).differentiable one_ne_zero) x
  have hR : fderiv ℝ (mollRem ε ub A G) x e =
      anisoOp A x (fderiv ℝ (∇ w) x e) + fderiv ℝ (anisoOp A) x e (∇ w x) -
        fderiv ℝ (fluxVec ε A G) x e := by
    have h1 : DifferentiableAt ℝ (fun y => anisoOp A y (∇ w y)) x := hOd.clm_apply hgd
    change fderiv ℝ ((fun y => anisoOp A y (∇ w y)) - fluxVec ε A G) x e = _
    rw [fderiv_sub h1 hFd, fderiv_clm_apply hOd hgd]
    simp
  rw [hR]
  -- second derivatives of `w` are first derivatives of `ρ_ε ⋆ Gᵢ` on the open set `U`
  have hU : IsOpen (thickening (δ - ε) K) := isOpen_thickening
  have h2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ w y (ev3 i)) x e =
      fderiv ℝ (rmoll ε (G i)) x e := fun i => by
    have hev : (fun y => fderiv ℝ w y (ev3 i)) =ᶠ[𝓝 x] rmoll ε (G i) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
        fderiv_rmoll_eq_rmoll hub hwg hε (closedBall_subset_of_mem_thickening hKV hy) i
    rw [hev.fderiv_eq]
  have hgi : ∀ i, (fderiv ℝ (∇ w) x e) i = fderiv ℝ (rmoll ε (G i)) x e := fun i => by
    rw [fderiv_coord_apply hgd e i, ← h2 i]
    have : (fun y => (∇ w y) i) = fun y => fderiv ℝ w y (ev3 i) := funext fun y =>
      gradient_coord w y i
    rw [this]
  simp only [PiLp.sub_apply, PiLp.add_apply, anisoOp_apply_coord, hgi]
  rw [fderiv_coord_apply hFd e k]
  simp_rw [fluxVec_coord]
  rw [fderiv_mollFlux hε hAG k x e]
  simp only [tcomm, Finset.sum_sub_distrib]
  ring

/-- `‖(∂ₑ Aᵀ) ∇w_ε - ∂ₑ R_ε‖² ≤ 3 Σₖ Σᵢ tcomm² ` on `U`. -/
theorem norm_sq_commVec_le {V K : Set R3} {δ ε : ℝ} (hKV : cthickening δ K ⊆ V) (hε : 0 < ε)
    {ub : R3 → ℝ} (hub : MemLp ub 2 volume) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) {x : R3} (hx : x ∈ thickening (δ - ε) K) (e : R3) :
    ‖fderiv ℝ (anisoOp A) x e (∇ (rmoll ε ub) x) - fderiv ℝ (mollRem ε ub A G) x e‖ ^ 2 ≤
      3 * ∑ k : Fin 3, ∑ i : Fin 3, tcomm ε A G e i k x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [commVec_coord hKV hε hub hA hAG hwg hx e k, Real.norm_eq_abs, sq_abs, neg_sq]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
    (f := fun i => tcomm ε A G e i k x)
  simpa using this


/-! ### 5. The uniform `L²` bound and the interior `H²` estimate for `w_ε` -/

/-- **Uniform bound for the remainder term** of `caccioppoli_h2_dir`, independent of `ε`:
`∫ ζ² ‖(∂ₑ Aᵀ) ∇w_ε - ∂ₑ R_ε‖² ≤ Z² · 9 (K_A κₑ)² Σᵢ ∫ Gᵢ²` for `tsupport ζ ⊆ K`, `|ζ| ≤ Z`. -/
theorem integral_sq_commVec_le {V K : Set R3} {δ ε : ℝ} (hKV : cthickening δ K ⊆ V)
    (hε : 0 < ε) (hεδ : ε < δ) {ub : R3 → ℝ} (hub : MemLp ub 2 volume)
    {A : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hG : ∀ i, MemLp (G i) 2 volume) (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) {ζ : R3 → ℝ} (hζK : tsupport ζ ⊆ K) {Z : ℝ}
    (hZ : ∀ x, |ζ x| ≤ Z) (e : R3) :
    ∫ x, ζ x ^ 2 *
        ‖fderiv ℝ (anisoOp A) x e (∇ (rmoll ε ub) x) - fderiv ℝ (mollRem ε ub A G) x e‖ ^ 2 ≤
      Z ^ 2 * (9 * ((KA : ℝ) * friedConst 3 e) ^ 2 * ∑ i : Fin 3, ∫ x, G i x ^ 2) := by
  have hT := fun i k => tcomm_L2_bound hε hG hAG hAL e i k
  have hint : Integrable (fun x => Z ^ 2 * (3 * ∑ k : Fin 3, ∑ i : Fin 3,
      tcomm ε A G e i k x ^ 2)) volume :=
    ((integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (hT i k).1).const_mul 3).const_mul _
  have hpt : ∀ x, ζ x ^ 2 *
      ‖fderiv ℝ (anisoOp A) x e (∇ (rmoll ε ub) x) - fderiv ℝ (mollRem ε ub A G) x e‖ ^ 2 ≤
      Z ^ 2 * (3 * ∑ k : Fin 3, ∑ i : Fin 3, tcomm ε A G e i k x ^ 2) := fun x => by
    by_cases hx : x ∈ tsupport ζ
    · have hxU : x ∈ thickening (δ - ε) K := self_subset_thickening (by linarith) K (hζK hx)
      have hz : ζ x ^ 2 ≤ Z ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ x) 2
      exact mul_le_mul hz (norm_sq_commVec_le hKV hε hub hA hAG hwg hxU e) (sq_nonneg _)
        (sq_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      have : 0 ≤ ∑ k : Fin 3, ∑ i : Fin 3, tcomm ε A G e i k x ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hint
    (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => (hT i k).1]
  simp_rw [integral_finsetSum _ fun i _ => (hT i _).1]
  have hZ2 : 0 ≤ Z ^ 2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hZ2
  calc 3 * ∑ k : Fin 3, ∑ i : Fin 3, ∫ x, tcomm ε A G e i k x ^ 2
      ≤ 3 * ∑ _k : Fin 3, ∑ i : Fin 3, ((KA : ℝ) * friedConst 3 e) ^ 2 * ∫ x, G i x ^ 2 := by
        gcongr with k _ i _
        exact (hT i k).2
    _ = 9 * ((KA : ℝ) * friedConst 3 e) ^ 2 * ∑ i : Fin 3, ∫ x, G i x ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
        ring

/-- **Interior `H²` estimate for the mollified solution, uniform in `ε`** (AH79B rung 3c
part 2). `V` open data domain, `K` compact with `cthickening δ K ⊆ V`, `0 < ε < δ`,
`w_ε = ρ_ε ⋆ ub`, `ζ ∈ C²_c` with `tsupport ζ ⊆ K` and `|ζ| ≤ Z`, `Aᵀ` elliptic with constant
`c` and bounded by `Λ`, entries `C¹` and `K_A`-Lipschitz. -/
theorem mollified_caccioppoli_h2 {V K : Set R3} {δ ε : ℝ} (hKV : cthickening δ K ⊆ V)
    (hε : 0 < ε) (hεδ : ε < δ) {ub : R3 → ℝ} (hub : MemLp ub 2 volume)
    {A : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) {G : Fin 3 → R3 → ℝ}
    (hG : ∀ i, MemLp (G i) 2 volume) (hAG : ∀ i j, MemLp (fun y => A y i j * G i y) 2 volume)
    (hwg : IsWeakGradOn V ub G) (hwe : IsWeakAnisoSolOn V A G) {c Λ : ℝ} (hc : 0 < c)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ ⟪anisoOp A x ξ, ξ⟫) (hΛ : ∀ x, ‖anisoOp A x‖ ≤ Λ)
    {ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) (hζK : tsupport ζ ⊆ K)
    {Z : ℝ} (hZ : ∀ x, |ζ x| ≤ Z) (e : R3) :
    c / 2 * ∫ x, ζ x ^ 2 * ‖∇ (fun y => fderiv ℝ (rmoll ε ub) y e) x‖ ^ 2
      ≤ (4 * Λ ^ 2 / c + 1) * (∫ x, (fderiv ℝ (rmoll ε ub) x e) ^ 2 * ‖∇ ζ x‖ ^ 2)
        + (1 / c + 1) *
          (Z ^ 2 * (9 * ((KA : ℝ) * friedConst 3 e) ^ 2 * ∑ i : Fin 3, ∫ x, G i x ^ 2)) := by
  have h := caccioppoli_h2_dir (volume : Measure R3) (contDiff_rmoll hε hub) hζ hζc
    (contDiff_anisoOp hA) (contDiff_mollRem hε hub hA hAG) hc hell hΛ hζK
    (fun φ hφ hφc hφK => weak_eq_mollRem hKV hε hεδ.le hAG hwe φ hφ hφc hφK) e
  have hpos : (0 : ℝ) ≤ 1 / c + 1 := by positivity
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_sq_commVec_le hKV hε hεδ hub hA hAL hG hAG hwg hζK hZ e) hpos))

end MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D
