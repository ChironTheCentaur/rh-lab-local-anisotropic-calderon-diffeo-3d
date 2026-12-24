/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-!
# Push-forward by a compactly supported diffeomorphism and gauge directions (`AH79B` rung 7)

* `CubeDiffeo L`: a `C³` diffeomorphism of `ℝ³` that is the identity off a compact subset of the
  open cube of side `L`.
* `CubeDiffeo.push D A`: the push-forward conductivity `|det N|⁻¹ N A Nᵀ ∘ F⁻¹`, `N = DF`.
* `CubeDiffeo.push_gaugeDir`: **gauge directions are natural**. If `W(F x) = DF(x) V(x)`, then
  `F_* (gaugeDir V A) = gaugeDir W (F_* A)`.
* `CubeDiffeo.contDiff_push`, `exists_lipschitz_push`, `exists_elliptic_push`: the push-forward of
  a `C¹` globally Lipschitz elliptic background is one again.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.CubeDiffeoPush3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

/-- A `C³` diffeomorphism `F` of `ℝ³` with inverse `G`, equal to the identity off a compact subset
`K` of the open cube `{|xᵢ| < L/2}`. -/
structure CubeDiffeo (L : ℝ) where
  /-- The diffeomorphism. -/
  F : R3 → R3
  /-- Its inverse. -/
  G : R3 → R3
  /-- The compact set off which it is the identity. -/
  K : Set R3
  smooth_F : ContDiff ℝ 3 F
  smooth_G : ContDiff ℝ 3 G
  left_inv : ∀ x, G (F x) = x
  right_inv : ∀ x, F (G x) = x
  compact : IsCompact K
  inside : ∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2
  fix : ∀ x, x ∉ K → F x = x

namespace CubeDiffeo

variable {L : ℝ} (D : CubeDiffeo L)

theorem fix_G {x : R3} (hx : x ∉ D.K) : D.G x = x := by
  conv_lhs => rw [← D.fix x hx]
  exact D.left_inv x

/-- The inverse diffeomorphism. -/
def symm : CubeDiffeo L :=
  ⟨D.G, D.F, D.K, D.smooth_G, D.smooth_F, D.right_inv, D.left_inv, D.compact, D.inside,
    fun _ hx => D.fix_G hx⟩

theorem differentiable_F : Differentiable ℝ D.F := D.smooth_F.differentiable (by norm_num)

theorem mem_K_iff (x : R3) : D.F x ∈ D.K ↔ x ∈ D.K := by
  constructor
  · intro h
    by_contra hx
    exact hx (D.fix x hx ▸ h)
  · intro hx
    by_contra h
    have := D.fix_G h
    rw [D.left_inv] at this
    exact h (this ▸ hx)

/-- The Jacobian matrix `DF(x)`. -/
def jac (x : R3) : M3 := clmToMat (fderiv ℝ D.F x)

theorem jac_apply (x : R3) (i j : Fin 3) :
    D.jac x i j = fderiv ℝ D.F x (EuclideanSpace.single j 1) i := rfl

theorem contDiff_jac (i j : Fin 3) : ContDiff ℝ 2 fun x => D.jac x i j := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ D.F) := D.smooth_F.fderiv_right (by norm_num)
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp (h1.clm_apply contDiff_const)

theorem continuous_jac (i j : Fin 3) : Continuous fun x => D.jac x i j :=
  (D.contDiff_jac i j).continuous

theorem clmToMat_id' : clmToMat (ContinuousLinearMap.id ℝ R3) = 1 := by
  ext i j
  simp [clmToMat, Matrix.one_apply]

/-- `DG(F x) · DF(x) = 1`. -/
theorem jac_symm_mul (x : R3) : D.symm.jac (D.F x) * D.jac x = 1 := by
  have h := (D.symm.differentiable_F (D.F x)).hasFDerivAt.comp x (D.differentiable_F x).hasFDerivAt
  have he : D.symm.F ∘ D.F = id := funext D.left_inv
  rw [he] at h
  have := h.unique (hasFDerivAt_id x)
  rw [jac, jac, ← clmToMat_comp', this, clmToMat_id']

theorem jac_mul_symm (x : R3) : D.jac x * D.symm.jac (D.F x) = 1 :=
  mul_eq_one_comm.1 (D.jac_symm_mul x)

theorem det_jac_ne (x : R3) : (D.jac x).det ≠ 0 := fun h => by
  have := congrArg Matrix.det (D.jac_mul_symm x)
  simp [Matrix.det_mul, h] at this

theorem jac_eq_one {x : R3} (hx : x ∉ D.K) : D.jac x = 1 := by
  have : D.F =ᶠ[𝓝 x] id := by
    filter_upwards [D.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy using D.fix y hy
  rw [jac, this.fderiv_eq, fderiv_id, clmToMat_id']

/-- The push-forward `F_* A = |det N|⁻¹ N A Nᵀ ∘ F⁻¹`, `N = DF`. -/
def push (A : AnisoMatR 3) : AnisoMatR 3 := pushforwardAniso D.G D.jac A

theorem push_apply (A : AnisoMatR 3) (y : R3) :
    D.push A y = pushforwardMatAt (D.jac (D.G y)) (A (D.G y)) := rfl

theorem push_F (A : AnisoMatR 3) (x : R3) :
    D.push A (D.F x) = pushforwardMatAt (D.jac x) (A x) := by
  rw [push_apply, D.left_inv]

theorem pushforwardMatAt_comp {J J' : M3} (h : J' * J = 1) (M : M3) :
    pushforwardMatAt J' (pushforwardMatAt J M) = M := by
  have hd : |J'.det| * |J.det| = 1 := by rw [← abs_mul, ← Matrix.det_mul, h]; simp
  have ht : Jᵀ * J'ᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have e : J' * (J * M * Jᵀ) * J'ᵀ = M := by
    calc _ = (J' * J) * M * (Jᵀ * J'ᵀ) := by noncomm_ring
      _ = M := by rw [h, ht, one_mul, mul_one]
  rw [pushforwardMatAt, pushforwardMatAt, Matrix.mul_smul, Matrix.smul_mul, e, smul_smul,
    ← mul_inv, hd, inv_one, one_smul]

theorem push_symm_push (A : AnisoMatR 3) : D.symm.push (D.push A) = A := by
  funext x
  change pushforwardMatAt (D.symm.jac (D.F x)) (D.push A (D.F x)) = A x
  rw [push_F, pushforwardMatAt_comp (D.jac_symm_mul x)]

theorem push_push_symm (A : AnisoMatR 3) : D.push (D.symm.push A) = A := D.symm.push_symm_push A

theorem push_of_not_mem (A : AnisoMatR 3) {y : R3} (hy : y ∉ D.K) : D.push A y = A y := by
  rw [push_apply, D.fix_G hy, D.jac_eq_one hy]
  simp [pushforwardMatAt]

/-! ## Naturality of the gauge directions -/

/-- The transported field `W = (DF · V) ∘ F⁻¹`. -/
def pushField (V : R3 → R3) (y : R3) : R3 := fderiv ℝ D.F (D.G y) (V (D.G y))

theorem isGaugeField_pushField {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K) :
    IsGaugeField L (D.pushField V) (D.K ∪ K) where
  smooth := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ D.F) := D.smooth_F.fderiv_right (by norm_num)
    have hG : ContDiff ℝ 2 D.G := D.smooth_G.of_le (by norm_num)
    exact (h1.comp hG).clm_apply (hF.smooth.comp hG)
  compact := D.compact.union hF.compact
  inside x hx i := hx.elim (fun h => D.inside x h i) fun h => hF.inside x h i
  vanish x hx := by
    simp only [Set.mem_union, not_or] at hx
    rw [pushField, D.fix_G hx.1, hF.vanish x hx.2, map_zero]

/-- The derivative of the determinant of a `3 × 3` matrix curve. -/
theorem hasDerivAt_det3 {n : ℝ → M3} {n' : M3} {s : ℝ}
    (hn : ∀ i j, HasDerivAt (fun t => n t i j) (n' i j) s) :
    HasDerivAt (fun t => (n t).det) ((n s).adjugate * n').trace s := by
  simp only [Matrix.det_fin_three]
  have h := (((((((hn 0 0).mul (hn 1 1)).mul (hn 2 2)).sub
    (((hn 0 0).mul (hn 1 2)).mul (hn 2 1))).sub (((hn 0 1).mul (hn 1 0)).mul (hn 2 2))).add
    (((hn 0 1).mul (hn 1 2)).mul (hn 2 0))).add (((hn 0 2).mul (hn 1 0)).mul (hn 2 1))).sub
    (((hn 0 2).mul (hn 1 1)).mul (hn 2 0))
  refine h.congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.mul_apply]
  ring

/-- **The algebra behind naturality.** If `|det n| a = n b nᵀ` along a curve, with derivatives
`n' = P`, `b'`, `a'` at `s`, then `a'` is determined. -/
theorem deriv_push_curve {n a b : ℝ → M3} {P a' b' : M3} {s : ℝ}
    (hn : ∀ i j, HasDerivAt (fun t => n t i j) (P i j) s)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (b' i j) s)
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (a' i j) s) (hd : (n s).det ≠ 0)
    (h : ∀ t, |(n t).det| • a t = n t * b t * (n t)ᵀ) :
    |(n s).det| • a' + ((n s)⁻¹ * P).trace • (|(n s).det| • a s) =
      P * b s * (n s)ᵀ + n s * b' * (n s)ᵀ + n s * b s * Pᵀ := by
  have hdet := (hasDerivAt_abs hd).comp s (hasDerivAt_det3 hn)
  have hsgn : (SignType.sign (n s).det : ℝ) * ((n s).adjugate * P).trace =
      ((n s)⁻¹ * P).trace * |(n s).det| := by
    rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
    have : (n s).det⁻¹ * |(n s).det| = (SignType.sign (n s).det : ℝ) := by
      rw [inv_mul_eq_iff_eq_mul₀ hd, self_mul_sign]
    rw [← this]; ring
  ext i j
  have hL := hdet.mul (ha i j)
  have hR := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hn i k).mul (hb k l)).mul (hn j l)
  have hfun : (fun t => |(n t).det|) * (fun t => a t i j) =
      fun t => ∑ l : Fin 3, (∑ k : Fin 3, n t i k * b t k l) * n t j l := by
    funext t
    have := congrArg (fun M : M3 => M i j) (h t)
    simpa [Matrix.mul_apply] using this
  have hL' : HasDerivAt ((fun t => |(n t).det|) * (fun t => a t i j)) _ s := hL
  rw [hfun] at hL'
  have := hL'.unique hR
  simp only [Function.comp_apply] at this
  rw [hsgn] at this
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp only [Fin.sum_univ_three, Pi.mul_apply] at this ⊢
  linarith

theorem gaugeDir_algebra {N Ni A B E P Q X Y : M3} {d : ℝ} (hd : d ≠ 0) (hN : N * Ni = 1)
    (hA : d • A = N * B * Nᵀ) (hQ : Q * N = P + N * E)
    (hY : d • Y + (Ni * P).trace • (d • A) = P * B * Nᵀ + N * X * Nᵀ + N * B * Pᵀ) :
    Q * A + A * Qᵀ - Q.trace • A - Y =
      d⁻¹ • (N * (E * B + B * Eᵀ - E.trace • B - X) * Nᵀ) := by
  have hN' : Ni * N = 1 := mul_eq_one_comm.1 hN
  have hQt : Q.trace = (Ni * P).trace + E.trace := by
    have : Q = (P + N * E) * Ni := by rw [← hQ, mul_assoc, hN, mul_one]
    rw [this, add_mul, Matrix.trace_add, Matrix.trace_mul_comm P, Matrix.trace_mul_comm (N * E),
      ← mul_assoc, hN', one_mul]
  have h1 : d • (Q * A) = (P + N * E) * B * Nᵀ := by
    rw [← Matrix.mul_smul, hA, ← hQ]; noncomm_ring
  have h2 : d • (A * Qᵀ) = N * B * (P + N * E)ᵀ := by
    rw [← Matrix.smul_mul, hA, ← hQ, Matrix.transpose_mul]; noncomm_ring
  have hY' : d • Y = P * B * Nᵀ + N * X * Nᵀ + N * B * Pᵀ - (Ni * P).trace • (d • A) :=
    eq_sub_of_add_eq hY
  have h3 : d • (Q * A + A * Qᵀ - Q.trace • A - Y) =
      N * (E * B + B * Eᵀ - E.trace • B - X) * Nᵀ := by
    rw [smul_sub, smul_sub, smul_add, h1, h2, hY', smul_comm d, hQt, add_smul, hA]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, mul_add, add_mul, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    abel
  rw [← h3, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem hasDerivAt_line {f : R3 → ℝ} {x v : R3} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 h1

/-- `DW(F x) DF(x) = ∂_V DF(x) + DF(x) DV(x)`. -/
theorem gaugeJac_pushField {V : R3 → R3} (hV : Differentiable ℝ V) (x : R3) :
    gaugeJac (D.pushField V) (D.F x) * D.jac x =
      (Matrix.of fun i j => fderiv ℝ (fun z => D.jac z i j) x (V x)) + D.jac x * gaugeJac V x := by
  have hF2 : ContDiff ℝ 2 (fderiv ℝ D.F) := D.smooth_F.fderiv_right (by norm_num)
  have hFd := hF2.differentiable (by norm_num)
  have hWF : D.pushField V ∘ D.F = fun z => fderiv ℝ D.F z (V z) := by
    funext z; simp [pushField, D.left_inv]
  have hWd : DifferentiableAt ℝ (D.pushField V) (D.F x) := by
    have hG : Differentiable ℝ D.G := D.symm.differentiable_F
    exact ((hFd.comp hG).clm_apply (hV.comp hG)) _
  have h1 := hWd.hasFDerivAt.comp x (D.differentiable_F x).hasFDerivAt
  rw [hWF] at h1
  have h2 := (hFd x).hasFDerivAt.clm_apply (hV x).hasFDerivAt
  have h12 := h1.unique h2
  rw [gaugeJac, jac, ← clmToMat_comp', h12]
  have hsym := (D.smooth_F.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; norm_num)
  ext i j
  have hc : fderiv ℝ (fun z => D.jac z i j) x (V x) =
      fderiv ℝ (fderiv ℝ D.F) x (V x) (EuclideanSpace.single j 1) i := by
    have h3 := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hFd x).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)))
    have : (fun z => D.jac z i j) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘
        fun z => fderiv ℝ D.F z (EuclideanSpace.single j 1) := rfl
    rw [this, h3.fderiv]
    simp
  rw [Matrix.add_apply, Matrix.of_apply, hc, hsym (V x), gaugeJac, ← clmToMat_comp']
  simp [clmToMat, add_comm]

/-- **Gauge directions are natural**: `F_*(H_V^A) = H_W^{F_* A}` with `W = (DF · V) ∘ F⁻¹`. -/
theorem push_gaugeDir {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    (hPA : ∀ i j, ContDiff ℝ 1 fun x => D.push A x i j) {V : R3 → R3}
    (hV : Differentiable ℝ V) :
    D.push (gaugeDir V A) = gaugeDir (D.pushField V) (D.push A) := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x, D.F x = y := ⟨D.G y, D.right_inv y⟩
  have hd := D.det_jac_ne x
  have hrel : ∀ z, |(D.jac z).det| • D.push A (D.F z) = D.jac z * A z * (D.jac z)ᵀ := fun z => by
    rw [push_F, pushforwardMatAt, smul_smul, mul_inv_cancel₀ (abs_ne_zero.2 (D.det_jac_ne z)),
      one_smul]
  have hcurve := deriv_push_curve (s := 0) (n := fun t => D.jac (x + t • V x))
    (a := fun t => D.push A (D.F (x + t • V x))) (b := fun t => A (x + t • V x))
    (P := Matrix.of fun i j => fderiv ℝ (fun z => D.jac z i j) x (V x))
    (b' := Matrix.of fun i j => fderiv ℝ (fun z => A z i j) x (V x))
    (a' := Matrix.of fun i j => fderiv ℝ (fun z => D.push A z i j) (D.F x)
      (D.pushField V (D.F x)))
    (fun i j => hasDerivAt_line ((D.contDiff_jac i j).differentiable (by norm_num) x))
    (fun i j => hasDerivAt_line ((hA i j).differentiable (by norm_num) x))
    (fun i j => by
      have h1 := ((hPA i j).differentiable (by norm_num) (D.F x)).hasFDerivAt.comp x
        (D.differentiable_F x).hasFDerivAt
      have h2 := hasDerivAt_line (v := V x) h1.differentiableAt
      rw [h1.fderiv] at h2
      refine h2.congr_deriv ?_
      simp [pushField, D.left_inv])
    (by simpa using hd) (fun t => hrel _)
  simp only [zero_smul, add_zero] at hcurve
  have hN : D.jac x * (D.jac x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  have := gaugeDir_algebra (abs_ne_zero.2 hd) hN (hrel x) (D.gaugeJac_pushField hV x) hcurve
  rw [push_F]
  exact this.symm

/-! ## Regularity and ellipticity of the push-forward -/

theorem contDiff_push {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) (i j : Fin 3) :
    ContDiff ℝ 1 fun y => D.push A y i j := by
  have hG : ContDiff ℝ 1 D.G := D.smooth_G.of_le (by norm_num)
  have hJ : ∀ a b, ContDiff ℝ 1 fun y => D.jac (D.G y) a b := fun a b =>
    ((D.contDiff_jac a b).of_le (by norm_num)).comp hG
  have hdet : ContDiff ℝ 1 fun y => |(D.jac (D.G y)).det|⁻¹ := contDiff_iff_contDiffAt.2 fun y => by
    have hd := D.det_jac_ne (D.G y)
    have h := contDiffAt_det3 (x₀ := y) fun a b => (hJ a b).contDiffAt
    exact (h.abs hd).inv (abs_ne_zero.2 hd)
  have e : (fun y => D.push A y i j) = fun y => |(D.jac (D.G y)).det|⁻¹ *
      ∑ l : Fin 3, (∑ k : Fin 3, D.jac (D.G y) i k * A (D.G y) k l) * D.jac (D.G y) j l := by
    funext y
    simp [push_apply, pushforwardMatAt, Matrix.mul_apply]
  rw [e]
  exact hdet.mul (ContDiff.sum fun l _ => (ContDiff.sum fun k _ =>
    (hJ i k).mul ((hA k l).comp hG)).mul (hJ j l))

theorem exists_lipschitz_push {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) :
    ∃ K' : ℝ≥0, ∀ i j, LipschitzWith K' fun x => D.push A x i j := by
  have h : ∀ i j, ∃ k : ℝ≥0, LipschitzWith k fun x => D.push A x i j - A x i j := fun i j =>
    ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
      (HasCompactSupport.intro D.compact fun x hx => by simp [D.push_of_not_mem A hx])
      ((D.contDiff_push hA i j).sub (hA i j)) one_ne_zero
  choose k hk using h
  refine ⟨(∑ i, ∑ j, k i j) + KA, fun i j => ?_⟩
  have h1 := ((hk i j).add (hAL i j)).weaken (K' := (∑ i, ∑ j, k i j) + KA) (by
    gcongr
    exact (Finset.single_le_sum (f := fun j => k i j) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, k i j)
      (fun _ _ => zero_le) (Finset.mem_univ i)))
  simpa using h1

theorem exists_bound_jac : ∃ M : ℝ, 0 < M ∧ ∀ x i j, |D.jac x i j| ≤ M := by
  have h : ∀ i j, ∃ M : ℝ, ∀ x, |D.jac x i j| ≤ M := fun i j => by
    obtain ⟨M, hM⟩ := D.compact.exists_bound_of_continuousOn (D.continuous_jac i j).continuousOn
    refine ⟨max M 1, fun x => ?_⟩
    by_cases hx : x ∈ D.K
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [D.jac_eq_one hx]
      refine le_trans ?_ (le_max_right _ _)
      rw [Matrix.one_apply]
      split_ifs <;> simp
  choose M hM using h
  refine ⟨1 + ∑ i, ∑ j, |M i j|, by positivity, fun x i j => ?_⟩
  have h1 : |M i j| ≤ ∑ i, ∑ j, |M i j| :=
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  linarith [hM i j x, le_abs_self (M i j)]

theorem exists_bound_det : ∃ m : ℝ, 0 < m ∧ ∀ x, |(D.jac x).det| ≤ m := by
  obtain ⟨M, hM0, hM⟩ := D.exists_bound_jac
  refine ⟨6 * M ^ 3, by positivity, fun x => ?_⟩
  have h3 : ∀ a b c d e f, |D.jac x a b * D.jac x c d * D.jac x e f| ≤ M ^ 3 :=
    fun a b c d e f => by
      rw [abs_mul, abs_mul, pow_succ, pow_two]
      gcongr <;> exact hM x _ _
  rw [Matrix.det_fin_three, abs_le]
  have t1 := abs_le.1 (h3 0 0 1 1 2 2)
  have t2 := abs_le.1 (h3 0 0 1 2 2 1)
  have t3 := abs_le.1 (h3 0 1 1 0 2 2)
  have t4 := abs_le.1 (h3 0 1 1 2 2 0)
  have t5 := abs_le.1 (h3 0 2 1 0 2 1)
  have t6 := abs_le.1 (h3 0 2 1 1 2 0)
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

theorem sum_sq_mulVec_le {J : M3} {M : ℝ} (hM : ∀ i j, |J i j| ≤ M) (v : Fin 3 → ℝ) :
    ∑ i, (J.mulVec v i) ^ 2 ≤ 9 * M ^ 2 * ∑ i, v i ^ 2 := by
  have h : ∀ i, (J.mulVec v i) ^ 2 ≤ 3 * M ^ 2 * ∑ j, v j ^ 2 := fun i => by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => J i j) v
    have h2 : ∑ j, J i j ^ 2 ≤ 3 * M ^ 2 := by
      have : ∀ j ∈ Finset.univ, J i j ^ 2 ≤ M ^ 2 := fun j _ => sq_le_sq' (abs_le.1 (hM i j)).1
        (abs_le.1 (hM i j)).2
      simpa using Finset.sum_le_card_nsmul _ _ _ this
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem dotProduct_pushforwardMatAt (J M : M3) (v : Fin 3 → ℝ) :
    dotProduct v ((pushforwardMatAt J M).mulVec v) =
      |J.det|⁻¹ * dotProduct (Jᵀ.mulVec v) (M.mulVec (Jᵀ.mulVec v)) := by
  rw [pushforwardMatAt, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v J,
    ← Matrix.mulVec_transpose]

theorem isSymm_pushforwardMatAt {J M : M3} (hM : M.IsSymm) : (pushforwardMatAt J M).IsSymm := by
  rw [Matrix.IsSymm, pushforwardMatAt, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq, mul_assoc]

/-- The push-forward of an elliptic background is elliptic. -/
theorem exists_elliptic_push {A : AnisoMatR 3} {c C : ℝ} (hc : 0 < c)
    (hE : IsAnisoElliptic c C A) :
    ∃ c' C' : ℝ, 0 < c' ∧ IsAnisoElliptic c' C' (D.push A) := by
  obtain ⟨M, hM0, hM⟩ := D.exists_bound_jac
  obtain ⟨M', hM0', hM'⟩ := D.symm.exists_bound_jac
  obtain ⟨m, hm0, hm⟩ := D.exists_bound_det
  obtain ⟨m', hm0', hm'⟩ := D.symm.exists_bound_det
  refine ⟨m⁻¹ * (c * (9 * M' ^ 2)⁻¹), m' * (|C| * (9 * M ^ 2)), by positivity, fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, D.F x = y := ⟨D.G y, D.right_inv y⟩
  rw [push_F]
  refine ⟨isSymm_pushforwardMatAt (hE x).1, fun v => ?_⟩
  rw [dotProduct_pushforwardMatAt]
  set w := (D.jac x)ᵀ.mulVec v with hw
  obtain ⟨h1, h2⟩ := (hE x).2 w
  have hd := abs_pos.2 (D.det_jac_ne x)
  have hdinv : |(D.jac x).det|⁻¹ ≤ m' := by
    have h := congrArg Matrix.det (D.jac_mul_symm x)
    rw [Matrix.det_mul, Matrix.det_one] at h
    have h' : |(D.jac x).det|⁻¹ = |(D.symm.jac (D.F x)).det| := by
      rw [← abs_inv, inv_eq_of_mul_eq_one_right h]
    rw [h']; exact hm' _
  have hdlow : m⁻¹ ≤ |(D.jac x).det|⁻¹ := inv_anti₀ hd (hm x)
  have hwle : ∑ i, w i ^ 2 ≤ 9 * M ^ 2 * ∑ i, v i ^ 2 :=
    sum_sq_mulVec_le (fun i j => hM x j i) v
  have hvw : v = (D.symm.jac (D.F x))ᵀ.mulVec w := by
    rw [hw, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, D.jac_mul_symm, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hvle : ∑ i, v i ^ 2 ≤ 9 * M' ^ 2 * ∑ i, w i ^ 2 := by
    conv_lhs => rw [hvw]
    exact sum_sq_mulVec_le (fun i j => hM' _ j i) w
  have hw0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have h3 : (9 * M' ^ 2)⁻¹ * ∑ i, v i ^ 2 ≤ ∑ i, w i ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact hvle
    calc _ = m⁻¹ * (c * ((9 * M' ^ 2)⁻¹ * ∑ i, v i ^ 2)) := by ring
      _ ≤ |(D.jac x).det|⁻¹ * (c * ∑ i, w i ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  · calc _ ≤ |(D.jac x).det|⁻¹ * (|C| * ∑ i, w i ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self C) hw0
      _ ≤ m' * (|C| * (9 * M ^ 2 * ∑ i, v i ^ 2)) := by gcongr
      _ = _ := by ring

end CubeDiffeo

end MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
