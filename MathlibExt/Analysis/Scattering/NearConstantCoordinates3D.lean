/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
public import MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
public import MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D

/-!
# Changes of coordinates near the identity

The change of coordinates `F = id + v` for a small `v` that vanishes off the open cube `Q_L`, and
its effect on a conductivity `1 + P`.

## Main results

* `exists_cubeDiffeo`: `id + v` is a diffeomorphism of `ℝ³` with inverse bounded in `C⁶`.
* `mSmall_push`: the push-forward of `1 + P` is close to `1`.
* `divFree_push`: if every coordinate function `F_j` solves `div (A ∇F_j) = 0`, the columns of the
  push-forward of `A` are divergence free.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.NearConstantCoordinates3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The diffeomorphism -/

/-- The vector field with components `v`. -/
def vecOf (v : Fin 3 → R3 → ℝ) (x : R3) : R3 := v 0 x • 𝐞 0 + v 1 x • 𝐞 1 + v 2 x • 𝐞 2

theorem vecOf_apply (v : Fin 3 → R3 → ℝ) (x : R3) (l : Fin 3) : vecOf v x l = v l x := by
  fin_cases l <;> simp [vecOf]

theorem contDiff_vecOf {n : ℕ} {δ : ℝ} {v : Fin 3 → R3 → ℝ} (hv : ∀ l, Small n δ (v l)) :
    ContDiff ℝ n (vecOf v) :=
  (((hv 0).1.smul contDiff_const).add ((hv 1).1.smul contDiff_const)).add
    ((hv 2).1.smul contDiff_const)

theorem norm_iteratedFDeriv_vecOf {n : ℕ} {δ : ℝ} {v : Fin 3 → R3 → ℝ}
    (hv : ∀ l, Small n δ (v l)) (k : ℕ) (hk : k ≤ n) (x : R3) :
    ‖iteratedFDeriv ℝ k (vecOf v) x‖ ≤ 3 * δ := by
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hc : ∀ l, ContDiff ℝ k fun x => v l x • 𝐞 l := fun l =>
    ((hv l).1.of_le hk').smul contDiff_const
  have h : ∀ l, ‖iteratedFDeriv ℝ k (fun x => v l x • 𝐞 l) x‖ ≤ δ := fun l => by
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (𝐞 l)).norm_iteratedFDeriv_comp_left
      (hv l).1.contDiffAt hk' (x := x)
    have h2 : ‖ContinuousLinearMap.toSpanSingleton ℝ (𝐞 l)‖ = 1 := by
      rw [ContinuousLinearMap.norm_toSpanSingleton]; simp
    rw [h2, one_mul] at h1
    exact h1.trans ((hv l).2 k hk x)
  have e : vecOf v = ((fun x => v 0 x • 𝐞 0) + fun x => v 1 x • 𝐞 1) + fun x => v 2 x • 𝐞 2 := rfl
  have h12 : ContDiff ℝ k ((fun x => v 0 x • 𝐞 0) + fun x => v 1 x • 𝐞 1) := (hc 0).add (hc 1)
  rw [e, iteratedFDeriv_add_apply h12.contDiffAt (hc 2).contDiffAt,
    iteratedFDeriv_add_apply (hc 0).contDiffAt (hc 1).contDiffAt]
  refine (norm_add₃_le).trans ?_
  linarith [h 0, h 1, h 2]

theorem mem_closedBox3_iff {L : ℝ} {x : R3} : x ∈ closedBox3 L ↔ ∀ j, |x j| ≤ L / 2 := by
  refine forall_congr' fun j => ?_
  rw [mem_Icc, abs_le, neg_div]

theorem exists_cubeDiffeo {L δ : ℝ} {v : Fin 3 → R3 → ℝ}
    (hv : ∀ l, Small 6 δ (v l)) (hδ : Nat.factorial 6 * (3 * δ) ≤ 1 / 4)
    (h0 : ∀ l x, (∃ j, L / 2 ≤ |x j|) → v l x = 0) :
    ∃ D : CubeDiffeo (L + 1), D.F = (fun x => x + vecOf v x) ∧ D.K = closedBox3 L ∧
      ContDiff ℝ 6 D.F ∧ ContDiff ℝ 6 D.G ∧
      ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k D.G x‖ ≤ 2 ^ k := by
  have hδ0 := (hv 0).nonneg
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  have hδ1 : 3 * δ ≤ 1 / 2 := by rw [h6] at hδ; linarith
  have hw : ContDiff ℝ 6 (vecOf v) := contDiff_vecOf (n := 6) hv
  have hwd := hw.differentiable (by norm_num)
  have hfd : ∀ x, ‖fderiv ℝ (vecOf v) x‖ ≤ 1 / 2 := fun x => by
    have h := norm_iteratedFDeriv_vecOf hv 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans hδ1
  have hF : ContDiff ℝ 6 fun x => x + vecOf v x := contDiff_id.add hw
  have happ : ApproximatesLinearOn (fun x => x + vecOf v x)
      ((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := vecOf v)
      (fun z _ => hwd z) (fun z _ => hfd z) (mem_univ y) (mem_univ x)
    have e : x + vecOf v x - (y + vecOf v y) -
        ((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) (x - y) =
        vecOf v x - vecOf v y := by simp; abel
    rw [e]
    simpa using h
  have hc : Subsingleton R3 ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊ = 1 := by
      ext; exact ContinuousLinearMap.norm_id
    rw [this, inv_one]
    exact NNReal.half_lt_self one_ne_zero
  set e := happ.toHomeomorph _ hc
  have he : ∀ x, e x = x + vecOf v x := fun x => rfl
  have hinj : ∀ x, Function.Injective (ContinuousLinearMap.id ℝ R3 + fderiv ℝ (vecOf v) x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun w hw0 => ?_
    have h1 : w = -(fderiv ℝ (vecOf v) x w) := by
      rw [eq_neg_iff_add_eq_zero]; simpa using hw0
    have h2 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
      calc ‖w‖ = ‖fderiv ℝ (vecOf v) x w‖ := by conv_lhs => rw [h1, norm_neg]
        _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hfd x)
    exact norm_le_zero_iff.1 (by linarith)
  have hG : ContDiff ℝ 6 e.symm := by
    refine e.contDiff_symm (f₀' := fun x => (LinearEquiv.ofInjectiveEndo
      ((ContinuousLinearMap.id ℝ R3 + fderiv ℝ (vecOf v) x : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3)
      (hinj x)).toContinuousLinearEquiv) (fun x => ?_) hF
    exact (hasFDerivAt_id x).add (hwd x).hasFDerivAt
  have hGe : ∀ y, e.symm y + vecOf v (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨⟨fun x => x + vecOf v x, e.symm, closedBox3 L, hF.of_le (by norm_num),
    hG.of_le (by norm_num), fun x => e.symm_apply_apply x, hGe, isCompact_closedBox3 L,
    fun x hx i => ?_, fun x hx => ?_⟩, rfl, rfl, hF, hG, ?_⟩
  · linarith [mem_closedBox3_iff.1 hx i]
  · rw [mem_closedBox3_iff] at hx
    push Not at hx
    obtain ⟨j, hj⟩ := hx
    have : vecOf v x = 0 := by
      ext l; rw [vecOf_apply, h0 l x ⟨j, hj.le⟩]; rfl
    rw [this, add_zero]
  · exact norm_iteratedFDeriv_inverse_le (n := 6) hw hG (norm_iteratedFDeriv_vecOf hv) hδ hGe

/-! ### The push-forward is close to `1` -/

theorem small_deriv {n : ℕ} {δ : ℝ} {f : R3 → ℝ} (hf : Small (n + 1) δ f) (j : Fin 3) :
    Small n δ fun x => fderiv ℝ f x (𝐞 j) := by
  have hd : ContDiff ℝ n (fderiv ℝ f) := hf.1.fderiv_right (by norm_cast)
  refine ⟨hd.clm_apply contDiff_const, fun k hk x => ?_⟩
  have h := (ContinuousLinearMap.apply ℝ ℝ (𝐞 j)).norm_iteratedFDeriv_comp_left
    hd.contDiffAt (by exact_mod_cast hk : (k : ℕ∞ω) ≤ n) (x := x)
  have h1 : ‖ContinuousLinearMap.apply ℝ ℝ (𝐞 j)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      have := T.le_opNorm (𝐞 j)
      simpa using this
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans
    (hf.2 (k + 1) (by omega) x))

theorem jac_eq {L : ℝ} (D : CubeDiffeo L) {v : Fin 3 → R3 → ℝ} (hv : ∀ l, Differentiable ℝ (v l))
    (hF : D.F = fun x => x + vecOf v x) (x : R3) :
    D.jac x = 1 + Matrix.of fun i j => fderiv ℝ (v i) x (𝐞 j) := by
  ext i j
  have h1 : (fun y => D.F y i) = fun y => y i + v i y := by
    funext y; rw [hF]; simp [vecOf_apply]
  have h2 : fderiv ℝ (fun y => D.F y i) x (𝐞 j) = D.jac x i j := by
    have h := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (D.differentiable_F x).hasFDerivAt
    rw [show (fun y => D.F y i) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ D.F from rfl, h.fderiv]
    rfl
  have h3 : HasFDerivAt (fun y : R3 => y i + v i y)
      ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ) + fderiv ℝ (v i) x) x :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.add (hv i x).hasFDerivAt
  rw [← h2, h1, h3.fderiv]
  simp [Matrix.one_apply]

/-- The push-forward of `1 + P` by `id + v` is close to `1`. -/
theorem mSmall_push {L δ : ℝ} (D : CubeDiffeo L) {v : Fin 3 → R3 → ℝ}
    (hv : ∀ l, Small 6 δ (v l)) (hF : D.F = fun x => x + vecOf v x) (hG : ContDiff ℝ 5 D.G)
    (hb : ∀ k, 1 ≤ k → k ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ k D.G x‖ ≤ 2 ^ k)
    {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hP : MSmall 5 δ P) (hδ : 10 ^ 7 * δ ≤ 1) :
    MSmall 5 (10 ^ 9 * δ) fun y => D.push (fun x => 1 + P x) y - 1 := by
  have hδ0 := (hv 0).nonneg
  set V : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun x => Matrix.of fun i j => fderiv ℝ (v i) x (𝐞 j)
  have hV : MSmall 5 δ V := fun i j => small_deriv (n := 5) (hv i) j
  have hJ : ∀ x, D.jac x = 1 + V x := jac_eq D (fun l => (hv l).1.differentiable (by norm_num)) hF
  have hd := hV.det_one_add (by linarith)
  have hE := hV.sandwich hP (by linarith)
  set d : R3 → ℝ := fun x => (1 + V x).det - 1
  have hdc : HasCompactSupport d := HasCompactSupport.intro D.compact fun x hx => by
    simp only [d]; rw [← hJ, D.jac_eq_one hx]; simp
  have hq := hd.inv_one_add (by norm_num; linarith) hdc
  set q : R3 → ℝ := fun x => (1 + d x)⁻¹ - 1
  set E : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun x => (1 + V x) * (1 + P x) * (1 + V x)ᵀ - 1
  have hpos : ∀ x, 0 < 1 + d x := fun x => by
    have h := _root_.abs_le.1 (hd.abs_le x)
    have := h.1
    norm_num at this
    linarith
  have key : ∀ y i j, (D.push (fun x => 1 + P x) y - 1) i j =
      (fun x => (q x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + E x i j) + q x * E x i j)
        (D.G y) := by
    intro y i j
    set x := D.G y
    have h1 : D.push (fun x => 1 + P x) y =
        |(D.jac x).det|⁻¹ • (D.jac x * (1 + P x) * (D.jac x)ᵀ) := rfl
    have h2 : (D.jac x).det = 1 + d x := by rw [hJ]; simp [d]
    have h3 : D.jac x * (1 + P x) * (D.jac x)ᵀ = 1 + E x := by rw [hJ]; simp [E]
    rw [h1, h2, h3, abs_of_pos (hpos x)]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, q]
    ring
  intro i j
  have hq1 : Small 5 (2 * (15 * 4 ^ 5 * δ)) fun x => q x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    by_cases h : i = j
    · subst h; simpa only [Matrix.one_apply_eq, mul_one] using hq
    · simp only [Matrix.one_apply_ne h, mul_zero]
      exact ⟨contDiff_const, fun k _ x => by
        rw [show (fun _ : R3 => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]
        simpa using hq.nonneg⟩
  have hsum := ((hq1.add (hE i j)).add (hq.mul (hE i j))).mono
    (b := 200000 * δ) (by norm_num; nlinarith)
  have hcomp := hsum.comp hG hb
  have e : (fun y => (D.push (fun x => 1 + P x) y - 1) i j) = fun y =>
      (fun x => (q x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + E x i j) + q x * E x i j)
        (D.G y) := funext fun y => key y i j
  rw [e]
  refine hcomp.mono ?_
  norm_num [Nat.factorial]
  linarith

/-! ### The push-forward is divergence free -/

/-- A `C¹` field that is weakly divergence free is so against `C¹` test functions. -/
theorem weak_div_of_contDiff_one {q : Fin 3 → R3 → ℝ} (hq : ∀ i, ContDiff ℝ 1 (q i))
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = 0)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∑ i, ∫ x, q i x * gradVec ψ x i = 0 := by
  have hdc : ∀ i, Continuous fun x => fderiv ℝ (q i) x (𝐞 i) := fun i =>
    ((hq i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ibp : ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = -∫ x, φ x * ∑ i, fderiv ℝ (q i) x (𝐞 i) := by
    intro φ hφ hφc
    have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
    have i1 : ∀ i, Integrable fun x => fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have h1 : ∀ i, ∫ x, q i x * gradVec φ x i = -∫ x, fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (i1 i)
        (((hq i).continuous.mul (hφd i)).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
        (((hq i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        (fun x _ => (hq i).differentiable (by norm_num) x)
        (fun x _ => hφ.differentiable (by norm_num) x)
    simp only [h1, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => i1 i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => ∑ i, fderiv ℝ (q i) x (𝐞 i))
    (continuous_finsetSum _ fun i _ => hdc i).locallyIntegrable fun φ hφ hφc => by
      have h1 := ibp φ (hφ.of_le (by simp)) hφc
      rw [h φ hφ hφc] at h1
      simpa using h1.symm
  rw [ibp ψ hψ hψc, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  simp [hx]

/-- `div (A ∇F_j) = 0` for the coordinate function `F_j` gives a divergence-free column. -/
theorem divFree_push {L : ℝ} (D : CubeDiffeo L) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) (j : Fin 3)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, (∑ k, A x i k * D.jac x j k) * gradVec φ x i = 0)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ y, D.push A y i j * gradVec φ y i = 0 := by
  have hq : ∀ i, ContDiff ℝ 1 fun x => ∑ k, A x i k * D.jac x j k := fun i =>
    ContDiff.sum fun k _ => (hA i k).mul ((D.contDiff_jac j k).of_le (by norm_num))
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  have hψ : ContDiff ℝ 1 (φ ∘ D.F) := hφ.comp (D.smooth_F.of_le (by norm_num))
  have hψc : HasCompactSupport (φ ∘ D.F) := hφc.comp_homeomorph e
  have h0 := weak_div_of_contDiff_one hq h hψ hψc
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
  have i1 : ∀ i, Integrable fun y => D.push A y i j * gradVec φ y i := fun i =>
    ((D.contDiff_push hA i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : ∀ i, Integrable fun x => (∑ k, A x i k * D.jac x j k) * gradVec (φ ∘ D.F) x i :=
    fun i => ((hq i).continuous.mul
      (continuous_gradVec_coord_h1 hψ i)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i]
  rw [← integral_finsetSum _ fun i _ => i2 i] at h0
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    MeasurableSet.univ (f := D.F) (f' := fderiv ℝ D.F)
    (fun x _ => (D.differentiable_F x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun y => ∑ i, D.push A y i j * gradVec φ y i)
  have hr : range D.F = univ := e.surjective.range_eq
  rw [image_univ, hr, Measure.restrict_univ] at hcv
  rw [hcv, ← h0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hgrad : ∀ i, gradVec (φ ∘ D.F) x i = ∑ k, gradVec φ (D.F x) k * D.jac x k i := by
    intro i
    have hc := ((hφ.differentiable (by norm_num) (D.F x)).hasFDerivAt.comp x
      (D.differentiable_F x).hasFDerivAt).fderiv
    rw [gradVec, hc, ContinuousLinearMap.comp_apply]
    set w := fderiv ℝ D.F x (EuclideanSpace.single i 1) with hw
    have hw' : w = ∑ k, D.jac x k i • 𝐞 k := by
      ext l
      simp only [D.jac_apply, ← hw]
      fin_cases l <;> simp [Fin.sum_univ_three]
    rw [hw', map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hdet : |(fderiv ℝ D.F x).det| = |(D.jac x).det| := by
    rw [CubeDiffeo.jac, clmToMat_det_eq]
  have hd := abs_pos.2 (D.det_jac_ne x)
  simp only [smul_eq_mul, hdet, D.push_F, pushforwardMatAt, hgrad, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  generalize |(D.jac x).det| = t at hd
  have ht : ∀ a, t * (t⁻¹ * a) = a := fun a => by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [Finset.mul_sum]
  simp only [mul_assoc, ht, Fin.sum_univ_three]
  ring

theorem integral_ofReal_mul {f : R3 → ℝ} {a : R3 → ℂ} (h1 : Integrable fun x => f x * (a x).re)
    (h2 : Integrable fun x => f x * (a x).im) :
    ∫ x, (f x : ℂ) * a x =
      ((∫ x, f x * (a x).re : ℝ) : ℂ) + ((∫ x, f x * (a x).im : ℝ) : ℂ) * Complex.I := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add h1.ofReal (h2.ofReal.mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  conv_lhs => rw [← Complex.re_add_im (a x)]
  push_cast; ring

/-- Real weak equations give complex ones. -/
theorem isWeakDivFree_ofReal {q : Fin 3 → R3 → ℝ}
    (hi : ∀ i (ψ : R3 → ℝ), Continuous ψ → HasCompactSupport ψ → Integrable fun x => q i x * ψ x)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = 0) :
    IsWeakDivFree fun i x => (q i x : ℂ) := by
  intro φ hφ hφc
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hm : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hmc : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have I1 : ∀ {ψ : R3 → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i,
      Integrable fun x => q i x * gradVec ψ x i := fun hψ hψc i =>
    hi i _ (continuous_gradVec_coord_h1 (hψ.of_le (by simp)) i) (hψc.fderiv_apply (𝕜 := ℝ) _)
  have e : ∀ i, ∫ x, (q i x : ℂ) * fderiv ℝ φ x (𝐞 i) =
      ((∫ x, q i x * gradVec (fun y => (φ y).re) x i : ℝ) : ℂ) +
        ((∫ x, q i x * gradVec (fun y => (φ y).im) x i : ℝ) : ℂ) * Complex.I := fun i => by
    have h1 := I1 hr hrc i
    have h2 := I1 hm hmc i
    simp only [gradVec_re hφ, gradVec_im hφ] at h1 h2 ⊢
    exact integral_ofReal_mul h1 h2
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, h _ hr hrc,
    h _ hm hmc]
  simp

end MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
