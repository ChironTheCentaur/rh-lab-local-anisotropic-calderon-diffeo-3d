/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCoordinates3D

/-!
# Local uniqueness near the identity, up to a change of coordinates

Let `A` be a conductivity on the cube `Q_L ⊂ ℝ³` such that `A - 1`, extended by zero, is a small
`C¹⁸` function on `ℝ³` (so `A = 1` to order 18 on the boundary). Then `A` has the
Dirichlet-to-Neumann map of `1` if and only if it is the push-forward of `1` by a diffeomorphism
that fixes the boundary.

## Route

Let `A = 1 + P` have the boundary data of `1`. For each coordinate function `x_l` there is a
solution `F_l = x_l + v_l` of `div (A ∇F_l) = 0` on `ℝ³` with `v_l = 0` off the cube. The estimates
on the Fourier side make `v_l` small in `C⁶`, so `F` is a diffeomorphism that fixes everything off
the open cube. In the coordinates `F` the conductivity is `1 + H` with `div H = 0` and `H` small,
and it still has the boundary data of `1`. Then `H = 0` by `eq_zero_of_equal_dtn`.

## Main results

* `hasEqual_push`: a diffeomorphism that fixes everything off the open cube does not change the
  boundary data.
* `exists_push_eq_one`: small `P` with the boundary data of `1` is removed by such a diffeomorphism.
* `local_uniqueness`: the equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix Topology

namespace MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.NearConstantBootstrap3D
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The ellipticity constants do not matter -/

theorem elliptic_mono {c C c' C' : ℝ} {A : AnisoMatR 3} (h : IsAnisoElliptic c C A) (hc : c' ≤ c)
    (hC : C ≤ C') : IsAnisoElliptic c' C' A := fun x => by
  refine ⟨(h x).1, fun v => ?_⟩
  have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hc h0).trans ((h x).2 v).1,
    ((h x).2 v).2.trans (mul_le_mul_of_nonneg_right hC h0)⟩

theorem pairing_eq {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c) (hc' : 0 < c') {A : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hE' : IsAnisoElliptic c' C' A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc hA hE g h = weakAnisoDtNPairing hL hc' hA hE' g h := by
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_unique hL hc' hA hE'
    (weakAnisoDirichletLift_sub_mem hL hc hA hE g) (weakAnisoDirichletLift_harmonic hL hc hA hE g)]

theorem hasEqual_change {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c) (hc' : 0 < c')
    {A B : AnisoMatR 3} {hA : ∀ i j, Continuous fun x => A x i j}
    {hB : ∀ i j, Continuous fun x => B x i j} {hEA : IsAnisoElliptic c C A}
    {hEB : IsAnisoElliptic c C B} (hEA' : IsAnisoElliptic c' C' A) (hEB' : IsAnisoElliptic c' C' B)
    (h : HasEqualWeakH1AnisoDtN hL hc hA hB hEA hEB) :
    HasEqualWeakH1AnisoDtN hL hc' hA hB hEA' hEB' := fun g h' hg hh => by
  rw [← pairing_eq hL hc hc' hA hEA hEA', ← pairing_eq hL hc hc' hB hEB hEB']
  exact h g h' hg hh

/-! ### The boundary of the cube -/

theorem mem_boxSetND_iff {L : ℝ} {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ j, -L / 2 < x j ∧ x j ≤ L / 2 := by
  refine forall_congr' fun j => ?_
  rw [InteriorGradientL4DtN3D.inner_b3, mem_Ioc]

theorem exists_le_abs_of_notMem {L : ℝ} {x : R3} (hx : x ∉ boxSetND b3 L) :
    ∃ j, L / 2 ≤ |x j| := by
  by_contra! h
  refine hx (mem_boxSetND_iff.2 fun j => ?_)
  have := abs_lt.1 (h j)
  constructor <;> linarith [this.1, this.2]

theorem notMem_of_lt_abs {L : ℝ} {x : R3} (hx : ∃ j, L / 2 < |x j|) : x ∉ boxSetND b3 L := by
  obtain ⟨j, hj⟩ := hx
  intro h
  have := mem_boxSetND_iff.1 h j
  exact absurd (abs_le.2 ⟨by linarith [this.1], this.2⟩) (not_le.2 hj)

/-- A continuous function that vanishes off the closed cube vanishes on its boundary. -/
theorem eq_zero_of_le_abs {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (h : ∀ x : R3, (∃ j, L / 2 < |x j|) → f x = 0) (x : R3) (hx : ∃ j, L / 2 ≤ |x j|) :
    f x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have h1 : Tendsto (fun t : ℝ => f (t • x)) (𝓝[>] 1) (𝓝 (f x)) := by
    have : Continuous fun t : ℝ => f (t • x) := hf.comp (continuous_id.smul continuous_const)
    have h2 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using h2
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (h _ ⟨j, ?_⟩).symm
  have ht1 : (1 : ℝ) < t := ht
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
  nlinarith

/-- A diffeomorphism that fixes everything off the open cube does not change the boundary data. -/
theorem hasEqual_push {L L' c C : ℝ} (hL : 0 < L) (hc : 0 < c) (D : CubeDiffeo L')
    (hD : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) {A : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hB : ∀ i j, Continuous fun x => D.push A x i j) (hEB : IsAnisoElliptic c C (D.push A)) :
    HasEqualWeakH1AnisoDtN hL hc hB hA hEB hE := by
  have hinj : Function.Injective D.F := Function.LeftInverse.injective D.left_inv
  have hG : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.G x = x := fun x hx => by
    conv_lhs => rw [← hD x hx]
    exact D.left_inv x
  have hin : ∀ x, (∀ j, |x j| < L / 2) → ∀ j, |D.F x j| < L / 2 := fun x hx => by
    by_contra! h
    have h1 := hinj (hD _ h)
    rw [h1] at h
    obtain ⟨j, hj⟩ := h
    exact absurd (hx j) (not_lt.2 hj)
  have hmem : ∀ x ∈ boxSetND b3 L, D.F x ∈ boxSetND b3 L := fun x hx => by
    by_cases h : ∃ j, L / 2 ≤ |x j|
    · rwa [hD x h]
    · push Not at h
      refine mem_boxSetND_iff.2 fun j => ?_
      have := abs_lt.1 (hin x h j)
      constructor <;> linarith [this.1, this.2]
  have himg : D.F '' boxSetND b3 L = boxSetND b3 L := by
    refine Subset.antisymm (image_subset_iff.2 hmem) fun y hy => ⟨D.G y, ?_, D.right_inv y⟩
    by_contra h
    have h1 := hD _ (exists_le_abs_of_notMem h)
    rw [D.right_inv] at h1
    exact h (h1 ▸ hy)
  have hface : ∀ (j : Fin 3) (y : Fin 2 → ℝ),
      (∃ k, L / 2 ≤ |boxPoint b3 j (L / 2) y k|) ∧ ∃ k, L / 2 ≤ |boxPoint b3 j (-L / 2) y k| := by
    intro j y
    have hp : ∀ t, boxPoint b3 j t y j = t := fun t => by
      rw [← InteriorGradientL4DtN3D.inner_b3, boxPoint_inner_same]
    refine ⟨⟨j, ?_⟩, ⟨j, ?_⟩⟩
    · rw [hp]; exact le_abs_self _
    · rw [hp, neg_div, abs_neg]; exact le_abs_self _
  exact hasEqualWeakH1AnisoDtN_pushforward hL hc hA hE (D.smooth_F.of_le (by norm_num))
    (D.smooth_G.of_le (by norm_num)) himg hinj.injOn (fun x _ => D.left_inv x)
    (fun x _ => D.right_inv x)
    (fun x _ => by rw [← clmToMat_det_eq]; exact D.det_jac_ne x)
    (fun j y _ => ⟨hD _ (hface j y).1, hD _ (hface j y).2⟩)
    (fun j y _ => ⟨hG _ (hface j y).1, hG _ (hface j y).2⟩) rfl hB hEB

/-! ### The coordinate functions -/

theorem gradVec_coord (l : Fin 3) (x : R3) (j : Fin 3) :
    gradVec (fun y : R3 => y l) x j = if j = l then 1 else 0 := by
  have h := (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  rw [gradVec, show (fun y : R3 => y l) = (EuclideanSpace.proj l : R3 →L[ℝ] ℝ) from rfl, h.fderiv]
  simp [eq_comm]

/-- The weighted Wiener norm of a small `P` is small. -/
theorem lintegral_pHat_le (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ),
    MSmall 18 δ P → (∀ x, x ∉ Metric.closedBall (0 : R3) R → P x = 0) →
    ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * 5 + 4)) * pHat P κ ≤ ENNReal.ofReal (B * δ) := by
  obtain ⟨K, hK, h⟩ := Small.decay 18 R
  have hJ : Integrable (fun κ : R3 => (1 + ‖κ‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  set J := ∫ κ : R3, (1 + ‖κ‖) ^ (-(4 : ℝ))
  have hJ0 : 0 ≤ J := integral_nonneg fun κ => by positivity
  refine ⟨9 * K * J + 1, by positivity, fun δ P hP hs => ?_⟩
  have hδ := hP.nonneg
  have hpt : ∀ κ : R3, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * 5 + 4)) * pHat P κ ≤
      ENNReal.ofReal (9 * K * δ * (1 + ‖κ‖) ^ (-(4 : ℝ))) := fun κ => by
    have hκ : 0 < 1 + ‖κ‖ := by positivity
    have h1 : ∀ i j, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * 5 + 4)) * ‖hat (fun x => (P x i j : ℂ)) κ‖ₑ ≤
        ENNReal.ofReal (K * δ * (1 + ‖κ‖) ^ (-(4 : ℝ))) := fun i j => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := h δ _ (hP i j) (fun x hx => by rw [hs x hx]; rfl) κ
      have h3 : (1 + ‖κ‖) ^ (-(4 : ℝ)) = ((1 + ‖κ‖) ^ 4)⁻¹ := by
        rw [Real.rpow_neg hκ.le]; norm_cast
      rw [h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h2
      ring
    rw [pHat, Finset.mul_sum]
    calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ENNReal.ofReal (K * δ * (1 + ‖κ‖) ^ (-(4 : ℝ))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => h1 i j
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, show (((3 : ℕ) : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal 9 by
            norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  refine (lintegral_mono hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hJ.const_mul _)
    (Eventually.of_forall fun κ => by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- One coordinate function: the solution `x_l + U` is `x_l + v` with `v` small in `C⁶` and zero off
the open cube. -/
theorem exists_small_rep {L B δ : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hPc : ∀ i j, Continuous fun x => P x i j) (hs : ∀ x, x ∉ boxSetND b3 L → P x = 0)
    (hB : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ (2 * 5 + 4)) * pHat P κ ≤ ENNReal.ofReal (B * δ))
    (hB0 : 0 ≤ B * δ) (hB1 : B * δ ≤ 1 / 4) {l : Fin 3} {U : H1Box3 L} (hU : U ∈ H10Box3 L hL)
    (hw : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, fluxR P (fun y => y l) U i x * gradVec φ x i = 0) :
    ∃ v : R3 → ℝ, Small 6 (4 * (1 + L) * (B * δ)) v ∧
      (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → v x = 0) ∧
      ∀ i, (fun x => gradVec v x i) =ᵐ[volume] ext0 U i.succ := by
  have hball := boxSetND_subset_closedBall hL
  have hAc : ∀ i j, Continuous fun x => (1 + P x) i j := fun i j =>
    (continuous_const (y := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).add (hPc i j)
  have hcoord : ContDiff ℝ 1 fun y : R3 => y l :=
    (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff
  have hm : ∀ k, MemLp (fun x => (ext0 U k x : ℂ)) 2 := fun k => (memLp_ext0 U k).ofReal
  have hgrad : IsWeakGrad (fun x => (ext0 U 0 x : ℂ)) fun i x => (ext0 U i.succ x : ℂ) := by
    intro φ hφ hφc i
    have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
    have hi : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
    have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
    have hic : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
    have I0 : ∀ {ψ : R3 → ℝ} (k), Continuous ψ → HasCompactSupport ψ →
        Integrable fun x => ext0 U k x * ψ x := fun k h1 h2 =>
      (memLp_ext0 U k).integrable_mul (h1.memLp_of_hasCompactSupport (p := 2) h2)
    have hdr := continuous_gradVec_coord_h1 (hr.of_le (by simp)) i
    have hdi := continuous_gradVec_coord_h1 (hi.of_le (by simp)) i
    have h1 := weakGrad_ext hL hU hr hrc i
    have h2 := weakGrad_ext hL hU hi hic i
    have h3 := I0 0 hdr (hrc.fderiv_apply (𝕜 := ℝ) _)
    have h4 := I0 0 hdi (hic.fderiv_apply (𝕜 := ℝ) _)
    simp only [gradVec_re hφ] at h3
    simp only [gradVec_im hφ] at h4
    rw [integral_ofReal_mul h3 h4,
      integral_ofReal_mul (I0 i.succ hr.continuous hrc) (I0 i.succ hi.continuous hic)]
    simp only [← gradVec_re hφ, ← gradVec_im hφ]
    rw [h1, h2]
    push_cast; ring
  have hdiv : IsWeakDivFree fun i x =>
      ∑ j, ((1 + P x) i j : ℂ) * ((if j = l then 1 else 0) + (ext0 U j.succ x : ℂ)) := by
    have h := isWeakDivFree_ofReal (fun i ψ h1 h2 => integrable_fluxR_mul hAc hcoord U i h1 h2) hw
    convert h using 3 with i x
    rw [fluxR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradVec_coord]
    split_ifs <;> push_cast <;> rfl
  have hquarter : ENNReal.ofReal (B * δ) ≤ 1 / 4 := by
    refine (ENNReal.ofReal_le_ofReal hB1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hz : ∀ k x, x ∉ Metric.closedBall (0 : R3) L → (ext0 U k x : ℂ) = 0 := fun k x hx => by
    rw [ext0_of_notMem _ _ fun h => hx (hball h)]; rfl
  have hest := lintegral_grad_le 5 hPc (fun x hx => hs x fun h => hx (hball h)) (l := l)
    (fun i => hm i.succ) (hz 0) (fun i => hz i.succ) hgrad hdiv (hB.trans hquarter)
  have hest' := hest.trans (mul_le_mul_right hB 4)
  have hfin : (4 : ℝ≥0∞) * ENNReal.ofReal (B * δ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  obtain ⟨w, hwC, hwe, hwb⟩ := exists_smooth_rep 5 (hm 0) (fun i => hm i.succ) (hz 0)
    (fun i => hz i.succ) hgrad (ne_top_of_le_ne_top hfin hest')
  have hΘ : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ 4 * (B * δ) := fun k h1 h2 x => by
    refine (hwb k h1 h2 x).trans ((ENNReal.toReal_mono hfin hest').trans (le_of_eq ?_))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]; norm_num
  set v : R3 → ℝ := fun x => (w x).re
  have hvC : ContDiff ℝ 6 v := Complex.reCLM.contDiff.comp hwC
  have hve : v =ᵐ[volume] ext0 U 0 := by
    filter_upwards [hwe] with x hx
    simp only [v, hx, Complex.ofReal_re]
  have hvb : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ 4 * (B * δ) := fun k h1 h2 x => by
    have h3 := Complex.reCLM.norm_iteratedFDeriv_comp_left hwC.contDiffAt
      (by exact_mod_cast h2 : (k : ℕ∞ω) ≤ ((5 + 1 : ℕ) : ℕ∞ω)) (x := x)
    rw [Complex.reCLM_norm, one_mul] at h3
    exact h3.trans (hΘ k h1 h2 x)
  have hv0 : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → v x = 0 := by
    refine eq_zero_of_le_abs hL hvC.continuous fun x hx => ?_
    have ho : IsOpen {x : R3 | ∃ j, L / 2 < |x j|} := by
      rw [show {x : R3 | ∃ j, L / 2 < |x j|} = ⋃ j, {x : R3 | L / 2 < |x j|} by ext; simp]
      exact isOpen_iUnion fun j => isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := v) (g := fun _ => 0) ?_ ho
      hvC.continuous.continuousOn continuousOn_const hx
    filter_upwards [ae_restrict_of_ae hve, ae_restrict_mem ho.measurableSet] with y h1 h2
    rw [h1, ext0_of_notMem _ _ (notMem_of_lt_abs h2)]
  have hvd := hvC.differentiable (by norm_num)
  have hsup : ∀ x, |v x| ≤ 4 * (B * δ) * L := fun x => by
    by_cases hx : ∃ j, L / 2 ≤ |x j|
    · rw [hv0 x hx, abs_zero]; positivity
    · push Not at hx
      have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
        (C := 4 * (B * δ)) (fun z _ => hvd z)
        (fun z _ => by simpa [norm_iteratedFDeriv_one] using hvb 1 le_rfl (by norm_num) z)
        (mem_univ (x + L • 𝐞 0)) (mem_univ x)
      rw [hv0 (x + L • 𝐞 0) ⟨0, ?_⟩, sub_zero, Real.norm_eq_abs] at h1
      · refine h1.trans (le_of_eq ?_)
        rw [sub_add_cancel_left, norm_neg, norm_smul]
        simp [abs_of_pos hL]
      · have := (abs_lt.1 (hx 0)).1
        have h2 : (x + L • 𝐞 0 : R3) 0 = x 0 + L := by simp
        rw [h2]
        exact le_trans (by linarith) (le_abs_self _)
  refine ⟨v, ⟨hvC, fun k hk x => ?_⟩, hv0, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hsup x).trans (by nlinarith)
    · exact (hvb k h hk x).trans (by nlinarith [mul_nonneg hB0 hL.le])
  · have hv1 : ContDiff ℝ 1 v := hvC.of_le (by norm_num)
    have hdc := continuous_gradVec_coord_h1 hv1 i
    refine ae_eq_of_integral_contDiff_smul_eq hdc.locallyIntegrable
      ((memLp_ext0 U _).locallyIntegrable (by norm_num)) fun φ hφ hφc => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hdφ := continuous_gradVec_coord_h1 hφ1 i
    have h1 : ∫ x, v x * gradVec φ x i = -∫ x, gradVec v x i * φ x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
        ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        ((hvC.continuous.mul hdφ).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
        ((hvC.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        (fun x _ => hvd x) (fun x _ => hφ1.differentiable (by norm_num) x)
    have h2 : ∫ x, v x * gradVec φ x i = ∫ x, ext0 U 0 x * gradVec φ x i :=
      integral_congr_ae (by filter_upwards [hve] with x hx; rw [hx])
    have h3 := weakGrad_ext hL hU hφ hφc i
    simp only [smul_eq_mul, mul_comm (φ _)]
    linarith

/-! ### The weighted norm of the pushed-forward conductivity -/

/-- The norm in `eq_zero_of_equal_dtn` is small for a small `C⁵` matrix field. -/
theorem weighted_norm_le (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ),
    MSmall 5 δ H → (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) →
    (∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2) ∧
    ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 ≤ B * δ ^ 2 := by
  obtain ⟨K, hK, h⟩ := Small.decay 5 R
  have hJ : Integrable (fun κ : R3 => (1 + ‖κ‖) ^ (-(5 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  set J := ∫ κ : R3, (1 + ‖κ‖) ^ (-(5 : ℝ))
  have hJ0 : 0 ≤ J := integral_nonneg fun κ => by positivity
  refine ⟨9 * K ^ 2 * J + 1, by positivity, fun δ H hH hs => ?_⟩
  have hδ := hH.nonneg
  have hpt : ∀ i j (κ : R3), (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 ≤
      (K * δ) ^ 2 * (1 + ‖κ‖) ^ (-(5 : ℝ)) := fun i j κ => by
    have hκ : 0 < 1 + ‖κ‖ := by positivity
    have h2 : (1 + ‖κ‖) ^ 5 * ‖hatH H κ i j‖ ≤ K * δ :=
      h δ _ (hH i j) (fun x hx => by rw [hs x hx]; rfl) κ
    have h3 : (1 + ‖κ‖) ^ (-(5 : ℝ)) = ((1 + ‖κ‖) ^ 5)⁻¹ := by
      rw [Real.rpow_neg hκ.le]; norm_cast
    have h4 : 1 + ‖κ‖ ^ 5 ≤ (1 + ‖κ‖) ^ 5 := by
      have := pow_add_pow_le (zero_le_one' ℝ) (norm_nonneg κ) (n := 5) (by norm_num)
      simpa using this
    rw [h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 * (1 + ‖κ‖) ^ 5 ≤
        (1 + ‖κ‖) ^ 5 * ‖hatH H κ i j‖ ^ 2 * (1 + ‖κ‖) ^ 5 := by gcongr
      _ = ((1 + ‖κ‖) ^ 5 * ‖hatH H κ i j‖) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hcont : ∀ i j, Continuous fun κ => hatH H κ i j := fun i j => by
    refine continuous_hat (f := fun x => (H x i j : ℂ)) ?_
    refine Integrable.ofReal ((hH i j).1.continuous.integrable_of_hasCompactSupport ?_)
    exact HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
      rw [hs x hx]; rfl
  have hint : ∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 := fun i j => by
    refine (hJ.const_mul ((K * δ) ^ 2)).mono' ?_ (Eventually.of_forall fun κ => ?_)
    · exact ((continuous_const.add (continuous_norm.pow 5)).mul
        ((hcont i j).norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact hpt i j κ
  refine ⟨hint, ?_⟩
  calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (K * δ) ^ 2 * J := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← integral_const_mul]
        exact integral_mono (hint i j) (hJ.const_mul _) (hpt i j)
    _ = 9 * K ^ 2 * J * δ ^ 2 := by simp; ring
    _ ≤ _ := by nlinarith [sq_nonneg δ]

/-! ### Local uniqueness -/

/-- **A small perturbation with the boundary data of `1` is removed by a change of coordinates**
that fixes everything off the open cube. -/
theorem exists_push_eq_one {L : ℝ} (hL : 0 < L) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic c C fun x => 1 + P x) (hE1 : IsAnisoElliptic c C fun _ : R3 => 1),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
      HasEqualWeakH1AnisoDtN hL hc hPc h1c hE hE1 →
      ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) ∧
        D.push (fun x => 1 + P x) = fun _ => 1 := by
  obtain ⟨B, hB0, hB⟩ := lintegral_pHat_le L
  obtain ⟨B', hB0', hB'⟩ := weighted_norm_le L
  obtain ⟨ε₀, hε₀, hmain⟩ := eq_zero_of_equal_dtn hL
  -- `v` and `P` are `M ε`-small
  set M : ℝ := 1 + 4 * (1 + L) * B
  have hM : 1 ≤ M := by simp only [M]; linarith [show 0 ≤ 4 * (1 + L) * B by positivity]
  set ε : ℝ := min ((10 ^ 7 * M)⁻¹) (min ((4 * B)⁻¹) (ε₀ * (B' * (10 ^ 9 * M) ^ 2)⁻¹))
  have hε : 0 < ε := by positivity
  have e1 : 10 ^ 7 * (M * ε) ≤ 1 := by
    have : ε ≤ (10 ^ 7 * M)⁻¹ := min_le_left _ _
    rw [← mul_assoc]
    calc 10 ^ 7 * M * ε ≤ 10 ^ 7 * M * (10 ^ 7 * M)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have e2 : B * ε ≤ 1 / 4 := by
    have : ε ≤ (4 * B)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    calc B * ε ≤ B * (4 * B)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp
  have e3 : B' * (10 ^ 9 * (M * ε)) ^ 2 ≤ ε₀ := by
    have h1 : ε ≤ ε₀ * (B' * (10 ^ 9 * M) ^ 2)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε ≤ 1 := by nlinarith
    calc B' * (10 ^ 9 * (M * ε)) ^ 2 = B' * (10 ^ 9 * M) ^ 2 * (ε * ε) := by ring
      _ ≤ B' * (10 ^ 9 * M) ^ 2 * (ε₀ * (B' * (10 ^ 9 * M) ^ 2)⁻¹ * 1) := by gcongr
      _ = ε₀ := by field_simp
  refine ⟨ε, hε, fun c C hc P hPc h1c hE hE1 hP hs hdtn => ?_⟩
  have hball := boxSetND_subset_closedBall hL
  have hP1 : ∀ i j, ContDiff ℝ 1 fun x => (1 + P x) i j := fun i j =>
    (contDiff_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).add
      ((hP i j).1.of_le (by norm_num))
  -- the coordinate functions
  have hex : ∀ l : Fin 3, ∃ U ∈ H10Box3 L hL, ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, fluxR P (fun y => y l) U i x * gradVec φ x i = 0 := fun l => by
    have hG : ContDiff ℝ ∞ fun y : R3 => y l := (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff
    refine exists_real_solution hL hc hPc h1c hE hE1 hs hdtn hG (fun x => ?_) fun φ hφ hφc => ?_
    · rw [divAnisoOpR_one]
      simp only [gradVec_coord]
      simp [gradVec]
    · have h := isWeakDivFree_const l (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
        (hφc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp))
      have hd : ∀ x i, fderiv ℝ (fun x => (φ x : ℂ)) x (𝐞 i) = (gradVec φ x i : ℂ) := fun x i => by
        have hd := Complex.ofRealCLM.hasFDerivAt.comp x
          (hφ.differentiable (by simp) x).hasFDerivAt
        rw [show (fun x => (φ x : ℂ)) = Complex.ofRealCLM ∘ φ from rfl, hd.fderiv]; rfl
      have h2 : ((∑ i, ∫ x, gradVec (fun y : R3 => y l) x i * gradVec φ x i : ℝ) : ℂ) = 0 := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hd, gradVec_coord]
        split_ifs <;> simp
      exact_mod_cast h2
  choose U hU hUw using hex
  choose v hv hv0 hvg using fun l => exists_small_rep hL (fun i j => (hP i j).1.continuous) hs
    (hB ε P hP fun x hx => hs x fun h => hx (hball h)) (by positivity) e2 (hU l) (hUw l)
  have hv' : ∀ l, Small 6 (M * ε) (v l) := fun l => (hv l).mono (by simp only [M]; nlinarith)
  have hP5 : MSmall 5 (M * ε) P := fun i j =>
    ⟨(hP i j).1.of_le (by norm_num), fun k hk x => ((hP i j).2 k (by omega) x).trans
      (le_mul_of_one_le_left hε.le hM)⟩
  -- the diffeomorphism
  obtain ⟨D, hDF, hDK, hF6, hG6, hGb⟩ := exists_cubeDiffeo (L := L) hv'
    (by norm_num [Nat.factorial]; linarith) hv0
  have hDfix : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x := fun x hx => by
    have : vecOf (fun l => v l) x = 0 := by ext l; rw [vecOf_apply, hv0 l x hx]; rfl
    rw [hDF]; simp only; rw [this, add_zero]
  have hsmall := mSmall_push D hv' hDF (hG6.of_le (by norm_num))
    (fun k h1 h2 => hGb k h1 (by omega)) hP5 e1
  set A' : AnisoMatR 3 := D.push fun x => 1 + P x
  set H : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun y => A' y - 1
  have hA' : A' = fun y => 1 + H y := by funext y; simp [H]
  have hH0 : ∀ y, y ∉ boxSetND b3 L → H y = 0 := fun y hy => by
    ext i j
    refine eq_zero_of_le_abs hL (hsmall i j).1.continuous (fun x hx => ?_) y
      (exists_le_abs_of_notMem hy)
    have hxK : x ∉ D.K := by
      rw [hDK, mem_closedBox3_iff]; push Not; exact hx
    have h1 : H x = 0 := by
      simp only [H, A']
      rw [D.push_of_not_mem _ hxK, hs x (notMem_of_lt_abs hx)]; simp
    change H x i j = 0
    rw [h1]; rfl
  have hA'c : ∀ i j, Continuous fun y => A' y i j := fun i j => (D.contDiff_push hP1 i j).continuous
  -- the columns are divergence free
  have hcol : ∀ j, IsWeakDivFree fun i y => (H y i j : ℂ) := fun j => by
    have hd : IsWeakDivFree fun i y => (A' y i j : ℂ) :=
      isWeakDivFree_ofReal (fun i ψ h1 h2 => ((hA'c i j).mul h1).integrable_of_hasCompactSupport
        h2.mul_left) fun φ hφ hφc => divFree_push D hP1 j (fun ψ hψ hψc => ?_)
          (hφ.of_le (by simp)) hφc
    · intro φ hφ hφc
      have hdc : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdcc : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
        hφc.fderiv_apply (𝕜 := ℝ) _
      have h1 := hd φ hφ hφc
      have h2 := isWeakDivFree_const j φ hφ hφc
      have h3 : ∀ i, ∫ x, (H x i j : ℂ) * fderiv ℝ φ x (𝐞 i) =
          (∫ x, (A' x i j : ℂ) * fderiv ℝ φ x (𝐞 i)) -
            ∫ x, (if i = j then (1 : ℂ) else 0) * fderiv ℝ φ x (𝐞 i) := fun i => by
        have i1 : Integrable fun x => (A' x i j : ℂ) * fderiv ℝ φ x (𝐞 i) :=
          ((Complex.continuous_ofReal.comp (hA'c i j)).mul (hdc i)).integrable_of_hasCompactSupport
            (hdcc i).mul_left
        have i2 : Integrable fun x => (if i = j then (1 : ℂ) else 0) * fderiv ℝ φ x (𝐞 i) :=
          (continuous_const.mul (hdc i)).integrable_of_hasCompactSupport (hdcc i).mul_left
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [H, Matrix.sub_apply, Matrix.one_apply]
        split_ifs <;> push_cast <;> ring
      simp only [h3, Finset.sum_sub_distrib]
      rw [h1, h2, sub_zero]
    · rw [← hUw j ψ hψ hψc]
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [hvg j 0, hvg j 1, hvg j 2] with x h0 h1 h2
      have hg : ∀ k, D.jac x j k = gradVec (fun y : R3 => y j) x k + ext0 (U j) k.succ x := by
        intro k
        rw [jac_eq D (fun l => (hv l).1.differentiable (by norm_num)) hDF, gradVec_coord]
        have hk : gradVec (v j) x k = ext0 (U j) k.succ x := by
          fin_cases k
          exacts [h0, h1, h2]
        rw [← hk]
        simp [Matrix.one_apply, gradVec, eq_comm]
      simp only [hg, fluxR]
  -- the boundary data
  obtain ⟨c', C', hc', hE'⟩ := D.exists_elliptic_push hc hE
  have hcc : 0 < min c c' := lt_min hc hc'
  have E0 := elliptic_mono hE (min_le_left c c') (le_max_left C C')
  have E1 := elliptic_mono hE1 (min_le_left c c') (le_max_left C C')
  have E2 : IsAnisoElliptic (min c c') (max C C') A' :=
    elliptic_mono hE' (min_le_right c c') (le_max_right C C')
  have hd1 := hasEqual_push hL hcc D hDfix hPc E0 hA'c E2
  have hd2 := hasEqualWeakH1AnisoDtN_trans hL hcc hd1 (hasEqual_change hL hc hcc E0 E1 hdtn)
  have hd3 : ∀ (X : AnisoMatR 3), X = A' → ∀ (hXc : ∀ i j, Continuous fun y => X y i j)
      (hXE : IsAnisoElliptic (min c c') (max C C') X),
      HasEqualWeakH1AnisoDtN hL hcc hXc h1c hXE E1 := by
    rintro X rfl hXc hXE; exact hd2
  obtain ⟨n1, n2⟩ := hB' _ H hsmall fun x hx => hH0 x fun h => hx (hball h)
  have hfinal := hmain _ _ hcc H (by simpa only [hA'] using hA'c) h1c (by simpa only [hA'] using E2)
    E1 hH0 hcol n1 (n2.trans e3) (hd3 _ hA'.symm _ _)
  refine ⟨D, hDfix, ?_⟩
  change A' = _
  rw [hA', hfinal]
  funext y; simp

/-- **Local uniqueness near `1`, up to a change of coordinates.** Let `1 + P` be a conductivity on
the cube `Q_L`, with `P` of class `C¹⁸`, zero off the cube, and small in `C¹⁸`. It has the same
Dirichlet-to-Neumann map as `1` if and only if it is the push-forward of `1` by a `C³`
diffeomorphism that fixes everything off the open cube. -/
theorem local_uniqueness {L : ℝ} (hL : 0 < L) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic c C fun x => 1 + P x) (hE1 : IsAnisoElliptic c C fun _ : R3 => 1),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
      (HasEqualWeakH1AnisoDtN hL hc hPc h1c hE hE1 ↔
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) ∧
          (fun x => 1 + P x) = D.push fun _ => 1) := by
  obtain ⟨ε, hε, h⟩ := exists_push_eq_one hL
  refine ⟨ε, hε, fun c C hc P hPc h1c hE hE1 hP hs => ⟨fun hdtn => ?_, ?_⟩⟩
  · obtain ⟨D, hD, hD1⟩ := h c C hc P hPc h1c hE hE1 hP hs hdtn
    refine ⟨D.symm, fun x hx => ?_, ?_⟩
    · change D.G x = x
      conv_lhs => rw [← hD x hx]
      exact D.left_inv x
    · rw [← hD1, D.push_symm_push]
  · rintro ⟨D, hD, hD1⟩
    have key : ∀ (X : AnisoMatR 3), X = D.push (fun _ => 1) →
        ∀ (hXc : ∀ i j, Continuous fun y => X y i j) (hXE : IsAnisoElliptic c C X),
        HasEqualWeakH1AnisoDtN hL hc hXc h1c hXE hE1 := by
      rintro X rfl hXc hXE; exact hasEqual_push hL hc D hD h1c hE1 hXc hXE
    exact key _ hD1 hPc hE

end MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
