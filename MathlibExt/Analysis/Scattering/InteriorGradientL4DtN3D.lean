/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D
public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/-!
# Interior `L⁴` gradients of the weak anisotropic Dirichlet lifts on the cube `Q_L`

AH79B rung 3d. For `u ∈ H1Box3 L` write `ubOf u`, `GOf u i` for its value and gradient
representatives, extended by `0` off `Q_L`. Then:

* `isWeakGradOn_of_H1Box3`: `GOf u` is the weak gradient of `ubOf u` on the open cube;
* `isWeakAnisoSolOn_weakAnisoDirichletLift`: for the weak Dirichlet lift
  `u = weakAnisoDirichletLift … g`, `GOf u` solves `∫ Σ Aᵢⱼ Gᵢ ∂ⱼφ = 0` on the open cube;
* `abs_entry_le_of_isAnisoElliptic`, `norm_anisoOp_le`, `inner_anisoOp_ge`: the hypotheses of
  rung 3c follow from `IsAnisoElliptic` (with `Λ = 9 C_max`);
* `memLp_four_grad_weakAnisoDirichletLift`: **for every compact `S` inside the open cube and
  every `C¹` globally Lipschitz uniformly elliptic `A`, the gradient of the weak Dirichlet lift
  lies in `L⁴(S)`** (smooth bump cut-offs, `eLpNorm_six_cutoff_mul_le`, a finite ball cover);
* `continuous_interiorPairing`: for two such lifts `u_h`, `u_g`, the interior pairing
  `H ↦ ∫_S Σ Hᵢⱼ ∂ᵢu_h ∂ⱼu_g` is continuous in `H ∈ L²(S)^{3×3}` (Hölder `1/2 + 1/4 + 1/4`).

## Honest scope

Standard interior regularity. `A` is assumed `C¹` with globally Lipschitz entries, on top of
`IsAnisoElliptic`. Nothing here concerns `SolenoidalInjective` or `HasGaugeSolenoidalSplit`
(both remain open).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D

open MeasureTheory Metric Real Set Topology Filter Module Matrix
open scoped Gradient RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The open cube -/

/-- The open cube `{x | ∀ j, x j ∈ (-L/2, L/2)}`. -/
def openBox3 (L : ℝ) : Set R3 := {x | ∀ j : Fin 3, x j ∈ Ioo (-L / 2) (L / 2)}

lemma inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

lemma isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have : openBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBox3]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)

lemma openBox3_subset (L : ℝ) : openBox3 L ⊆ boxSetND b3 L := fun x hx j => by
  rw [inner_b3]; exact Ioo_subset_Ioc_self (hx j)

lemma vanishesBoxBdryR_of_tsupport {L : ℝ} {φ : R3 → ℝ} (hφ : tsupport φ ⊆ openBox3 L) :
    VanishesBoxBdryR L φ := by
  intro j y _
  have hnot : ∀ t, (t = L / 2 ∨ t = -L / 2) → boxPoint b3 j t y ∉ openBox3 L := by
    intro t ht hx
    have h := hx j
    rw [← inner_b3, boxPoint_inner_same] at h
    rcases ht with rfl | rfl
    · linarith [h.2]
    · linarith [h.1]
  exact ⟨image_eq_zero_of_notMem_tsupport fun h => hnot _ (Or.inl rfl) (hφ h),
    image_eq_zero_of_notMem_tsupport fun h => hnot _ (Or.inr rfl) (hφ h)⟩

/-! ## Representatives of an `H1Box3` element -/

/-- Value representative of `u ∈ H1Box3 L`, extended by `0` off `Q_L`. -/
noncomputable def ubOf {L : ℝ} (u : H1Box3 L) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0

/-- Gradient representative of `u ∈ H1Box3 L`, extended by `0` off `Q_L`. -/
noncomputable def GOf {L : ℝ} (u : H1Box3 L) (i : Fin 3) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ

lemma memLp_coord {L : ℝ} (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp_memLp' (Lp.memLp u.1)

lemma memLp_ubOf {L : ℝ} (u : H1Box3 L) : MemLp (ubOf u) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
    (memLp_coord u 0)

lemma memLp_GOf {L : ℝ} (u : H1Box3 L) (i : Fin 3) : MemLp (GOf u i) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
    (memLp_coord u i.succ)

lemma inner_ibpTestVec (a : EuclideanSpace ℝ (Fin 4)) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪a, ibpTestVec φ j x⟫ = a 0 * gradVec φ x j + a j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

lemma gradVec_eq (φ : R3 → ℝ) (x : R3) (j : Fin 3) : gradVec φ x j = fderiv ℝ φ x (ev3 j) := rfl

/-- **The `H1Box3` weak identity** gives the weak gradient on the open cube. -/
theorem isWeakGradOn_of_H1Box3 {L : ℝ} (u : H1Box3 L) :
    IsWeakGradOn (openBox3 L) (ubOf u) (GOf u) := by
  intro φ hφ hφc hφV j
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hzero := u.2 φ hφ2 (vanishesBoxBdryR_of_tsupport hφV) j
  rw [MeasureTheory.L2.inner_def] at hzero
  have hae : (fun x => ⟪(u.1 x : EuclideanSpace ℝ (Fin 4)),
      (ibpTestLp L φ (hφ2.of_le (by norm_num)) j) x⟫) =ᵐ[μBox3 L]
      fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * fderiv ℝ φ x (ev3 j) +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x := by
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (hφ2.of_le (by norm_num)) j)).coeFn_toLp] with x hx
    dsimp only [ibpTestLp]
    rw [hx, inner_ibpTestVec, gradVec_eq]
  rw [integral_congr_ae hae] at hzero
  have hd : MemLp (fun x => fderiv ℝ φ x (ev3 j)) 2 (μBox3 L) :=
    memLp_two_μBox3_of_continuous L
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hp : MemLp φ 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hφ.continuous
  have hi1 : Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
      fderiv ℝ φ x (ev3 j)) (μBox3 L) := (memLp_coord u 0).integrable_mul hd
  have hi2 : Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
      (μBox3 L) := (memLp_coord u j.succ).integrable_mul hp
  rw [integral_add hi1 hi2] at hzero
  have e1 : ∫ y, ubOf u y * fderiv ℝ φ y (ev3 j) =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * fderiv ℝ φ x (ev3 j) ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [ubOf, hx]
  have e2 : ∫ y, GOf u j y * φ y =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [GOf, hx]
  rw [e1, e2]; linarith


/-- **The weak anisotropic equation on the open cube** for any `u` that is `A`-harmonic against
`H10Box3` (in particular the weak Dirichlet lift). -/
theorem isWeakAnisoSolOn_of_harmonic {L : ℝ} (hL : 0 < L) {A : AnisoMatR 3} (u : H1Box3 L)
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :
    IsWeakAnisoSolOn (openBox3 L) A (GOf u) := by
  intro φ hφ hφc hφV
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have h0 := hu _ (embH1_mem_H10Box3 hL hφ2 (vanishesBoxBdryR_of_tsupport hφV))
  unfold h1AnisoBilin at h0
  have e1 : ∫ y, ∑ i : Fin 3, ∑ j : Fin 3, A y i j * GOf u i y * fderiv ℝ φ y (ev3 j) =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, A x i j * (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        fderiv ℝ φ x (ev3 j) ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [GOf, hx]
  rw [e1, ← h0]
  have hjet : ((embH1 L hL φ (hφ2.of_le (by norm_num))).1 : R3 → EuclideanSpace ℝ (Fin 4))
      =ᵐ[μBox3 L] jet4 φ :=
    (memLp_two_μBox3_of_continuous L (continuous_jet4 (hφ2.of_le (by norm_num)))).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hjet] with x hx
  rw [hx]
  simp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ, dotProduct, mulVec, Finset.mul_sum,
    gradVec_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## Rung-3c hypotheses from `IsAnisoElliptic` -/

lemma abs_entry_le_of_isAnisoElliptic {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (x : R3) (i j : Fin 3) : |A x i j| ≤ C := by
  obtain ⟨hS, hq⟩ := hE x
  have hs : ∀ a b : Fin 3, A x a b = A x b a := fun a b => hS.apply b a
  have hp := hq (fun k => if k = i then 1 else if k = j then 1 else 0)
  have hm := hq (fun k => if k = i then 1 else if k = j then -1 else 0)
  have hi := hq (fun k => if k = i then 1 else 0)
  have hj := hq (fun k => if k = j then 1 else 0)
  have h01 := hs 0 1; have h02 := hs 0 2; have h12 := hs 1 2
  rw [abs_le]
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, mulVec, Fin.sum_univ_three] at hp hm hi hj ⊢ <;>
    constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2, hi.1, hi.2, hj.1, hj.2]

lemma norm_eij_le (i j : Fin 3) : ‖eij i j‖ ≤ 1 := by
  unfold eij
  have h1 : ‖ev3 j‖ = 1 := by simp [ev3]
  rw [ContinuousLinearMap.norm_smulRight_apply, h1, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x i

lemma norm_anisoOp_le {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (x : R3) : ‖anisoOp A x‖ ≤ 9 * C := by
  have hb : ∀ i j : Fin 3, ‖A x i j • eij i j‖ ≤ C := fun i j => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |A x i j| * ‖eij i j‖ ≤ C * 1 :=
          mul_le_mul (abs_entry_le_of_isAnisoElliptic hc hE x i j) (norm_eij_le i j)
            (norm_nonneg _) ((abs_nonneg _).trans (abs_entry_le_of_isAnisoElliptic hc hE x i j))
      _ = C := mul_one C
  calc ‖anisoOp A x‖ = ‖∑ i : Fin 3, ∑ j : Fin 3, A x i j • eij i j‖ := rfl
    _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, A x i j • eij i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A x i j • eij i j‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 9 * C := by simp; ring

lemma inner_anisoOp_ge {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A) (x ξ : R3) :
    c * ‖ξ‖ ^ 2 ≤ ⟪anisoOp A x ξ, ξ⟫ := by
  have h := ((hE x).2 (fun k => ξ k)).1
  have hn : ‖ξ‖ ^ 2 = ∑ k : Fin 3, ξ k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hi : ⟪anisoOp A x ξ, ξ⟫ = ∑ k : Fin 3, (∑ i : Fin 3, A x i k * ξ i) * ξ k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, anisoOp_apply_coord]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hn, hi]
  simp only [dotProduct, mulVec, Fin.sum_univ_three] at h ⊢
  linarith


/-! ## Interior `L⁴`: one ball, then a compact set -/

/-- **`L⁴` on a ball** whose triple lies in the open cube. -/
theorem memLp_four_GOf_closedBall {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    {u : H1Box3 L} (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0)
    {x₀ : R3} {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ openBox3 L) (j : Fin 3) :
    MemLp (GOf u j) 4 (volume.restrict (closedBall x₀ r)) := by
  let ζ : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  have hζ : ContDiff ℝ 2 ζ := ζ.contDiff
  have hζc : HasCompactSupport ζ := ζ.hasCompactSupport
  have hζK : tsupport ζ ⊆ closedBall x₀ (2 * r) := ζ.tsupport_eq.le
  have hZ : ∀ x, |ζ x| ≤ 1 := fun x => by rw [abs_of_nonneg ζ.nonneg]; exact ζ.le_one
  obtain ⟨D, hD⟩ := (hζ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  have hD' : ∀ x, ‖∇ (⇑ζ) x‖ ≤ D := fun x => by rw [norm_gradient_eq]; exact hD x
  have hKV : cthickening r (closedBall x₀ (2 * r)) ⊆ openBox3 L := by
    rw [cthickening_closedBall hr.le (by linarith) x₀]
    exact (closedBall_subset_closedBall (by linarith)).trans hball
  have hAG : ∀ i k, MemLp (fun y => A y i k * GOf u i y) 2 volume := fun i k =>
    memLp_mul_of_bound (hA i k).continuous (fun x => abs_entry_le_of_isAnisoElliptic hc hE x i k)
      (memLp_GOf u i)
  have h6 := eLpNorm_six_cutoff_mul_le hKV hr (memLp_ubOf u) hA hAL (memLp_GOf u) hAG
    (isWeakGradOn_of_H1Box3 u) (isWeakAnisoSolOn_of_harmonic hL u hu) hc
    (fun x ξ => inner_anisoOp_ge hE x ξ) (fun x => norm_anisoOp_le hc hE x) hζ hζc hζK hZ hD' j
  have h4 := eLpNorm_four_restrict_le_of_cutoff_eq_one ζ.continuous
    (memLp_GOf u j).aestronglyMeasurable measurableSet_closedBall
    (fun x hx => ζ.one_of_mem_closedBall hx)
  have hfin : eLpNorm (fun x => ζ x * GOf u j x) 6 volume *
      volume (closedBall x₀ r) ^ (1 / (4 : ℝ) - 1 / 6) < ⊤ :=
    ENNReal.mul_lt_top (lt_of_le_of_lt h6 (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ENNReal.ofReal_lt_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
  exact lt_of_le_of_lt h4 hfin

/-- **`L⁴` on every compact subset of the open cube** for any `A`-harmonic `u`. -/
theorem memLp_four_GOf_of_isCompact {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    {u : H1Box3 L} (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0)
    {S : Set R3} (hS : IsCompact S) (hSV : S ⊆ openBox3 L) (j : Fin 3) :
    MemLp (GOf u j) 4 (volume.restrict S) := by
  have hr : ∀ x ∈ S, ∃ r > 0, closedBall x (3 * r) ⊆ openBox3 L := fun x hx => by
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp (isOpen_openBox3 L) x (hSV hx)
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hεV⟩
  choose! r hrpos hrV using hr
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun x => closedBall x (r x))
    fun x hx => closedBall_mem_nhds x (hrpos x hx)
  have key : ∀ t' : Finset R3, (∀ x ∈ t', x ∈ S) →
      MemLp (GOf u j) 4 (volume.restrict (⋃ x ∈ t', closedBall x (r x))) := by
    intro t'
    induction t' using Finset.induction_on with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hs
      rw [Finset.set_biUnion_insert]
      exact ((memLp_four_GOf_closedBall hL hc hA hAL hE hu (hrpos a (hs a (by simp)))
        (hrV a (hs a (by simp))) j).add_measure
          (ih fun x hx => hs x (by simp [hx]))).mono_measure (Measure.restrict_union_le _ _)
  exact (key t htS).mono_measure (Measure.restrict_mono hcover le_rfl)

/-- **Rung 3d, part 1.** The gradient of the weak anisotropic Dirichlet lift of any `g ∈ H¹(Q_L)`
lies in `L⁴(S)` for every compact `S` inside the open cube. -/
theorem memLp_four_grad_weakAnisoDirichletLift {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (g : H1Box3 L) {S : Set R3} (hS : IsCompact S) (hSV : S ⊆ openBox3 L) (i : Fin 3) :
    MemLp (fun x => ((weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE g).1 x :
      EuclideanSpace ℝ (Fin 4)) i.succ) 4 (volume.restrict S) := by
  refine (memLp_four_GOf_of_isCompact hL hc hA hAL hE
    (weakAnisoDirichletLift_harmonic hL hc (fun i j => (hA i j).continuous) hE g) hS hSV i).ae_eq ?_
  refine (ae_restrict_iff' hS.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
  exact indicator_of_mem (openBox3_subset L (hSV hx)) _

/-! ## Continuity of the interior pairing in `H` -/

instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Interior pairing `∫_S Σᵢⱼ Hᵢⱼ ∂ᵢu ∂ⱼv` for `H ∈ L²(S)^{3×3}`. -/
noncomputable def interiorPairing (S : Set R3) {L : ℝ} (u v : H1Box3 L)
    (H : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict S)) : ℝ :=
  ∫ x in S, ∑ i : Fin 3, ∑ j : Fin 3, (H i j : R3 → ℝ) x *
    ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)

/-- `H ↦ ∫_S Σ Hᵢⱼ ∂ᵢu ∂ⱼv` is continuous on `L²(S)^{3×3}` once `∇u, ∇v ∈ L⁴(S)`. -/
theorem continuous_interiorPairing (S : Set R3) {L : ℝ} {u v : H1Box3 L}
    (hu : ∀ i : Fin 3, MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) 4
      (volume.restrict S))
    (hv : ∀ j : Fin 3, MemLp (fun x => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) 4
      (volume.restrict S)) :
    Continuous (interiorPairing S u v) := by
  have hw : ∀ i j : Fin 3, MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
      (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) 2 (volume.restrict S) :=
    fun i j => (hu i).mul (hv j)
  have heq : interiorPairing S u v =
      fun H => ∑ i : Fin 3, ∑ j : Fin 3, ⟪H i j, (hw i j).toLp _⟫ := by
    funext H
    unfold interiorPairing
    have hint : ∀ i j : Fin 3, Integrable (fun x => (H i j : R3 → ℝ) x *
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))
        (volume.restrict S) := fun i j => (Lp.memLp (H i j)).integrable_mul (hw i j)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hw i j).coeFn_toLp] with x hx
    rw [hx]; simp [mul_comm]
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).inner continuous_const

/-- **Rung 3d, part 2.** For the weak Dirichlet lifts `u_h`, `u_g` of any `h, g ∈ H¹(Q_L)` and any
compact `S` inside the open cube, `H ↦ ∫_S Σ Hᵢⱼ ∂ᵢu_h ∂ⱼu_g` is continuous on `L²(S)^{3×3}`. -/
theorem continuous_interiorPairing_weakAnisoDirichletLift {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (h g : H1Box3 L) {S : Set R3} (hS : IsCompact S) (hSV : S ⊆ openBox3 L) :
    Continuous (interiorPairing S
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE h)
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE g)) :=
  continuous_interiorPairing S
    (memLp_four_grad_weakAnisoDirichletLift hL hc hA hAL hE h hS hSV)
    (memLp_four_grad_weakAnisoDirichletLift hL hc hA hAL hE g hS hSV)

end MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
