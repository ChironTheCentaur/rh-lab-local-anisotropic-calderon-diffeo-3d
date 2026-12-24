/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicVanishing3D
public import MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D

/-!
# Equal boundary data on a cube, seen from a larger cube

Let `A₀` be a `C¹` Lipschitz elliptic matrix field and `A = A₀ + H` with `H = 0` off the cube
`Q_ℓ`. If `A` and `A₀` have the same Dirichlet-to-Neumann map on `Q_ℓ`, then for the weak
`A₀`-solutions `u, v` with `C²` data on a larger cube

  `|∫ H ∇u · ∇v| ≤ D(u, v) sup |H| ‖H‖_{L²}`,

with `D` independent of `H`. This is the hypothesis `DataBound` of `IsotropicVanishing3D`.

## Route

The equality of the boundary pairings extends from `C²` data to limits of such data in `H¹(Q_ℓ)`.
Restrictions to `Q_ℓ` of `H¹` functions on a larger cube are such limits, by mollification. So with
the `A`-solution `u + w`, `w ∈ H¹₀(Q_ℓ)`, one has `∫ H ∇(u + w) · ∇v = 0`, and the energy estimate
`c ‖∇w‖ ≤ ‖H ∇u‖` leaves a term quadratic in `H`. Interior `L⁴` bounds of the gradients finish.

## Main results

* `exists_restrict`: restriction to a smaller cube and approximation by smooth functions.
* `exists_extend`: extension by zero to a larger cube.
* `continuous_lift`: the weak solution depends continuously on the data.
* `lift_sub_grad_le`: the energy estimate.
* `abs_bilin_le`: the quadratic bound on `Q_ℓ`.
* `dataBound_of_equal_dtn`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicDataBound3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
open MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D (rmoll contDiff_rmoll ev3
  tendsto_integral_sq_rmoll_sub fderiv_rmoll_eq_rmoll)
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D (boxSetND_b3_mono)
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D (ext0 ext0_of_notMem memLp_ext0
  weakGrad_ext)
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D (frobSq)
open MathlibExt.Analysis.Scattering.IsotropicVanishing3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℝ⁴`, the values of `(u, ∇u)`. -/
local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {ℓ L c C : ℝ}

/-! ### Restriction and approximation -/

theorem closedBall_subset_openBox {ε : ℝ} (h : ℓ + 2 * ε < L) {x : R3} (hx : x ∈ boxSetND b3 ℓ) :
    Metric.closedBall x ε ⊆ openBox3 L := fun y hy j => by
  have h1 : |y j - x j| ≤ ε := by
    have h2 : ‖(y - x) j‖ ≤ ‖y - x‖ := PiLp.norm_apply_le _ _
    exact h2.trans (mem_closedBall_iff_norm.1 hy)
  have h3 := hx j
  rw [inner_b3] at h3
  have h4 := abs_le.1 h1
  constructor <;> linarith [h3.1, h3.2]

theorem norm_sq_ambient (U : H1Ambient ℓ) :
    ‖U‖ ^ 2 = ∑ k, ∫ x, (U x : R4) k ^ 2 ∂(μBox3 ℓ) := by
  have h : ∀ k, Integrable (fun x => (U x : R4) k ^ 2) (μBox3 ℓ) := fun k =>
    ((EuclideanSpace.proj k : R4 →L[ℝ] ℝ).comp_memLp' (Lp.memLp U)).integrable_sq
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_finsetSum _ fun k _ => h k]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- If on `Q_ℓ` the derivatives of the mollifications of `f 0` are the mollifications of `f 1`,
`f 2`, `f 3`, these mollifications converge in `H¹(Q_ℓ)`. -/
theorem tendsto_embH1_rmoll (hℓ : 0 < ℓ) {f : Fin 4 → R3 → ℝ} (hf : ∀ k, MemLp (f k) 2 volume)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝[>] 0))
    (hd : ∀ n, ∀ x ∈ boxSetND b3 ℓ, ∀ i : Fin 3,
      fderiv ℝ (rmoll (e n) (f 0)) x (ev3 i) = rmoll (e n) (f i.succ) x)
    {V : H1Ambient ℓ} (hVf : ∀ᵐ x ∂(μBox3 ℓ), ∀ k, (V x : R4) k = f k x)
    (hG : ∀ n, ContDiff ℝ 1 (rmoll (e n) (f 0))) :
    ∃ W : H1Box3 ℓ, W.1 = V ∧
      Tendsto (fun n => embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)) atTop (𝓝 W) := by
  have hjet : ∀ n, ∀ x ∈ boxSetND b3 ℓ, ∀ k, jet4 (rmoll (e n) (f 0)) x k = rmoll (e n) (f k) x :=
    fun n x hx => by
      refine Fin.cases ?_ fun i => ?_
      · simp [jet4]
      · simpa [jet4, gradVec, ev3] using hd n x hx i
  have hamb : Tendsto (fun n => (embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)).1) atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ n, ‖(embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)).1 - V‖ ^ 2 ≤
        ∑ k, ∫ x, (rmoll (e n) (f k) x - f k x) ^ 2 := fun n => by
      rw [norm_sq_ambient]
      refine Finset.sum_le_sum fun k _ => ?_
      have hi : Integrable (fun x => (rmoll (e n) (f k) x - f k x) ^ 2) :=
        ((MollifiedAnisoWeakSol3D.memLp_rmoll_and_integral_sq_le (he n) (hf k)).1.sub
          (hf k)).integrable_sq
      refine le_trans (le_of_eq (integral_congr_ae ?_))
        (setIntegral_le_integral hi (Eventually.of_forall fun x => sq_nonneg _))
      filter_upwards [Lp.coeFn_sub (embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)).1 V,
        (memLp_two_μBox3_of_continuous ℓ (continuous_jet4 (hG n))).coeFn_toLp, hVf,
        ae_restrict_mem (measurableSet_boxSetND b3 ℓ)] with x h1 h2 h3 hx
      have h2' : (embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)).1 x = jet4 (rmoll (e n) (f 0)) x := h2
      rw [h1, Pi.sub_apply, h2', PiLp.sub_apply, h3 k, hjet n x hx k]
    have h2 : Tendsto (fun n => ∑ k, ∫ x, (rmoll (e n) (f k) x - f k x) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ =>
        (tendsto_integral_sq_rmoll_sub (hf k)).comp he0
    have h3 := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun n => sq_nonneg _) h1 h2)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  have hV : V ∈ H1Box3 ℓ := (isClosed_H1Box3 ℓ).mem_of_tendsto hamb
    (Eventually.of_forall fun n => (embH1 ℓ hℓ (rmoll (e n) (f 0)) (hG n)).2)
  exact ⟨⟨V, hV⟩, rfl, tendsto_subtype_rng.2 hamb⟩

/-- Radii tending to zero that fit between the two cubes. -/
theorem exists_radii (hℓL : ℓ < L) : ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ (∀ n, ℓ + 2 * e n < L) ∧
    Tendsto e atTop (𝓝[>] 0) := by
  have he : ∀ n : ℕ, 0 < (L - ℓ) / 4 * (1 / ((n : ℝ) + 1)) := fun n =>
    mul_pos (by linarith) (by positivity)
  refine ⟨fun n => (L - ℓ) / 4 * (1 / ((n : ℝ) + 1)), he, fun n => ?_,
    tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall he⟩⟩
  · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h2 : (L - ℓ) / 4 * (1 / ((n : ℝ) + 1)) ≤ (L - ℓ) / 4 * 1 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((L - ℓ) / 4)
    rwa [mul_zero] at h

/-- An `H¹` function on `Q_L` restricts to `H¹(Q_ℓ)`, `ℓ < L`, and there it is a limit of smooth
functions. -/
theorem exists_restrict (hℓ : 0 < ℓ) (hℓL : ℓ < L) (u : H1Box3 L) :
    ∃ (U : H1Box3 ℓ) (G : ℕ → R3 → ℝ) (hG : ∀ n, ContDiff ℝ 2 (G n)),
      (∀ᵐ x ∂(μBox3 ℓ), (U.1 x : R4) = u.1 x) ∧
        Tendsto (fun n => embH1 ℓ hℓ (G n) ((hG n).of_le (by norm_num))) atTop (𝓝 U) := by
  have hsub : μBox3 ℓ ≤ μBox3 L := Measure.restrict_mono (boxSetND_b3_mono hℓL.le) le_rfl
  have hm : MemLp (fun x => (u.1 x : R4)) 2 (μBox3 ℓ) := (Lp.memLp u.1).mono_measure hsub
  obtain ⟨e, he, he4, he0⟩ := exists_radii hℓL
  set f : Fin 4 → R3 → ℝ := Fin.cons (ubOf u) (GOf u)
  have hf : ∀ k, MemLp (f k) 2 volume := Fin.cases (memLp_ubOf u) (memLp_GOf u)
  have hG : ∀ n, ContDiff ℝ 2 (rmoll (e n) (f 0)) := fun n => contDiff_rmoll (n := 2) (he n) (hf 0)
  obtain ⟨U, hUV, hU⟩ := tendsto_embH1_rmoll hℓ hf he he0 (fun n x hx i =>
    fderiv_rmoll_eq_rmoll (memLp_ubOf u) (isWeakGradOn_of_H1Box3 u) (he n)
      (closedBall_subset_openBox (he4 n) hx) i) (V := hm.toLp _) (by
        filter_upwards [hm.coeFn_toLp, ae_restrict_mem (measurableSet_boxSetND b3 ℓ)] with x h1 hx k
        have hx' := boxSetND_b3_mono hℓL.le hx
        rw [h1]
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [f, ubOf, hx']
        · simp [f, GOf, hx']) (fun n => (hG n).of_le (by norm_num))
  exact ⟨U, _, hG, by rw [hUV]; exact hm.coeFn_toLp, hU⟩

/-- The extension by zero of `E ∈ H¹₀(Q_ℓ)` is in `H¹₀(Q_L)`, and there it is a limit of smooth
functions supported in the open cube. -/
theorem exists_extend (hℓ : 0 < ℓ) (hL : 0 < L) (hℓL : ℓ < L) {E : H1Box3 ℓ}
    (hE : E ∈ H10Box3 ℓ hℓ) :
    ∃ F ∈ H10Box3 L hL, (∀ᵐ x ∂(μBox3 L), ∀ k, (F.1 x : R4) k = ext0 E k x) ∧
      ∃ (φ : ℕ → R3 → ℝ) (hφ : ∀ n, ContDiff ℝ ∞ (φ n)), (∀ n, tsupport (φ n) ⊆ openBox3 L) ∧
        Tendsto (fun n => embH1 L hL (φ n) ((hφ n).of_le (by simp))) atTop (𝓝 F) := by
  obtain ⟨e, he, he4, he0⟩ := exists_radii hℓL
  have hf : ∀ k, MemLp (ext0 E k) 2 volume := memLp_ext0 E
  have hm : MemLp (fun x => (WithLp.toLp 2 fun k => ext0 E k x : R4)) 2 (μBox3 L) :=
    MemLp.of_eval_piLp fun k => (hf k).restrict _
  have hw : MollifiedAnisoWeakSol3D.IsWeakGradOn univ (ext0 E 0) fun i => ext0 E i.succ :=
    fun φ hφ hφc _ j => weakGrad_ext hℓ hE hφ hφc j
  have hG : ∀ n, ContDiff ℝ 2 (rmoll (e n) (ext0 E 0)) := fun n =>
    contDiff_rmoll (n := 2) (he n) (hf 0)
  have hVk : ∀ᵐ x ∂(μBox3 L), ∀ k, (hm.toLp _ x : R4) k = ext0 E k x := by
    filter_upwards [hm.coeFn_toLp] with x hx k
    rw [hx]
  obtain ⟨F, hFV, hF⟩ := tendsto_embH1_rmoll hL hf he he0 (fun n x _ i =>
    fderiv_rmoll_eq_rmoll (hf 0) hw (he n) (subset_univ _) i) hVk
      (fun n => (hG n).of_le (by norm_num))
  have hts : ∀ n, tsupport (rmoll (e n) (ext0 E 0)) ⊆ openBox3 L := fun n => by
    have hcl : IsClosed {x : R3 | ∀ j : Fin 3, |x j| ≤ ℓ / 2 + e n} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx j => ?_
    · by_contra hx'
      refine hx ?_
      unfold rmoll
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ boxSetND b3 ℓ
      · have h1 : e n ≤ ‖x - y‖ := by
          by_contra h
          refine hx' fun j => ?_
          have h2 : |x j - y j| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) j
          have h3 := hy j
          rw [inner_b3] at h3
          have h4 := abs_le.1 (h2.trans (not_le.1 h).le)
          exact abs_le.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
        simp [BoxMollifierCaccioppoli3D.moll_eq_zero_of_norm_ge (he n) h1]
      · simp [ext0_of_notMem E 0 hy]
    · have h := abs_le.1 (hx j)
      have := he4 n
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz : ∀ n x, x ∉ openBox3 L → rmoll (e n) (ext0 E 0) x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hts n h)
  refine ⟨F, (isClosed_H10Box3 L hL).mem_of_tendsto hF (Eventually.of_forall fun n => ?_), by
    rw [hFV]; exact hVk, _, fun n => contDiff_infty.2 fun m =>
      contDiff_rmoll (n := m) (he n) (hf 0), hts, hF⟩
  refine embH1_mem_H10Box3 hL (hG n) ?_
  intro j y _
  have hnot : ∀ t, (t = L / 2 ∨ t = -L / 2) → BoxGreensAlessandriniDtN.boxPoint b3 j t y ∉
      openBox3 L := by
    intro t ht hx
    have h := hx j
    rw [← inner_b3, BoxGreensAlessandriniDtN.boxPoint_inner_same] at h
    rcases ht with rfl | rfl
    · linarith [h.2]
    · linarith [h.1]
  exact ⟨hz n _ (hnot _ (Or.inl rfl)), hz n _ (hnot _ (Or.inr rfl))⟩

/-- The form on `Q_ℓ` against `e` is the form on `Q_L` against its extension by zero. -/
theorem bilin_extend (hℓL : ℓ < L) {A : AnisoMatR 3} {W e : H1Box3 ℓ} {w F : H1Box3 L}
    (hW : ∀ᵐ x ∂(μBox3 ℓ), (W.1 x : R4) = w.1 x)
    (hFe : ∀ᵐ x ∂(μBox3 L), ∀ k, (F.1 x : R4) k = ext0 e k x) :
    h1AnisoBilin ℓ A W e = h1AnisoBilin L A w F := by
  have hsub : boxSetND b3 ℓ ⊆ boxSetND b3 L := boxSetND_b3_mono hℓL.le
  set q : R3 → ℝ := fun x => dotProduct (fun i : Fin 3 => (w.1 x : R4) i.succ)
    ((A x).mulVec fun j : Fin 3 => ext0 e j.succ x)
  have hq : ∀ x, x ∉ boxSetND b3 ℓ → q x = 0 := fun x hx => by
    simp [q, ext0_of_notMem e _ hx, dotProduct, Matrix.mulVec]
  have h1 : h1AnisoBilin L A w F = ∫ x in boxSetND b3 L, q x := by
    refine integral_congr_ae ?_
    filter_upwards [hFe] with x hx
    simp only [q, hx]
  have h2 : h1AnisoBilin ℓ A W e = ∫ x in boxSetND b3 ℓ, q x := by
    refine integral_congr_ae ?_
    filter_upwards [hW, ae_restrict_mem (measurableSet_boxSetND b3 ℓ)] with x hx hx'
    simp only [q, hx, ext0, indicator_of_mem hx']
  rw [h2, h1, setIntegral_eq_integral_of_forall_compl_eq_zero hq,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hq x fun h => hx (hsub h)]

/-- A weak solution on `Q_L` is a weak solution on `Q_ℓ`. -/
theorem harmonic_restrict (hℓ : 0 < ℓ) (hL : 0 < L) (hℓL : ℓ < L) {A : AnisoMatR 3}
    {W : H1Box3 ℓ} {w : H1Box3 L} (hW : ∀ᵐ x ∂(μBox3 ℓ), (W.1 x : R4) = w.1 x)
    (hw : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = 0) :
    ∀ e ∈ H10Box3 ℓ hℓ, h1AnisoBilin ℓ A W e = 0 := fun e he => by
  obtain ⟨F, hF, hFe, -⟩ := exists_extend hℓ hL hℓL he
  rw [bilin_extend hℓL hW hFe]
  exact hw F hF

/-! ### Continuity of the solution operator -/

/-- The weak solution depends continuously on the data. -/
theorem continuous_lift (hℓ : 0 < ℓ) (hc : 0 < c) {A : AnisoMatR 3}
    (hAc : ∀ i j : Fin 3, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A) :
    Continuous (weakAnisoDirichletLift hℓ hc hAc hE) := by
  set K := √((1 + ℓ ^ 2 / 12)) * (c⁻¹ * |C|)
  have hK : 0 ≤ K := by positivity
  have hb : ∀ g : H1Box3 ℓ, ‖weakAnisoDirichletLift hℓ hc hAc hE g‖ ≤ (K + 1) * ‖g‖ := fun g => by
    set e := weakAnisoDirichletLift hℓ hc hAc hE g - g
    have he : e ∈ H10Box3 ℓ hℓ := weakAnisoDirichletLift_sub_mem hℓ hc hAc hE g
    set a := √(h1GradNormSq ℓ e)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hga : √(h1GradNormSq ℓ g) ≤ ‖g‖ := by
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      rw [h1_norm_sq_eq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have haa : a ^ 2 = h1GradNormSq ℓ e := Real.sq_sqrt (sq_nonneg _)
    have h1 : c * a ^ 2 ≤ |C| * ‖g‖ * a := by
      have h2 := h1AnisoBilin_ge_elliptic hc hAc hE e
      have h3 : h1AnisoBilin ℓ A e e = -h1AnisoBilin ℓ A g e := by
        have h4 := weakAnisoDirichletLift_harmonic hℓ hc hAc hE g e he
        have h5 := h1AnisoBilin_sub_left hc hAc hE (weakAnisoDirichletLift hℓ hc hAc hE g) g e
        rw [h5, h4, zero_sub]
      have h6 := abs_h1AnisoBilin_le hc hAc hE g e
      rw [haa]
      refine (h2.trans (h3.le.trans (neg_le_abs _))).trans (h6.trans ?_)
      have := le_abs_self C
      gcongr
    have h7 : a ≤ c⁻¹ * |C| * ‖g‖ := by
      rcases ha.eq_or_lt with h | h
      · rw [← h]; positivity
      · have h8 : c * a ≤ |C| * ‖g‖ := by nlinarith
        rw [mul_assoc, le_inv_mul_iff₀ hc]
        exact h8
    have h9 : ‖e‖ ≤ K * ‖g‖ := by
      have h10 := h10_norm_sq_le_grad hℓ he
      rw [← haa] at h10
      calc ‖e‖ ≤ √((1 + ℓ ^ 2 / 12) * a ^ 2) := Real.le_sqrt_of_sq_le h10
        _ = √(1 + ℓ ^ 2 / 12) * a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]
        _ ≤ √(1 + ℓ ^ 2 / 12) * (c⁻¹ * |C| * ‖g‖) := by gcongr
        _ = K * ‖g‖ := by simp only [K]; ring
    have h11 : weakAnisoDirichletLift hℓ hc hAc hE g = e + g := by simp [e]
    rw [h11]
    refine (norm_add_le _ _).trans ?_
    linarith
  refine LipschitzWith.continuous (K := (K + 1).toNNReal) (LipschitzWith.of_dist_le_mul
    fun g h => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← weakAnisoDirichletLift_sub, Real.coe_toNNReal _ (by positivity)]
  exact hb _

theorem tendsto_bilin (hc : 0 < c) {A : AnisoMatR 3}
    (hAc : ∀ i j : Fin 3, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    {u v : ℕ → H1Box3 ℓ} {U V : H1Box3 ℓ} (hu : Tendsto u atTop (𝓝 U))
    (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => h1AnisoBilin ℓ A (u n) (v n)) atTop (𝓝 (h1AnisoBilin ℓ A U V)) := by
  have hg : ∀ {w : ℕ → H1Box3 ℓ} {W : H1Box3 ℓ}, Tendsto w atTop (𝓝 W) →
      Tendsto (fun n => √(h1GradNormSq ℓ (w n))) atTop (𝓝 √(h1GradNormSq ℓ W)) := fun h =>
    ((Real.continuous_sqrt.comp (continuous_h1GradNormSq ℓ)).tendsto _).comp h
  have h0 : Tendsto (fun n => h1AnisoBilin ℓ A (u n - U) (v n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => u n - U) atTop (𝓝 0) := by simpa using hu.sub_const U
    have h2 := ((hg h1).const_mul C).mul (hg hv)
    have h3 : √(h1GradNormSq ℓ (0 : H1Box3 ℓ)) = 0 := by simp [h1GradNormSq]
    rw [h3, mul_zero, zero_mul] at h2
    exact squeeze_zero_norm (fun n => by
      rw [Real.norm_eq_abs]; exact abs_h1AnisoBilin_le hc hAc hE _ _) h2
  have h4 := h0.add (((continuous_h1AnisoBilin_right hc hAc hE U).tendsto V).comp hv)
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [h1AnisoBilin_sub_left hc hAc hE, sub_add_cancel]

/-- Equal boundary pairings extend to limits of `C²` data. -/
theorem pairing_eq_of_tendsto (hℓ : 0 < ℓ) (hc : 0 < c) {A₁ A₂ : AnisoMatR 3}
    (h1c : ∀ i j : Fin 3, Continuous fun x => A₁ x i j)
    (h2c : ∀ i j : Fin 3, Continuous fun x => A₂ x i j)
    (hE1 : IsAnisoElliptic c C A₁) (hE2 : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hℓ hc h1c h2c hE1 hE2) {U V : H1Box3 ℓ}
    {G K : ℕ → R3 → ℝ} (hG : ∀ n, ContDiff ℝ 2 (G n)) (hK : ∀ n, ContDiff ℝ 2 (K n))
    (hU : Tendsto (fun n => embH1 ℓ hℓ (G n) ((hG n).of_le (by norm_num))) atTop (𝓝 U))
    (hV : Tendsto (fun n => embH1 ℓ hℓ (K n) ((hK n).of_le (by norm_num))) atTop (𝓝 V)) :
    h1AnisoBilin ℓ A₁ (weakAnisoDirichletLift hℓ hc h1c hE1 U) V =
      h1AnisoBilin ℓ A₂ (weakAnisoDirichletLift hℓ hc h2c hE2 U) V := by
  have h1 := tendsto_bilin hc h1c hE1 (((continuous_lift hℓ hc h1c hE1).tendsto U).comp hU) hV
  have h2 := tendsto_bilin hc h2c hE2 (((continuous_lift hℓ hc h2c hE2).tendsto U).comp hU) hV
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (hdtn (G n) (K n) (hG n) (hK n)).symm

/-! ### The quadratic bound on the small cube -/

/-- The weak gradient as a vector. -/
def gradAt (u : H1Box3 ℓ) (x : R3) : Fin 3 → ℝ := fun i => (u.1 x : R4) i.succ

theorem memLp_gradAt (u : H1Box3 ℓ) (i : Fin 3) : MemLp (fun x => gradAt u x i) 2 (μBox3 ℓ) :=
  memLp_coord u i.succ

theorem h1GradNormSq_eq (u : H1Box3 ℓ) :
    h1GradNormSq ℓ u = ∫ x, ∑ i, gradAt u x i ^ 2 ∂(μBox3 ℓ) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, gradAt, Real.norm_eq_abs, sq_abs]

/-- `|∫ a · b| ≤ ‖a‖ ‖b‖`. -/
theorem abs_integral_sum_le {a b : R3 → Fin 3 → ℝ} (ha : ∀ i, MemLp (fun x => a x i) 2 (μBox3 ℓ))
    (hb : ∀ i, MemLp (fun x => b x i) 2 (μBox3 ℓ)) :
    |∫ x, ∑ i, a x i * b x i ∂(μBox3 ℓ)| ≤
      √(∫ x, ∑ i, a x i ^ 2 ∂(μBox3 ℓ)) * √(∫ x, ∑ i, b x i ^ 2 ∂(μBox3 ℓ)) := by
  have hv : ∀ {a : R3 → Fin 3 → ℝ}, (∀ i, MemLp (fun x => a x i) 2 (μBox3 ℓ)) →
      MemLp (fun x => (WithLp.toLp 2 (a x) : R3)) 2 (μBox3 ℓ) := fun h => MemLp.of_eval_piLp h
  have hn : ∀ {a : R3 → Fin 3 → ℝ} (h : ∀ i, MemLp (fun x => a x i) 2 (μBox3 ℓ)),
      ‖(hv h).toLp _‖ = √(∫ x, ∑ i, a x i ^ 2 ∂(μBox3 ℓ)) := fun {a} h => by
    rw [← Real.sqrt_sq (norm_nonneg ((hv h).toLp _)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hv h).coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp
  rw [← hn ha, ← hn hb]
  refine le_trans (le_of_eq ?_) (abs_real_inner_le_norm ((hv ha).toLp _) ((hv hb).toLp _))
  rw [L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(hv ha).coeFn_toLp, (hv hb).coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [PiLp.inner_apply, mul_comm]

/-- `H ∇u`. -/
def mulGrad (H : R3 → M3) (u : H1Box3 ℓ) (x : R3) : Fin 3 → ℝ := (H x).mulVec (gradAt u x)

theorem memLp_mulGrad {H : R3 → M3} (hH : ∀ i j, Continuous fun x => H x i j) (u : H1Box3 ℓ)
    (i : Fin 3) : MemLp (fun x => mulGrad H u x i) 2 (μBox3 ℓ) := by
  have h : ∀ j, MemLp (fun x => H x i j * gradAt u x j) 2 (μBox3 ℓ) := fun j => by
    obtain ⟨M, hM⟩ := (BoxSobolevH1DtN3D.isCompact_closedBox3 ℓ).exists_bound_of_continuousOn
      (hH i j).continuousOn
    refine (memLp_gradAt u j).of_le_mul (c := M)
      ((hH i j).aestronglyMeasurable.mul (memLp_gradAt u j).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 ℓ)] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x (BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 ℓ hx))
      (norm_nonneg _)
  simp only [mulGrad, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => h j

theorem bilin_eq (H : R3 → M3) (u v : H1Box3 ℓ) :
    h1AnisoBilin ℓ H u v = ∫ x, ∑ i, gradAt u x i * mulGrad H v x i ∂(μBox3 ℓ) := rfl

/-- **Energy estimate.** If `U` is a weak solution for `A₀`, its corrector for `A₀ + H` with the
same boundary values satisfies `c ‖∇w‖ ≤ ‖H ∇U‖`. -/
theorem lift_sub_grad_le (hℓ : 0 < ℓ) (hc : 0 < c) {A₀ : AnisoMatR 3} {H : R3 → M3}
    (h0c : ∀ i j : Fin 3, Continuous fun x => A₀ x i j)
    (hAc : ∀ i j : Fin 3, Continuous fun x => (A₀ x + H x) i j)
    (hE0 : IsAnisoElliptic c C A₀) (hE : IsAnisoElliptic c C fun x => A₀ x + H x)
    (hHc : ∀ i j, Continuous fun x => H x i j) (hHs : ∀ x, (H x).IsSymm) {U : H1Box3 ℓ}
    (hUh : ∀ e ∈ H10Box3 ℓ hℓ, h1AnisoBilin ℓ A₀ U e = 0) :
    c * √(h1GradNormSq ℓ (weakAnisoDirichletLift hℓ hc hAc hE U - U)) ≤
      √(∫ x, ∑ i, mulGrad H U x i ^ 2 ∂(μBox3 ℓ)) := by
  set P := weakAnisoDirichletLift hℓ hc hAc hE U
  set w := P - U
  have hw : w ∈ H10Box3 ℓ hℓ := weakAnisoDirichletLift_sub_mem hℓ hc hAc hE U
  set a := √(h1GradNormSq ℓ w)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a ^ 2 = h1GradNormSq ℓ w := Real.sq_sqrt (sq_nonneg _)
  have hag : √(∫ x, ∑ i, gradAt w x i ^ 2 ∂(μBox3 ℓ)) = a := by rw [← h1GradNormSq_eq]
  have hbd : |h1AnisoBilin ℓ H w U| ≤ a * √(∫ x, ∑ i, mulGrad H U x i ^ 2 ∂(μBox3 ℓ)) := by
    rw [bilin_eq, ← hag]
    exact abs_integral_sum_le (memLp_gradAt w) (memLp_mulGrad hHc U)
  set b := √(∫ x, ∑ i, mulGrad H U x i ^ 2 ∂(μBox3 ℓ))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h2 : c * a ^ 2 ≤ a * b := by
    rw [haa]
    refine (h1AnisoBilin_ge_elliptic hc hAc hE w).trans ?_
    rw [h1AnisoBilin_sub_left hc hAc hE P U w, weakAnisoDirichletLift_harmonic hℓ hc hAc hE U w hw,
      zero_sub]
    have h3 : h1AnisoBilin ℓ H U w = h1AnisoBilin ℓ (fun x => A₀ x + H x) U w := by
      rw [← sub_zero (h1AnisoBilin ℓ (fun x => A₀ x + H x) U w), ← hUh w hw,
        ← h1AnisoBilin_sub_mat hc hAc h0c hE hE0]
      simp only [add_sub_cancel_left]
    rw [← h3, h1AnisoBilin_symm hHs]
    exact (neg_le_abs _).trans hbd
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hb
  · nlinarith

/-- **The first variation is quadratic.** Let `A₀ + H` and `A₀` have the same boundary data on
`Q_ℓ`. For `A₀`-solutions `U`, `V` that are limits of `C²` functions,
`c |∫ H ∇U · ∇V| ≤ ‖H ∇U‖ ‖H ∇V‖`. -/
theorem abs_bilin_le (hℓ : 0 < ℓ) (hc : 0 < c) {A₀ : AnisoMatR 3} {H : R3 → M3}
    (h0c : ∀ i j : Fin 3, Continuous fun x => A₀ x i j)
    (hAc : ∀ i j : Fin 3, Continuous fun x => (A₀ x + H x) i j)
    (hE0 : IsAnisoElliptic c C A₀) (hE : IsAnisoElliptic c C fun x => A₀ x + H x)
    (hHc : ∀ i j, Continuous fun x => H x i j) (hHs : ∀ x, (H x).IsSymm)
    (hdtn : HasEqualWeakH1AnisoDtN hℓ hc hAc h0c hE hE0) {U V : H1Box3 ℓ}
    {G K : ℕ → R3 → ℝ} (hG : ∀ n, ContDiff ℝ 2 (G n)) (hK : ∀ n, ContDiff ℝ 2 (K n))
    (hU : Tendsto (fun n => embH1 ℓ hℓ (G n) ((hG n).of_le (by norm_num))) atTop (𝓝 U))
    (hV : Tendsto (fun n => embH1 ℓ hℓ (K n) ((hK n).of_le (by norm_num))) atTop (𝓝 V))
    (hUh : ∀ e ∈ H10Box3 ℓ hℓ, h1AnisoBilin ℓ A₀ U e = 0)
    (hVh : ∀ e ∈ H10Box3 ℓ hℓ, h1AnisoBilin ℓ A₀ V e = 0) :
    c * |h1AnisoBilin ℓ H U V| ≤ √(∫ x, ∑ i, mulGrad H U x i ^ 2 ∂(μBox3 ℓ)) *
      √(∫ x, ∑ i, mulGrad H V x i ^ 2 ∂(μBox3 ℓ)) := by
  have hsub : ∀ u v : H1Box3 ℓ, h1AnisoBilin ℓ H u v =
      h1AnisoBilin ℓ (fun x => A₀ x + H x) u v - h1AnisoBilin ℓ A₀ u v := fun u v => by
    rw [← h1AnisoBilin_sub_mat hc hAc h0c hE hE0]
    simp only [add_sub_cancel_left]
  have hlift : U = weakAnisoDirichletLift hℓ hc h0c hE0 U :=
    weakAnisoDirichletLift_unique hℓ hc h0c hE0 (by simp) hUh
  set P := weakAnisoDirichletLift hℓ hc hAc hE U
  set w := P - U
  have hw : w ∈ H10Box3 ℓ hℓ := weakAnisoDirichletLift_sub_mem hℓ hc hAc hE U
  have hpair := pairing_eq_of_tendsto hℓ hc hAc h0c hE hE0 hdtn hG hK hU hV
  rw [← hlift] at hpair
  have hPU : ∀ v, h1AnisoBilin ℓ A₀ w v = h1AnisoBilin ℓ A₀ P v - h1AnisoBilin ℓ A₀ U v :=
    fun v => h1AnisoBilin_sub_left hc h0c hE0 P U v
  have hPU' : ∀ v, h1AnisoBilin ℓ (fun x => A₀ x + H x) w v =
      h1AnisoBilin ℓ (fun x => A₀ x + H x) P v - h1AnisoBilin ℓ (fun x => A₀ x + H x) U v :=
    fun v => h1AnisoBilin_sub_left hc hAc hE P U v
  have hwV : h1AnisoBilin ℓ A₀ w V = 0 := by
    rw [h1AnisoBilin_symm (fun x => (hE0 x).1)]; exact hVh w hw
  -- `∫ H ∇U · ∇V = -∫ H ∇w · ∇V`
  have h1 : h1AnisoBilin ℓ H U V = -h1AnisoBilin ℓ H w V := by
    rw [hsub U V, hsub w V, hPU' V, hpair, hwV]; ring
  -- the energy estimate
  set a := √(h1GradNormSq ℓ w)
  have hag : √(∫ x, ∑ i, gradAt w x i ^ 2 ∂(μBox3 ℓ)) = a := by rw [← h1GradNormSq_eq]
  have hbd : ∀ v, |h1AnisoBilin ℓ H w v| ≤ a * √(∫ x, ∑ i, mulGrad H v x i ^ 2 ∂(μBox3 ℓ)) :=
    fun v => by
      rw [bilin_eq, ← hag]
      exact abs_integral_sum_le (memLp_gradAt w) (memLp_mulGrad hHc v)
  set b := √(∫ x, ∑ i, mulGrad H U x i ^ 2 ∂(μBox3 ℓ))
  have h4 : c * a ≤ b := lift_sub_grad_le hℓ hc h0c hAc hE0 hE hHc hHs hUh
  rw [h1, abs_neg]
  calc c * |h1AnisoBilin ℓ H w V| ≤ c * (a * √(∫ x, ∑ i, mulGrad H V x i ^ 2 ∂(μBox3 ℓ))) := by
        gcongr; exact hbd V
    _ = c * a * √(∫ x, ∑ i, mulGrad H V x i ^ 2 ∂(μBox3 ℓ)) := by ring
    _ ≤ _ := by gcongr

/-! ### The data condition -/

/-- `‖H ∇u‖² ≤ sup |H| ‖H‖ ‖|∇u|²‖`. -/
theorem integral_mulGrad_le {H : R3 → M3} (hHc : ∀ i j, Continuous fun x => H x i j) {δ : ℝ}
    (hδ : 0 ≤ δ) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hHi : Integrable fun x => frobSq (H x)) (u : H1Box3 ℓ)
    (hu : MemLp (fun x => ∑ i, gradAt u x i ^ 2) 2 (μBox3 ℓ)) :
    ∫ x, ∑ i, mulGrad H u x i ^ 2 ∂(μBox3 ℓ) ≤
      δ * √(∫ x, frobSq (H x)) * √(∫ x, (∑ i, gradAt u x i ^ 2) ^ 2 ∂(μBox3 ℓ)) := by
  have hf0 : ∀ x, 0 ≤ frobSq (H x) := fun x => by unfold frobSq; positivity
  have hfc : Continuous fun x => √(frobSq (H x)) := Real.continuous_sqrt.comp (by
    unfold frobSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hHc i j).pow 2)
  have hf : MemLp (fun x => √(frobSq (H x))) 2 (μBox3 ℓ) := memLp_two_μBox3_of_continuous ℓ hfc
  have hfg : Integrable (fun x => √(frobSq (H x)) * ∑ i, gradAt u x i ^ 2) (μBox3 ℓ) :=
    hf.integrable_mul hu
  have h1 : ∫ x, ∑ i, mulGrad H u x i ^ 2 ∂(μBox3 ℓ) ≤
      δ * ∫ x, √(frobSq (H x)) * ∑ i, gradAt u x i ^ 2 ∂(μBox3 ℓ) := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => (memLp_mulGrad hHc u i).integrable_sq)
      (hfg.const_mul δ) fun x => ?_
    have h2 : ∑ i, mulGrad H u x i ^ 2 ≤ frobSq (H x) * ∑ i, gradAt u x i ^ 2 := by
      simp only [mulGrad, Matrix.mulVec, dotProduct, frobSq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine h2.trans ?_
    have h3 : √(frobSq (H x)) ≤ δ := Real.sqrt_le_iff.2 ⟨hδ, hHb x⟩
    calc frobSq (H x) * ∑ i, gradAt u x i ^ 2
        = √(frobSq (H x)) * (√(frobSq (H x)) * ∑ i, gradAt u x i ^ 2) := by
          rw [← mul_assoc, Real.mul_self_sqrt (hf0 x)]
      _ ≤ δ * (√(frobSq (H x)) * ∑ i, gradAt u x i ^ 2) := by gcongr
  have h4 : ∫ x, √(frobSq (H x)) * ∑ i, gradAt u x i ^ 2 ∂(μBox3 ℓ) ≤
      √(∫ x, frobSq (H x)) * √(∫ x, (∑ i, gradAt u x i ^ 2) ^ 2 ∂(μBox3 ℓ)) := by
    have h5 := abs_real_inner_le_norm (hf.toLp _) (hu.toLp _)
    have hn : ∀ {f : R3 → ℝ} (h : MemLp f 2 (μBox3 ℓ)),
        ‖h.toLp f‖ = √(∫ x, f x ^ 2 ∂(μBox3 ℓ)) := fun {f} h => by
      rw [← Real.sqrt_sq (norm_nonneg (h.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hn hf, hn hu, L2.inner_def] at h5
    have h6 : ∫ x, ⟪hf.toLp _ x, hu.toLp _ x⟫_ℝ ∂(μBox3 ℓ) =
        ∫ x, √(frobSq (H x)) * ∑ i, gradAt u x i ^ 2 ∂(μBox3 ℓ) := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_comm]
      rfl
    rw [h6] at h5
    refine (le_abs_self _).trans (h5.trans ?_)
    gcongr
    simp only [Real.sq_sqrt (hf0 _)]
    exact setIntegral_le_integral hHi (Eventually.of_forall hf0)
  calc _ ≤ _ := h1
    _ ≤ δ * (√(∫ x, frobSq (H x)) * √(∫ x, (∑ i, gradAt u x i ^ 2) ^ 2 ∂(μBox3 ℓ))) := by gcongr
    _ = _ := by ring

/-- **Equal boundary data on `Q_ℓ` give the data condition on a larger cube.** -/
theorem dataBound_of_equal_dtn {L' c' C' : ℝ} (hℓ : 0 < ℓ) (hℓL' : ℓ ≤ L') (hL : 0 < L)
    (hL'L : L' < L) (hc : 0 < c) (hc' : 0 < c') {A₀ : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j)
    (hE0 : IsAnisoElliptic c C A₀) (hE' : IsAnisoElliptic c' C' A₀)
    (h0c : ∀ i j : Fin 3, Continuous fun x => A₀ x i j) :
    ∃ D : (R3 → ℝ) → (R3 → ℝ) → ℝ, ∀ (H : R3 → M3) (hAc : ∀ i j : Fin 3, Continuous fun x =>
        (A₀ x + H x) i j) (hE : IsAnisoElliptic c C fun x => A₀ x + H x), Continuous H →
      (∀ x, (H x).IsSymm) → (∀ x, x ∉ boxSetND b3 ℓ → H x = 0) →
        HasEqualWeakH1AnisoDtN hℓ hc hAc h0c hE hE0 → DataBound L' hL hc' hA hE' D H := by
  have hℓL : ℓ < L := hℓL'.trans_lt hL'L
  suffices key : ∀ g h : R3 → ℝ, ∃ d : ℝ, ∀ (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (H : R3 → M3) (hAc : ∀ i j : Fin 3, Continuous fun x => (A₀ x + H x) i j)
      (hE : IsAnisoElliptic c C fun x => A₀ x + H x), Continuous H →
      (∀ x, (H x).IsSymm) → (∀ x, x ∉ boxSetND b3 ℓ → H x = 0) →
        HasEqualWeakH1AnisoDtN hℓ hc hAc h0c hE hE0 → ∀ δ : ℝ, 0 ≤ δ →
          (∀ x, frobSq (H x) ≤ δ ^ 2) →
            |∫ x, frob (H x) (ofE9 (liftData L' hL hc' hA hE' hg hh x)) ∂(μBox3 L')| ≤
              d * δ * √(∫ x, frobSq (H x)) by
    choose D hD using key
    exact ⟨D, fun H hAc hE h1 h2 h3 h4 g h hg hh δ h5 h6 =>
      hD g h hg hh H hAc hE h1 h2 h3 h4 δ h5 h6⟩
  intro g h
  by_cases hgh : ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h
  swap
  · exact ⟨0, fun hg hh => absurd ⟨hg, hh⟩ hgh⟩
  obtain ⟨hg, hh⟩ := hgh
  -- the two solutions on the large cube and their restrictions
  set uh := weakAnisoDirichletLift hL hc' (fun i j => (hA i j).continuous) hE'
    (embH1 L hL h (hh.of_le (by norm_num)))
  set ug := weakAnisoDirichletLift hL hc' (fun i j => (hA i j).continuous) hE'
    (embH1 L hL g (hg.of_le (by norm_num)))
  obtain ⟨U, G, hG, hUu, hU⟩ := exists_restrict hℓ hℓL uh
  obtain ⟨V, K, hK, hVu, hV⟩ := exists_restrict hℓ hℓL ug
  have hUh := harmonic_restrict hℓ hL hℓL hUu (weakAnisoDirichletLift_harmonic hL hc' _ hE' _)
  have hVh := harmonic_restrict hℓ hL hℓL hVu (weakAnisoDirichletLift_harmonic hL hc' _ hE' _)
  have h4 : ∀ {W : H1Box3 ℓ} {k : H1Box3 L}, (∀ᵐ x ∂(μBox3 ℓ), (W.1 x : R4) =
      (weakAnisoDirichletLift hL hc' (fun i j => (hA i j).continuous) hE' k).1 x) →
        MemLp (fun x => ∑ i, gradAt W x i ^ 2) 2 (μBox3 ℓ) := fun {W k} hW => by
    have h1 := memLp_liftData hL hℓL hc' hA hAL hE' k k
    have h2 : MemLp (fun x => ∑ i : Fin 3, gradOuter
        (weakAnisoDirichletLift hL hc' (fun i j => (hA i j).continuous) hE' k)
        (weakAnisoDirichletLift hL hc' (fun i j => (hA i j).continuous) hE' k) x i i) 2
        (μBox3 ℓ) := memLp_finsetSum _ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (i, i)).comp_memLp' h1
    refine h2.ae_eq ?_
    filter_upwards [hW] with x hx
    simp only [gradAt, hx, gradOuter, Matrix.of_apply, sq]
  have hU4 := h4 hUu
  have hV4 := h4 hVu
  set NU := √(∫ x, (∑ i, gradAt U x i ^ 2) ^ 2 ∂(μBox3 ℓ))
  set NV := √(∫ x, (∑ i, gradAt V x i ^ 2) ^ 2 ∂(μBox3 ℓ))
  refine ⟨c⁻¹ * √(NU * NV), fun hg' hh' H hAc hE hHc hHs hH0 hdtn δ hδ hHb => ?_⟩
  have hHe : ∀ i j, Continuous fun x => H x i j := fun i j => hHc.matrix_elem i j
  have hsub : boxSetND b3 ℓ ⊆ boxSetND b3 L' := boxSetND_b3_mono hℓL'
  have hHi : Integrable fun x => frobSq (H x) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro (BoxSobolevH1DtN3D.isCompact_closedBox3 ℓ) fun x hx => ?_)
    · unfold frobSq
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hHe i j).pow 2
    · simp [frobSq, hH0 x fun h => hx (BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 ℓ h)]
  have hpair : ∫ x, frob (H x) (ofE9 (liftData L' hL hc' hA hE' hg' hh' x)) ∂(μBox3 L') =
      h1AnisoBilin ℓ H U V := by
    have h1 : ∫ x, frob (H x) (ofE9 (liftData L' hL hc' hA hE' hg' hh' x)) ∂(μBox3 L') =
        ∫ x, frob (H x) (gradOuter uh ug x) ∂(μBox3 L') := by
      have hm := memLp_liftData hL hL'L hc' hA hAL hE' (embH1 L hL h (hh.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num)))
      refine integral_congr_ae ?_
      simp only [liftData, subCubeData, hm, ↓reduceDIte]
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, ofE9_toE9]
    have h0 : ∀ x, x ∉ boxSetND b3 ℓ → frob (H x) (gradOuter uh ug x) = 0 := fun x hx => by
      simp [frob, hH0 x hx]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h => hx (hsub h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine integral_congr_ae ?_
    filter_upwards [hUu, hVu] with x h2 h3
    rw [frob_gradOuter, h2, h3]
  rw [hpair]
  have h5 := abs_bilin_le hℓ hc h0c hAc hE0 hE hHe hHs hdtn hG hK hU hV hUh hVh
  have h6 := integral_mulGrad_le hHe hδ hHb hHi U hU4
  have h7 := integral_mulGrad_le hHe hδ hHb hHi V hV4
  set N := √(∫ x, frobSq (H x))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hNU : 0 ≤ NU := Real.sqrt_nonneg _
  have hNV : 0 ≤ NV := Real.sqrt_nonneg _
  have h8 : c * |h1AnisoBilin ℓ H U V| ≤ δ * N * √(NU * NV) := by
    refine h5.trans ?_
    calc _ ≤ √(δ * N * NU) * √(δ * N * NV) := by gcongr
      _ = δ * N * √(NU * NV) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity) NV, Real.sqrt_mul hNU]
          have := Real.mul_self_sqrt (show 0 ≤ δ * N by positivity)
          linear_combination √NU * √NV * this
  rw [← le_inv_mul_iff₀ hc] at h8
  refine h8.trans_eq ?_
  ring

end MathlibExt.Analysis.Scattering.IsotropicDataBound3D
