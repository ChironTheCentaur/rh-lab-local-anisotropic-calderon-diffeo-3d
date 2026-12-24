/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
public import MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D

/-!
# The linearized data on a closed sub-cube (`AH79B` interior route, steps 2-4)

Fix `0 < L' < L`. Perturbations `H` live in `L²(Q_{L'})^{3×3}` (`L2M L'`); the weak Dirichlet
lifts `u_g` live on the big cube `Q_L`, for a `C¹`, globally Lipschitz, uniformly elliptic
background `A₀` (no CTA, product, analyticity or smallness assumption).

* `isCompact_closedBox3`, `closedBox3_subset_openBox3`: the closed sub-cube `Q̄_{L'}` is a compact
  subset of the open cube `Q_L`, so rung 3 applies to it:
  `memLp_four_grad_weakAnisoDirichletLift_closedBox3`,
  `continuous_interiorPairing_weakAnisoDirichletLift_closedBox3` (**closed sub-cube corollary**).
* `subCubeData L' u v ∈ L2M L'`: the matrix field `∇u ⊗ ∇v` on `Q_{L'}`, which is `L²` because
  `∇u, ∇v ∈ L⁴(Q̄_{L'})`. Then `⟪H, subCubeData L' u_h u_g⟫ = ∫_{Q_{L'}} ∇u_h · H ∇u_g`
  (`inner_subCubeData_eq`), a continuous linear functional of `H ∈ L²`.
* `inner_subCubeData_eq_zero_of_mem_gaugeClosure` (**step 3, any background**): the `AH79B`
  kernel statement extends by continuity from `C²` gauge directions to their whole
  `L²(Q_{L'})`-closure `gaugeClosure L' A₀`: weak gauge directions have vanishing linearized
  data. At `A₀ = 1` this covers `Φ D = D + Dᵀ - tr D` for every weak Jacobian `D ∈ h10Jac L'`
  of an `H¹₀(Q_{L'})` field (`inner_subCubeData_symTrL2_eq_zero`).
* `SubCubeSolenoidalInjective` (step 4 hypothesis): an a.e. **symmetric** `L²(Q_{L'})` field
  orthogonal to `gaugeClosure L' A₀` with vanishing data is `0`.
* `subCube_kernel_eq_gaugeClosure` (**step 4, conditional capstone**): under
  `SubCubeSolenoidalInjective`, the a.e. symmetric `L²` perturbations supported in `Q̄_{L'}` with
  vanishing linearized data are exactly the weak gauge directions `gaugeClosure L' A₀`.
  `subCube_kernel_eq_symTr_h10Jac`: at `A₀ = 1` these are exactly `Φ D`, `D ∈ h10Jac L'`.
  No splitting hypothesis is needed: the split is the Hilbert projection, and it preserves
  symmetry because gauge directions are symmetric (`ae_symm_of_mem_gaugeClosure`).

## Correction (rung 5)

The first version of this file omitted the symmetry hypothesis from `SubCubeSolenoidalInjective`
and from both kernel theorems. That hypothesis was false for every background, and without
symmetry of `Z` both kernel characterizations are themselves false: see
`SubCubeSolenoidalCounterexample3D`. Both hold, as stated now, for a.e. symmetric `Z`.

## Honest scope

`SubCubeSolenoidalInjective` is a **hypothesis** here; nothing in this file proves it for any
background. At `A₀ = 1` it is proved in `SubCubeSolenoidalInjectiveOne3D`. For a general smooth
background a December 2026 preprint (Cârstea–Feizmohammadi–Krupchyk–Uhlmann, arXiv:2612.32591,
unrefereed) claims it on smooth domains; it is not used here. For `C¹` backgrounds on a cube no
proof is known to us. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

open MeasureTheory Metric Real Set Topology Filter Module Matrix
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open scoped Gradient RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The closed sub-cube -/

/-- The closed cube `Q̄_L = {x | ∀ j, x j ∈ [-L/2, L/2]}`. -/
def closedBox3 (L : ℝ) : Set R3 := {x | ∀ j : Fin 3, x j ∈ Icc (-L / 2) (L / 2)}

theorem isCompact_closedBox3 (L : ℝ) : IsCompact (closedBox3 L) := by
  have h : closedBox3 L =
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
        Set.univ.pi fun _ : Fin 3 => Icc (-L / 2) (L / 2) := by
    ext x
    simp only [closedBox3, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem closedBox3_subset_openBox3 {L' L : ℝ} (h : L' < L) : closedBox3 L' ⊆ openBox3 L :=
  fun x hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

theorem boxSetND_subset_closedBox3 (L : ℝ) : boxSetND b3 L ⊆ closedBox3 L := fun x hx j => by
  have := hx j
  rw [inner_b3] at this
  exact Ioc_subset_Icc_self this

/-- **Closed sub-cube corollary of rung 3**, part 1: `∇u_g ∈ L⁴(Q̄_{L'})` for `L' < L`. -/
theorem memLp_four_grad_weakAnisoDirichletLift_closedBox3 {L' L c C : ℝ} (hL : 0 < L)
    (hL'L : L' < L) (hc : 0 < c) {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (g : H1Box3 L) (i : Fin 3) :
    MemLp (fun x => ((weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE g).1 x :
      EuclideanSpace ℝ (Fin 4)) i.succ) 4 (volume.restrict (closedBox3 L')) :=
  memLp_four_grad_weakAnisoDirichletLift hL hc hA hAL hE g (isCompact_closedBox3 L')
    (closedBox3_subset_openBox3 hL'L) i

/-- **Closed sub-cube corollary of rung 3**, part 2: the interior pairing on `Q̄_{L'}` is
continuous in `H ∈ L²(Q̄_{L'})^{3×3}`. -/
theorem continuous_interiorPairing_weakAnisoDirichletLift_closedBox3 {L' L c C : ℝ}
    (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (h g : H1Box3 L) :
    Continuous (interiorPairing (closedBox3 L')
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE h)
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE g)) :=
  continuous_interiorPairing_weakAnisoDirichletLift hL hc hA hAL hE h g
    (isCompact_closedBox3 L') (closedBox3_subset_openBox3 hL'L)

/-! ## The data vector `∇u ⊗ ∇v ∈ L²(Q_{L'})` -/

/-- The matrix field `(∇u ⊗ ∇v)ᵢⱼ = ∂ᵢu ∂ⱼv` of two `H¹(Q_L)` functions. -/
def gradOuter {L : ℝ} (u v : H1Box3 L) (x : R3) : M3 :=
  Matrix.of fun i j => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
    (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ

open Classical in
/-- The data vector of `u, v` on the sub-cube: `∇u ⊗ ∇v` as an element of `L²(Q_{L'})` when it is
square integrable there (and `0` otherwise). -/
def subCubeData (L' : ℝ) {L : ℝ} (u v : H1Box3 L) : L2M L' :=
  if h : MemLp (fun x => toE9 (gradOuter u v x)) 2 (μBox3 L') then h.toLp _ else 0

theorem memLp_toE9_of_entries {μ : Measure R3} {f : R3 → M3}
    (hf : ∀ i j : Fin 3, MemLp (fun x => f x i j) 2 μ) : MemLp (fun x => toE9 (f x)) 2 μ := by
  simp_rw [toE9_eq_sum]
  refine memLp_finsetSum (f := fun (p : Fin 3 × Fin 3) x =>
    f x p.1 p.2 • EuclideanSpace.single p (1 : ℝ)) Finset.univ fun p _ => ?_
  exact MemLp.smul (r := 2) (hf p.1 p.2) (memLp_top_const (EuclideanSpace.single p (1 : ℝ)))

/-- `∇u ⊗ ∇v ∈ L²(Q_{L'})` as soon as `∇u, ∇v ∈ L⁴(Q̄_{L'})`. -/
theorem memLp_toE9_gradOuter {L' L : ℝ} {u v : H1Box3 L}
    (hu : ∀ i : Fin 3, MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) 4
      (volume.restrict (closedBox3 L')))
    (hv : ∀ j : Fin 3, MemLp (fun x => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) 4
      (volume.restrict (closedBox3 L'))) :
    MemLp (fun x => toE9 (gradOuter u v x)) 2 (μBox3 L') := by
  refine memLp_toE9_of_entries fun i j => ?_
  have h := MemLp.mul (r := 2) (hu i) (hv j)
  exact MemLp.ae_eq (Eventually.of_forall fun x => by simp [gradOuter])
    (h.mono_measure (Measure.restrict_mono (boxSetND_subset_closedBox3 L') le_rfl))

theorem frob_gradOuter {L : ℝ} (G : M3) (u v : H1Box3 L) (x : R3) :
    frob G (gradOuter u v x) =
      dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        (G.mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) := by
  simp only [frob, gradOuter, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The data functional: `⟪H, subCubeData L' u v⟫ = ∫_{Q_{L'}} Σᵢⱼ Hᵢⱼ ∂ᵢu ∂ⱼv`. -/
theorem inner_subCubeData_eq {L' L : ℝ} {u v : H1Box3 L}
    (h : MemLp (fun x => toE9 (gradOuter u v x)) 2 (μBox3 L')) (Z : L2M L') :
    ⟪Z, subCubeData L' u v⟫ = ∫ x, frob (ofE9 (Z x)) (gradOuter u v x) ∂(μBox3 L') := by
  simp only [subCubeData, h, ↓reduceDIte]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_comm, inner_toE9_left]
  simp only [frob]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [ofE9, mul_comm]

/-! ## Step 3: weak gauge directions have vanishing data (any `C¹` background) -/

theorem isGaugeField_mono {L' L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L' V K)
    (h : L' ≤ L) : IsGaugeField L V K :=
  ⟨hF.smooth, hF.compact, fun x hx i => (hF.inside x hx i).trans_le (by linarith),
    hF.vanish⟩

/-- The measurable-background lift of `AH79B` is the continuous-background lift of rung 3. -/
theorem weakAnisoDirichletLiftMeas_eq {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hAc : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc (isMeasurableAnisoElliptic_of_continuous hAc hE) g =
      weakAnisoDirichletLift hL hc hAc hE g :=
  weakAnisoDirichletLift_unique hL hc hAc hE (weakAnisoDirichletLiftMeas_sub_mem hL hc _ g)
    (weakAnisoDirichletLiftMeas_harmonic hL hc _ g)

/-- The data vector of the lifts of `C²` boundary data `h, g` on the sub-cube `Q_{L'}`. -/
def liftData (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A₀ : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) : L2M L' :=
  subCubeData L'
    (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE
      (embH1 L hL h (hh.of_le (by norm_num))))
    (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE
      (embH1 L hL g (hg.of_le (by norm_num))))

theorem memLp_liftData {L' L c C : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    (u v : H1Box3 L) :
    MemLp (fun x => toE9 (gradOuter
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE u)
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE v) x)) 2 (μBox3 L') :=
  memLp_toE9_gradOuter
    (memLp_four_grad_weakAnisoDirichletLift_closedBox3 hL hL'L hc hA hAL hE u)
    (memLp_four_grad_weakAnisoDirichletLift_closedBox3 hL hL'L hc hA hAL hE v)

/-- A `C²` gauge direction for `Q_{L'}` has vanishing sub-cube data (`AH79B` on the big cube). -/
theorem inner_liftData_gaugeDir_eq_zero {L' L c C : ℝ} (hL : 0 < L) (hL'L : L' < L)
    (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L' V K) {Z : L2M L'}
    (hZ : (Z : R3 → E9) =ᵐ[μBox3 L'] fun x => toE9 (gaugeDir V A₀ x)) :
    ⟪Z, liftData L' hL hc hA hE hg hh⟫ = 0 := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
  have hFL : IsGaugeField L V K := isGaugeField_mono hF hL'L.le
  rw [liftData, inner_subCubeData_eq (memLp_liftData hL hL'L hc hA hAL hE _ _)]
  set uh := weakAnisoDirichletLift hL hc hAc hE (embH1 L hL h (hh.of_le (by norm_num)))
  set ug := weakAnisoDirichletLift hL hc hAc hE (embH1 L hL g (hg.of_le (by norm_num)))
  have hcongr : (fun x => frob (ofE9 (Z x)) (gradOuter uh ug x)) =ᵐ[μBox3 L']
      fun x => frob (gaugeDir V A₀ x) (gradOuter uh ug x) := by
    filter_upwards [hZ] with x hx
    rw [hx, ofE9_toE9]
  have hvan : ∀ x, x ∉ K → frob (gaugeDir V A₀ x) (gradOuter uh ug x) = 0 := fun x hx => by
    simp [frob, hF.gaugeDir_of_not_mem hx]
  rw [integral_congr_ae hcongr, setIntegral_box_eq hF hvan, ← setIntegral_box_eq hFL hvan]
  have h79 := gaugeDir_mem_ker_linearized_dtn_3D_H1 hL hc hA hE hFL hg hh
  rw [weakAnisoDirichletLiftMeas_eq hL hc hAc hE, weakAnisoDirichletLiftMeas_eq hL hc hAc hE]
    at h79
  rw [← h79, h1AnisoBilin]
  exact integral_congr_ae (Eventually.of_forall fun x => frob_gradOuter _ uh ug x)

/-- **Step 3 (any `C¹` Lipschitz background).** Every weak gauge direction
`Z ∈ gaugeClosure L' A₀` (the `L²(Q_{L'})`-closure of the `C²` gauge directions) has vanishing
linearized data `∫_{Q_{L'}} ∇u_h · Z ∇u_g = 0` for all `C²` boundary data `g, h`. -/
theorem inner_liftData_eq_zero_of_mem_gaugeClosure {L' L c C : ℝ} (hL : 0 < L) (hL'L : L' < L)
    (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) {Z : L2M L'}
    (hZ : Z ∈ gaugeClosure L' A₀) : ⟪Z, liftData L' hL hc hA hE hg hh⟫ = 0 := by
  set W := liftData L' hL hc hA hE hg hh
  have hle : gaugeClosure L' A₀ ≤ (ℝ ∙ W)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    refine Submodule.span_le.mpr fun Y hY => ?_
    obtain ⟨V, K, hF, hYV⟩ := hY
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_liftData_gaugeDir_eq_zero hL hL'L hc hA hAL hE hg hh hF hYV
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hZ)

/-- The constant background `A₀ = 1`. -/
theorem isAnisoElliptic_one' : IsAnisoElliptic 1 1 (fun _ : R3 => (1 : M3)) := by
  intro x
  refine ⟨Matrix.isSymm_one, fun v => ?_⟩
  simp [dotProduct, pow_two]

/-- **Step 3 at `A₀ = 1`.** For every weak Jacobian `D ∈ h10Jac L'` of an `H¹₀(Q_{L'})` field,
`Φ D = D + Dᵀ - tr D` has vanishing linearized data at the Euclidean background. -/
theorem inner_liftData_symTrL2_eq_zero {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) {D : L2M L'}
    (hD : D ∈ h10Jac L') :
    ⟪symTrL2 L' D, liftData L' hL one_pos (A₀ := fun _ => (1 : M3)) (fun _ _ => contDiff_const)
      isAnisoElliptic_one'
      hg hh⟫ = 0 :=
  inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L one_pos (A₀ := fun _ => (1 : M3))
    (fun _ _ => contDiff_const)
    (KA := 0) (fun _ _ => LipschitzWith.const _) isAnisoElliptic_one' hg hh
    (map_h10Jac_le_gaugeClosure_one L' ⟨⟨D, hD⟩, rfl⟩)

/-! ## Step 4: the conditional capstone on the sub-cube -/

/-- **Weak gauge directions are symmetric**: every element of `gaugeClosure L A₀` is a.e.
symmetric when `A₀` is. -/
theorem ae_symm_of_mem_gaugeClosure {L : ℝ} {A₀ : AnisoMatR 3} (hS : ∀ x, (A₀ x).IsSymm)
    {Y : L2M L} (hY : Y ∈ gaugeClosure L A₀) :
    ∀ᵐ x ∂(μBox3 L), (ofE9 (Y x))ᵀ = ofE9 (Y x) := by
  let τ : E9 →L[ℝ] E9 := LinearMap.toContinuousLinearMap
    { toFun := fun v => toE9 (ofE9 v)ᵀ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : L2M L →L[ℝ] L2M L := ContinuousLinearMap.compLpL 2 (μBox3 L) τ
  have hT : ∀ W : L2M L, (T W : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (ofE9 (W x))ᵀ := fun W =>
    ContinuousLinearMap.coeFn_compLp _ W
  have hle : gaugeClosure L A₀ ≤ LinearMap.eqLocus T.toLinearMap LinearMap.id := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun W hW => ?_)
      (isClosed_eq T.continuous continuous_id)
    obtain ⟨V, K, _, hWV⟩ := hW
    change T W = W
    refine Lp.ext ?_
    filter_upwards [hT W, hWV] with x h1 h2
    rw [h1, h2, ofE9_toE9, gaugeDir_isSymm hS V x]
  have hfix : T Y = Y := hle hY
  filter_upwards [hT Y] with x hx
  rw [hfix] at hx
  exact (congrArg ofE9 hx).symm

/-- **Solenoidal injectivity on the sub-cube** (a hypothesis, not proved here): an a.e.
symmetric `L²(Q_{L'})` perturbation orthogonal to all weak gauge directions whose linearized data
vanish for all `C²` boundary data is `0`. The symmetry hypothesis is necessary. -/
def SubCubeSolenoidalInjective (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) : Prop :=
  ∀ S ∈ (gaugeClosure L' A₀)ᗮ, (∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x)) →
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫ = 0) → S = 0

/-- **Step 4 (conditional capstone).** Under sub-cube solenoidal injectivity, an a.e. symmetric
`L²` perturbation supported in `Q̄_{L'}` has vanishing linearized data iff it is a weak gauge
direction. -/
theorem subCube_kernel_eq_gaugeClosure {L' L c C : ℝ} (hL : 0 < L) (hL'L : L' < L)
    (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    (hinj : SubCubeSolenoidalInjective L' hL hc hA hE) (Z : L2M L')
    (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫ = 0) ↔ Z ∈ gaugeClosure L' A₀ := by
  refine ⟨fun hdata => ?_, fun hZ g h hg hh =>
    inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L hc hA hAL hE hg hh hZ⟩
  obtain ⟨Y, hY, S, hS, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := gaugeClosure L' A₀) Z
  have hSs : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x) := by
    filter_upwards [hZ, ae_symm_of_mem_gaugeClosure (fun x => (hE x).1) hY,
      Lp.coeFn_add Y S] with x h1 h2 h3
    have e3 : ofE9 ((Y + S : L2M L') x) = ofE9 (Y x) + ofE9 (S x) := by rw [h3]; rfl
    rw [e3, Matrix.transpose_add, h2] at h1
    exact add_left_cancel h1
  have hS0 : S = 0 := hinj S hS hSs fun g h hg hh => by
    have h1 := hdata g h hg hh
    rw [inner_add_left, inner_liftData_eq_zero_of_mem_gaugeClosure hL hL'L hc hA hAL hE hg hh hY,
      zero_add] at h1
    exact h1
  rw [hS0, add_zero]
  exact hY

/-- **Step 4 at `A₀ = 1`.** Under sub-cube solenoidal injectivity at the Euclidean background, the
kernel of the linearized data on a.e. symmetric `L²(Q_{L'})` fields is exactly `{Φ D | D ∈ h10Jac
L'}`: the linearized gauge `DV + DVᵀ - div V` of an `H¹₀(Q_{L'})` vector field. -/
theorem subCube_kernel_eq_symTr_h10Jac {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L)
    (hinj : SubCubeSolenoidalInjective L' hL one_pos (A₀ := fun _ => (1 : M3))
      (fun _ _ => contDiff_const)
      isAnisoElliptic_one') (Z : L2M L')
    (hZ : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL one_pos (A₀ := fun _ => (1 : M3)) (fun _ _ => contDiff_const)
        isAnisoElliptic_one' hg hh⟫ = 0) ↔
      ∃ D ∈ h10Jac L', Z = symTrL2 L' D := by
  rw [subCube_kernel_eq_gaugeClosure hL hL'L one_pos (A₀ := fun _ => (1 : M3)) _ (KA := 0)
    (fun _ _ => LipschitzWith.const _) _ hinj Z hZ]
  constructor
  · intro hZ
    obtain ⟨⟨D, hD⟩, hDZ⟩ := gaugeClosure_one_le_map_h10Jac L' hZ
    exact ⟨D, hD, hDZ.symm⟩
  · rintro ⟨D, hD, rfl⟩
    exact map_h10Jac_le_gaugeClosure_one L' ⟨⟨D, hD⟩, rfl⟩

end MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
