/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeDiffeoPush3D

/-!
# Transfer of the linearized data and of the gauge kernel under a diffeomorphism (`AH79B` rung 7)

For a `CubeDiffeo L'` with map `F` and a cube `Q_L ⊇ Q_{L'}`:

* `CubeDiffeo.compOp`: `v ↦ M(x) v(F x)` is bounded on `L²(Q_L)`.
* `CubeDiffeo.jetOp_lift`: the Dirichlet lift for the background `F_* A` composed with `F` is the
  Dirichlet lift for `A` with the same boundary values.
* `CubeDiffeo.inner_liftData_push`: `S` tested against the data vectors of `F_* A` equals
  `(F⁻¹)_* S` tested against those of `A`.
* `CubeDiffeo.pushL2_mem_gaugeClosure`: the push-forward maps `gaugeClosure L' A` into
  `gaugeClosure L' (F_* A)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.CubeDiffeoPush3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℝ⁴` as Euclidean space. -/
local notation "R4" => EuclideanSpace ℝ (Fin 4)

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

namespace CubeDiffeo

variable {L' : ℝ} (D : CubeDiffeo L')

/-! ## The cubes and Lebesgue measure -/

theorem boxPoint_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 j t y j = t := by
  rw [← InteriorGradientL4DtN3D.inner_b3, boxPoint_inner_same]

theorem subset_box {L : ℝ} (hL : L' ≤ L) {x : R3} (hx : x ∈ D.K) : x ∈ boxSetND b3 L := by
  intro j
  rw [InteriorGradientL4DtN3D.inner_b3]
  have := abs_lt.mp (D.inside x hx j)
  constructor <;> linarith

theorem mem_box_iff {L : ℝ} (hL : L' ≤ L) (x : R3) :
    D.F x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L := by
  by_cases hx : x ∈ D.K
  · exact ⟨fun _ => D.subset_box hL hx, fun _ => D.subset_box hL ((D.mem_K_iff x).2 hx)⟩
  · rw [D.fix x hx]

theorem image_box {L : ℝ} (hL : L' ≤ L) : D.F '' boxSetND b3 L = boxSetND b3 L := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (D.mem_box_iff hL x).2 hx
  · intro hy
    refine ⟨D.G y, ?_, D.right_inv y⟩
    rw [← D.mem_box_iff hL, D.right_inv]
    exact hy

theorem continuous_F : Continuous D.F := D.smooth_F.continuous

theorem injective_F : Function.Injective D.F := Function.LeftInverse.injective D.left_inv

/-- The image of the measure of the cube is dominated by a multiple of it. -/
theorem exists_map_le {L : ℝ} (hL : L' ≤ L) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ Measure.map D.F (μBox3 L) ≤ c • μBox3 L := by
  obtain ⟨m, hm0, hm⟩ := D.symm.exists_bound_det
  refine ⟨ENNReal.ofReal m, ENNReal.ofReal_ne_top, Measure.le_iff.2 fun s hs => ?_⟩
  have hb : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  rw [Measure.map_apply D.continuous_F.measurable hs, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply (D.continuous_F.measurable hs), Measure.restrict_apply hs]
  have e : D.F ⁻¹' s ∩ boxSetND b3 L = D.G '' (s ∩ boxSetND b3 L) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨D.F x, ⟨h1, (D.mem_box_iff hL x).2 h2⟩, D.left_inv x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa [D.right_inv] using h1, (D.symm.mem_box_iff hL y).2 h2⟩
  rw [e]
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume (hs.inter hb) fun x _ =>
    (D.symm.differentiable_F x).hasFDerivAt.hasFDerivWithinAt).trans ?_
  refine (setLIntegral_mono measurable_const fun x _ => ?_).trans
    (le_of_eq (setLIntegral_const _ _))
  rw [← clmToMat_det_eq]
  exact ENNReal.ofReal_le_ofReal (hm x)

theorem quasiMeasurePreserving {L : ℝ} (hL : L' ≤ L) :
    QuasiMeasurePreserving D.F (μBox3 L) (μBox3 L) := by
  obtain ⟨c, -, hc⟩ := D.exists_map_le hL
  exact ⟨D.continuous_F.aemeasurable, Measure.absolutelyContinuous_of_le_smul hc⟩

/-- Change of variables on the cube. -/
theorem integral_box_comp {L : ℝ} (hL : L' ≤ L) (f : R3 → ℝ) :
    ∫ y, f y ∂(μBox3 L) = ∫ x, |(D.jac x).det| * f (D.F x) ∂(μBox3 L) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    (measurableSet_boxSetND b3 L)
    (fun x _ => (D.differentiable_F x).hasFDerivAt.hasFDerivWithinAt) D.injective_F.injOn f
  rw [D.image_box hL] at h
  simp only [smul_eq_mul, ← clmToMat_det_eq] at h
  exact h

/-! ## Composition operators on `L²` -/

section CompOp

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

theorem exists_eLpNorm_comp_le {L : ℝ} (hL : L' ≤ L) {M : R3 → E →L[ℝ] E'} (hM : Continuous M) :
    ∃ B : ℝ≥0, ∀ v : Lp E 2 (μBox3 L), MemLp (fun x => M x (v (D.F x))) 2 (μBox3 L) ∧
      eLpNorm (fun x => M x (v (D.F x))) 2 (μBox3 L) ≤ B * eLpNorm v 2 (μBox3 L) := by
  obtain ⟨c, hc, hle⟩ := D.exists_map_le hL
  obtain ⟨b, hb⟩ :=
    (InteriorGaugeKernelSubCube3D.isCompact_closedBox3 L).exists_bound_of_continuousOn
      hM.continuousOn
  have hbae : ∀ᵐ x ∂(μBox3 L), ‖M x‖ ≤ b := by
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
    exact Eventually.of_forall fun x hx =>
      hb x (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L hx)
  refine ⟨b.toNNReal * (c ^ (1 / (2 : ℝ≥0∞).toReal)).toNNReal, fun v => ?_⟩
  have hct : c ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  have hv : AEStronglyMeasurable v (Measure.map D.F (μBox3 L)) :=
    (Lp.aestronglyMeasurable v).mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  have h1 : AEStronglyMeasurable (fun x => v (D.F x)) (μBox3 L) :=
    hv.comp_measurable D.continuous_F.measurable
  have hmeas : AEStronglyMeasurable (fun x => M x (v (D.F x))) (μBox3 L) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hM.aestronglyMeasurable.prodMk h1)
  have h2 : eLpNorm (fun x => v (D.F x)) 2 (μBox3 L) ≤
      c ^ (1 / (2 : ℝ≥0∞).toReal) * eLpNorm v 2 (μBox3 L) := by
    have e := eLpNorm_map_measure (p := 2) hv D.continuous_F.aemeasurable
    change eLpNorm (v ∘ D.F) 2 (μBox3 L) ≤ _
    rw [← e]
    refine (eLpNorm_mono_measure _ hle).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ (Lp.aestronglyMeasurable v), smul_eq_mul]
    simp
  have h3 : eLpNorm (fun x => M x (v (D.F x))) 2 (μBox3 L) ≤
      ((b.toNNReal * (c ^ (1 / (2 : ℝ≥0∞).toReal)).toNNReal : ℝ≥0) : ℝ≥0∞) *
        eLpNorm v 2 (μBox3 L) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => v (D.F x))
      (c := b.toNNReal) hmeas ?_ 2).trans ?_
    · filter_upwards [hbae] with x hx
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnNorm, NNReal.coe_mul]
      refine ((M x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact hx.trans (Real.le_coe_toNNReal b)
    · rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hct, mul_assoc]
      exact mul_le_mul_right h2 _
  exact ⟨lt_of_le_of_lt h3 (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top v)), h3⟩

/-- `v ↦ M(x) v(F x)` as a bounded operator on `L²(Q_L)`. -/
def compOp {L : ℝ} (hL : L' ≤ L) (M : R3 → E →L[ℝ] E') (hM : Continuous M) :
    Lp E 2 (μBox3 L) →L[ℝ] Lp E' 2 (μBox3 L) :=
  LinearMap.mkContinuous
    { toFun := fun v => ((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.toLp _
      map_add' := fun v w => by
        refine Lp.ext ?_
        filter_upwards [((D.exists_eLpNorm_comp_le hL hM).choose_spec (v + w)).1.coeFn_toLp,
          ((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.coeFn_toLp,
          ((D.exists_eLpNorm_comp_le hL hM).choose_spec w).1.coeFn_toLp,
          Lp.coeFn_add (((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.toLp _)
            (((D.exists_eLpNorm_comp_le hL hM).choose_spec w).1.toLp _),
          (D.quasiMeasurePreserving hL).ae (Lp.coeFn_add v w)] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
      map_smul' := fun a v => by
        refine Lp.ext ?_
        filter_upwards [((D.exists_eLpNorm_comp_le hL hM).choose_spec (a • v)).1.coeFn_toLp,
          ((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.coeFn_toLp,
          Lp.coeFn_smul a (((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.toLp _),
          (D.quasiMeasurePreserving hL).ae (Lp.coeFn_smul a v)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul] }
    (D.exists_eLpNorm_comp_le hL hM).choose fun v => by
      have h := ((D.exists_eLpNorm_comp_le hL hM).choose_spec v).2
      change ‖((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top v).ne) h

theorem coeFn_compOp {L : ℝ} (hL : L' ≤ L) (M : R3 → E →L[ℝ] E') (hM : Continuous M)
    (v : Lp E 2 (μBox3 L)) :
    D.compOp hL M hM v =ᵐ[μBox3 L] fun x => M x (v (D.F x)) :=
  ((D.exists_eLpNorm_comp_le hL hM).choose_spec v).1.coeFn_toLp

end CompOp

/-! ## Push-forward of `L²` matrix fields -/

/-- `X ↦ |det J|⁻¹ J X Jᵀ` on `E9`, with `J = DF(F⁻¹ y)`. -/
def matOp (y : R3) : E9 →L[ℝ] E9 := LinearMap.toContinuousLinearMap
  { toFun := fun v => toE9 (pushforwardMatAt (D.jac (D.G y)) (ofE9 v))
    map_add' := fun v w => by
      have : ofE9 (v + w) = ofE9 v + ofE9 w := rfl
      rw [this, pushforwardMatAt, mul_add, add_mul, smul_add]; rfl
    map_smul' := fun a v => by
      have : ofE9 (a • v) = a • ofE9 v := rfl
      rw [this, pushforwardMatAt, Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl }

theorem matOp_apply (y : R3) (v : E9) :
    D.matOp y v = toE9 (pushforwardMatAt (D.jac (D.G y)) (ofE9 v)) := rfl

theorem continuous_matOp : Continuous D.matOp := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [matOp_apply]
  have hG : Continuous D.G := D.symm.continuous_F
  have hdet : Continuous fun y => |(D.jac (D.G y)).det|⁻¹ := by
    have h : Continuous fun y => (D.jac (D.G y)).det :=
      (continuous_matrix fun i j => (D.continuous_jac i j).comp hG).matrix_det
    exact h.abs.inv₀ fun y => abs_ne_zero.2 (D.det_jac_ne _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  simp only [pushforwardMatAt, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact hdet.mul (continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun k _ =>
    ((D.continuous_jac _ _).comp hG).mul continuous_const).mul ((D.continuous_jac _ _).comp hG))

/-- The push-forward `F_*` on `L²(Q_L)` matrix fields. -/
def pushL2 {L : ℝ} (hL : L' ≤ L) : L2M L →L[ℝ] L2M L :=
  D.symm.compOp hL D.matOp D.continuous_matOp

theorem coeFn_pushL2 {L : ℝ} (hL : L' ≤ L) (Z : L2M L) :
    ∀ᵐ y ∂(μBox3 L), ofE9 (D.pushL2 hL Z y) =
      pushforwardMatAt (D.jac (D.G y)) (ofE9 (Z (D.G y))) := by
  filter_upwards [D.symm.coeFn_compOp hL D.matOp D.continuous_matOp Z] with y hy
  exact (congrArg ofE9 hy).trans rfl

theorem pushL2_pushL2_symm {L : ℝ} (hL : L' ≤ L) (Z : L2M L) :
    D.pushL2 hL (D.symm.pushL2 hL Z) = Z := by
  refine Lp.ext ?_
  filter_upwards [D.coeFn_pushL2 hL (D.symm.pushL2 hL Z),
    (D.symm.quasiMeasurePreserving hL).ae (D.symm.coeFn_pushL2 hL Z)] with y h1 h2
  have h2' : ofE9 (D.symm.pushL2 hL Z (D.G y)) =
      pushforwardMatAt (D.symm.jac y) (ofE9 (Z y)) := by
    refine h2.trans ?_
    change pushforwardMatAt (D.symm.jac (D.F (D.G y))) (ofE9 (Z (D.F (D.G y)))) = _
    rw [D.right_inv]
  have hinv : D.jac (D.G y) * D.symm.jac y = 1 := D.symm.jac_symm_mul y
  rw [h2', pushforwardMatAt_comp hinv] at h1
  exact congrArg toE9 h1

theorem symm_pushL2 {L : ℝ} (hL : L' ≤ L) {Z : L2M L}
    (hZ : ∀ᵐ x ∂(μBox3 L), (ofE9 (Z x))ᵀ = ofE9 (Z x)) :
    ∀ᵐ x ∂(μBox3 L), (ofE9 (D.pushL2 hL Z x))ᵀ = ofE9 (D.pushL2 hL Z x) := by
  filter_upwards [D.coeFn_pushL2 hL Z, (D.symm.quasiMeasurePreserving hL).ae hZ] with x h1 h2
  rw [h1]
  exact isSymm_pushforwardMatAt h2

/-- **The push-forward maps weak gauge directions of `A` to weak gauge directions of `F_* A`.** -/
theorem pushL2_mem_gaugeClosure {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    {Z : L2M L'} (hZ : Z ∈ gaugeClosure L' A) :
    D.pushL2 le_rfl Z ∈ gaugeClosure L' (D.push A) := by
  have hle : gaugeClosure L' A ≤
      (gaugeClosure L' (D.push A)).comap (D.pushL2 le_rfl).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun Y hY => ?_) ?_
    · obtain ⟨V, K, hF, hYV⟩ := hY
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨D.pushField V, D.K ∪ K, D.isGaugeField_pushField hF, ?_⟩)
      filter_upwards [D.coeFn_pushL2 le_rfl Y,
        (D.symm.quasiMeasurePreserving le_rfl).ae hYV] with y h1 h2
      have h2' : Y (D.G y) = toE9 (gaugeDir V A (D.G y)) := h2
      rw [h2', ofE9_toE9] at h1
      have h3 := congrFun (D.push_gaugeDir hA (D.contDiff_push hA)
        (hF.smooth.differentiable (by norm_num))) y
      rw [push_apply, ← h1] at h3
      exact congrArg toE9 h3
    · exact (Submodule.isClosed_topologicalClosure _).preimage (D.pushL2 le_rfl).continuous
  exact hle hZ

/-! ## Composition on `H¹` -/

/-- The jet map `(u, p) ↦ (u, DFᵀ p)`. -/
def jetMap (x : R3) : R4 →L[ℝ] R4 := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun k : Fin 4 => Fin.cases (v 0)
      (fun j : Fin 3 => ((D.jac x)ᵀ.mulVec fun i : Fin 3 => v i.succ) j) k
    map_add' := fun v w => by
      ext k
      refine Fin.cases rfl (fun j => ?_) k
      simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    map_smul' := fun a v => by
      ext k
      refine Fin.cases rfl (fun j => ?_) k
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }

theorem jetMap_zero (x : R3) (v : R4) : D.jetMap x v 0 = v 0 := rfl

theorem jetMap_succ (x : R3) (v : R4) (j : Fin 3) :
    D.jetMap x v j.succ = ((D.jac x)ᵀ.mulVec fun i : Fin 3 => v i.succ) j := rfl

theorem continuous_jetMap : Continuous D.jetMap := by
  refine continuous_clm_apply.2 fun v => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.cases continuous_const (fun j => ?_) k
  simp only [Fin.cases_succ, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun i _ => (D.continuous_jac i j).mul continuous_const

/-- Composition with `F` on jets in `L²(Q_L; ℝ⁴)`. -/
def jetOp {L : ℝ} (hL : L' ≤ L) : H1Ambient L →L[ℝ] H1Ambient L :=
  D.compOp hL D.jetMap D.continuous_jetMap

theorem jetOp_embH1 {L : ℝ} (hL : L' ≤ L) (hL0 : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (huF : ContDiff ℝ 1 (u ∘ D.F)) :
    D.jetOp hL (embH1 L hL0 u hu).1 = (embH1 L hL0 (u ∘ D.F) huF).1 := by
  refine Lp.ext ?_
  have h1 := (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp
  have h2 := (memLp_two_μBox3_of_continuous L (continuous_jet4 huF)).coeFn_toLp
  filter_upwards [D.coeFn_compOp hL D.jetMap D.continuous_jetMap (embH1 L hL0 u hu).1,
    (D.quasiMeasurePreserving hL).ae h1, h2] with x h3 h4 h5
  refine h3.trans (Eq.trans ?_ h5.symm)
  have h4' : (embH1 L hL0 u hu).1 (D.F x) = jet4 u (D.F x) := h4
  rw [h4']
  ext k
  refine Fin.cases rfl (fun j => ?_) k
  rw [jetMap_succ]
  have hc := gradVec_comp_eq (D.differentiable_F x) (hu.differentiable (by norm_num) (D.F x))
  exact (congrFun hc j).symm

theorem comp_boxPoint {L : ℝ} (hL : L' ≤ L) (hL0 : 0 < L) (j : Fin 3) (y : Fin 2 → ℝ) :
    D.F (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      D.F (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y := by
  constructor <;> refine D.fix _ fun hx => ?_ <;> have h := D.inside _ hx j <;>
    rw [boxPoint_self] at h
  · rw [abs_of_pos (by linarith)] at h; linarith
  · rw [abs_of_neg (by linarith)] at h; linarith

/-- Composition with `F` preserves `H¹₀(Q_L)`. -/
theorem jetOp_mem_H10 {L : ℝ} (hL : L' ≤ L) (hL0 : 0 < L) :
    ∀ u ∈ H10Box3 L hL0, ∃ v ∈ H10Box3 L hL0, v.1 = D.jetOp hL u.1 := by
  refine H10Box3_closed_prop hL0 ?_ fun e he hb => ?_
  · have hc : IsClosed ((Subtype.val : H1Box3 L → H1Ambient L) '' (H10Box3 L hL0 : Set _)) :=
      (isClosed_H1Box3 L).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_H10Box3 L hL0)
    exact hc.preimage ((D.jetOp hL).continuous.comp continuous_subtype_val)
  · have hF2 : ContDiff ℝ 2 D.F := D.smooth_F.of_le (by norm_num)
    refine ⟨_, embH1_mem_H10Box3 hL0 (he.comp hF2) fun j y hy => ?_,
      (D.jetOp_embH1 hL hL0 _ _).symm⟩
    obtain ⟨h1, h2⟩ := D.comp_boxPoint hL hL0 j y
    simp only [Function.comp_apply, h1, h2]
    exact hb j y hy

/-- The energy form is transported by composition. -/
theorem h1AnisoBilin_push {L : ℝ} (hL : L' ≤ L) (A : AnisoMatR 3) {u v u' v' : H1Box3 L}
    (hu : u'.1 = D.jetOp hL u.1) (hv : v'.1 = D.jetOp hL v.1) :
    h1AnisoBilin L (D.push A) u v = h1AnisoBilin L A u' v' := by
  rw [h1AnisoBilin, D.integral_box_comp hL, h1AnisoBilin]
  refine integral_congr_ae ?_
  filter_upwards [D.coeFn_compOp hL D.jetMap D.continuous_jetMap u.1,
    D.coeFn_compOp hL D.jetMap D.continuous_jetMap v.1] with x h1 h2
  have h1' : u'.1 x = D.jetMap x (u.1 (D.F x)) := by rw [hu]; exact h1
  have h2' : v'.1 x = D.jetMap x (v.1 (D.F x)) := by rw [hv]; exact h2
  simp only [h1', h2', jetMap_succ, push_F]
  exact tartar_pointwise_identity (D.det_jac_ne x) _ _

/-- **The Dirichlet lift for `F_* A`, composed with `F`, is the Dirichlet lift for `A`** with the
same boundary values. -/
theorem jetOp_lift {L c C c' C' : ℝ} (hL : L' ≤ L) (hL0 : 0 < L) (hc : 0 < c) (hc' : 0 < c')
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous fun x => A x i j)
    (hE : IsAnisoElliptic c C A) (hA' : ∀ i j : Fin 3, Continuous fun x => D.push A x i j)
    (hE' : IsAnisoElliptic c' C' (D.push A)) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    (weakAnisoDirichletLift hL0 hc hA hE (embH1 L hL0 g (hg.of_le (by norm_num)))).1 =
      D.jetOp hL
        (weakAnisoDirichletLift hL0 hc' hA' hE' (embH1 L hL0 g (hg.of_le (by norm_num)))).1 := by
  set eg := embH1 L hL0 g (hg.of_le (by norm_num)) with heg
  set u := weakAnisoDirichletLift hL0 hc' hA' hE' eg with hu
  have hF2 : ContDiff ℝ 2 D.F := D.smooth_F.of_le (by norm_num)
  have hgF : ContDiff ℝ 2 (g ∘ D.F) := hg.comp hF2
  obtain ⟨w, hw, hwe⟩ := D.jetOp_mem_H10 hL hL0 (u - eg)
    (weakAnisoDirichletLift_sub_mem hL0 hc' hA' hE' eg)
  set egF := embH1 L hL0 (g ∘ D.F) (hgF.of_le (by norm_num)) with hegF
  have hval : (w + egF).1 = D.jetOp hL u.1 := by
    have h1 : D.jetOp hL eg.1 = egF.1 := D.jetOp_embH1 hL hL0 _ _
    have h2 : (w + egF).1 = w.1 + egF.1 := rfl
    have h3 : (u - eg).1 = u.1 - eg.1 := rfl
    rw [h2, hwe, h3, map_sub, h1, sub_add_cancel]
  rw [← hval]
  refine congrArg Subtype.val (weakAnisoDirichletLift_unique hL0 hc hA hE (g := eg) ?_ ?_).symm
  · have : w + egF - eg = w + (egF - eg) := by abel
    rw [this]
    refine Submodule.add_mem _ hw (embH1_sub_mem_H10Box3_of_sameBdryTrace hL0 hgF hg
      fun j y _ => ?_)
    obtain ⟨h1, h2⟩ := D.comp_boxPoint hL hL0 j y
    simp only [Function.comp_apply, h1, h2, and_self]
  · refine H10Box3_closed_prop hL0
      (isClosed_eq (continuous_h1AnisoBilin_right hc hA hE _) continuous_const) fun e he hb => ?_
    have hG2 : ContDiff ℝ 2 D.G := D.smooth_G.of_le (by norm_num)
    have heG : ContDiff ℝ 2 (e ∘ D.G) := he.comp hG2
    have hcomp : (e ∘ D.G) ∘ D.F = e := by funext x; simp [D.left_inv]
    have hj : (embH1 L hL0 e (he.of_le (by norm_num))).1 =
        D.jetOp hL (embH1 L hL0 (e ∘ D.G) (heG.of_le (by norm_num))).1 := by
      rw [D.jetOp_embH1 hL hL0 _ (by rw [hcomp]; exact he.of_le (by norm_num))]
      simp only [hcomp]
    rw [← D.h1AnisoBilin_push hL A hval hj]
    refine weakAnisoDirichletLift_harmonic hL0 hc' hA' hE' eg _
      (embH1_mem_H10Box3 hL0 heG fun j y hy => ?_)
    obtain ⟨h1, h2⟩ := D.symm.comp_boxPoint hL hL0 j y
    change e (D.G _) = 0 ∧ e (D.G _) = 0
    have h1' : D.G (boxPoint b3 j (L / 2) y) = _ := h1
    have h2' : D.G (boxPoint b3 j (-L / 2) y) = _ := h2
    rw [h1', h2']
    exact hb j y hy

/-! ## The data and the kernel -/

/-- **Transfer of the linearized data.** -/
theorem inner_liftData_push {L c C c' C' : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    (hE : IsAnisoElliptic c C A) {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j)
    (hA' : ∀ i j, ContDiff ℝ 1 fun x => D.push A x i j) (hE' : IsAnisoElliptic c' C' (D.push A))
    {KA' : ℝ≥0} (hAL' : ∀ i j, LipschitzWith KA' fun x => D.push A x i j)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (Z : L2M L') :
    ⟪Z, liftData L' hL hc' hA' hE' hg hh⟫_ℝ =
      ⟪D.symm.pushL2 le_rfl Z, liftData L' hL hc hA hE hg hh⟫_ℝ := by
  rw [liftData, liftData, inner_subCubeData_eq (memLp_liftData hL hL'L hc' hA' hAL' hE' _ _),
    inner_subCubeData_eq (memLp_liftData hL hL'L hc hA hAL hE _ _),
    D.integral_box_comp le_rfl]
  have hsub : boxSetND b3 L' ⊆ boxSetND b3 L := fun x hx j =>
    ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hae : ∀ f : R3 → ℝ, ∀ hf : ContDiff ℝ 2 f, ∀ᵐ x ∂(μBox3 L'),
      (weakAnisoDirichletLift hL hc (fun i j => (hA i j).continuous) hE
        (embH1 L hL f (hf.of_le (by norm_num)))).1 x = D.jetMap x
      ((weakAnisoDirichletLift hL hc' (fun i j => (hA' i j).continuous) hE'
        (embH1 L hL f (hf.of_le (by norm_num)))).1 (D.F x)) := fun f hf => by
    refine ae_mono (Measure.restrict_mono hsub le_rfl) ?_
    rw [D.jetOp_lift hL'L.le hL hc hc' (fun i j => (hA i j).continuous) hE
      (fun i j => (hA' i j).continuous) hE' hf]
    exact D.coeFn_compOp hL'L.le D.jetMap D.continuous_jetMap _
  refine integral_congr_ae ?_
  filter_upwards [hae h hh, hae g hg, D.symm.coeFn_pushL2 le_rfl Z] with x h1 h2 h3
  have h3' : ofE9 (D.symm.pushL2 le_rfl Z x) =
      pushforwardMatAt (D.symm.jac (D.F x)) (ofE9 (Z (D.F x))) := h3
  rw [frob_gradOuter, frob_gradOuter, h3', h1, h2]
  simp only [jetMap_succ]
  have hd : |(D.symm.jac (D.F x)).det| * |(D.jac x).det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, D.jac_symm_mul]; simp
  have hd0 : (D.symm.jac (D.F x)).det ≠ 0 := D.symm.det_jac_ne _
  have hT : ∀ p : Fin 3 → ℝ, (D.symm.jac (D.F x))ᵀ.mulVec ((D.jac x)ᵀ.mulVec p) = p := fun p => by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, D.jac_mul_symm, Matrix.transpose_one,
      Matrix.one_mulVec]
  have ht := tartar_pointwise_identity (A := ofE9 (Z (D.F x))) hd0
    ((D.jac x)ᵀ.mulVec fun i : Fin 3 => ((weakAnisoDirichletLift hL hc'
      (fun i j => (hA' i j).continuous) hE' (embH1 L hL h (hh.of_le (by norm_num)))).1 (D.F x) :
        R4) i.succ)
    ((D.jac x)ᵀ.mulVec fun i : Fin 3 => ((weakAnisoDirichletLift hL hc'
      (fun i j => (hA' i j).continuous) hE' (embH1 L hL g (hg.of_le (by norm_num)))).1 (D.F x) :
        R4) i.succ)
  rw [hT, hT] at ht
  rw [← ht, ← mul_assoc, mul_comm |(D.jac x).det|, hd, one_mul]

/-- **Transfer of the kernel theorem.** If zero data force a weak gauge direction for `A`, the same
holds for `F_* A`. -/
theorem mem_gaugeClosure_push {L c C c' C' : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)
    (hE : IsAnisoElliptic c C A) {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A x i j)
    (hker : ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
      (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) → Z ∈ gaugeClosure L' A)
    (hA' : ∀ i j, ContDiff ℝ 1 fun x => D.push A x i j) (hE' : IsAnisoElliptic c' C' (D.push A))
    {S : L2M L'} (hS : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x))
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc' hA' hE' hg hh⟫_ℝ = 0) :
    S ∈ gaugeClosure L' (D.push A) := by
  obtain ⟨K', hAL'⟩ := D.exists_lipschitz_push hA hAL
  have h := D.pushL2_mem_gaugeClosure hA (hker (D.symm.pushL2 le_rfl S) (D.symm.symm_pushL2 _ hS)
    fun g h hg hh => by
      rw [← D.inner_liftData_push hL hL'L hc hc' hA hE hAL hA' hE' hAL' hg hh]
      exact hdata g h hg hh)
  rwa [D.pushL2_pushL2_symm] at h

end CubeDiffeo

end MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
