/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
public import MathlibExt.Analysis.Scattering.CubeGaugeStability3D

/-!
# Symmetric solenoidal injectivity for backgrounds near the identity (`AH79B` rung 5)

The data map of the linearized anisotropic Calderón problem has no closed range, so injectivity
at `A₀ = 1` does not pass to nearby backgrounds by a soft perturbation argument. This file does
the perturbation with one quantitative input.

* `SmallFourierDefect L' … A₀ ρ` (**named input**): every a.e. symmetric `S ∈ L²(Q_{L'})^{3×3}`
  whose linearized data at `A₀` vanish has a Fourier transform within `ρ ‖S‖` in `L²` of the
  gauge form `ξᵢ wⱼ + ξⱼ wᵢ - δᵢⱼ ξ·w`, `w = Ŝ ξ / |ξ|²`.
* `subCubeSymSolenoidalInjective_of_near_one` (**capstone**): for every `L' > 0` there is `ε > 0`
  such that every `C¹` elliptic background `A₀` with `|A₀ - 1| ≤ ε` and `|DA₀| ≤ ε` on `Q_{L'}`,
  and with `SmallFourierDefect` for `ρ = ε`, satisfies `SubCubeSymSolenoidalInjective`. The number
  `ε` depends on `L'` only.
* `smallFourierDefect_one`: at `A₀ = 1` the input holds with `ρ = 0`, so the capstone contains
  rung 4's unconditional theorem.

## What is not proved here

`SmallFourierDefect` for a non-constant `A₀` is a hypothesis. For isotropic `A₀ = g · 1` near `1`
it is expected from complex geometrical optics solutions (`WienerCGO3D`); for genuinely anisotropic
`A₀` no proof is known to this development.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Matrix

namespace MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3 FourierGaugeSym
  isCompact_closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.HalfSpaceReflection3D (ej)
open MathlibExt.Analysis.Scattering.HalfSpaceKorn3D (pdv str)
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.CubeGaugeStability3D

/-- The entries of the zero extension of `S`, as a family of functions. -/
def ent (L' : ℝ) (S : L2M L') (i j : Fin 3) (x : R3) : ℝ := symMat L' S x i j

/-- **Named input: small Fourier defect.** Zero linearized data at `A₀` force the Fourier
transform of a symmetric perturbation to be within `ρ ‖S‖` (in `L²`) of the gauge form. -/
def SmallFourierDefect (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) (ρ : ℝ) : Prop :=
  ∀ S : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x)) →
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) →
    ∀ i j, eLpNorm (defect (cast3 (ent L' S)) i j) 2 volume ≤ ENNReal.ofReal (ρ * ‖S‖)

/-- At `A₀ = 1` the Fourier defect vanishes. -/
theorem smallFourierDefect_one {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L) :
    SmallFourierDefect L' hL one_pos (A₀ := fun _ => (1 : M3))
      (fun _ _ => contDiff_const) isAnisoElliptic_one' 0 := by
  intro S _ hdata i j
  have hF := fourierGaugeSym_symMat hL hL'L S hdata
  have h0 : defect (cast3 (ent L' S)) i j =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with ξ hξ
    obtain ⟨w, hw⟩ := hF ξ hξ
    have hw' : ∀ i j, 𝓕 (cast3 (ent L' S) i j) ξ = gaugeSym ξ w i j := hw
    rw [defect, wv_eq hξ hw', hw', sub_self]
  rw [eLpNorm_congr_ae h0]
  simp

/-! ## Norms of the entries -/

theorem ofReal_norm_eq (L' : ℝ) (S : L2M L') : ENNReal.ofReal ‖S‖ = eLpNorm S 2 (μBox3 L') := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top S)]

theorem eLpNorm_ent_le {L' : ℝ} (S : L2M L') (i j : Fin 3) :
    eLpNorm (ent L' S i j) 2 volume ≤ ENNReal.ofReal ‖S‖ := by
  have hB := measurableSet_boxSetND b3 L'
  have he : ent L' S i j = (boxSetND b3 L').indicator fun y => symEntry S y i j := by
    funext x; rfl
  have hm := memLp_symMat S i j
  have hm' : AEStronglyMeasurable (fun y => symEntry S y i j) (μBox3 L') := by
    have h := (((memLp_entry S i j).aestronglyMeasurable.add
      (memLp_entry S j i).aestronglyMeasurable).const_mul (1 / 2 : ℝ))
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [symEntry, Pi.add_apply]; ring
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet, ofReal_norm_eq]
  refine eLpNorm_mono hm' fun x => ?_
  have h : ∀ a b, |ofE9 (S x) a b| ≤ ‖(S : R3 → E9) x‖ := fun a b => by
    simpa using PiLp.norm_apply_le ((S : R3 → E9) x) (a, b)
  have h1 := abs_le.1 (h i j)
  have h2 := abs_le.1 (h j i)
  simp only [symEntry]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem rN_ent_le {L' : ℝ} (S : L2M L') : rN (ent L' S) ≤ 9 * ENNReal.ofReal ‖S‖ := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => eLpNorm_ent_le S i j).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## From components to a gauge field -/

/-- The vector field with components `V`. -/
def vec (V : Fin 3 → R3 → ℝ) (x : R3) : R3 := WithLp.toLp 2 fun i => V i x

theorem contDiff_vec {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 2 (V i)) :
    ContDiff ℝ 2 (vec V) := contDiff_euclidean.2 hV

theorem isGaugeField_vec {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 2 (V i)) {s L' : ℝ}
    (hs : s < L') (hz : ∀ i, ∀ x ∉ closedCube3 s, V i x = 0) :
    IsGaugeField L' (vec V) (closedCube3 s) where
  smooth := contDiff_vec hV
  compact := isCompact_closedCube3 s
  inside x hx i := by
    have := hx i
    rw [Set.mem_Icc] at this
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [this.1], this.2⟩) (by linarith)
  vanish x hx := by
    ext i
    simp [vec, hz i x hx]

theorem gaugeJac_vec {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 2 (V i)) (y : R3) (i j : Fin 3) :
    gaugeJac (vec V) y i j = pdv (V i) j y :=
  gaugeJac_apply_eq ((contDiff_vec hV).differentiable (by norm_num)) y i j

/-- **Error of replacing the constant background by `A₀`.** If `|A₀ - 1| ≤ ε` and `|DA₀| ≤ ε` at
`y`, the gauge directions differ by at most `ε (9 Σ ‖DVₖ‖ + Σ |Vₖ|)`. -/
theorem abs_gaugeDir_sub_phi_le {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 2 (V i))
    {A₀ : AnisoMatR 3} {ε : ℝ} (hε : 0 ≤ ε) {y : R3} (h0 : ∀ i j, |A₀ y i j - (1 : M3) i j| ≤ ε)
    (h1 : ∀ i j, ‖fderiv ℝ (fun z => A₀ z i j) y‖ ≤ ε) (i j : Fin 3) :
    |phi V i j y - gaugeDir (vec V) A₀ y i j| ≤
      ε * (9 * ∑ k, ‖fderiv ℝ (V k) y‖ + ∑ k, ‖V k y‖) := by
  set N := ∑ k, ‖fderiv ℝ (V k) y‖ with hN
  set P := ∑ k, ‖V k y‖ with hP
  have hpd : ∀ k m, |pdv (V k) m y| ≤ N := fun k m => by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ‖fderiv ℝ (V k) y‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k))
    simpa [pdv] using (fderiv ℝ (V k) y).le_opNorm (ej m)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hprod : ∀ k m a b, |pdv (V k) m y * (A₀ y a b - (1 : M3) a b)| ≤ N * ε := fun k m a b => by
    rw [abs_mul]; exact mul_le_mul (hpd k m) (h0 a b) (abs_nonneg _) hN0
  have hvec : ‖vec V y‖ ≤ P := by
    have h : vec V y = ∑ k, V k y • ej k := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (vec V y)]
      simp [vec]
    rw [h]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    simp [norm_smul]
  have hD : |fderiv ℝ (fun z => A₀ z i j) y (vec V y)| ≤ ε * P :=
    ((fderiv ℝ (fun z => A₀ z i j) y).le_opNorm _).trans
      (mul_le_mul (h1 i j) hvec (norm_nonneg _) hε)
  have e : phi V i j y - gaugeDir (vec V) A₀ y i j =
      -(∑ k, pdv (V i) k y * (A₀ y k j - (1 : M3) k j)) -
        (∑ k, pdv (V j) k y * (A₀ y i k - (1 : M3) i k)) +
        (∑ k, pdv (V k) k y * (A₀ y i j - (1 : M3) i j)) +
        fderiv ℝ (fun z => A₀ z i j) y (vec V y) := by
    simp only [phi, str, gaugeDir, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag, Matrix.of_apply,
      gaugeJac_vec hV, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have s1 : |∑ k, pdv (V i) k y * (A₀ y k j - (1 : M3) k j)| ≤ 3 * (N * ε) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hprod i k k j).trans
      (by simp))
  have s2 : |∑ k, pdv (V j) k y * (A₀ y i k - (1 : M3) i k)| ≤ 3 * (N * ε) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hprod j k i k).trans
      (by simp))
  have s3 : |∑ k, pdv (V k) k y * (A₀ y i j - (1 : M3) i j)| ≤ 3 * (N * ε) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hprod k k i j).trans
      (by simp))
  rw [e]
  have h1 := abs_le.1 s1
  have h2 := abs_le.1 s2
  have h3 := abs_le.1 s3
  have h4 := abs_le.1 hD
  rw [abs_le]
  constructor <;> nlinarith

/-! ## The capstone -/

/-- **Symmetric solenoidal injectivity near the identity.** There is `ε = ε(L') > 0` such that a
`C¹` elliptic background within `ε` of `1` in `C¹(Q_{L'})` whose Fourier defect is at most `ε ‖S‖`
has no nonzero a.e. symmetric `S ⊥ gaugeClosure` with vanishing linearized data. -/
theorem subCubeSymSolenoidalInjective_of_near_one {L' : ℝ} (hL' : 0 < L') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A₀ : AnisoMatR 3}
      (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀),
      (∀ x ∈ closedCube3 L', ∀ i j, |A₀ x i j - (1 : M3) i j| ≤ ε) →
      (∀ x ∈ closedCube3 L', ∀ i j, ‖fderiv ℝ (fun z => A₀ z i j) x‖ ≤ ε) →
      SmallFourierDefect L' hL hc hA hE ε →
      SubCubeSymSolenoidalInjective L' hL hc hA hE := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_closedCube3 L').isBounded.subset_ball 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hLR : closedCube3 L' ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨C, hC, hst⟩ := exists_gauge_approx hL' hR hLR
  set c₀ := C.toReal
  have hc₀ : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hCc : C = ENNReal.ofReal c₀ := (ENNReal.ofReal_toReal hC).symm
  -- total constant: `9 (C (9 ε + δ) + ε (30 C (9 + δ)))`, chosen below `1/2`
  set ε : ℝ := 1 / (6000 * (c₀ + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε * (c₀ + 1) = 1 / 6000 := by rw [hε]; field_simp
  refine ⟨ε, hεpos, fun {L c C'} hL hc {A₀} hA hE hA0 hA1 hdef S hS hsym hdata => ?_⟩
  by_contra hne
  have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hne
  set n := ‖S‖
  -- apply the stability estimate with `δ = ε ‖S‖`
  obtain ⟨s, V, hsL, hV, hVz, hVS, hVn⟩ := hst (ent L' S) (fun i j => memLp_symMat S i j)
    (fun i j x hx => by simp [ent, symMat_eq_zero S hx]) (ε * n) (by positivity)
  have hG := isGaugeField_vec hV hsL hVz
  have hmem : MemLp (fun x => toE9 (gaugeDir (vec V) A₀ x)) 2 (μBox3 L') :=
    memLp_toE9_gaugeDir hG hA
  set G : L2M L' := hmem.toLp _
  have hGc : G ∈ gaugeClosure L' A₀ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨vec V, _, hG, hmem.coeFn_toLp⟩)
  have horth : ⟪S, G⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hGc hS
  have hbox : boxSetND b3 L' ⊆ closedCube3 L' := boxSetND_subset_closedBox3 L'
  -- sizes
  have hdefN : eN (defect (cast3 (ent L' S))) ≤ ENNReal.ofReal (9 * (ε * n)) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdef S hsym hdata i j).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
    norm_num
    rfl
  have hrN : rN (ent L' S) ≤ ENNReal.ofReal (9 * n) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
    have hn : ENNReal.ofReal n = ‖S‖ₑ := ofReal_norm S
    rw [hn]
    simpa using rN_ent_le S
  have e1 : ∀ i j, eLpNorm (fun x => ent L' S i j x - phi V i j x) 2 (μBox3 L') ≤
      ENNReal.ofReal (c₀ * (10 * (ε * n))) := fun i j => by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (hbox.trans hLR) le_rfl)).trans
      ((hVS i j).trans ?_)
    rw [hCc, ENNReal.ofReal_mul hc₀]
    refine mul_le_mul_right ?_ _
    refine (add_le_add hdefN le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hε2 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; nlinarith
  have hVb : C * (rN (ent L' S) + ENNReal.ofReal (ε * n)) ≤ ENNReal.ofReal (c₀ * (10 * n)) := by
    rw [hCc, ENNReal.ofReal_mul hc₀]
    refine mul_le_mul_right ((add_le_add hrN le_rfl).trans ?_) _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  -- replacing `1` by `A₀`
  have hcd : ∀ i j, Continuous fun x => gaugeDir (vec V) A₀ x i j := fun i j =>
    hG.continuous_gaugeDir hA i j
  have hV1 : ∀ i, ContDiff ℝ 1 (V i) := fun i => (hV i).of_le (by norm_num)
  have e2 : ∀ i j, eLpNorm (fun x => phi V i j x - gaugeDir (vec V) A₀ x i j) 2 (μBox3 L') ≤
      ENNReal.ofReal (ε * (30 * (c₀ * (10 * n)))) := fun i j => by
    refine (eLpNorm_mono_ae_real (g := fun x => ε * (9 * ∑ k, ‖fderiv ℝ (V k) x‖ + ∑ k, ‖V k x‖))
      ((continuous_phi hV1 i j).sub (hcd i j)).aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_boxSetND b3 L')).mono fun x hx =>
        abs_gaugeDir_sub_phi_le hV hεpos.le (hA0 x (hbox hx)) (hA1 x (hbox hx)) i j)).trans ?_
    have e : (fun x => ε * (9 * ∑ k, ‖fderiv ℝ (V k) x‖ + ∑ k, ‖V k x‖)) =
        ε • ((9 : ℝ) • (∑ k, fun x => ‖fderiv ℝ (V k) x‖) + ∑ k, fun x => ‖V k x‖) := by
      funext x; simp
    rw [e]
    have hres : (μBox3 L') ≤ volume := Measure.restrict_le_self
    have t1 : eLpNorm (∑ k, fun x => ‖fderiv ℝ (V k) x‖) 2 (μBox3 L') ≤
        3 * ENNReal.ofReal (c₀ * (10 * n)) := by
      refine (eLpNorm_sum_le (p := 2) one_le_two).trans ((Finset.sum_le_sum fun k _ =>
        (?_ : _ ≤ ENNReal.ofReal (c₀ * (10 * n)))).trans (le_of_eq (by simp)))
      rw [eLpNorm_norm _ ((hV1 k).continuous_fderiv (by norm_num)).aestronglyMeasurable]
      exact (eLpNorm_mono_measure _ hres).trans ((hVn k).2.trans hVb)
    have t2 : eLpNorm (∑ k, fun x => ‖V k x‖) 2 (μBox3 L') ≤
        3 * ENNReal.ofReal (c₀ * (10 * n)) := by
      refine (eLpNorm_sum_le (p := 2) one_le_two).trans ((Finset.sum_le_sum fun k _ =>
        (?_ : _ ≤ ENNReal.ofReal (c₀ * (10 * n)))).trans (le_of_eq (by simp)))
      rw [eLpNorm_norm _ (hV k).continuous.aestronglyMeasurable]
      exact (eLpNorm_mono_measure _ hres).trans ((hVn k).1.trans hVb)
    refine (eLpNorm_const_smul_le (c := ε)).trans ?_
    rw [Real.eNorm_eq_ofReal hεpos.le, ENNReal.ofReal_mul hεpos.le]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_add_le (p := 2) one_le_two).trans ((add_le_add
      ((eLpNorm_const_smul_le (c := (9 : ℝ))).trans (mul_le_mul_right t1 _)) t2).trans
      (le_of_eq ?_))
    rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 9),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 30)]
    simp only [ENNReal.ofReal_ofNat]
    ring
  -- the distance from `S` to `G`
  have hent : ∀ i j, eLpNorm (fun x => ent L' S i j x - gaugeDir (vec V) A₀ x i j) 2 (μBox3 L') ≤
      ENNReal.ofReal (n / 18) := fun i j => by
    have e : (fun x => ent L' S i j x - gaugeDir (vec V) A₀ x i j) =
        (fun x => ent L' S i j x - phi V i j x) +
          fun x => phi V i j x - gaugeDir (vec V) A₀ x i j := by
      funext x; simp
    rw [e]
    refine (eLpNorm_add_le (p := 2) one_le_two).trans ((add_le_add (e1 i j) (e2 i j)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hεc : ε * c₀ ≤ 1 / 6000 := by rw [← hε1]; nlinarith
    have : c₀ * (10 * (ε * n)) + ε * (30 * (c₀ * (10 * n))) = 310 * (ε * c₀) * n := by ring
    rw [this]
    nlinarith
  have hcoe : ((S - G : L2M L') : R3 → E9) =ᵐ[μBox3 L']
      fun x => toE9 (Matrix.of fun i j => ent L' S i j x - gaugeDir (vec V) A₀ x i j) := by
    filter_upwards [Lp.coeFn_sub S G, hmem.coeFn_toLp, coeFn_ae_eq_symMat hsym] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ext p
    simp [ent]
  have hdist : ‖S - G‖ ≤ n / 2 := by
    have hae : ∀ i j, AEStronglyMeasurable
        (fun x => ent L' S i j x - gaugeDir (vec V) A₀ x i j) (μBox3 L') := fun i j =>
      ((memLp_symMat S i j).aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
        (hcd i j).aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    have hb : eLpNorm (fun x => toE9 (Matrix.of fun i j =>
        ent L' S i j x - gaugeDir (vec V) A₀ x i j)) 2 (μBox3 L') ≤
        ENNReal.ofReal (n / 2) := by
      refine (eLpNorm_mono_real (g := fun x => ∑ p : Fin 3 × Fin 3,
        ‖ent L' S p.1 p.2 x - gaugeDir (vec V) A₀ x p.1 p.2‖) (aestronglyMeasurable_toE9 hae)
        fun x => norm_toE9_le_sum _).trans ?_
      rw [← Finset.sum_fn]
      refine (eLpNorm_sum_le (p := 2) one_le_two).trans ((Finset.sum_le_sum fun p _ =>
        (?_ : _ ≤ ENNReal.ofReal (n / 18))).trans (le_of_eq ?_))
      · rw [eLpNorm_norm _ (hae p.1 p.2)]; exact hent p.1 p.2
      · rw [Finset.sum_const, nsmul_eq_mul, show n / 2 = 9 * (n / 18) by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have h2 : n ^ 2 ≤ n * (n / 2) := by
    calc n ^ 2 = ⟪S, S - G⟫_ℝ := by
          rw [inner_sub_right, horth, sub_zero, real_inner_self_eq_norm_sq]
      _ ≤ ‖S‖ * ‖S - G‖ := real_inner_le_norm _ _
      _ ≤ n * (n / 2) := mul_le_mul_of_nonneg_left hdist hSpos.le
  nlinarith

end MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
