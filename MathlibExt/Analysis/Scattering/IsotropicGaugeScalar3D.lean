/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D
public import MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D

/-!
# Gauge part plus scalar part at a background `γ² · 1` (`AH79B` rung 6)

`exists_scalar_mod_gauge` (**capstone**): let `γ > 0` be `C²`, with no closeness to a constant. If
`γ⁻² S` has a Fourier transform of the form `δᵢⱼ a + ξᵢ wⱼ + ξⱼ wᵢ`, then `S = Y + f · 1` where `Y`
is in the closed gauge space of `γ² · 1` and `f ∈ L²` vanishes off the cube.

Proof: `γ⁻² S = r · 1 + T` with `T` in Fourier gauge form, so `T = lim Φ(DVₙ)` with `Vₙ` smooth and
compactly supported in the open cube. The gauge direction of `Vₙ` at `γ² · 1` is
`γ² Φ(DVₙ) - (Vₙ·∇γ²) · 1`, and `Vₙ` converges in `L²` by the Korn and Poincaré bounds of rung 5
(`exists_H1_bound`), which are used at the background `1` only.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ContDiff ENNReal NNReal Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D (gaugeSym wv_eq)
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.HalfSpaceKorn3D
open MathlibExt.Analysis.Scattering.CubeGaugeStability3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D
open MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ## Elementary bounds -/

/-- A continuous function is bounded by a positive number on the closed cube. -/
theorem exists_bound_cube (a : ℝ) {g : R3 → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closedCube3 a, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedCube3 a).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

/-- Multiplication by a function bounded on the cube, for fields that vanish off it. -/
theorem eLpNorm_mul_le_of_cube {a B : ℝ} {g u : R3 → ℝ} (hg : Continuous g)
    (hu : AEStronglyMeasurable u volume)
    (hB : ∀ x ∈ closedCube3 a, ‖g x‖ ≤ B) (hz : ∀ x ∉ closedCube3 a, u x = 0) :
    eLpNorm (fun x => g x * u x) 2 volume ≤ ENNReal.ofReal B * eLpNorm u 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.aestronglyMeasurable.mul hu)
    (Eventually.of_forall fun x => ?_) 2
  rw [Pi.mul_apply, norm_mul]
  by_cases hx : x ∈ closedCube3 a
  · exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
  · simp [hz x hx]

theorem eLpNorm_toE9_le_sum {D : R3 → M3} {L : ℝ}
    (hD : ∀ i j, AEStronglyMeasurable (fun x => D x i j) (μBox3 L)) :
    eLpNorm (fun x => toE9 (D x)) 2 (μBox3 L) ≤
      ∑ p : Fin 3 × Fin 3, eLpNorm (fun x => D x p.1 p.2) 2 (μBox3 L) := by
  refine (eLpNorm_mono_real (g := fun x => ∑ p : Fin 3 × Fin 3, ‖D x p.1 p.2‖)
    (aestronglyMeasurable_toE9 hD) fun x => norm_toE9_le_sum (D x)).trans ?_
  rw [← Finset.sum_fn]
  refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [eLpNorm_norm _ (hD p.1 p.2)]

/-- A field in Fourier gauge form has zero defect. -/
theorem eN_defect_eq_zero {T : Fin 3 → Fin 3 → R3 → ℝ} (hT : FourierGaugeSym T) :
    eN (defect (cast3 T)) = 0 := by
  have h : ∀ i j, eLpNorm (defect (cast3 T) i j) 2 volume = 0 := fun i j => by
    have h0 : defect (cast3 T) i j =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with ξ hξ
      obtain ⟨w, hw⟩ := hT ξ hξ
      have hw' : ∀ i j, FourierTransform.fourier (cast3 T i j) ξ = gaugeSym ξ w i j := hw
      rw [defect, wv_eq hξ hw', hw' i j, sub_self]
    rw [eLpNorm_congr_ae h0]; simp
  simp [eN, h]

/-! ## The gauge direction at `γ² · 1` -/

/-- `gaugeDir V (γ²·1) = γ² Φ(DV) - (V·∇γ²)·1`. -/
theorem gaugeDir_iso {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) {V : Fin 3 → R3 → ℝ}
    (hV : ∀ i, ContDiff ℝ 2 (V i)) (y : R3) (i j : Fin 3) :
    gaugeDir (vec V) (fun x => (γ x) ^ 2 • (1 : M3)) y i j =
      (γ y) ^ 2 * phi V i j y -
        if i = j then ∑ k, V k y * (2 * γ y * fderiv ℝ γ y 𝐞(k)) else 0 := by
  have dγ := (hγ.differentiable (by norm_num)) y
  have hd : HasFDerivAt (fun z => ((γ z) ^ 2 • (1 : M3)) i j)
      ((1 : M3) i j • ((2 * γ y) • fderiv ℝ γ y)) y := by
    have h := ((hasDerivAt_pow 2 (γ y)).comp_hasFDerivAt y dγ.hasFDerivAt).mul_const
      ((1 : M3) i j)
    simpa [Function.comp_def, Matrix.smul_apply] using h
  have hvec : vec V y = ∑ k, V k y • 𝐞(k) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (vec V y)]
    simp [vec]
  have hD : fderiv ℝ γ y (vec V y) = ∑ k, V k y * fderiv ℝ γ y 𝐞(k) := by
    rw [hvec, map_sum]; simp
  have hd' : fderiv ℝ (fun z => ((γ z) ^ 2 • (1 : M3)) i j) y (vec V y) =
      (1 : M3) i j * (2 * γ y * ∑ k, V k y * fderiv ℝ γ y 𝐞(k)) := by
    rw [hd.fderiv, smul_apply, smul_apply, hD, smul_eq_mul, smul_eq_mul]
  change (gaugeJac (vec V) y * ((γ y) ^ 2 • (1 : M3)) +
    ((γ y) ^ 2 • (1 : M3)) * (gaugeJac (vec V) y)ᵀ -
    (gaugeJac (vec V) y).trace • ((γ y) ^ 2 • (1 : M3))) i j -
      fderiv ℝ (fun z => ((γ z) ^ 2 • (1 : M3)) i j) y (vec V y) = _
  rw [hd']
  simp only [phi, str, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag,
    gaugeJac_vec hV, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pdv_sub {f g : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (m : Fin 3) (x : R3) :
    pdv (fun y => f y - g y) m x = pdv f m x - pdv g m x := by
  have h := ((hf.differentiable (by norm_num)) x).hasFDerivAt.sub
    ((hg.differentiable (by norm_num)) x).hasFDerivAt
  exact congrArg (fun T : R3 →L[ℝ] ℝ => T 𝐞(m)) h.fderiv

theorem phi_sub {V W : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 2 (V i))
    (hW : ∀ i, ContDiff ℝ 2 (W i)) (i j : Fin 3) (x : R3) :
    phi (fun k y => V k y - W k y) i j x = phi V i j x - phi W i j x := by
  simp only [phi, str, pdv_sub (hV _) (hW _)]
  split_ifs
  · rw [Finset.sum_sub_distrib]; ring
  · ring

/-! ## The capstone -/

/-- **Potentials with a limit.** A field in Fourier gauge form in the cube is a limit of `Φ(DVₙ)`
with `Vₙ` compactly supported in the open cube and convergent in `L²`. -/
theorem exists_potential_seq {L' : ℝ} (hL' : 0 < L') {T : Fin 3 → Fin 3 → R3 → ℝ}
    (hT2 : ∀ i j, MemLp (T i j) 2 volume) (hTz : ∀ i j, ∀ x ∉ closedCube3 L', T i j x = 0)
    (hT : FourierGaugeSym T) :
    ∃ (s : ℕ → ℝ) (V : ℕ → Fin 3 → R3 → ℝ) (W : Fin 3 → R3 → ℝ), (∀ n, s n < L') ∧
      (∀ n i, ContDiff ℝ 2 (V n i)) ∧ (∀ n i, ∀ x ∉ closedCube3 (s n), V n i x = 0) ∧
      (∀ i, MemLp (W i) 2 volume) ∧
      (∀ i, Tendsto (fun n => eLpNorm (V n i - W i) 2 volume) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (fun x => T i j x - phi (V n) i j x) 2 (μBox3 L'))
        atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_closedCube3 L').isBounded.subset_ball 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hLR : closedCube3 L' ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨C, hC, hst⟩ := exists_gauge_approx hL' hR hLR
  obtain ⟨K, hK, hH1⟩ := exists_H1_bound R
  set c := C.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hCc : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC).symm
  set k := K.toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hKk : K = ENNReal.ofReal k := (ENNReal.ofReal_toReal hK).symm
  set η : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hη
  have hη0 : ∀ n, 0 < η n := fun n => by positivity
  have hanti : ∀ {a b : ℕ}, a ≤ b → η b ≤ η a := fun h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hη' : Tendsto η atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose s V hs hV hVz hVT hVn using fun n => hst T hT2 hTz (η n) (hη0 n)
  have hVT' : ∀ n i j, eLpNorm (fun x => T i j x - phi (V n) i j x) 2
      (volume.restrict (Metric.ball 0 R)) ≤ ENNReal.ofReal (c * η n) := fun n i j => by
    refine (hVT n i j).trans (le_of_eq ?_)
    rw [eN_defect_eq_zero hT, zero_add, hCc, ENNReal.ofReal_mul hc]
  have hsub : ∀ n, ∀ x ∉ closedCube3 L', x ∉ closedCube3 (s n) := fun n x hx => by
    obtain ⟨j, hj⟩ := not_mem_closedCube3_iff.1 hx
    exact not_mem_closedCube3_iff.2 ⟨j, by linarith [hs n]⟩
  have hVc : ∀ n i, HasCompactSupport (V n i) := fun n i =>
    HasCompactSupport.intro (isCompact_closedCube3 (s n)) (hVz n i)
  have hV2 : ∀ n i, MemLp (V n i) 2 volume := fun n i =>
    (hV n i).continuous.memLp_of_hasCompactSupport (hVc n i)
  have hV1 : ∀ n i, ContDiff ℝ 1 (V n i) := fun n i => (hV n i).of_le (by norm_num)
  have hTr : ∀ i j, AEStronglyMeasurable (T i j) (volume.restrict (Metric.ball 0 R)) :=
    fun i j => (hT2 i j).aestronglyMeasurable.restrict
  have hcau : ∀ i, ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (V n i - V m i) 2 volume < ENNReal.ofReal ((k * (2 * c) + 1) * η N) :=
    fun i N n m hn hm => by
      have h := hH1 (fun i x => V n i x - V m i x) (fun i => (hV n i).sub (hV m i))
        (closedCube3 L') (isCompact_closedCube3 L') hLR
        (fun i x hx => by rw [hVz n i x (hsub n x hx), hVz m i x (hsub m x hx), sub_zero])
        (ENNReal.ofReal (2 * c * η N)) (fun a b => ?_) i
      · refine lt_of_le_of_lt h.1 ?_
        rw [hKk, ← ENNReal.ofReal_mul hk]
        exact (ENNReal.ofReal_lt_ofReal_iff (by have := hη0 N; positivity)).2
          (by nlinarith [hη0 N])
      · have e : phi (fun k y => V n k y - V m k y) a b =
            (fun x => T a b x - phi (V m) a b x) - fun x => T a b x - phi (V n) a b x := by
          funext x; rw [phi_sub (hV n) (hV m)]; simp
        rw [e]
        refine (eLpNorm_sub_le (p := 2) one_le_two).trans ((add_le_add (hVT' m a b)
          (hVT' n a b)).trans ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg hc (hη0 _).le) (mul_nonneg hc (hη0 _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left (hanti hn) hc, mul_le_mul_of_nonneg_left (hanti hm) hc]
  have hsum : ∑' n, ENNReal.ofReal ((k * (2 * c) + 1) * η n) ≠ ⊤ := by
    have hsm : Summable fun n => (k * (2 * c) + 1) * η n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hη0 n; positivity) hsm]
    exact ENNReal.ofReal_ne_top
  choose W hW2 hW using fun i =>
    Lp.cauchy_complete_eLpNorm one_le_two (fun n => hV2 n i) hsum (hcau i)
  refine ⟨s, V, W, hs, hV, hVz, hW2, hW, fun i j => ?_⟩
  have h0 : Tendsto (fun n => ENNReal.ofReal (c * η n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    simpa using ENNReal.tendsto_ofReal (hη'.const_mul c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun n => (eLpNorm_mono_measure _ (Measure.restrict_mono
      ((InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L').trans hLR) le_rfl)).trans
        (hVT' n i j)

/-- **Gauge part plus scalar part at `γ² · 1`.** -/
theorem exists_scalar_mod_gauge {L' : ℝ} (hL' : 0 < L') {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x) {S : L2M L'} (hsym : ∀ᵐ x ∂(μBox3 L'), (ofE9 (S x))ᵀ = ofE9 (S x))
    (hG : ScalarGaugeSym (cast3 (wF L' S γ))) :
    ∃ f : R3 → ℝ, MemLp f 2 volume ∧ (∀ x ∉ closedCube3 L', f x = 0) ∧
      ∃ Y ∈ gaugeClosure L' (fun x => (γ x) ^ 2 • (1 : M3)),
        ((S - Y : L2M L') : R3 → E9) =ᵐ[μBox3 L'] fun x => toE9 (f x • (1 : M3)) := by
  have hbox : boxSetND b3 L' ⊆ closedCube3 L' :=
    InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L'
  have hcγ := hγ.continuous
  have hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((hγ.of_le (by norm_num)).pow 2).mul contDiff_const
  have hEz : ∀ i j, ∀ x ∉ closedCube3 L', ent L' S i j x = 0 := fun i j x hx =>
    ent_eq_zero S i j fun h => hx (hbox h)
  -- `F = γ⁻² S`
  have hgi : Continuous fun x => (γ x ^ 2)⁻¹ :=
    (hcγ.pow 2).inv₀ fun x => pow_ne_zero 2 (hpos x).ne'
  obtain ⟨B₀, -, hB₀⟩ := exists_bound_cube L' hgi
  have hFe : ∀ i j, wF L' S γ i j = fun x => (γ x ^ 2)⁻¹ * ent L' S i j x := fun i j => by
    funext x; rw [wF, div_eq_inv_mul]
  have hF2 : ∀ i j, MemLp (wF L' S γ i j) 2 volume := fun i j => by
    rw [hFe]
    exact (eLpNorm_mul_le_of_cube hgi (memLp_symMat S i j).aestronglyMeasurable hB₀
      (hEz i j)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memLp_symMat S i j).eLpNorm_lt_top)
  have hFz : ∀ i j, ∀ x ∉ closedCube3 L', wF L' S γ i j x = 0 := fun i j x hx => by
    simp [wF, hEz i j x hx]
  obtain ⟨r, hr2, hrz, hTG⟩ := exists_gauge_split hF2 hFz hG
  set T : Fin 3 → Fin 3 → R3 → ℝ := fun i j x => wF L' S γ i j x - if i = j then r x else 0
    with hT
  have hT2 : ∀ i j, MemLp (T i j) 2 volume := fun i j => by
    by_cases hij : i = j
    · simp only [hT, hij, ite_true]; exact (hF2 j j).sub hr2
    · simp only [hT, hij, ite_false, sub_zero]; exact hF2 i j
  have hTz : ∀ i j, ∀ x ∉ closedCube3 L', T i j x = 0 := fun i j x hx => by
    simp [hT, hFz i j x hx, hrz x hx]
  obtain ⟨s, V, W, hsL, hV, hVz, hW2, hW, hVT⟩ := exists_potential_seq hL' hT2 hTz hTG
  -- the coefficients
  set g : Fin 3 → R3 → ℝ := fun k x => 2 * γ x * fderiv ℝ γ x 𝐞(k) with hg
  have hgc : ∀ k, Continuous (g k) := fun k => (continuous_const.mul hcγ).mul
    ((hγ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨B₁, -, hB₁⟩ := exists_bound_cube L' (hcγ.pow 2)
  choose B₂ _ hB₂ using fun k => exists_bound_cube L' (hgc k)
  have hKm : MeasurableSet (closedCube3 L') := (isCompact_closedCube3 L').measurableSet
  set f : R3 → ℝ := (closedCube3 L').indicator fun x => γ x ^ 2 * r x + ∑ k, g k x * W k x
    with hf
  have hWi : ∀ k, MemLp ((closedCube3 L').indicator (W k)) 2 volume := fun k =>
    (hW2 k).indicator hKm.nullMeasurableSet
  have hf2 : MemLp f 2 volume := by
    have e : f = fun x => γ x ^ 2 * r x + ∑ k, g k x * (closedCube3 L').indicator (W k) x := by
      funext x
      by_cases hx : x ∈ closedCube3 L'
      · simp only [hf, indicator_of_mem hx]
      · simp [hf, indicator_of_notMem hx, hrz x hx]
    rw [e]
    refine MemLp.add ?_ (memLp_finsetSum _ fun k _ => ?_)
    · exact (eLpNorm_mul_le_of_cube (hcγ.pow 2) hr2.aestronglyMeasurable hB₁ hrz).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr2.eLpNorm_lt_top)
    · exact (eLpNorm_mul_le_of_cube (hgc k) (hWi k).aestronglyMeasurable (hB₂ k)
        fun x hx => indicator_of_notMem hx _).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hWi k).eLpNorm_lt_top)
  refine ⟨f, hf2, fun x hx => indicator_of_notMem hx _, ?_⟩
  have hfm : ∀ i j, AEStronglyMeasurable (fun x => (f x • (1 : M3)) i j) (μBox3 L') := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hf2.aestronglyMeasurable.restrict.mul_const _
  have hFs : MemLp (fun x => toE9 (f x • (1 : M3))) 2 (μBox3 L') := by
    refine (eLpNorm_toE9_le_sum hfm).trans_lt (ENNReal.sum_lt_top.2 fun p _ => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((hf2.restrict _).mul_const _).eLpNorm_lt_top
  refine ⟨S - hFs.toLp _, ?_, by simpa using hFs.coeFn_toLp⟩
  have hGf := fun n => isGaugeField_vec (hV n) (hsL n) (hVz n)
  have hmem : ∀ n, MemLp (fun x => toE9 (gaugeDir (vec (V n)) (fun x => (γ x) ^ 2 • (1 : M3)) x)) 2
      (μBox3 L') := fun n => memLp_toE9_gaugeDir (hGf n) hA
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop)
    (f := fun n => (hmem n).toLp _) ?_ (Eventually.of_forall fun n =>
      Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨vec (V n), _, hGf n, (hmem n).coeFn_toLp⟩))
  -- the error
  set D : ℕ → R3 → M3 := fun n x => Matrix.of fun i j =>
    γ x ^ 2 * (T i j x - phi (V n) i j x) + if i = j then ∑ k, g k x * (V n k x - W k x) else 0
    with hD
  have hDm1 : ∀ n i j, AEStronglyMeasurable (fun x => T i j x - phi (V n) i j x) (μBox3 L') :=
    fun n i j => (hT2 i j).aestronglyMeasurable.restrict.sub
      (continuous_phi (fun i => (hV n i).of_le (by norm_num)) i j).aestronglyMeasurable
  have hDm2 : ∀ n k, AEStronglyMeasurable (fun x => V n k x - W k x) (μBox3 L') := fun n k =>
    (hV n k).continuous.aestronglyMeasurable.sub (hW2 k).aestronglyMeasurable.restrict
  have hDm3 : ∀ n, AEStronglyMeasurable (fun x => ∑ k, g k x * (V n k x - W k x)) (μBox3 L') :=
    fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hgc k).aestronglyMeasurable.mul (hDm2 n k)
  have hDm : ∀ n i j, AEStronglyMeasurable (fun x => D n x i j) (μBox3 L') := fun n i j => by
    simp only [hD, Matrix.of_apply]
    refine ((hcγ.pow 2).aestronglyMeasurable.mul (hDm1 n i j)).add ?_
    split_ifs
    · exact hDm3 n
    · exact aestronglyMeasurable_const
  have hcoe : ∀ n, ((S - hFs.toLp _ - (hmem n).toLp _ : L2M L') : R3 → E9) =ᵐ[μBox3 L']
      fun x => toE9 (D n x) := fun n => by
    filter_upwards [Lp.coeFn_sub (S - hFs.toLp _) ((hmem n).toLp _), Lp.coeFn_sub S (hFs.toLp _),
      (hmem n).coeFn_toLp, hFs.coeFn_toLp, coeFn_ae_eq_symMat hsym,
      ae_restrict_mem (measurableSet_boxSetND b3 L')] with x h1 h2 h3 h4 h5 hx
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
    ext ⟨i, j⟩
    have hx' := hbox hx
    have hγ0 : γ x ^ 2 ≠ 0 := pow_ne_zero 2 (hpos x).ne'
    have hent : symMat L' S x i j = γ x ^ 2 * wF L' S γ i j x := by
      rw [wF, mul_div_cancel₀ _ hγ0]; rfl
    simp only [PiLp.sub_apply, toE9_apply, gaugeDir_iso hγ (hV n), hD, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hf, indicator_of_mem hx', hent, hT, hg]
    by_cases hij : i = j
    · simp only [hij, ite_true, Fin.sum_univ_three]; ring
    · simp only [hij, ite_false]; ring
  have hbd : ∀ n, eLpNorm (fun x => toE9 (D n x)) 2 (μBox3 L') ≤ ∑ p : Fin 3 × Fin 3,
      (ENNReal.ofReal B₁ * eLpNorm (fun x => T p.1 p.2 x - phi (V n) p.1 p.2 x) 2 (μBox3 L') +
        ∑ k, ENNReal.ofReal (B₂ k) * eLpNorm (V n k - W k) 2 volume) := fun n => by
    refine (eLpNorm_toE9_le_sum (hDm n)).trans (Finset.sum_le_sum fun p _ => ?_)
    have e : (fun x => D n x p.1 p.2) = (fun x => γ x ^ 2 * (T p.1 p.2 x - phi (V n) p.1 p.2 x)) +
        fun x => if p.1 = p.2 then ∑ k, g k x * (V n k x - W k x) else 0 := rfl
    rw [e]
    refine (eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hcγ.pow 2).aestronglyMeasurable.mul (hDm1 n _ _)) ?_ 2
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L')] with x hx
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB₁ x (hbox hx)) (norm_nonneg _)
    · split_ifs
      · rw [← Finset.sum_fn]
        refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := V n k - W k)
          ((hgc k).aestronglyMeasurable.mul (hDm2 n k)) ?_ 2).trans
          (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
        filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L')] with x hx
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB₂ k x (hbox hx)) (norm_nonneg _)
      · simp
  have hlim : Tendsto (fun n => ∑ p : Fin 3 × Fin 3,
      (ENNReal.ofReal B₁ * eLpNorm (fun x => T p.1 p.2 x - phi (V n) p.1 p.2 x) 2 (μBox3 L') +
        ∑ k, ENNReal.ofReal (B₂ k) * eLpNorm (V n k - W k) 2 volume)) atTop (𝓝 0) := by
    have hm : ∀ {u : ℕ → ℝ≥0∞} (B : ℝ), Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => ENNReal.ofReal B * u n) atTop (𝓝 0) := fun B hu => by
      simpa using ENNReal.Tendsto.const_mul hu (Or.inr ENNReal.ofReal_ne_top)
    have h1 : ∀ p : Fin 3 × Fin 3, Tendsto (fun n => ENNReal.ofReal B₁ *
        eLpNorm (fun x => T p.1 p.2 x - phi (V n) p.1 p.2 x) 2 (μBox3 L') +
        ∑ k, ENNReal.ofReal (B₂ k) * eLpNorm (V n k - W k) 2 volume) atTop (𝓝 0) := fun p => by
      have h2 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => hm (B₂ k) (hW k)
      simpa using (hm B₁ (hVT p.1 p.2)).add h2
    simpa using tendsto_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) => h1 p
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  refine le_trans (le_of_eq ?_) (hbd n)
  rw [eLpNorm_sub_comm, ← eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_congr_ae (hcoe n)]

end MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D
