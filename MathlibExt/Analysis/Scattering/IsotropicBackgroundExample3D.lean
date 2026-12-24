/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D

/-!
# Nonconstant backgrounds satisfying the small-defect hypotheses (`AH79B` rung 5)

`exists_nonconstant_background`: for every `ε > 0` there is a nonconstant `γ` that meets every
hypothesis of `smallFourierDefect_isotropic`, with `γ² · 1` uniformly elliptic and Lipschitz. It is
`γ = cosh(a x₀)` near the cube, cut off to `1` far away, so `Δγ = a² γ` on the cube and the
potential is the constant `a²`. `exists_nonconstant_smallFourierDefect` combines the two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D

/-! ## A constant potential as a lattice series -/

/-- The coefficients of the constant `s`. -/
def dq (s : ℝ) : K3 → ℂ := Pi.single 0 (s : ℂ)

theorem ser_dq (θ s : ℝ) (x : R3) : ser θ 0 (dq s) x = s := by
  have h0 : lat (0 : K3) 0 = 0 := by ext i; simp
  rw [ser, tsum_eq_single 0 fun k hk => by rw [dq, Pi.single_eq_of_ne hk, zero_mul]]
  rw [dq, Pi.single_eq_same, h0, ex_zero, mul_one]

theorem wn_dq {s : ℝ} (hs : 0 ≤ s) : wn (dq s) = ENNReal.ofReal s := by
  rw [wn, tsum_eq_single 0 fun k hk => by rw [dq, Pi.single_eq_of_ne hk]; simp]
  rw [dq, Pi.single_eq_same, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs]
  simp [wt]

/-! ## The profile -/

/-- `x ↦ cosh(a x₀)`. -/
def prof (a : ℝ) (x : R3) : ℝ := Real.cosh (a * x 0)

theorem contDiff_prof (a : ℝ) : ContDiff ℝ 2 (prof a) :=
  Real.contDiff_cosh.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)

theorem hasFDerivAt_lin (a : ℝ) (x : R3) :
    HasFDerivAt (fun y : R3 => a * y 0) (a • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)) x :=
  (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul a

theorem fderiv_prof (a : ℝ) (x : R3) (i : Fin 3) :
    fderiv ℝ (prof a) x 𝐞(i) = Real.sinh (a * x 0) * (a * 𝐞(i) 0) := by
  have h := ((Real.hasDerivAt_cosh (a * x 0)).comp_hasFDerivAt x (hasFDerivAt_lin a x)).fderiv
  exact (congrArg (fun T : R3 →L[ℝ] ℝ => T 𝐞(i)) h).trans (by simp)

theorem laplace_prof (a : ℝ) (x : R3) :
    ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (prof a) y 𝐞(i)) x 𝐞(i) = a ^ 2 * prof a x := by
  have h : ∀ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (prof a) y 𝐞(i)) x 𝐞(i) =
      (a * 𝐞(i) 0) * (Real.cosh (a * x 0) * (a * 𝐞(i) 0)) := fun i => by
    simp only [fderiv_prof]
    have h := (((Real.hasDerivAt_sinh (a * x 0)).comp_hasFDerivAt x
      (hasFDerivAt_lin a x)).mul_const (a * 𝐞(i) 0)).fderiv
    exact (congrArg (fun T : R3 →L[ℝ] ℝ => T 𝐞(i)) h).trans (by
      simp only [smul_apply, smul_eq_mul]
      rfl)
  simp only [h, Fin.sum_univ_three, prof]
  simp
  ring

/-- A small frequency makes the profile `C¹`-close to `1`. -/
theorem exists_freq {L ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ^ 2 ≤ ε ∧ Real.cosh (a * L) - 1 ≤ ε ∧ Real.sinh (a * L) * a ≤ ε := by
  have h1 : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => a ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun a : ℝ => Real.cosh (a * L) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => Real.cosh (a * L) - 1 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun a : ℝ => Real.sinh (a * L) * a) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => Real.sinh (a * L) * a := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha0, ha1, ha2, ha3⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((h1.eventually_lt_const hε).and
        ((h2.eventually_lt_const hε).and (h3.eventually_lt_const hε)))).exists
  exact ⟨a, ha0, ha1.le, ha2.le, ha3.le⟩

theorem isAnisoElliptic_sq {γ : R3 → ℝ} {M : ℝ} (h1 : ∀ x, 1 ≤ γ x) (h2 : ∀ x, γ x ≤ M) :
    IsAnisoElliptic 1 (M ^ 2) fun x => (γ x) ^ 2 • (1 : M3) := by
  refine fun x => ⟨by simp [Matrix.IsSymm], fun v => ?_⟩
  have e : dotProduct v (((γ x) ^ 2 • (1 : M3)).mulVec v) = γ x ^ 2 * ∑ i : Fin 3, v i ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx := h1 x
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (one_le_pow₀ hx) hs,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (h2 x) 2) hs⟩

/-- If `γ - 1` is `C¹` with compact support, then `γ² · 1` is Lipschitz. -/
theorem exists_lipschitz_sq {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∃ K : ℝ≥0, ∀ i j, LipschitzWith K fun x => ((1 + u x) ^ 2 • (1 : M3)) i j := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
    (f := fun x => u x * (2 + u x)) hc.mul_right (hu.mul (contDiff_const.add hu)) one_ne_zero
  refine ⟨K, fun i j => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  rw [Real.dist_eq] at h ⊢
  have e : ((1 + u x) ^ 2 • (1 : M3)) i j - ((1 + u y) ^ 2 • (1 : M3)) i j =
      (u x * (2 + u x) - u y * (2 + u y)) * (1 : M3) i j := by
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hone : |(1 : M3) i j| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [e, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hone).trans h

/-! ## The background -/

/-- **Nonconstant backgrounds exist at every scale.** -/
theorem exists_nonconstant_background {L' L θ ε : ℝ} (hL' : 0 < L') (hL'L : L' < L) (hε : 0 < ε) :
    ∃ γ : R3 → ℝ, ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
      (∃ C : ℝ, IsAnisoElliptic 1 C fun x => (γ x) ^ 2 • (1 : M3)) ∧
      (∃ K : ℝ≥0, ∀ i j, LipschitzWith K fun x => ((γ x) ^ 2 • (1 : M3)) i j) ∧
      (∀ x ∈ closedCube3 L', |γ x - 1| ≤ ε) ∧
      (∀ x ∈ closedCube3 L', ∀ i, |fderiv ℝ γ x 𝐞(i)| ≤ ε) ∧
      (∃ q : K3 → ℂ, wn q ≤ ENNReal.ofReal ε ∧ ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
        ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
          γ x * ser θ 0 q x) ∧
      ∃ x ∈ closedCube3 L', ∃ y ∈ closedCube3 L', γ x ≠ γ y := by
  have hL : 0 < L := hL'.trans hL'L
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := exists_freq (L := L) hε
  let φ : ContDiffBump (0 : R3) := ⟨2 * L, 3 * L, by linarith, by linarith⟩
  set u : R3 → ℝ := fun x => φ x * (prof a x - 1) with hu
  have cu : ContDiff ℝ 2 u := φ.contDiff.mul ((contDiff_prof a).sub contDiff_const)
  have hp1 : ∀ x, 1 ≤ prof a x := fun x => Real.one_le_cosh _
  have hu0 : ∀ x, 0 ≤ u x := fun x => mul_nonneg φ.nonneg (by linarith [hp1 x])
  have hus : HasCompactSupport u := φ.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := hus.exists_bound_of_continuous cu.continuous
  -- the cube lies in the ball where the cutoff is `1`
  have hball : ∀ x : R3, (∀ i, |x i| ≤ L / 2) → x ∈ Metric.ball (0 : R3) (2 * L) := fun x hx => by
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h : ∀ i, ‖x i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    nlinarith [h 0, h 1, h 2]
  have heq : ∀ x ∈ Metric.ball (0 : R3) (2 * L), 1 + u x = prof a x := fun x hx => by
    have : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [hu, this]; ring
  have hev : ∀ x ∈ Metric.ball (0 : R3) (2 * L), (fun y => 1 + u y) =ᶠ[𝓝 x] prof a := fun x hx =>
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) heq
  have hd : ∀ x ∈ Metric.ball (0 : R3) (2 * L),
      fderiv ℝ (fun y => 1 + u y) x = fderiv ℝ (prof a) x := fun x hx => (hev x hx).fderiv_eq
  have hcube : ∀ x ∈ closedCube3 L', ∀ i, |x i| ≤ L / 2 := fun x hx i => by
    have := hx i
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hax : ∀ x ∈ closedCube3 L', |a * x 0| ≤ |a * L| := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left ((hcube x hx 0).trans (by linarith)) (abs_nonneg _)
  refine ⟨fun x => 1 + u x, contDiff_const.add cu, fun x => by linarith [hu0 x],
    ⟨(1 + M) ^ 2, isAnisoElliptic_sq (fun x => by linarith [hu0 x]) fun x => ?_⟩,
    exists_lipschitz_sq (cu.of_le (by norm_num)) hus, fun x hx => ?_,
    fun x hx i => ?_, ⟨dq (a ^ 2), ?_, fun x hx => ?_⟩, 0, ?_, (L' / 2) • 𝐞(0), ?_, ?_⟩
  · have := (Real.le_norm_self _).trans (hM x)
    linarith
  · change |1 + u x - 1| ≤ ε
    rw [heq x (hball x (hcube x hx)), abs_of_nonneg (by linarith [hp1 x])]
    exact (sub_le_sub_right (Real.cosh_le_cosh.2 (hax x hx)) 1).trans ha2
  · rw [hd x (hball x (hcube x hx)), fderiv_prof, abs_mul, abs_mul, abs_of_pos ha]
    have h1 : |Real.sinh (a * x 0)| ≤ Real.sinh (a * L) := by
      rw [Real.abs_sinh, ← abs_of_pos (mul_pos ha hL)]
      exact Real.sinh_le_sinh.2 (hax x hx)
    have h2 : |(𝐞(i) : R3) 0| ≤ 1 := by
      have := PiLp.norm_apply_le (𝐞(i) : R3) 0
      simpa using this
    have h0 := (abs_nonneg _).trans h1
    calc |Real.sinh (a * x 0)| * (a * |(𝐞(i) : R3) 0|) ≤ Real.sinh (a * L) * (a * 1) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 ha.le) (by positivity) h0
      _ ≤ ε := by rw [mul_one]; exact ha3
  · rw [wn_dq (sq_nonneg a)]; exact ENNReal.ofReal_le_ofReal ha1
  · have hxb := hball x hx
    have h2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun z => 1 + u z) y 𝐞(i)) x =
        fderiv ℝ (fun y => fderiv ℝ (prof a) y 𝐞(i)) x := fun i =>
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxb)
        fun y hy => by simp only [hd y hy])
    simp only [h2]
    rw [laplace_prof, ser_dq, heq x hxb]
    push_cast; ring
  · intro j; simp only [PiLp.zero_apply, Set.mem_Icc]; constructor <;> linarith
  · intro j
    have h : ((L' / 2) • 𝐞(0) : R3) j = if j = 0 then L' / 2 else 0 := by
      simp
    rw [h, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  · have h0 : (0 : R3) ∈ Metric.ball (0 : R3) (2 * L) := Metric.mem_ball_self (by positivity)
    have hy : ((L' / 2) • 𝐞(0) : R3) ∈ Metric.ball (0 : R3) (2 * L) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(𝐞(0) : R3)‖ = 1 := by simp
      rw [h1, mul_one]
      linarith
    change 1 + u 0 ≠ 1 + u _
    rw [heq _ h0, heq _ hy]
    have : 1 < prof a ((L' / 2) • 𝐞(0)) := by
      rw [prof, Real.one_lt_cosh]
      simpa using ⟨ha.ne', hL'.ne'⟩
    have hz : prof a 0 = 1 := by simp [prof]
    rw [hz]; exact this.ne

/-- **The small-defect estimate at a nonconstant background.** -/
theorem exists_nonconstant_smallFourierDefect {L' L ρ : ℝ} (hL' : 0 < L') (hL'L : L' < L)
    (hL : 0 < L) (hρ : 0 < ρ) :
    ∃ (γ : R3 → ℝ) (C : ℝ) (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
      (hE : IsAnisoElliptic 1 C fun x => (γ x) ^ 2 • (1 : M3)),
      (∃ x ∈ closedCube3 L', ∃ y ∈ closedCube3 L', γ x ≠ γ y) ∧
      SmallFourierDefect L' hL one_pos hA hE ρ := by
  have hθ : 0 < 1 / L := by positivity
  have hθL : 1 / L * (L / 2) < π := by
    have : 1 / L * (L / 2) = 1 / 2 := by field_simp
    rw [this]; linarith [Real.pi_gt_three]
  obtain ⟨ε, hε, h⟩ := smallFourierDefect_isotropic hL hL'L hθ hθL hρ
  obtain ⟨γ, cγ, pγ, ⟨C, hE⟩, -, h1, h2, ⟨q, hq, hγq⟩, hne⟩ :=
    exists_nonconstant_background (θ := 1 / L) hL' hL'L hε
  have hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((cγ.of_le (by norm_num)).pow 2).mul contDiff_const
  exact ⟨γ, C, hA, hE, hne, h one_pos cγ pγ hA hE h1 h2 q hq hγq⟩

end MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D
