/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-!
# Low frequencies of a perturbation of the identity that the boundary data do not see

Second step towards local uniqueness, up to a change of coordinates, in the anisotropic Calderón
problem near a constant background. Let `H` be a bounded symmetric matrix field on `ℝ³`, supported
in the ball of radius `R`, with `div H = 0`. Suppose every exponential `e^{ζ·x}`, `ζ·ζ = 0`, has a
solution `u = e^{ζ·x} + w` of `div ((1 + H) ∇u) = 0` with `w = 0` off that ball
(`HasExpSolutions`). This is what equal boundary data for `1 + H` and `1` should give. Then

  `|∫ H_ij e^{iκ·x}| ≤ 33 C (1 + |κ|) ∫ |H|²`  as long as  `2 C (1 + |κ|) sup |H| ≤ 1`,

with `C = 2R + 4 + e^{2R}`. The bound is quadratic in `H`.

## Route

For `κ ≠ 0` take a frame `a, c, e` with `e = κ / |κ|`, and `ζ = |κ| (a / √2 + i (±c + e) / 2)`. Then
`η = iκ - ζ` is again null, and testing the equation with `e^{η·x}` gives
`η·Ĥ(κ)ζ = - ∫ e^{η·x} η·H∇w`, which is quadratic by the error estimate. Since `Ĥ(κ) e = 0`, the
four choices of frame (`±c`, and `a`, `c` exchanged) determine `Ĥ(κ)`. At each `κ` one
`ζ` with `|ζ| = |κ|` is used; no limit `|ζ| → ∞` is taken.

## Main results

* `linear_estimate_all`: the linear estimate of `NearConstantCorrector3D` for every `τ ≥ 0`.
* `pairing_identity`: the identity above.
* `fourier_quadratic`: the quadratic bound.

The scheme is that of Lin (arXiv:2609.17261); no novelty is claimed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantFourier3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The linear estimate for every size of the frequency -/

theorem nullVec_zero (b : OrthonormalBasis (Fin 3) ℝ R3) : nullVec b 0 = 0 := by
  funext j; simp [nullVec, cvec]

theorem norm_ew_nullVec (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) (x : R3) :
    ‖ew (nullVec b τ) x‖ = Real.exp (-(τ * ⟪b 0, x⟫)) := by
  rw [ew, Complex.norm_exp]
  congr 1
  simp [nullVec, cvec, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The energy estimate: `ζ = 0`. -/
theorem linear_estimate_zero (b : OrthonormalBasis (Fin 3) ℝ R3) {R : ℝ} (hR : 0 ≤ R)
    {w : R3 → ℂ} {g W : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (hW : ∀ i, MemLp (W i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0)
    (hgrad : IsWeakGrad w g) (hdiv : IsWeakDivFree fun i x => g i x + W i x) :
    ∑ i, ∫ x, ‖g i x‖ ^ 2 ≤ ∑ i, ∫ x, ‖W i x‖ ^ 2 := by
  have h := linear_estimate_of_symbol b (τ := 0) (K := 1) hR (fun n => ?_) hg hW hws hgs hWs
    hgrad hdiv
  · have h1 : ∀ x, ew (nullVec b 0) x = 1 := fun x => by rw [nullVec_zero]; simp [ew]
    simpa only [h1, mul_one, one_pow, one_mul] using h
  · rw [modeVec, sum_norm_sq_cvec, sum_sq_cvec, one_mul]
    simp only [zero_smul, inner_zero_left, norm_zero, mul_zero, ofReal_zero, zero_mul, add_zero]
    rw [norm_real, Real.norm_eq_abs]
    norm_num

/-- `C = 2R + 4 + e^{2R}`. -/
def constC (R : ℝ) : ℝ := 2 * R + 4 + Real.exp (2 * R)

theorem constC_pos {R : ℝ} (hR : 0 ≤ R) : 0 < constC R := by unfold constC; positivity

/-- **Linear estimate for every `τ ≥ 0`**: `‖e^{-ζ·x} ∇w‖ ≤ C (1 + τ) ‖e^{-ζ·x} W‖`. -/
theorem linear_estimate_all (b : OrthonormalBasis (Fin 3) ℝ R3) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 ≤ τ)
    {w : R3 → ℂ} {g W : Fin 3 → R3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (hW : ∀ i, MemLp (W i) 2)
    (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0)
    (hWs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → W i x = 0)
    (hgrad : IsWeakGrad w g) (hdiv : IsWeakDivFree fun i x => g i x + W i x) :
    ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
      (constC R * (1 + τ)) ^ 2 * ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 := by
  have hW0 : 0 ≤ ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have he0 := Real.exp_pos (2 * R)
  rcases le_total 1 τ with h1 | h1
  · refine (linear_estimate b hR h1 hg hW hws hgs hWs hgrad hdiv).trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hW0
    refine mul_le_mul ?_ (by linarith) hτ (constC_pos hR).le
    unfold constC; linarith
  · -- the weight lies between `e^{-R}` and `e^{R}` on the ball
    have hip : ∀ x ∈ Metric.closedBall (0 : R3) R, |τ * ⟪b 0, x⟫| ≤ R := fun x hx => by
      have h2 : |⟪b 0, x⟫| ≤ R := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1, one_mul]; simpa using hx
      rw [abs_mul, abs_of_nonneg hτ]
      nlinarith [abs_nonneg ⟪b 0, x⟫]
    have hA : ∀ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2 ≤
        Real.exp (2 * R) * ∫ x, ‖g i x‖ ^ 2 := fun i => by
      rw [← integral_const_mul]
      refine integral_mono (memLp_mul_ew (hg i) (hgs i) _).norm.integrable_sq
        ((hg i).norm.integrable_sq.const_mul _) fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [norm_mul, mul_pow, norm_ew_nullVec, ← Real.exp_nat_mul]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        push_cast
        linarith [(abs_le.1 (hip x hx)).1]
      · simp [hgs i x hx]
    have hB : ∀ i, ∫ x, ‖W i x‖ ^ 2 ≤
        Real.exp (2 * R) * ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 := fun i => by
      rw [← integral_const_mul]
      refine integral_mono (hW i).norm.integrable_sq
        ((memLp_mul_ew (hW i) (hWs i) _).norm.integrable_sq.const_mul _) fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [norm_mul, mul_pow, norm_ew_nullVec, ← Real.exp_nat_mul]
        rw [mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
        push_cast
        linarith [(abs_le.1 (hip x hx)).2]
      · simp [hWs i x hx]
    have h3 := linear_estimate_zero b hR hg hW hws hgs hWs hgrad hdiv
    calc ∑ i, ∫ x, ‖g i x * ew (nullVec b τ) x‖ ^ 2
        ≤ Real.exp (2 * R) * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hA i
      _ ≤ Real.exp (2 * R) * ∑ i, ∫ x, ‖W i x‖ ^ 2 := by gcongr
      _ ≤ Real.exp (2 * R) * (Real.exp (2 * R) * ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2) := by
          rw [Finset.mul_sum (a := Real.exp (2 * R)) (f := fun i =>
            ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2)]
          gcongr with i
          exact hB i
      _ = Real.exp (2 * R) ^ 2 * ∑ i, ∫ x, ‖W i x * ew (nullVec b τ) x‖ ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          have : Real.exp (2 * R) ≤ constC R := by unfold constC; linarith
          nlinarith [constC_pos hR]

/-! ### The pairing identity -/

/-- For every null `ζ = τ (b₀ + i b₁)`, `τ > 0`, the equation `div ((1 + H) ∇u) = 0` has a weak
solution `u = e^{ζ·x} + w` on `ℝ³` with `∇w ∈ L²` and `w = 0` off the ball of radius `R`. -/
def HasExpSolutions (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) : Prop :=
  ∀ (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ), 0 < τ → ∃ (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ),
    (∀ i, MemLp (g i) 2) ∧ (∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0) ∧
    (∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) ∧ IsWeakGrad w g ∧
    IsWeakDivFree fun i x => ∑ j, ((1 + H x) i j : ℂ) *
      (nullVec b τ j * (ew (nullVec b τ) x)⁻¹ + g j x)

/-- `H = 0` has the exponentials themselves as solutions, so `HasExpSolutions` can be satisfied. -/
theorem hasExpSolutions_zero (R : ℝ) : HasExpSolutions (fun _ => 0) R := by
  intro b τ _
  refine ⟨0, fun _ => 0, fun _ => MemLp.zero, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro φ _ _ i; simp
  · have h : (fun i x => ∑ j, ((1 + (0 : Matrix (Fin 3) (Fin 3) ℝ)) i j : ℂ) *
        (nullVec b τ j * (ew (nullVec b τ) x)⁻¹ + (0 : R3 → ℂ) x)) =
        fun i x => nullVec b τ i * (ew (nullVec b τ) x)⁻¹ := by
      funext i x
      simp [Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ)]
    simpa only [h] using isWeakDivFree_exp (sum_sq_nullVec b τ)

/-- `Ĥ(κ) = ∫ H e^{iκ·x}`, entry by entry. -/
def hatH (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ∫ x, (H x i j : ℂ) * ew (cvec 0 (-κ)) x

theorem norm_ew_imag (κ : R3) (x : R3) : ‖ew (cvec 0 κ) x‖ = 1 := by
  rw [ew, Complex.norm_exp]
  simp [cvec, Fin.sum_univ_three]

section Pairing

variable {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hHm : ∀ i j, Measurable fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
  (hδ : 0 ≤ δ)

include hHm hHs hHb hδ

omit hδ in
theorem memLp_entry (i j : Fin 3) : MemLp (fun x => (H x i j : ℂ)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_ofReal.comp (hHm i j)).aestronglyMeasurable).2 ?_
  refine (integrable_frobSq hHm hHs hHb).mono'
    ((measurable_ofReal.comp (hHm i j)).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  exact (Finset.single_le_sum (f := fun j => H x i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, H x i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

omit hHm hHs hHb hδ in
/-- An `L²` function supported in a ball is integrable against any `e^{-z·x}`. -/
theorem integrable_mul_ew {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) (z : Fin 3 → ℂ) :
    Integrable fun x => f x * ew z x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : R3) R)
    fun x hx => ?_).1 ?_
  · by_contra h; exact hx (by simp [hfs x h])
  · have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
      isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume)).ne
    exact ((memLp_mul_ew hf hfs z).restrict _).integrable (by norm_num)

/-- **Pairing identity.** With `u = e^{ζ·x} + w` as above, `η` null and `ζ + η = iκ`,
`η·Ĥ(κ)ζ = - ∫ e^{η·x} η·H∇w`. -/
theorem pairing_identity {ζ η : Fin 3 → ℂ} {κ : R3} (hη : ∑ j, η j ^ 2 = 0)
    (hsum : ∀ j, ζ j + η j = (κ j : ℂ) * I) {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg : ∀ i, MemLp (g i) 2) (hws : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0)
    (hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → g i x = 0) (hgrad : IsWeakGrad w g)
    (hdiv : IsWeakDivFree fun i x => g i x + flux H ζ g i x) :
    ∑ i, ∑ j, η i * hatH H κ i j * ζ j =
      -∫ x, ∑ i, ∑ j, η i * ((H x i j : ℂ) * (g j x * ew (-η) x)) := by
  have hfs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → flux H ζ g i x = 0 := fun i x hx => by
    simp [flux, hHs x hx]
  have hfl := memLp_flux hHm hHs hHb hδ ζ hg
  have hHgs : ∀ i j x, x ∉ Metric.closedBall (0 : R3) R → (H x i j : ℂ) * g j x = 0 :=
    fun i j x hx => by simp [hgs j x hx]
  have hHg : ∀ i j, Integrable fun x => (H x i j : ℂ) * (g j x * ew (-η) x) := fun i j =>
    (memLp_entry hHm hHs hHb i j).integrable_mul (memLp_mul_ew (hg j) (hgs j) (-η))
  have hHe : ∀ i j, Integrable fun x => (H x i j : ℂ) * ew (cvec 0 (-κ)) x := fun i j =>
    integrable_mul_ew (R := R) (memLp_entry hHm hHs hHb i j) (fun x hx => by simp [hHs x hx]) _
  have hd := coeff_div (R := R) hdiv (fun i x hx => by simp [hgs i x hx, hfs i x hx]) (-η)
  have hew : ∀ x, (ew ζ x)⁻¹ * ew (-η) x = ew (cvec 0 (-κ)) x := fun x => by
    rw [ew, ew, ew, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    rw [neg_neg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hsum j
    simp only [Pi.neg_apply, cvec, PiLp.zero_apply, PiLp.neg_apply, ofReal_zero, ofReal_neg]
    linear_combination (x j : ℂ) * this
  have h1 : ∀ i, ∫ x, (g i x + flux H ζ g i x) * ew (-η) x =
      -η i * (∫ x, w x * ew (-η) x) + ((∑ j, hatH H κ i j * ζ j) +
        ∫ x, ∑ j, (H x i j : ℂ) * (g j x * ew (-η) x)) := fun i => by
    simp only [add_mul]
    rw [integral_add (integrable_mul_ew (hg i) (hgs i) _) (integrable_mul_ew (hfl i) (hfs i) _),
      coeff_grad hgrad hws hgs]
    congr 1
    have h2 : ∀ x, flux H ζ g i x * ew (-η) x =
        (∑ j, (H x i j : ℂ) * ew (cvec 0 (-κ)) x * ζ j) +
          ∑ j, (H x i j : ℂ) * (g j x * ew (-η) x) := fun x => by
      rw [flux, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hew x]; ring
    simp only [h2]
    rw [integral_add (integrable_finsetSum _ fun j _ => (hHe i j).mul_const _)
      (integrable_finsetSum _ fun j _ => hHg i j),
      integral_finsetSum _ fun j _ => (hHe i j).mul_const _]
    simp only [integral_mul_const, hatH, Matrix.of_apply]
  have h3 : ∫ x, ∑ i, ∑ j, η i * ((H x i j : ℂ) * (g j x * ew (-η) x)) =
      ∑ i, η i * ∫ x, ∑ j, (H x i j : ℂ) * (g j x * ew (-η) x) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHg i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    simp only [Finset.mul_sum]
  rw [h3]
  simp only [h1, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_add,
    Finset.sum_add_distrib] at hd
  have h4 : ∑ i, η i * -(η i * ∫ x, w x * ew (-η) x) = 0 := by
    have : ∑ i, η i * -(η i * ∫ x, w x * ew (-η) x) =
        -((∑ i, η i ^ 2) * ∫ x, w x * ew (-η) x) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hη]; simp
  rw [h4] at hd
  have hd' : ∑ i, η i * ∑ j, hatH H κ i j * ζ j =
      -∑ i, η i * ∫ x, ∑ j, (H x i j : ℂ) * (g j x * ew (-η) x) := by
    linear_combination -hd
  rw [← hd']
  simp only [Finset.mul_sum, mul_assoc]

omit hHm hHb hδ in
/-- `div H = 0` gives `Ĥ(κ)ᵀ κ = 0`. -/
theorem hatH_div (hdivH : ∀ j, IsWeakDivFree fun i x => (H x i j : ℂ)) (κ : R3) (j : Fin 3) :
    ∑ i, (κ i : ℂ) * hatH H κ i j = 0 := by
  have h := coeff_div (R := R) (hdivH j) (fun i x hx => by simp [hHs x hx]) (cvec 0 (-κ))
  have h2 : ∑ i, cvec 0 (-κ) i * ∫ x, (H x i j : ℂ) * ew (cvec 0 (-κ)) x =
      -I * ∑ i, (κ i : ℂ) * hatH H κ i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cvec, hatH, Matrix.of_apply, PiLp.zero_apply, PiLp.neg_apply, ofReal_zero,
      ofReal_neg]
    ring
  rw [h2] at h
  simpa using h

/-- **Quadratic bound for one pair.** For `ζ = τ (b₀ + i b₁)` and `ζ + η = iκ` with `η` null,
`|η·Ĥ(κ)ζ| ≤ 3√2 C (1 + τ) τ² ∫ |H|²`. -/
theorem pairing_bound (hR : 0 ≤ R) (hsol : HasExpSolutions H R)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {τ m : ℝ} (hτ : 0 < τ)
    (hsmall : 2 * (constC R * (1 + τ)) * δ ≤ 1) {κ : R3}
    (hnull : ∑ j, ((κ j : ℂ) * I - nullVec b τ j) ^ 2 = 0)
    (hm : 0 ≤ m) (hηm : ∑ j, ‖(κ j : ℂ) * I - nullVec b τ j‖ ^ 2 = m ^ 2) :
    ‖∑ i, ∑ j, ((κ i : ℂ) * I - nullVec b τ i) * hatH H κ i j * nullVec b τ j‖ ≤
      3 * m * (constC R * (1 + τ)) * τ * ∫ x, frobSq (H x) := by
  obtain ⟨w, g, hg, hws, hgs, hgrad, heq⟩ := hsol b τ hτ
  set z := nullVec b τ
  set η : Fin 3 → ℂ := fun j => (κ j : ℂ) * I - z j
  set K := constC R * (1 + τ)
  have hK : 0 < K := mul_pos (constC_pos hR) (by linarith)
  have hdiv := isWeakDivFree_of_solution b hHm hHs hHb hδ hg heq
  have hG := absorb_estimate b hK.le hHm hHs hHb hδ hsmall hg hgs
    (linear_estimate_all b hR hτ.le hg (memLp_flux hHm hHs hHb hδ _ hg) hws hgs
      (fun i x hx => by simp [flux, hHs x hx]) hgrad hdiv)
  rw [pairing_identity hHm hHs hHb hδ (η := η) (ζ := z) hnull (fun j => by simp [η]) hg hws hgs
    hgrad hdiv, norm_neg]
  have hwt : ∀ x, ‖ew (-η) x‖ = ‖ew z x‖ := fun x => by
    have : ew (-η) x = ew z x * ew (cvec 0 (-κ)) x := by
      rw [ew, ew, ew, ← Complex.exp_add]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [η, Pi.neg_apply, cvec, PiLp.zero_apply, PiLp.neg_apply, ofReal_zero, ofReal_neg]
      ring
    rw [this, norm_mul, norm_ew_imag, mul_one]
  set F := fun x => frobSq (H x)
  set G := fun x => ∑ i, ‖g i x * ew z x‖ ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by simp only [F, frobSq]; positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [G]; positivity
  have hDi : ∀ i, Integrable fun x => ‖g i x * ew z x‖ ^ 2 := fun i =>
    (memLp_mul_ew (hg i) (hgs i) z).norm.integrable_sq
  have hFi : Integrable F := integrable_frobSq hHm hHs hHb
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => hDi i
  set t := 3 * K * τ
  have ht : 0 < t := by positivity
  have hpt : ∀ x, ‖∑ i, ∑ j, η i * ((H x i j : ℂ) * (g j x * ew (-η) x))‖ ≤
      m / 2 * (t * F x + t⁻¹ * G x) := fun x => by
    have hrow : ∀ i, ‖∑ j, (H x i j : ℂ) * (g j x * ew (-η) x)‖ ^ 2 ≤
        (∑ j, H x i j ^ 2) * G x := fun i => by
      calc _ ≤ (∑ j, |H x i j| * ‖g j x * ew z x‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
            exact Finset.sum_le_sum fun j _ => by
              rw [norm_mul, norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hwt]
        _ ≤ (∑ j, |H x i j| ^ 2) * ∑ j, ‖g j x * ew z x‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by simp only [sq_abs, G]
    have hsq : ‖∑ i, ∑ j, η i * ((H x i j : ℂ) * (g j x * ew (-η) x))‖ ^ 2 ≤
        m ^ 2 * (F x * G x) := by
      simp only [← Finset.mul_sum]
      calc _ ≤ (∑ i, ‖η i‖ * ‖∑ j, (H x i j : ℂ) * (g j x * ew (-η) x)‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
            exact Finset.sum_le_sum fun i _ => (norm_mul _ _).le
        _ ≤ (∑ i, ‖η i‖ ^ 2) * ∑ i, ‖∑ j, (H x i j : ℂ) * (g j x * ew (-η) x)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ m ^ 2 * (F x * G x) := by
            rw [hηm]
            gcongr
            refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
            rw [← Finset.sum_mul]; rfl
    refine le_of_sq_le_sq ?_ (by have := hF0 x; have := hG0 x; positivity)
    refine hsq.trans ?_
    have h5 : F x * G x = (t * F x) * (t⁻¹ * G x) := by field_simp
    rw [h5]
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (t * F x - t⁻¹ * G x))]
  refine (norm_integral_le_of_norm_le
    (((hFi.const_mul t).add (hGi.const_mul t⁻¹)).const_mul (m / 2))
    (Eventually.of_forall hpt)).trans ?_
  have hIG : ∫ x, G x ≤ t ^ 2 * ∫ x, F x := by
    have hIF : 0 ≤ ∫ x, F x := integral_nonneg hF0
    simp only [G]
    rw [integral_finsetSum _ fun i _ => hDi i]
    refine hG.trans ?_
    gcongr
    simp only [t]
    nlinarith [mul_pos hK hτ, sq_nonneg (K * τ)]
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hFi.const_mul t) (hGi.const_mul t⁻¹), integral_const_mul,
    integral_const_mul]
  have h6 : t⁻¹ * ∫ x, G x ≤ t * ∫ x, F x := by
    rw [inv_mul_le_iff₀ ht]; linarith
  calc _ ≤ m / 2 * (t * (∫ x, F x) + t * ∫ x, F x) := by gcongr
    _ = _ := by simp only [t, F]; ring

end Pairing

/-! ### Recovering the matrix -/

/-- Two orthogonal unit vectors start an orthonormal basis. -/
theorem exists_basis_pair {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = p ∧ b 1 = q := by
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![p, q, 0]) := by
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact hp
      · exact hq
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | exact absurd rfl hij | exact hpq | exact (real_inner_comm _ _).trans hpq
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa using hb 0 (by simp), by simpa using hb 1 (by simp)⟩

/-- A unit vector is the last vector of an orthonormal basis. -/
theorem exists_basis_last {e : R3} (he : ‖e‖ = 1) :
    ∃ f : OrthonormalBasis (Fin 3) ℝ R3, f 2 = e := by
  have ho : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => e) := by
    constructor
    · rintro ⟨i, hi⟩; exact he
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 rfl⟩

/-- The four choices of frame bound the entries of `M` in the plane orthogonal to `e`. -/
theorem abs_entries_of_frames {p q s : ℂ} {E : ℝ} (h1 : ‖p / 2 - q / 4 + I * (s / √2)‖ ≤ E)
    (h2 : ‖p / 2 - q / 4 - I * (s / √2)‖ ≤ E) (h3 : ‖q / 2 - p / 4 + I * (s / √2)‖ ≤ E)
    (h4 : ‖q / 2 - p / 4 - I * (s / √2)‖ ≤ E) : ‖p‖ ≤ 4 * E ∧ ‖q‖ ≤ 4 * E ∧ ‖s‖ ≤ 3 / 2 * E := by
  have h2' : (0 : ℝ) < √2 := by positivity
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2'.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : p = (2 / 3 : ℂ) * ((2 * (p / 2 - q / 4 + I * (s / √2)) +
        2 * (p / 2 - q / 4 - I * (s / √2))) + ((q / 2 - p / 4 + I * (s / √2)) +
        (q / 2 - p / 4 - I * (s / √2)))) := by ring
    rw [e, norm_mul]
    have := norm_add₄_le (a := 2 * (p / 2 - q / 4 + I * (s / √2)))
      (b := 2 * (p / 2 - q / 4 - I * (s / √2))) (c := q / 2 - p / 4 + I * (s / √2))
      (d := q / 2 - p / 4 - I * (s / √2))
    rw [← add_assoc]
    norm_num at this ⊢
    linarith
  · have e : q = (2 / 3 : ℂ) * ((2 * (q / 2 - p / 4 + I * (s / √2)) +
        2 * (q / 2 - p / 4 - I * (s / √2))) + ((p / 2 - q / 4 + I * (s / √2)) +
        (p / 2 - q / 4 - I * (s / √2)))) := by ring
    rw [e, norm_mul]
    have := norm_add₄_le (a := 2 * (q / 2 - p / 4 + I * (s / √2)))
      (b := 2 * (q / 2 - p / 4 - I * (s / √2))) (c := p / 2 - q / 4 + I * (s / √2))
      (d := p / 2 - q / 4 - I * (s / √2))
    rw [← add_assoc]
    norm_num at this ⊢
    linarith
  · have e : s = (√2 : ℂ) * (-I / 2) * ((p / 2 - q / 4 + I * (s / √2)) -
        (p / 2 - q / 4 - I * (s / √2))) := by
      have hst : s = (√2 : ℂ) * (s / √2) := by field_simp
      linear_combination hst + (√2 : ℂ) * (s / √2) * I_sq
    have h5 := norm_sub_le (p / 2 - q / 4 + I * (s / √2)) (p / 2 - q / 4 - I * (s / √2))
    have h6 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hE : 0 ≤ E := (norm_nonneg _).trans h1
    rw [e, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h2'.le]
    have h7 : ‖(-I / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h7]
    calc √2 * (1 / 2) * _ ≤ 3 / 2 * (1 / 2) * (2 * E) := by gcongr; linarith
      _ = _ := by ring

/-- The bilinear form `u·Mv`. -/
def bil (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : R3) : ℂ := ∑ i, ∑ j, (u i : ℂ) * M i j * (v j : ℂ)

theorem bil_comm {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) (u v : R3) :
    bil M u v = bil M v u := by
  rw [bil, bil, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring

/-- `η·Mζ` for `ζ = τ a + iρ (σ c + e)`, `η = iκ - ζ`, `κ = 2ρ e`, when `M e = 0`. -/
theorem frame_value {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) {a c e : R3}
    (he : ∀ j, ∑ i, (e i : ℂ) * M i j = 0) (τ ρ σ : ℂ) :
    ∑ i, ∑ j, (2 * ρ * e i * I - (τ * a i + ρ * (σ * c i + e i) * I)) * M i j *
        (τ * a j + ρ * (σ * c j + e j) * I) =
      -(τ ^ 2 * bil M a a + 2 * τ * ρ * σ * I * bil M a c - ρ ^ 2 * σ ^ 2 * bil M c c) := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp only [bil, Fin.sum_univ_three] at h0 h1 h2 ⊢
  rw [hs 1 0, hs 2 0, hs 2 1] at *
  linear_combination
    ((ρ * I) * (τ * a 0 + ρ * (σ * c 0 + e 0) * I) - (ρ * I) * (τ * a 0 + ρ * σ * c 0 * I)) * h0 +
    ((ρ * I) * (τ * a 1 + ρ * (σ * c 1 + e 1) * I) - (ρ * I) * (τ * a 1 + ρ * σ * c 1 * I)) * h1 +
    ((ρ * I) * (τ * a 2 + ρ * (σ * c 2 + e 2) * I) - (ρ * I) * (τ * a 2 + ρ * σ * c 2 * I)) * h2 -
    ρ ^ 2 * σ ^ 2 * (c 0 * (M 0 0 * c 0 + M 0 1 * c 1 + M 0 2 * c 2) +
      c 1 * (M 0 1 * c 0 + M 1 1 * c 1 + M 1 2 * c 2) +
      c 2 * (M 0 2 * c 0 + M 1 2 * c 1 + M 2 2 * c 2)) * I_sq

/-- A vector orthogonal to the last basis vector is the sum of its first two components. -/
theorem expand_two (f : OrthonormalBasis (Fin 3) ℝ R3) {v : Fin 3 → ℂ}
    (h : ∑ k, (f 2 k : ℂ) * v k = 0) (i : Fin 3) :
    v i = f 0 i * (∑ k, (f 0 k : ℂ) * v k) + f 1 i * ∑ k, (f 1 k : ℂ) * v k := by
  have hc : ∀ k, (f 0 i : ℂ) * f 0 k + f 1 i * f 1 k + f 2 i * f 2 k = if i = k then 1 else 0 :=
    fun k => by
      have := f.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        Fin.sum_univ_three] at this
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← ofReal_add]
      have h2 : f 0 i * f 0 k + f 1 i * f 1 k + f 2 i * f 2 k = if i = k then 1 else 0 := by
        simpa [Pi.single_apply, eq_comm] using this
      rw [h2]; split_ifs <;> simp
  have h1 : v i = ∑ k, (if i = k then 1 else 0) * v k := by simp
  rw [h1]
  simp only [← hc]
  simp only [Fin.sum_univ_three] at h ⊢
  linear_combination (f 2 i : ℂ) * h

theorem entry_expand {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i)
    (f : OrthonormalBasis (Fin 3) ℝ R3) (he : ∀ j, ∑ i, (f 2 i : ℂ) * M i j = 0) (i j : Fin 3) :
    M i j = f 0 i * f 0 j * bil M (f 0) (f 0) +
      (f 0 i * f 1 j + f 1 i * f 0 j) * bil M (f 0) (f 1) + f 1 i * f 1 j * bil M (f 1) (f 1) := by
  have hrow : ∀ u : R3, ∑ l, (f 2 l : ℂ) * (∑ k, (u k : ℂ) * M k l) = 0 := fun u => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := he k
    calc _ = (u k : ℂ) * ∑ l, (f 2 l : ℂ) * M l k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [hs k l]; ring
      _ = 0 := by rw [this, mul_zero]
  have hb : ∀ u v : R3, ∑ l, (v l : ℂ) * (∑ k, (u k : ℂ) * M k l) = bil M u v := fun u v => by
    rw [bil, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [expand_two f (v := fun i => M i j) (he j) i,
    expand_two f (v := fun l => ∑ k, (f 0 k : ℂ) * M k l) (hrow _) j,
    expand_two f (v := fun l => ∑ k, (f 1 k : ℂ) * M k l) (hrow _) j]
  simp only [hb]
  rw [bil_comm hs (f 1) (f 0)]
  ring

/-! ### The quadratic Fourier estimate -/

theorem hatH_symm {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hsym : ∀ x, (H x).IsSymm) (κ : R3)
    (i j : Fin 3) : hatH H κ i j = hatH H κ j i := by
  simp only [hatH, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [(hsym x).apply j i])

section Quadratic

variable {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hHm : ∀ i j, Measurable fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
  (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hsym : ∀ x, (H x).IsSymm)
  (hdivH : ∀ j, IsWeakDivFree fun i x => (H x i j : ℂ)) (hsol : HasExpSolutions H R)

include hHm hHs hHb hδ hR hsym hdivH hsol

/-- The estimate for one frame `a, c, e` at the frequency `κ = r e`. -/
theorem frame_bound {r : ℝ} (hr : 0 < r) (hsmall : 2 * (constC R * (1 + r)) * δ ≤ 1)
    {a c e : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (hac : ⟪a, c⟫ = 0)
    (hae : ⟪a, e⟫ = 0) (hce : ⟪c, e⟫ = 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ‖bil (hatH H (r • e)) a a / 2 - bil (hatH H (r • e)) c c / 4 +
        σ * (I * (bil (hatH H (r • e)) a c / √2))‖ ≤
      3 * (constC R * (1 + r)) * ∫ x, frobSq (H x) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h21 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hc2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hc22 : ((√2 : ℝ) : ℂ) * √2 = 2 := by rw [← ofReal_mul, h22]; norm_num
  set q : R3 := (√2)⁻¹ • (σ • c + e)
  have hsc : ‖σ • c + e‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_left, hce, hc, he, mul_one, Real.norm_eq_abs,
      sq_abs, hσ]
    norm_num
  have hsc' : ‖e - σ • c‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, hce, hc, he, mul_one,
      Real.norm_eq_abs, sq_abs, hσ]
    norm_num
  have hq : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by
      simp only [q]
      rw [norm_smul, mul_pow, hsc, norm_inv, Real.norm_of_nonneg h2.le, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg q]
  have haq : ⟪a, q⟫ = 0 := by
    simp only [q, inner_smul_right, inner_add_right, hac, hae]; ring
  obtain ⟨b, hb0, hb1⟩ := exists_basis_pair ha hq haq
  set τ := r / √2
  have hτ : 0 < τ := by positivity
  have hτr : τ ≤ r := div_le_self hr.le h21
  have hτ2 : τ ^ 2 = r ^ 2 / 2 := by simp only [τ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hcp := constC_pos hR
  have hz : ∀ j, nullVec b τ j = (τ : ℂ) * a j + ((r / 2 : ℝ) : ℂ) * (σ * c j + e j) * I := by
    intro j
    simp only [nullVec, cvec, hb0, hb1, q, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have : τ * ((√2)⁻¹ * (σ * c j + e j)) = r / 2 * (σ * c j + e j) := by
      calc τ * ((√2)⁻¹ * (σ * c j + e j)) = r / (√2 * √2) * (σ * c j + e j) := by
            simp only [τ]; ring
        _ = _ := by rw [h22]
    rw [this]; push_cast; ring
  -- `η = iκ - ζ` as a real part and an imaginary part
  have hη : ∀ j, (((r • e : R3) j : ℝ) : ℂ) * I - nullVec b τ j =
      cvec (-(τ • a)) ((r / 2) • (e - σ • c)) j := by
    intro j
    rw [hz]
    simp only [cvec, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
    push_cast; ring
  have hn1 : ‖-(τ • a)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_neg, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs, hτ2]
  have hn2 : ‖(r / 2) • (e - σ • c)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_smul, mul_pow, hsc', Real.norm_eq_abs, sq_abs]; ring
  have hin : ⟪-(τ • a), (r / 2) • (e - σ • c)⟫ = 0 := by
    simp only [inner_neg_left, inner_smul_left, inner_smul_right, inner_sub_right, hac, hae]
    simp
  have hsm : 2 * (constC R * (1 + τ)) * δ ≤ 1 := by
    refine le_trans ?_ hsmall
    gcongr
  have hP := pairing_bound hHm hHs hHb hδ hR hsol b (κ := r • e) (m := r) hτ hsm
    (by simp only [hη]; rw [sum_sq_cvec, hn1, hn2, hin]; simp) hr.le
    (by simp only [hη]; rw [sum_norm_sq_cvec, hn1, hn2]; ring)
  have hdv : ∀ j, ∑ i, (e i : ℂ) * hatH H (r • e) i j = 0 := fun j => by
    have h := hatH_div hHs hdivH (r • e) j
    simp only [PiLp.smul_apply, smul_eq_mul, ofReal_mul, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hr.ne')
  have hval := frame_value (hatH_symm hsym (r • e)) (a := a) (c := c) hdv (τ : ℂ)
    ((r / 2 : ℝ) : ℂ) (σ : ℂ)
  have heq : ∑ i, ∑ j, ((((r • e : R3) i : ℝ) : ℂ) * I - nullVec b τ i) * hatH H (r • e) i j *
      nullVec b τ j = -((r : ℂ) ^ 2 * (bil (hatH H (r • e)) a a / 2 -
        bil (hatH H (r • e)) c c / 4 + σ * (I * (bil (hatH H (r • e)) a c / √2)))) := by
    have h3 : ∀ i, (((r • e : R3) i : ℝ) : ℂ) * I = 2 * ((r / 2 : ℝ) : ℂ) * e i * I := fun i => by
      simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [hz, h3]
    rw [hval]
    have h4 : (τ : ℂ) ^ 2 = r ^ 2 / 2 := by exact_mod_cast hτ2
    have h5 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have h6 : (τ : ℂ) = r / √2 := by simp only [τ]; push_cast; rfl
    rw [h4, h5, h6]
    push_cast; field_simp; ring
  rw [heq, norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.le] at hP
  have hX : 0 ≤ ∫ x, frobSq (H x) := integral_nonneg fun x => by unfold frobSq; positivity
  refine le_of_mul_le_mul_left (hP.trans ?_) (pow_pos hr 2)
  calc 3 * r * (constC R * (1 + τ)) * τ * ∫ x, frobSq (H x)
      ≤ 3 * r * (constC R * (1 + r)) * r * ∫ x, frobSq (H x) := by gcongr
    _ = _ := by ring

/-- **Quadratic Fourier estimate.** Let `H` be a measurable symmetric matrix field on `ℝ³`,
supported in the ball of radius `R`, with `|H| ≤ δ` and `div H = 0`, such that every exponential
`e^{ζ·x}` has a solution of `div ((1 + H) ∇u) = 0` equal to it off the ball. If `κ ≠ 0` and
`2 C (1 + |κ|) δ ≤ 1`, then every entry of `Ĥ(κ) = ∫ H e^{iκ·x}` is at most
`33 C (1 + |κ|) ∫ |H|²`. -/
theorem fourier_quadratic {κ : R3} (hκ : κ ≠ 0) (hsmall : 2 * (constC R * (1 + ‖κ‖)) * δ ≤ 1)
    (i j : Fin 3) :
    ‖hatH H κ i j‖ ≤ 33 * (constC R * (1 + ‖κ‖)) * ∫ x, frobSq (H x) := by
  have hr : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  obtain ⟨f, hf⟩ := exists_basis_last (e := ‖κ‖⁻¹ • κ) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  have hκf : ‖κ‖ • f 2 = κ := by rw [hf, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have ho : ∀ k l, k ≠ l → ⟪f k, f l⟫ = 0 := fun k l h => f.orthonormal.2 h
  have h1 : ∀ k, ‖f k‖ = 1 := f.orthonormal.1
  have key := fun (a c : R3) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0)
      (hae : ⟪a, f 2⟫ = 0) (hce : ⟪c, f 2⟫ = 0) (σ : ℝ) (hσ : σ ^ 2 = 1) =>
    frame_bound hHm hHs hHb hδ hR hsym hdivH hsol hr hsmall ha hc (h1 2) hac hae hce hσ
  rw [hκf] at key
  set M := hatH H κ
  have hMs : ∀ i j, M i j = M j i := hatH_symm hsym κ
  set E := 3 * (constC R * (1 + ‖κ‖)) * ∫ x, frobSq (H x)
  have k1 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k2 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  have k3 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k4 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  rw [bil_comm hMs (f 1) (f 0)] at k3 k4
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at k1 k2 k3 k4
  obtain ⟨hp, hq, hs⟩ := abs_entries_of_frames k1 k2 k3 k4
  have hdv : ∀ j, ∑ i, (f 2 i : ℂ) * M i j = 0 := fun j => by
    have h := hatH_div hHs hdivH κ j
    have h3 : ∀ i, (κ i : ℂ) = (‖κ‖ : ℂ) * f 2 i := fun i => by
      conv_lhs => rw [← hκf]
      simp
    simp only [h3, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hr.ne')
  have hu : ∀ k l, ‖(f k l : ℂ)‖ ≤ 1 := fun k l => by
    rw [norm_real]; exact (PiLp.norm_apply_le (f k) l).trans_eq (h1 k)
  have hE : 0 ≤ E := (norm_nonneg _).trans k1
  have huu : ∀ k l m n, ‖(f k l : ℂ) * f m n‖ ≤ 1 := fun k l m n => by
    rw [norm_mul]
    exact (mul_le_mul (hu _ _) (hu _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [entry_expand hMs f hdv i j]
  calc _ ≤ ‖(f 0 i : ℂ) * f 0 j * bil M (f 0) (f 0)‖ +
        ‖((f 0 i : ℂ) * f 1 j + f 1 i * f 0 j) * bil M (f 0) (f 1)‖ +
        ‖(f 1 i : ℂ) * f 1 j * bil M (f 1) (f 1)‖ := norm_add₃_le
    _ ≤ 1 * (4 * E) + (1 + 1) * (3 / 2 * E) + 1 * (4 * E) := by
        rw [norm_mul (_ * _), norm_mul (_ + _), norm_mul (_ * _)]
        gcongr
        · exact huu _ _ _ _
        · exact (norm_add_le _ _).trans (add_le_add (huu _ _ _ _) (huu _ _ _ _))
        · exact huu _ _ _ _
    _ = _ := by simp only [E]; ring

end Quadratic

end MathlibExt.Analysis.Scattering.NearConstantFourier3D
