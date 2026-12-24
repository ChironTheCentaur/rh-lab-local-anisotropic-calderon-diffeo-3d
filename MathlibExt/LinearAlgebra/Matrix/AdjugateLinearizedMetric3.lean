/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The linearized metric of a `3 × 3` conductivity (`AH92` glue)

In dimension three a Riemannian metric `g` and its conductivity `A = √(det g) g⁻¹` determine each
other, and `g = adjugate A` (since `adjugate A = det A • A⁻¹` and `det A = √(det g)`). This file
records the Mathlib-only algebra and calculus of the map `A ↦ adjugate A` that the `AH92` fusion
needs, for all real `3 × 3` matrices.

## Main definitions

* `dAdj A H := adjugate (A + H) - adjugate A - adjugate H`: the derivative of `adjugate` at `A`
  in the direction `H` (the adjugate of a `3 × 3` matrix is a quadratic form in its entries).
  For a conductivity background `A₀` and a conductivity perturbation `H`, `dAdj A₀ H` is the
  linearized metric perturbation.

## Main results

* `adjugate_add_smul`: `adjugate (A + t • H) = adjugate A + t • dAdj A H + t ^ 2 • adjugate H`.
* `dAdj_add`, `dAdj_smul`: `dAdj A` is linear.
* `dAdj_one`: at the Euclidean background, `dAdj 1 H = (trace H) • 1 - H` (trace reversal).
* `dAdj_mul_add_adjugate_mul`: the linearized Jacobi identity
  `dAdj A H * A + adjugate A * H = trace (adjugate A * H) • 1`.
* `dAdj_eq_zero_iff`: if `det A ≠ 0` then `dAdj A H = 0 ↔ H = 0`.
* `dAdj_gaugeAlg`: the algebraic part of the gauge correspondence,
  `dAdj A (D * A + A * Dᵀ - trace D • A) = -(Dᵀ * adjugate A + adjugate A * D)`:
  the conductivity gauge direction of a vector field with Jacobian `D` is sent to minus the
  algebraic part of the Lie derivative of the metric `adjugate A`.
* `hasDerivAt_adjugate_apply`: the chain rule for `s ↦ adjugate (A s)`.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3

open _root_.Matrix

/-- Real `3 × 3` matrices. -/
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The derivative of `adjugate` at `A` in the direction `H`. For `3 × 3` matrices the adjugate is
quadratic, so this is the polarisation `adjugate (A + H) - adjugate A - adjugate H`. -/
noncomputable def dAdj (A H : M3) : M3 := adjugate (A + H) - adjugate A - adjugate H

theorem adjugate_add_smul (A H : M3) (t : ℝ) :
    adjugate (A + t • H) = adjugate A + t • dAdj A H + t ^ 2 • adjugate H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply, Matrix.smul_apply] <;> ring

theorem dAdj_add (A H K : M3) : dAdj A (H + K) = dAdj A H + dAdj A K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply] <;> ring

theorem dAdj_smul (A H : M3) (c : ℝ) : dAdj A (c • H) = c • dAdj A H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply, Matrix.smul_apply] <;> ring

theorem dAdj_zero (A : M3) : dAdj A 0 = 0 := by
  simpa using dAdj_smul A 0 0

theorem dAdj_neg (A H : M3) : dAdj A (-H) = -dAdj A H := by
  simpa using dAdj_smul A H (-1)

theorem dAdj_sub (A H K : M3) : dAdj A (H - K) = dAdj A H - dAdj A K := by
  rw [sub_eq_add_neg, dAdj_add, dAdj_neg, ← sub_eq_add_neg]

/-- At the Euclidean background the linearized metric is the trace reversal `tr H • 1 - H`
(this is `traceRev3` of `LinearizedAnisotropicCalderonTensorTomography3D`). -/
theorem dAdj_one (H : M3) : dAdj 1 H = H.trace • (1 : M3) - H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply, Matrix.trace_fin_three] <;> ring

/-- The linearized Jacobi identity: the `t`-coefficient of
`adjugate (A + t H) * (A + t H) = det (A + t H) • 1`. -/
theorem dAdj_mul_add_adjugate_mul (A H : M3) :
    dAdj A H * A + adjugate A * H = (adjugate A * H).trace • (1 : M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply, Matrix.trace_fin_three,
      Fin.sum_univ_three, Matrix.vecMul, dotProduct] <;> ring

/-- `dAdj A` is injective at every invertible `A`. -/
theorem dAdj_eq_zero_iff {A : M3} (hA : A.det ≠ 0) {H : M3} : dAdj A H = 0 ↔ H = 0 := by
  constructor
  · intro h
    have hJ := dAdj_mul_add_adjugate_mul A H
    rw [h, zero_mul, zero_add] at hJ
    have htr : (adjugate A * H).trace = 0 := by
      have := congrArg Matrix.trace hJ
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at this
      norm_num at this
      linarith
    rw [htr, zero_smul] at hJ
    have hdet : A.det • H = 0 := by
      rw [← smul_one_mul, ← Matrix.mul_adjugate, Matrix.mul_assoc, hJ, Matrix.mul_zero]
    exact (smul_eq_zero.mp hdet).resolve_left hA
  · rintro rfl; exact dAdj_zero A

theorem dAdj_injective {A : M3} (hA : A.det ≠ 0) {H K : M3} (h : dAdj A H = dAdj A K) :
    H = K := by
  rw [← sub_eq_zero, ← dAdj_eq_zero_iff hA, dAdj_sub, h, sub_self]

/-- **Algebraic gauge correspondence.** For a vector field with Jacobian `D` (entry `(i, j)` is
`∂_j V_i`), the algebraic part of the conductivity gauge direction
`D A + A Dᵀ - (tr D) A` is sent by `dAdj A` to minus the algebraic part
`Dᵀ g + g D` of the Lie derivative of the metric `g = adjugate A`. Holds for every `A`. -/
theorem dAdj_gaugeAlg (A D : M3) :
    dAdj A (D * A + A * Dᵀ - D.trace • A) = -(Dᵀ * adjugate A + adjugate A * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dAdj, adjugate_fin_three, Matrix.add_apply, Matrix.trace_fin_three,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.vecMul,
      dotProduct] <;> ring

/-- **Chain rule for the adjugate.** If every entry of `s ↦ A s` has a derivative at `s`, given
by the entries of `A'`, then every entry of `s ↦ adjugate (A s)` has derivative given by the
corresponding entry of `dAdj (A s) A'`. -/
theorem hasDerivAt_adjugate_apply {A : ℝ → M3} {A' : M3} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun r => A r i j) (A' i j) s) (i j : Fin 3) :
    HasDerivAt (fun r => adjugate (A r) i j) (dAdj (A s) A' i j) s := by
  fin_cases i <;> fin_cases j <;>
  · simp only [adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    first
    | refine HasDerivAt.congr_deriv
        (HasDerivAt.sub (HasDerivAt.mul (h _ _) (h _ _)) (HasDerivAt.mul (h _ _) (h _ _))) ?_
      simp [dAdj, adjugate_fin_three, Matrix.add_apply]; ring
    | refine HasDerivAt.congr_deriv (HasDerivAt.add
        (HasDerivAt.neg (HasDerivAt.mul (h _ _) (h _ _))) (HasDerivAt.mul (h _ _) (h _ _))) ?_
      simp [dAdj, adjugate_fin_three, Matrix.add_apply]; ring

/-- Entries of `z ↦ adjugate (A z)` are differentiable where the entries of `A` are. -/
theorem differentiableAt_adjugate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → M3} {y : E} (h : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => adjugate (A z) i j) y := by
  fin_cases i <;> fin_cases j <;>
  · simp only [adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    first
    | exact DifferentiableAt.sub (DifferentiableAt.mul (h _ _) (h _ _))
        (DifferentiableAt.mul (h _ _) (h _ _))
    | exact DifferentiableAt.add (DifferentiableAt.neg (DifferentiableAt.mul (h _ _) (h _ _)))
        (DifferentiableAt.mul (h _ _) (h _ _))

/-! ## Matrix fields: directional derivative, Jacobian and the two gauges -/

/-- The directional derivative `∂_v A (y)` of a matrix field, entry by entry. -/
noncomputable def dirDerivMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → M3) (y v : E) : M3 :=
  Matrix.of fun i j => fderiv ℝ (fun z => A z i j) y v

/-- **Chain rule for the metric field.** Where the entries of `A` are differentiable,
`∂_v (adjugate ∘ A) (y) = dAdj (A y) (∂_v A (y))`. -/
theorem dirDerivMat_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → M3} {y : E} (h : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) (v : E) :
    dirDerivMat (fun z => adjugate (A z)) y v = dAdj (A y) (dirDerivMat A y v) := by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hy : y + (0 : ℝ) • v = y := by simp
  have hent : ∀ i j, HasDerivAt (fun r : ℝ => A (y + r • v) i j)
      (dirDerivMat A y v i j) 0 := fun i j => by
    have := (h i j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hy.symm
    simpa [dirDerivMat, Function.comp_def] using this
  ext i j
  have h1 := (differentiableAt_adjugate_apply h i j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    hline hy.symm
  have h2 := hasDerivAt_adjugate_apply (A := fun r : ℝ => A (y + r • v)) hent i j
  simp only [hy] at h2
  exact h1.unique h2

/-- The Jacobian matrix of a vector field on `ℝ³`: entry `(i, j)` is `∂_j V_i`. -/
noncomputable def jacMat (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : M3 :=
  Matrix.of fun i j => fderiv ℝ (fun z => V z i) y (EuclideanSpace.single j 1)

/-- The **conductivity gauge direction** of a vector field `V` at a conductivity field `A`:
`J A + A Jᵀ - (tr J) A - ∂_V A`, with `J` the Jacobian of `V`. This is the derivative at
`t = 0` of the pushforward of `A` by `id + t V` (the sign convention of `AH79B`'s `gaugeDir`). -/
noncomputable def condGauge (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) → M3) (y : EuclideanSpace ℝ (Fin 3)) : M3 :=
  jacMat V y * A y + A y * (jacMat V y)ᵀ - (jacMat V y).trace • A y - dirDerivMat A y (V y)

/-- The **Lie derivative of a metric field** `g` along `V`, in Euclidean coordinates:
`(L_V g)_{ij} = V^k ∂_k g_{ij} + ∂_i V^k g_{kj} + g_{ik} ∂_j V^k`. -/
noncomputable def metricLie (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → M3) (y : EuclideanSpace ℝ (Fin 3)) : M3 :=
  dirDerivMat g y (V y) + (jacMat V y)ᵀ * g y + g y * jacMat V y

theorem jacMat_neg (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : jacMat (fun z => -V z) y = -jacMat V y := by
  ext i j
  simp [jacMat]

theorem metricLie_neg (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → M3) (y : EuclideanSpace ℝ (Fin 3)) :
    metricLie (fun z => -V z) g y = -metricLie V g y := by
  ext i j
  simp only [metricLie, jacMat_neg, dirDerivMat, Matrix.add_apply, Matrix.neg_apply,
    Matrix.of_apply, map_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  ring

/-- **Gauge correspondence.** The linearized metric of the conductivity gauge direction is minus
the Lie derivative of the metric `adjugate ∘ A`:
`dAdj (A y) (condGauge V A y) = -(L_V (adjugate ∘ A)) (y)`, wherever the entries of `A` are
differentiable. So a conductivity perturbation is a gauge direction exactly when its
linearized metric is a Lie derivative of the background metric (by `dAdj_injective`). -/
theorem dAdj_condGauge {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {A : EuclideanSpace ℝ (Fin 3) → M3} {y : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) :
    dAdj (A y) (condGauge V A y) = -metricLie V (fun z => adjugate (A z)) y := by
  unfold condGauge metricLie
  rw [dAdj_sub, dAdj_gaugeAlg, dirDerivMat_adjugate h]
  abel

/-- **Gauge recognition.** If `det (A y) ≠ 0` and the linearized metric of `H` at `y` is the
Lie derivative of the metric `adjugate ∘ A` along `-V`, i.e. `dAdj (A y) H = -(L_V g)(y)`,
then `H = condGauge V A y`. -/
theorem eq_condGauge_of_dAdj_eq {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {A : EuclideanSpace ℝ (Fin 3) → M3} {y : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) (hdet : (A y).det ≠ 0) {H : M3}
    (hH : dAdj (A y) H = -metricLie V (fun z => adjugate (A z)) y) :
    H = condGauge V A y :=
  dAdj_injective hdet (hH.trans (dAdj_condGauge h).symm)

end MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
