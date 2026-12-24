/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicAmplitude3D

/-!
# The high frequencies of a perturbation of an isotropic conductivity

Let `H` be a symmetric perturbation of `γ² · 1`, supported in a ball, that the boundary data do not
see (`HasCorrectors`) and that is normalised by `div (H ∇y_l) = 0` for functions `y_l` whose
gradients span. Then the transform of `M = γ⁻² H` satisfies, for `|κ| ≥ K(ε)`,
`|M̂(κ)| ≤ ε (E * |M̂|)(κ) + C |κ| ∫ |H|²`, where `E` is a summable weight on a lattice. In `L²` the
first term is at most `ε C ‖H‖`.

## Main results

* `exists_frame`: a smooth left inverse of the gradients `∇y_l`.
* `norm_div_hat_le`: the normalisation bounds `κ · M̂(κ)` by `M̂` at shifted frequencies.
* `exists_pointwise_bound`: the estimate above.
* `exists_high_frequency`: its integral over `K ≤ |κ| ≤ ρ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff InnerProductSpace

namespace MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicExponentials3D
open MathlibExt.Analysis.Scattering.IsotropicPairing3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The normalisation -/

/-- `div (H ∇y_l) = 0` for every `l`. -/
def InGauge {ι : Type*} (y : ι → R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ l, IsWeakDivFree fun i x => ∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ)

/-- Smooth functions `a` with `∑ l, a j l ∂ₖ y_l = δ_jk` on the ball of radius `R`. -/
def IsFrame {ι : Type*} [Fintype ι] (y : ι → R3 → ℝ) (R : ℝ) (a : Fin 3 → ι → R3 → ℝ) : Prop :=
  (∀ j l, ContDiff ℝ ∞ (a j l)) ∧ ∀ x ∈ Metric.closedBall (0 : R3) R, ∀ j k,
    ∑ l, a j l x * pd (y l) k x = if j = k then 1 else 0

/-- Spanning gradients have a smooth left inverse. -/
theorem exists_frame {ι : Type*} [Fintype ι] {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ ∞ (y l))
    {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hs : ∀ x ∈ Metric.ball (0 : R3) R', ∀ v : Fin 3 → ℝ,
      (∀ l, ∑ k, v k * pd (y l) k x = 0) → v = 0) : ∃ a, IsFrame y R a := by
  let χ : ContDiffBump (0 : R3) := ⟨(R + R') / 2, R', by linarith, by linarith⟩
  set P : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun x => Matrix.of fun j k =>
    χ x * (∑ l, pd (y l) j x * pd (y l) k x) + (1 - χ x) * if j = k then 1 else 0
  have cP : ∀ j k, ContDiff ℝ ∞ fun x => P x j k := fun j k => by
    simp only [P, Matrix.of_apply]
    exact (χ.contDiff.mul (ContDiff.sum fun l _ => (contDiff_pd (hy l) j).mul
      (contDiff_pd (hy l) k))).add ((contDiff_const.sub χ.contDiff).mul contDiff_const)
  have hq : ∀ x (v : Fin 3 → ℝ), v ⬝ᵥ (P x).mulVec v =
      χ x * (∑ l, (∑ k, v k * pd (y l) k x) ^ 2) + (1 - χ x) * ∑ k, v k ^ 2 := fun x v => by
    have h1 : ∀ l, (∑ k, v k * pd (y l) k x) ^ 2 =
        ∑ j, ∑ k, v j * (pd (y l) j x * pd (y l) k x) * v k := fun l => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [Finset.sum_comm (γ := ι)]
    simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply, Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp
    ring
  have hdet : ∀ x, (P x).det ≠ 0 := fun x h0 => by
    obtain ⟨v, hv, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hq x v
    rw [hPv, dotProduct_zero] at h1
    have h2 : 0 ≤ ∑ l, (∑ k, v k * pd (y l) k x) ^ 2 := by positivity
    have h3 : 0 < ∑ k, v k ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by
        have : v k ≠ 0 := hk
        positivity⟩
    have h4 := χ.nonneg (x := x)
    have h5 := χ.le_one (x := x)
    have h6 : (1 - χ x) * ∑ k, v k ^ 2 = 0 := by
      have := mul_nonneg h4 h2
      have := mul_nonneg (sub_nonneg.2 h5) h3.le
      linarith
    have h7 : χ x = 1 := by
      have := (mul_eq_zero.1 h6).resolve_right h3.ne'
      linarith
    rw [h6, h7, one_mul, add_zero] at h1
    refine hv (hs x ?_ v fun l => ?_)
    · by_contra hx
      have : χ x = 0 := χ.zero_of_le_dist (by simpa using hx)
      linarith
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h1.symm l
        (Finset.mem_univ l)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have cdet : ContDiff ℝ ∞ fun x => (P x).det := by
    simp only [Matrix.det_fin_three]
    have := cP
    fun_prop
  have cadj : ∀ j k, ContDiff ℝ ∞ fun x => (P x).adjugate j k := fun j k => by
    have := cP
    fin_cases j <;> fin_cases k <;>
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> fun_prop
  refine ⟨fun j l x => ∑ m, ((P x).det)⁻¹ * (P x).adjugate j m * pd (y l) m x, fun j l => ?_,
    fun x hx j k => ?_⟩
  · exact ContDiff.sum fun m _ => ((cdet.inv hdet).mul (cadj j m)).mul (contDiff_pd (hy l) m)
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (by change R ≤ (R + R') / 2; linarith) hx)
    have h2 : ∀ m, ∑ l, pd (y l) m x * pd (y l) k x = P x m k := fun m => by simp [P, h1]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h2]
    have h3 := congrFun (congrFun (Matrix.adjugate_mul (P x)) j) k
    rw [Matrix.mul_apply] at h3
    rw [h3, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hdet x), one_mul,
      Matrix.one_apply]

/-- `S(κ) = ∑ i j k, E k |M̂ᵢⱼ(κ + θ k)|`. -/
def shiftSum (θ : ℝ) (E : K3 → ℝ) (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) : ℝ :=
  ∑ i, ∑ j, ∑' k, E k * ‖hatH M (κ + θ • lat k 0) i j‖

theorem fderiv_ew_neg (κ x : R3) (i : Fin 3) :
    fderiv ℝ (ew (cvec 0 (-κ))) x (𝐞 i) = (κ i : ℂ) * I * ew (cvec 0 (-κ)) x := by
  rw [fderiv_ew]; simp [cvec]

section Gauge

variable {R δ : ℝ} {γ : R3 → ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}

theorem divSq_eq (γ : R3 → ℝ) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (x : R3) :
    (divSq γ H x i j : ℂ) = (H x i j : ℂ) * (((γ x ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [divSq, Matrix.of_apply]; push_cast; ring

theorem continuous_inv_sq (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    Continuous fun x => (((γ x ^ 2)⁻¹ : ℝ) : ℂ) := continuous_ofReal.comp
  ((hγ.continuous.pow 2).inv₀ fun x => (pow_pos (hpos x) 2).ne')

theorem integrable_divSq (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (i j : Fin 3) : Integrable fun x => (divSq γ H x i j : ℂ) := by
  simp only [divSq_eq]
  exact integrable_ball_mul (R := R) (memLp_entry hHm hHs hHb i j) (fun x hx => by simp [hHs x hx])
    (continuous_inv_sq hγ hpos)

/-- `div F = 0` tested with `C¹` functions of any support, for `F` supported in a ball. -/
theorem div_c1_ball {F : Fin 3 → R3 → ℂ} (h : IsWeakDivFree F) (hF : ∀ i, Integrable (F i))
    (hR : 0 ≤ R) (hFs : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 1 φ) : ∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = 0 := by
  obtain ⟨φ', h1, h2, h3⟩ := exists_cutoff_c1 hφ hR
  rw [← IsWeakDivFree.c1 h hF h1 h2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · simp only [(h3 x hx).2]
  · simp [hFs i x hx]

/-- The transform of `-div (H ∇y_l)` tested with the frame. -/
def divRem {ι : Type*} [Fintype ι] (y : ι → R3 → ℝ) (a : Fin 3 → ι → R3 → ℝ) (γ : R3 → ℝ)
    (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) (j : Fin 3) : ℂ :=
  ∑ l, ∑ i, ∫ x, (∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ)) *
    fderiv ℝ (fun z => ((a j l z * (γ z ^ 2)⁻¹ : ℝ) : ℂ) * ew (cvec 0 (-κ)) z) x (𝐞 i)

/-- `κ · M̂` is bounded by a sum of shifted transforms, up to the transform of `div (H ∇y_l)`. -/
theorem exists_div_bound_rem {ι : Type*} [Fintype ι] {y : ι → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ ∞ (y l)) {R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L)
    {a : Fin 3 → ι → R3 → ℝ} (ha : IsFrame y R a) (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ E : K3 → ℝ, (∀ k, 0 ≤ E k) ∧ Summable E ∧
      ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ), (∀ i j, Measurable fun x => H x i j) →
        (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
        ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH (divSq γ H) κ i j‖ ≤
          shiftSum (1 / L) E (divSq γ H) κ + ‖divRem y a γ H κ j‖ := by
  have hL : 0 < L := by linarith
  set ρ : Fin 3 → ι → R3 → ℝ := fun j l x => a j l x * (γ x ^ 2)⁻¹
  have cρ : ∀ j l, ContDiff ℝ ∞ (ρ j l) := fun j l =>
    (ha.1 j l).mul ((hγ.pow 2).inv fun x => (pow_pos (hpos x) 2).ne')
  set lam : Fin 3 → Fin 3 → Fin 3 → R3 → ℝ := fun j i k x =>
    γ x ^ 2 * ∑ l, pd (y l) k x * pd (ρ j l) i x
  have clam : ∀ j i k, ContDiff ℝ ∞ fun x => (lam j i k x : ℂ) := fun j i k =>
    ofRealCLM.contDiff.comp ((hγ.pow 2).mul (ContDiff.sum fun l _ =>
      (contDiff_pd (hy l) k).mul (contDiff_pd (cρ j l) i)))
  choose E hE0 hE hEm using fun j i k => exists_maj_smooth hL (clam j i k)
  set E' : K3 → ℝ := fun m => ∑ j, ∑ i, ∑ k, E j i k m
  have hle : ∀ j i k m, E j i k m ≤ E' m := fun j i k m =>
    (Finset.single_le_sum (f := fun k => E j i k m) (fun k _ => hE0 j i k m)
      (Finset.mem_univ k)).trans ((Finset.single_le_sum (f := fun i => ∑ k, E j i k m)
        (fun i _ => Finset.sum_nonneg fun k _ => hE0 j i k m) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun j => ∑ i, ∑ k, E j i k m) (fun j _ =>
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hE0 j i k m)
              (Finset.mem_univ j)))
  have hE' : Summable E' := summable_sum fun j _ => summable_sum fun i _ => summable_sum
    fun k _ => hE j i k
  refine ⟨E', fun m => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => hE0 j i k m, hE', fun H δ hHm hHs hHb κ j => ?_⟩
  set M := divSq γ H
  set osc : R3 → ℂ := ew (cvec 0 (-κ))
  have cosc : ContDiff ℝ ∞ osc := contDiff_ew _
  have hH2 := memLp_entry hHm hHs hHb
  have hH0 : ∀ i j x, x ∉ Metric.closedBall (0 : R3) R → (H x i j : ℂ) = 0 := fun i j x hx => by
    simp [hHs x hx]
  have hM1 : ∀ i j, Integrable fun x => (M x i j : ℂ) := integrable_divSq hγ hpos hHm hHs hHb
  have cr : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → Continuous fun x => (f x : ℂ) := fun h =>
    continuous_ofReal.comp h.continuous
  have cd : ∀ l i, Continuous fun x => fderiv ℝ (fun y => (ρ j l y : ℂ) * osc y) x (𝐞 i) :=
    fun l i => ((contDiff_ofReal_mul (cρ j l) cosc).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have iF : ∀ l i, Integrable fun x => (∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ)) *
      fderiv ℝ (fun y => (ρ j l y : ℂ) * osc y) x (𝐞 i) := fun l i => by
    simp only [Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ => integrable_ball_mul (hH2 i k) (hH0 i k)
      ((cr (contDiff_pd (hy l) k)).mul (cd l i))
  have i1 : ∀ i j, Integrable fun x => (M x i j : ℂ) * osc x := fun i j =>
    (hM1 i j).mul_bdd (c := 1) cosc.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_ew_imag _ x).le)
  have i2 : ∀ i k, Integrable fun x => (M x i k : ℂ) * osc x * (lam j i k x : ℂ) := fun i k => by
    simp only [M, divSq_eq, mul_assoc]
    exact integrable_ball_mul (hH2 i k) (hH0 i k)
      ((continuous_inv_sq hγ hpos).mul (cosc.continuous.mul (clam j i k).continuous))
  have hpt : ∀ i x, ∑ l, (∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ)) *
      fderiv ℝ (fun y => (ρ j l y : ℂ) * osc y) x (𝐞 i) =
        (M x i j : ℂ) * osc x * ((κ i : ℂ) * I) +
          ∑ k, (M x i k : ℂ) * osc x * (lam j i k x : ℂ) := fun i x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have h2 : ∀ k, ∑ l, (ρ j l x : ℂ) * (pd (y l) k x : ℂ) =
          (((γ x ^ 2)⁻¹ : ℝ) : ℂ) * if j = k then 1 else 0 := fun k => by
        have := ha.2 x hx j k
        have h3 : ∑ l, ρ j l x * pd (y l) k x = (γ x ^ 2)⁻¹ * if j = k then 1 else 0 := by
          rw [← this, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by simp only [ρ]; ring
        have h4 := congrArg ((↑) : ℝ → ℂ) h3
        push_cast at h4 ⊢
        rw [h4]; split_ifs <;> simp
      have h5 : (M x i j : ℂ) = ∑ k, (H x i k : ℂ) * ∑ l, (ρ j l x : ℂ) * (pd (y l) k x : ℂ) := by
        simp only [h2, M, divSq_eq]
        simp
      have h6 : ∀ k, (M x i k : ℂ) * (lam j i k x : ℂ) =
          (H x i k : ℂ) * ∑ l, (pd (y l) k x : ℂ) * (pd (ρ j l) i x : ℂ) := fun k => by
        have : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
        simp only [M, divSq_eq, lam]
        push_cast
        field_simp
      have h7 : ∀ k, (M x i k : ℂ) * osc x * (lam j i k x : ℂ) =
          osc x * ((H x i k : ℂ) * ∑ l, (pd (y l) k x : ℂ) * (pd (ρ j l) i x : ℂ)) := fun k => by
        rw [← h6]; ring
      simp only [h7, h5, fderiv_ofReal_mul (cρ j _) cosc, osc, fderiv_ew_neg]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (γ := ι), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    · have : ∀ i j, (M x i j : ℂ) = 0 := fun i j => by simp [M, divSq_eq, hHs x hx]
      simp [this, hHs x hx]
  have h1 : ∑ i, ((hatH M κ i j) * ((κ i : ℂ) * I) +
      ∑ k, ∫ x, (M x i k : ℂ) * osc x * (lam j i k x : ℂ)) = divRem y a γ H κ j := by
    have h2 : ∑ l, ∑ i, ∫ x, (∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ)) *
        fderiv ℝ (fun y => (ρ j l y : ℂ) * osc y) x (𝐞 i) = divRem y a γ H κ j := rfl
    rw [Finset.sum_comm] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum _ fun l _ => iF l i]
    simp only [hpt]
    rw [integral_add ((i1 i j).mul_const _) (integrable_finsetSum _ fun k _ => i2 i k),
      integral_finsetSum _ fun k _ => i2 i k, integral_mul_const]
    rfl
  have h3 : ∑ i, (κ i : ℂ) * hatH M κ i j =
      I * (∑ i, ∑ k, ∫ x, (M x i k : ℂ) * osc x * (lam j i k x : ℂ)) -
        I * divRem y a γ H κ j := by
    rw [Finset.sum_add_distrib] at h1
    have h4 : ∑ i, hatH M κ i j * ((κ i : ℂ) * I) = I * ∑ i, (κ i : ℂ) * hatH M κ i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4] at h1
    linear_combination (-I) * h1 + (∑ i, (κ i : ℂ) * hatH M κ i j) * I_sq
  rw [h3]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_I, one_mul]))
  rw [norm_mul, norm_I, one_mul, shiftSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  refine norm_integral_maj_le (S := bigBox L) (hM1 i k) (fun x hx => ?_) hE'
    ((hEm j i k).mono (hle j i k)) κ
  rw [divSq_eq, hH0 i k x fun h => hx (mem_bigBox le_rfl
    (ball_subset_boxSetND hRL (Metric.closedBall_subset_ball hRR h))), zero_mul]

/-- **The normalisation bounds `κ · M̂(κ)`.** -/
theorem exists_div_bound {ι : Type*} [Fintype ι] {y : ι → R3 → ℝ}
    (hy : ∀ l, ContDiff ℝ ∞ (y l)) {R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L)
    {a : Fin 3 → ι → R3 → ℝ} (ha : IsFrame y R a) (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) :
    ∃ E : K3 → ℝ, (∀ k, 0 ≤ E k) ∧ Summable E ∧
      ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ), (∀ i j, Measurable fun x => H x i j) →
        (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
        InGauge y H → ∀ (κ : R3) (j : Fin 3),
          ‖∑ i, (κ i : ℂ) * hatH (divSq γ H) κ i j‖ ≤ shiftSum (1 / L) E (divSq γ H) κ := by
  obtain ⟨E, hE0, hE, h⟩ := exists_div_bound_rem hy hR hRR hRL ha hγ hpos
  refine ⟨E, hE0, hE, fun H δ hHm hHs hHb hg κ j => ?_⟩
  have h0 : divRem y a γ H κ j = 0 := Finset.sum_eq_zero fun l _ =>
    div_c1_ball (R := R) (hg l) (fun i => integrable_finsetSum _ fun k _ =>
      integrable_ball_mul (R := R)
      (memLp_entry hHm hHs hHb i k) (fun x hx => by simp [hHs x hx])
        (continuous_ofReal.comp (contDiff_pd (hy l) k).continuous)) hR
      (fun i x hx => by simp [hHs x hx]) ((contDiff_ofReal_mul ((ha.1 j l).mul
        ((hγ.pow 2).inv fun x => (pow_pos (hpos x) 2).ne')) (contDiff_ew _)).of_le (by simp))
  simpa [h0] using h H δ hHm hHs hHb κ j

end Gauge

/-! ### Frames when `κ · M̂` does not vanish -/

/-- `η·Mζ` for `ζ = τ a + iρ (σ c + e)`, `η = -τ a + iρ (e - σ c)` and symmetric `M`. -/
theorem frame_value_full {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) (a c e : R3)
    (τ ρ σ : ℂ) :
    ∑ i, ∑ j, (-(τ * a i) + ρ * (e i - σ * c i) * I) * M i j *
        (τ * a j + ρ * (σ * c j + e j) * I) =
      -(τ ^ 2 * bil M a a + 2 * τ * ρ * σ * I * bil M a c - ρ ^ 2 * σ ^ 2 * bil M c c) -
        ρ ^ 2 * bil M e e := by
  simp only [bil, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  ring_nf
  simp only [I_sq]
  ring

/-- The entries of `M` from its values on an orthonormal basis. -/
theorem norm_entry_le (M : Matrix (Fin 3) (Fin 3) ℂ) (f : OrthonormalBasis (Fin 3) ℝ R3)
    (i j : Fin 3) : ‖M i j‖ ≤ ∑ k, ∑ l, ‖bil M (f k) (f l)‖ := by
  have hc : ∀ i k, ∑ m, (f m i : ℂ) * f m k = if i = k then 1 else 0 := fun i k => by
    have := f.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at this
    have h2 : ∑ m, f m i * f m k = if i = k then 1 else 0 := by
      simpa [Pi.single_apply, eq_comm] using this
    have h3 := congrArg ((↑) : ℝ → ℂ) h2
    push_cast at h3
    rw [h3]; split_ifs <;> simp
  have e : M i j = ∑ k, ∑ l, (f k i : ℂ) * f l j * bil M (f k) (f l) := by
    have h1 : M i j =
        ∑ m, ∑ n, (∑ k, (f k i : ℂ) * f k m) * (∑ l, (f l j : ℂ) * f l n) * M m n := by
      simp [hc]
    rw [h1]
    simp only [bil, Fin.sum_univ_three]
    ring
  have h1 : ∀ k l, ‖(f k l : ℂ)‖ ≤ 1 := fun k l => by
    rw [norm_real]; exact (PiLp.norm_apply_le (f k) l).trans_eq (f.orthonormal.1 k)
  conv_lhs => rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (h1 k i)).trans (h1 l j))

/-- The two null vectors of a frame `a, c, e` at the frequency `r e`. -/
theorem exists_two_bases {r : ℝ} {a c e : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (he : ‖e‖ = 1) (hac : ⟪a, c⟫_ℝ = 0) (hae : ⟪a, e⟫_ℝ = 0) (hce : ⟪c, e⟫_ℝ = 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ∃ b b' : OrthonormalBasis (Fin 3) ℝ R3,
      (∀ j, nullVec b (r / √2) j =
        ((r / √2 : ℝ) : ℂ) * a j + ((r / 2 : ℝ) : ℂ) * (σ * c j + e j) * I) ∧
      ∀ j, nullVec b' (r / √2) j =
        -(((r / √2 : ℝ) : ℂ) * a j) + ((r / 2 : ℝ) : ℂ) * (e j - σ * c j) * I := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ s : ℝ, s ^ 2 = 1 → ‖(√2)⁻¹ • (s • c + e)‖ = 1 := fun s hs => by
    have h1 : ‖s • c + e‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, norm_smul, inner_smul_left, hce, hc, he, mul_one, Real.norm_eq_abs,
        sq_abs, hs]
      norm_num
    have : ‖(√2)⁻¹ • (s • c + e)‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, h1, norm_inv, Real.norm_of_nonneg h2.le, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg ((√2)⁻¹ • (s • c + e))]
  have hort : ∀ s : ℝ, ⟪a, (√2)⁻¹ • (s • c + e)⟫_ℝ = 0 := fun s => by
    simp only [inner_smul_right, inner_add_right, hac, hae]; ring
  obtain ⟨b, hb0, hb1⟩ := exists_basis_pair ha (key σ hσ) (hort σ)
  obtain ⟨b', hb0', hb1'⟩ := exists_basis_pair (p := -a) (by rwa [norm_neg])
    (key (-σ) (by rw [neg_sq, hσ])) (by rw [inner_neg_left, hort, neg_zero])
  have hr : ∀ t : ℝ, r / √2 * ((√2)⁻¹ * t) = r / 2 * t := fun t => by
    calc r / √2 * ((√2)⁻¹ * t) = r / (√2 * √2) * t := by ring
      _ = _ := by rw [h22]
  refine ⟨b, b', fun j => ?_, fun j => ?_⟩
  · simp only [nullVec, cvec, hb0, hb1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hr]
    push_cast; ring
  · simp only [nullVec, cvec, hb0', hb1', PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul, hr]
    push_cast; ring

/-- The bilinear form is small on `e` if `Mᵀ e` is. -/
theorem norm_bil_le {M : Matrix (Fin 3) (Fin 3) ℂ} {e : R3} {q : ℝ}
    (h : ∀ j, ‖∑ i, (e i : ℂ) * M i j‖ ≤ q) {v : R3} (hv : ‖v‖ = 1) : ‖bil M e v‖ ≤ 3 * q := by
  have e1 : bil M e v = ∑ j, (∑ i, (e i : ℂ) * M i j) * v j := by
    rw [bil, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [e1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
    (by simp : ∑ _j : Fin 3, q = 3 * q))
  rw [norm_mul, norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le v j).trans_eq hv)).trans (h j)

/-- **The entries of `M̂(κ)` from the four frames.** `P` bounds the pairings, `q` bounds
`κ · M̂ / |κ|`. -/
theorem entry_le_of_frames {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) {r P q : ℝ}
    (hr : 0 < r) (f : OrthonormalBasis (Fin 3) ℝ R3)
    (hq : ∀ j, ‖∑ i, (f 2 i : ℂ) * M i j‖ ≤ q)
    (hP : ∀ b b' : OrthonormalBasis (Fin 3) ℝ R3,
      (∀ j, nullVec b (r / √2) j + nullVec b' (r / √2) j = (((r • f 2 : R3) j : ℝ) : ℂ) * I) →
      ‖∑ i, ∑ j, nullVec b' (r / √2) i * M i j * nullVec b (r / √2) j‖ ≤ P) (i j : Fin 3) :
    ‖M i j‖ ≤ 11 * (P / r ^ 2 + q) + 15 * q := by
  have h1 : ∀ k, ‖f k‖ = 1 := f.orthonormal.1
  have ho : ∀ k l, k ≠ l → ⟪f k, f l⟫_ℝ = 0 := fun k l h => f.orthonormal.2 h
  have hc2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hc22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : ∀ (a c : R3) (σ : ℝ), ‖a‖ = 1 → ‖c‖ = 1 → ⟪a, c⟫_ℝ = 0 → ⟪a, f 2⟫_ℝ = 0 →
      ⟪c, f 2⟫_ℝ = 0 → σ ^ 2 = 1 →
      ‖bil M a a / 2 - bil M c c / 4 + σ * (I * (bil M a c / √2))‖ ≤ P / r ^ 2 + q := by
    intro a c σ ha hc hac hae hce hσ
    obtain ⟨b, b', hb, hb'⟩ := exists_two_bases (r := r) ha hc (h1 2) hac hae hce hσ
    have hp := hP b b' fun j => by
      rw [hb, hb', PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [hb, hb'] at hp
    rw [frame_value_full hs] at hp
    have h5 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have e : bil M a a / 2 - bil M c c / 4 + σ * (I * (bil M a c / √2)) =
        (-(-(((r / √2 : ℝ) : ℂ) ^ 2 * bil M a a +
          2 * ((r / √2 : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) * σ * I * bil M a c
            - ((r / 2 : ℝ) : ℂ) ^ 2 * (σ : ℂ) ^ 2 * bil M c c) -
            ((r / 2 : ℝ) : ℂ) ^ 2 * bil M (f 2) (f 2))) / (r : ℂ) ^ 2 -
              bil M (f 2) (f 2) / 4 := by
      rw [h5]
      push_cast
      rw [div_pow, hc22]
      field_simp
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg hr.le]
      exact div_le_div_of_nonneg_right hp (by positivity)
    · rw [norm_div]
      have := norm_bil_le hq (h1 2)
      have : 0 ≤ q := (norm_nonneg _).trans (hq 0)
      norm_num
      linarith
  have h02 := ho 0 2 (by decide)
  have h12 := ho 1 2 (by decide)
  have k1 := key (f 0) (f 1) 1 (h1 0) (h1 1) (ho 0 1 (by decide)) h02 h12 (by norm_num)
  have k2 := key (f 0) (f 1) (-1) (h1 0) (h1 1) (ho 0 1 (by decide)) h02 h12 (by norm_num)
  have k3 := key (f 1) (f 0) 1 (h1 1) (h1 0) (ho 1 0 (by decide)) h12 h02 (by norm_num)
  have k4 := key (f 1) (f 0) (-1) (h1 1) (h1 0) (ho 1 0 (by decide)) h12 h02 (by norm_num)
  rw [bil_comm hs (f 1) (f 0)] at k3 k4
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at k1 k2 k3 k4
  obtain ⟨n0, n1, n01⟩ := abs_entries_of_frames k1 k2 k3 k4
  have n2 := fun k => norm_bil_le hq (h1 k)
  have n2' : ∀ k, ‖bil M (f k) (f 2)‖ ≤ 3 * q := fun k => by rw [bil_comm hs]; exact n2 k
  have n10 : ‖bil M (f 1) (f 0)‖ ≤ 3 / 2 * (P / r ^ 2 + q) := by rw [bil_comm hs]; exact n01
  refine (norm_entry_le M f i j).trans ?_
  simp only [Fin.sum_univ_three]
  linarith [n2 0, n2 1, n2 2, n2' 0, n2' 1]

/-! ### The estimate at one frequency -/

theorem norm_hatH_le {M : R3 → Matrix (Fin 3) (Fin 3) ℝ} (κ : R3) (i j : Fin 3) :
    ‖hatH M κ i j‖ ≤ ∫ x, ‖(M x i j : ℂ)‖ :=
  (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => by
    simp only [norm_mul, norm_ew_imag, mul_one]))

theorem summable_shift {E : K3 → ℝ} (h0 : ∀ k, 0 ≤ E k) (hE : Summable E) (θ : ℝ)
    (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) (i j : Fin 3) :
    Summable fun k => E k * ‖hatH M (κ + θ • lat k 0) i j‖ :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (h0 k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (norm_hatH_le _ i j) (h0 k)) (hE.mul_right _)

theorem shiftSum_nonneg {E : K3 → ℝ} (h0 : ∀ k, 0 ≤ E k) (θ : ℝ)
    (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) : 0 ≤ shiftSum θ E M κ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => tsum_nonneg fun k =>
    mul_nonneg (h0 k) (norm_nonneg _)

theorem shiftSum_mono {E E' : K3 → ℝ} (h0 : ∀ k, 0 ≤ E k) (h : ∀ k, E k ≤ E' k) (hE' : Summable E')
    (θ : ℝ) (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) (κ : R3) :
    shiftSum θ E M κ ≤ shiftSum θ E' M κ :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (summable_shift h0 (Summable.of_nonneg_of_le h0 h hE') θ M κ i j).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
      (summable_shift (fun k => (h0 k).trans (h k)) hE' θ M κ i j)

/-- **The estimate at one high frequency.** The number `n` is a remainder in the bound of
`κ · M̂(κ)`. -/
theorem exists_pointwise_bound {R R' L : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R' ≤ L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {E₂ : K3 → ℝ} (hE2 : ∀ k, 0 ≤ E₂ k)
    (sE2 : Summable E₂) :
    ∃ (E : K3 → ℝ) (C : ℝ), (∀ k, 0 ≤ E k) ∧ Summable E ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ κ : R3, K ≤ ‖κ‖ →
        ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ), (∀ i j, Measurable fun x => H x i j) →
          (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
          0 ≤ δ → C * ‖κ‖ ^ 2 * δ ^ 2 ≤ 1 → (∀ x, (H x).IsSymm) → ∀ n : ℝ, 0 ≤ n →
          (∀ j, ‖∑ i, (κ i : ℂ) * hatH (divSq γ H) κ i j‖ ≤
            shiftSum (1 / L) E₂ (divSq γ H) κ + n) →
          HasCorrectors γ H R R' → ∀ i j,
            ‖hatH (divSq γ H) κ i j‖ ≤ ε * shiftSum (1 / L) E (divSq γ H) κ +
              C * ‖κ‖ * (∫ x, frobSq (H x)) + 26 * (n / ‖κ‖) := by
  obtain ⟨E₁, C, hE1, sE1, hC, hpair⟩ := exists_pairing_bound hR hRR hRL hγ hpos
  refine ⟨fun k => E₁ k + E₂ k, 11 * C, fun k => add_nonneg (hE1 k) (hE2 k), sE1.add sE2,
    by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨τ₀, hτ₀, hpair⟩ := hpair (ε / 32) (by positivity) (by linarith)
  refine ⟨max (2 * τ₀) (32 / ε), le_max_of_le_left (by linarith), fun κ hκ H δ hHm hHs hHb hδ hsmall
    hsym n hn hg hcor i j => ?_⟩
  set M := divSq γ H
  set r := ‖κ‖
  set X := ∫ x, frobSq (H x)
  have hX : 0 ≤ X := integral_nonneg fun x => by unfold frobSq; positivity
  have hr2 : 2 * τ₀ ≤ r := (le_max_left _ _).trans hκ
  have hrε : 32 / ε ≤ r := (le_max_right _ _).trans hκ
  have hr : 0 < r := by linarith
  set E : K3 → ℝ := fun k => E₁ k + E₂ k
  set Q := shiftSum (1 / L) E M κ
  have hQ : 0 ≤ Q := shiftSum_nonneg (fun k => add_nonneg (hE1 k) (hE2 k)) _ _ _
  have hQ1 : shiftSum (1 / L) E₁ M κ ≤ Q :=
    shiftSum_mono hE1 (fun k => le_add_of_nonneg_right (hE2 k)) (sE1.add sE2) _ _ _
  have hQ2 : shiftSum (1 / L) E₂ M κ ≤ Q :=
    shiftSum_mono hE2 (fun k => le_add_of_nonneg_left (hE1 k)) (sE1.add sE2) _ _ _
  have hMs : ∀ i j, hatH M κ i j = hatH M κ j i := hatH_symm (fun x => by
    ext i j; simp only [M, divSq, Matrix.transpose_apply, Matrix.of_apply, (hsym x).apply i j]) κ
  obtain ⟨f, hf⟩ := exists_basis_last (e := r⁻¹ • κ) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  have hκf : r • f 2 = κ := by rw [hf, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h21 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h22 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set τ := r / √2
  have hτ : 0 < τ := by positivity
  have hτr : τ ≤ r := div_le_self hr.le h21
  have hτ2 : τ ^ 2 = r ^ 2 / 2 := by simp only [τ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hττ : τ₀ ≤ τ := by
    rw [le_div_iff₀ h2]; nlinarith
  have hsm : C * τ ^ 2 * δ ^ 2 ≤ 1 := by
    have : 0 ≤ C * r ^ 2 * δ ^ 2 := by positivity
    rw [hτ2]; linarith
  have hq : ∀ j, ‖∑ i, (f 2 i : ℂ) * hatH M κ i j‖ ≤ (Q + n) / r := fun j => by
    have h3 := (hg j).trans (add_le_add hQ2 le_rfl)
    have h4 : ∑ i, (κ i : ℂ) * hatH M κ i j = (r : ℂ) * ∑ i, (f 2 i : ℂ) * hatH M κ i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h5 : (κ i : ℂ) = (r : ℂ) * f 2 i := by
        rw [← ofReal_mul, ← smul_eq_mul, ← PiLp.smul_apply, hκf]
      rw [h5]; ring
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at h3
    rw [le_div_iff₀ hr]; linarith
  have hfin := entry_le_of_frames hMs hr f hq (P := ε / 32 * τ ^ 2 * Q + C * τ ^ 3 * X)
    (fun b b' h => (hpair b b' τ κ hττ (by rwa [hκf] at h) H δ hHm hHs hHb hδ hsm hcor).trans
      (add_le_add (mul_le_mul_of_nonneg_left hQ1 (by positivity)) le_rfl)) i j
  refine hfin.trans ?_
  have h5 : (ε / 32 * τ ^ 2 * Q + C * τ ^ 3 * X) / r ^ 2 ≤ ε / 64 * Q + C * r * X := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : τ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hτ.le hτr 3
    calc _ ≤ ε / 32 * τ ^ 2 * Q + C * r ^ 3 * X := by gcongr
      _ = _ := by rw [hτ2]; ring
  have h7 : Q / r ≤ ε / 32 * Q := by
    rw [div_le_iff₀ hr]
    have h8 : 1 ≤ ε / 32 * r := by
      rw [div_le_iff₀ hε] at hrε; linarith
    nlinarith
  have h9 : 0 ≤ ε * Q := by positivity
  have h10 : (Q + n) / r = Q / r + n / r := add_div _ _ _
  rw [h10]
  linarith

/-! ### The estimate in `L²` -/

/-- Cauchy-Schwarz for a sum with weights. -/
theorem sq_tsum_le {E m : K3 → ℝ} {c : ℝ} (h0 : ∀ k, 0 ≤ E k) (hE : Summable E)
    (hm : ∀ k, 0 ≤ m k) (hc : ∀ k, m k ≤ c) :
    (∑' k, E k * m k) ^ 2 ≤ (∑' k, E k) * ∑' k, E k * m k ^ 2 := by
  have s1 : Summable fun k => E k * m k := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (h0 k) (hm k)) (fun k => mul_le_mul_of_nonneg_left (hc k) (h0 k))
    (hE.mul_right c)
  have s2 : Summable fun k => E k * m k ^ 2 := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (h0 k) (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm k) (hc k) 2) (h0 k))
    (hE.mul_right (c ^ 2))
  set A := ∑' k, E k * m k
  set T := ∑' k, E k
  set S := ∑' k, E k * m k ^ 2
  have hT : 0 ≤ T := tsum_nonneg h0
  have key : ∀ t : ℝ, 2 * t * A - t ^ 2 * T ≤ S := fun t => by
    have h1 := ((s1.hasSum.mul_left (2 * t)).sub (hE.hasSum.mul_left (t ^ 2)))
    exact hasSum_le (fun k => by nlinarith [mul_nonneg (h0 k) (sq_nonneg (m k - t))]) h1 s2.hasSum
  rcases hT.eq_or_lt with h | h
  · have hz : ∀ k, E k = 0 := fun k => le_antisymm ((hE.le_tsum k fun j _ => h0 j).trans h.symm.le)
      (h0 k)
    have : A = 0 := by simp only [A, hz, zero_mul, tsum_zero]
    rw [this, ← h]; simp
  · have h1 := key (A / T)
    have h2 : 2 * (A / T) * A - (A / T) ^ 2 * T = A ^ 2 / T := by field_simp; ring
    rw [h2, div_le_iff₀ h] at h1
    linarith

/-- **A summable lattice weight acts boundedly on `L²`.** -/
theorem setIntegral_shift_le {E : K3 → ℝ} (h0 : ∀ k, 0 ≤ E k) (hE : Summable E) {m : R3 → ℝ}
    (hmc : Continuous m) (hm : ∀ κ, 0 ≤ m κ) {c : ℝ} (hc : ∀ κ, m κ ≤ c)
    (hm2 : Integrable fun κ => m κ ^ 2) (s : K3 → R3) {B : Set R3} (hB : volume B < ⊤) :
    IntegrableOn (fun κ => (∑' k, E k * m (κ + s k)) ^ 2) B ∧
      ∫ κ in B, (∑' k, E k * m (κ + s k)) ^ 2 ≤ (∑' k, E k) ^ 2 * ∫ κ, m κ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
  have hc0 : 0 ≤ c := (hm 0).trans (hc 0)
  have cT : Continuous fun κ => ∑' k, E k * m (κ + s k) := by
    refine continuous_tsum (u := fun k => E k * c) (fun k => by fun_prop) (hE.mul_right c)
      fun k κ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (h0 k) (hm _))]
    exact mul_le_mul_of_nonneg_left (hc _) (h0 k)
  have hb : ∀ κ, (∑' k, E k * m (κ + s k)) ^ 2 ≤ ((∑' k, E k) * c) ^ 2 := fun κ => by
    refine pow_le_pow_left₀ (tsum_nonneg fun k => mul_nonneg (h0 k) (hm _)) ?_ 2
    rw [← tsum_mul_right]
    exact (Summable.of_nonneg_of_le (fun k => mul_nonneg (h0 k) (hm _))
      (fun k => mul_le_mul_of_nonneg_left (hc _) (h0 k)) (hE.mul_right c)).tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (hc _) (h0 k)) (hE.mul_right c)
  have i1 : IntegrableOn (fun κ => (∑' k, E k * m (κ + s k)) ^ 2) B :=
    (integrable_const (((∑' k, E k) * c) ^ 2)).mono' (cT.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun κ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb κ)
  refine ⟨i1, ?_⟩
  have hT : 0 ≤ ∑' k, E k := tsum_nonneg h0
  have i2 : ∀ k, IntegrableOn (fun κ => E k * m (κ + s k) ^ 2) B := fun k =>
    ((hm2.comp_add_right (s k)).const_mul (E k)).integrableOn
  have hle : ∀ k, ∫ κ in B, E k * m (κ + s k) ^ 2 ≤ E k * ∫ κ, m κ ^ 2 := fun k => by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h0 k)
    refine (setIntegral_le_integral (hm2.comp_add_right (s k))
      (Eventually.of_forall fun κ => sq_nonneg _)).trans_eq ?_
    exact integral_add_right_eq_self (fun κ => m κ ^ 2) (s k)
  have hnn : ∀ k, 0 ≤ ∫ κ in B, E k * m (κ + s k) ^ 2 := fun k =>
    integral_nonneg fun κ => mul_nonneg (h0 k) (sq_nonneg _)
  have hsum : Summable fun k => ∫ κ in B, E k * m (κ + s k) ^ 2 :=
    Summable.of_nonneg_of_le hnn hle (hE.mul_right _)
  have h1 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict B) i2 (by
    simpa only [Real.norm_of_nonneg (mul_nonneg (h0 _) (sq_nonneg _))] using hsum)
  have cS : Continuous fun κ => ∑' k, E k * m (κ + s k) ^ 2 := by
    refine continuous_tsum (u := fun k => E k * c ^ 2) (fun k => by fun_prop) (hE.mul_right _)
      fun k κ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (h0 k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm _) (hc _) 2) (h0 k)
  have i3 : IntegrableOn (fun κ => ∑' k, E k * m (κ + s k) ^ 2) B := by
    refine (integrable_const ((∑' k, E k) * c ^ 2)).mono' cS.aestronglyMeasurable
      (Eventually.of_forall fun κ => ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg fun k => mul_nonneg (h0 k) (sq_nonneg _)),
      ← tsum_mul_right]
    have hl : ∀ k, E k * m (κ + s k) ^ 2 ≤ E k * c ^ 2 := fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm _) (hc _) 2) (h0 k)
    exact (Summable.of_nonneg_of_le (fun k => mul_nonneg (h0 k) (sq_nonneg _)) hl
      (hE.mul_right _)).tsum_le_tsum hl (hE.mul_right _)
  calc _ ≤ ∫ κ in B, (∑' k, E k) * ∑' k, E k * m (κ + s k) ^ 2 :=
        integral_mono i1 (i3.const_mul _) fun κ =>
          sq_tsum_le h0 hE (fun k => hm _) fun k => hc _
    _ = (∑' k, E k) * ∑' k, ∫ κ in B, E k * m (κ + s k) ^ 2 := by
        rw [integral_const_mul, h1.tsum_eq]
    _ ≤ (∑' k, E k) * ∑' k, E k * ∫ κ, m κ ^ 2 := by
        gcongr
        · exact hE.mul_right _
        · exact hle _
    _ = _ := by rw [tsum_mul_right]; ring

/-- The bound `|κ · M̂(κ)| ≤ S(κ) + N(κ)`, with a remainder `N` such that `N / |κ|` has a small
`L²` norm at high frequencies, relative to `X`. -/
structure DivDefect (θ : ℝ) (E : K3 → ℝ) (Λ s : ℝ) (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ)
    (N : R3 → ℝ) : Prop where
  nonneg : ∀ κ, 0 ≤ N κ
  bound : ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH M κ i j‖ ≤ shiftSum θ E M κ + N κ
  int : ∀ K : ℝ, 1 ≤ K → IntegrableOn (fun κ => (N κ / ‖κ‖) ^ 2) {κ : R3 | K ≤ ‖κ‖}
  tail : ∀ K : ℝ, 1 ≤ K → ∫ κ in {κ : R3 | K ≤ ‖κ‖}, (N κ / ‖κ‖) ^ 2 ≤ Λ * (K⁻¹ + s) * X

/-- **The high frequencies.** For `ε > 0` there is `K` such that every normalised perturbation `H`
that the data do not see satisfies, as long as `C ρ² δ² ≤ 1`,
`∑ ∫_{K ≤ |κ| ≤ ρ} |M̂|² ≤ ε ∫ |H|² + C ρ⁵ (∫ |H|²)²`, where `M = γ⁻² H`. -/
theorem exists_high_frequency {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') {γ : R3 → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) {E₂ : K3 → ℝ} (hE2 : ∀ k, 0 ≤ E₂ k)
    (sE2 : Summable E₂) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ K s₀ : ℝ, 1 ≤ K ∧ 0 < s₀ ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ), (∀ i j, Measurable fun x => H x i j) →
        (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, frobSq (H x) ≤ δ ^ 2) →
        0 ≤ δ → C * ρ ^ 2 * δ ^ 2 ≤ 1 → (∀ x, (H x).IsSymm) → ∀ (N : R3 → ℝ) (s : ℝ), s ≤ s₀ →
        DivDefect (1 / (2 * R')) E₂ Λ s (divSq γ H) (∫ x, frobSq (H x)) N →
        HasCorrectors γ H R R' →
          ∑ i, ∑ j, ∫ κ in {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}, ‖hatH (divSq γ H) κ i j‖ ^ 2 ≤
            ε * (∫ x, frobSq (H x)) + C * ρ ^ 5 * (∫ x, frobSq (H x)) ^ 2 := by
  obtain ⟨E, C, hE0, hE, hC, hpt⟩ := exists_pointwise_bound hR hRR (L := 2 * R') le_rfl hγ hpos
    hE2 sE2
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (continuous_inv_sq hγ hpos).continuousOn
  set v := volume.real (Metric.closedBall (0 : R3) 1)
  have hv : 0 ≤ v := measureReal_nonneg
  set A : ℝ := (∑' k, E k) ^ 2 * ((2 * Real.pi) ^ 3 * G ^ 2)
  have hA : 0 ≤ A := by positivity
  refine ⟨C + 27 * C ^ 2 * v, by positivity, fun ε hε hε1 => ?_⟩
  set ε' := ε / (4374 * A + 1)
  have hε' : 0 < ε' := by positivity
  have hε'ε : ε' ≤ ε := div_le_self hε.le (by linarith)
  have hε1' : ε' ≤ 1 := hε'ε.trans hε1
  have hεA : 4374 * ε' ^ 2 * A ≤ ε := by
    have h1 : ε' * (4374 * A + 1) = ε := by simp only [ε']; field_simp
    have h2 : ε' ^ 2 ≤ ε' := by nlinarith
    nlinarith
  obtain ⟨K₁, hK₁, hpt⟩ := hpt ε' hε' hε1'
  set K : ℝ := max K₁ (73008 * Λ / ε)
  have hK1 : K₁ ≤ K := le_max_left _ _
  have hK : 1 ≤ K := hK₁.trans hK1
  have hKΛ : 36504 * Λ * K⁻¹ ≤ ε / 2 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hε).1 (le_max_right K₁ (73008 * Λ / ε))
    linarith
  set s₀ : ℝ := ε / (73008 * Λ + 1)
  have hsΛ : 36504 * Λ * s₀ ≤ ε / 2 := by
    simp only [s₀]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨K, s₀, hK, by positivity,
    fun ρ hρ H δ hHm hHs hHb hδ hsmall hsym N s hss hN hcor => ?_⟩
  set M := divSq γ H
  set X := ∫ x, frobSq (H x)
  have hX : 0 ≤ X := integral_nonneg fun x => by unfold frobSq; positivity
  set B : Set R3 := {κ : R3 | K ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ}
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hBs : B ⊆ Metric.closedBall (0 : R3) ρ := fun κ hκ => by simpa using hκ.2
  have hBv : volume B < ⊤ := (measure_mono hBs).trans_lt measure_closedBall_lt_top
  have hBr : volume.real B ≤ ρ ^ 3 * v := by
    refine (measureReal_mono hBs measure_closedBall_lt_top.ne).trans_eq ?_
    rw [Measure.real, Measure.addHaar_closedBall' volume _ hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [v, Measure.real]
  have hM1 : ∀ i j, Integrable fun x => (M x i j : ℂ) := integrable_divSq hγ hpos hHm hHs hHb
  have hH2 := memLp_entry hHm hHs hHb
  have hH0 : ∀ i j x, x ∉ Metric.closedBall (0 : R3) R → (H x i j : ℂ) = 0 := fun i j x hx => by
    simp [hHs x hx]
  have hM2 : ∀ i j, MemLp (fun x => (M x i j : ℂ)) 2 := fun i j => by
    have := memLp_mul_ball (continuous_inv_sq hγ hpos) (hH2 i j) (hH0 i j)
    simpa only [M, divSq_eq, mul_comm] using this
  -- `∫ |M̂ᵢⱼ|² ≤ (2π)³ G² X`
  have hPl : ∀ i j, ∫ κ, ‖hatH M κ i j‖ ^ 2 ≤ (2 * Real.pi) ^ 3 * G ^ 2 * X := fun i j => by
    have h1 : ∫ κ, ‖hatH M κ i j‖ ^ 2 = (2 * Real.pi) ^ 3 * ∫ x, ‖(M x i j : ℂ)‖ ^ 2 :=
      integral_norm_sq_hat (hM1 i j) (hM2 i j)
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono (hM2 i j).norm.integrable_sq
      ((integrable_frobSq hHm hHs hHb).const_mul _) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have h2 : ‖(H x i j : ℂ)‖ ^ 2 ≤ frobSq (H x) := by
        rw [norm_real, Real.norm_eq_abs, sq_abs]
        exact (Finset.single_le_sum (f := fun j => H x i j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, H x i j ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      simp only [M, divSq_eq]
      rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hG x hx) 2) h2 (sq_nonneg _)
        (sq_nonneg _)
    · have h3 : 0 ≤ frobSq (H x) := by unfold frobSq; positivity
      simp only [M, divSq_eq, hH0 i j x hx, zero_mul, norm_zero]
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) h3
  have hcont : ∀ i j, Continuous fun κ => ‖hatH M κ i j‖ := fun i j =>
    (continuous_hat (hM1 i j)).norm
  have hsq : ∀ i j, Integrable fun κ => ‖hatH M κ i j‖ ^ 2 := fun i j => by
    have h0 : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
    have h1 := (integrable_comp_smul_iff volume _ h0).2
      (FourierPlancherelL1L2.memLp_two_fourier (hM1 i j) (hM2 i j)).norm.integrable_sq
    refine h1.congr (Eventually.of_forall fun κ => ?_)
    have h2 : hatH M κ i j = hat (fun x => (M x i j : ℂ)) κ := rfl
    simp only [h2, hat_eq_fourier]
  set T : Fin 3 → Fin 3 → R3 → ℝ := fun i j κ =>
    ∑' k, E k * ‖hatH M (κ + (1 / (2 * R')) • lat k 0) i j‖
  have hT := fun i j => setIntegral_shift_le hE0 hE (hcont i j) (fun κ => norm_nonneg _)
    (fun κ => norm_hatH_le κ i j) (hsq i j) (fun k => (1 / (2 * R')) • lat k 0) hBv
  have hTi : ∀ i j, IntegrableOn (fun κ => T i j κ ^ 2) B := fun i j => (hT i j).1
  have hTb : ∀ i j, ∫ κ in B, T i j κ ^ 2 ≤ A * X := fun i j => by
    refine (hT i j).2.trans ((mul_le_mul_of_nonneg_left (hPl i j) (sq_nonneg _)).trans_eq ?_)
    simp only [A]; ring
  have hIc : IntegrableOn (fun _ : R3 => 3 * (C * ρ * X) ^ 2) B := integrableOn_const hBv.ne
  have hBK : B ⊆ {κ : R3 | K ≤ ‖κ‖} := fun κ hκ => hκ.1
  have hNi : IntegrableOn (fun κ => 2028 * (N κ / ‖κ‖) ^ 2) B :=
    ((hN.int K hK).mono_set hBK).const_mul _
  have hNt : ∫ κ in B, 2028 * (N κ / ‖κ‖) ^ 2 ≤ 2028 * (Λ * (K⁻¹ + s₀) * X) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (setIntegral_mono_set (hN.int K hK) (Eventually.of_forall fun κ => sq_nonneg _)
      (Eventually.of_forall hBK)).trans ((hN.tail K hK).trans ?_)
    gcongr
  have hpp : ∀ i j, ∀ κ ∈ B, ‖hatH M κ i j‖ ^ 2 ≤
      27 * ε' ^ 2 * (∑ i, ∑ j, T i j κ ^ 2) + 3 * (C * ρ * X) ^ 2 +
        2028 * (N κ / ‖κ‖) ^ 2 := fun i j κ hκ => by
    have hs : C * ‖κ‖ ^ 2 * δ ^ 2 ≤ 1 := by
      refine le_trans ?_ hsmall
      have h1 : ‖κ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ.2 2
      have h2 : C ≤ C + 27 * C ^ 2 * v := le_add_of_nonneg_right (by positivity)
      gcongr
    have h1 := hpt κ (hK1.trans hκ.1) H δ hHm hHs hHb hδ hs hsym (N κ) (hN.nonneg κ)
      (hN.bound κ) hcor i j
    have h2 : C * ‖κ‖ * X ≤ C * ρ * X := by have := hκ.2; gcongr
    set Q := shiftSum (1 / (2 * R')) E M κ
    have hQ2 : Q ^ 2 ≤ 9 * ∑ i, ∑ j, T i j κ ^ 2 := by
      have e : Q = ∑ i, ∑ j, T i j κ := rfl
      have c1 : ∀ t : Fin 3 → ℝ, (∑ i, t i) ^ 2 ≤ 3 * ∑ i, t i ^ 2 := fun t => by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := t)
      calc Q ^ 2 ≤ 3 * ∑ i, (∑ j, T i j κ) ^ 2 := by rw [e]; exact c1 _
        _ ≤ 3 * ∑ i, 3 * ∑ j, T i j κ ^ 2 := by gcongr with i; exact c1 _
        _ = _ := by rw [← Finset.mul_sum]; ring
    have h3 : ‖hatH M κ i j‖ ^ 2 ≤ (ε' * Q + C * ρ * X + 26 * (N κ / ‖κ‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans (by linarith)) 2
    set u := ε' * Q
    set u' := C * ρ * X
    set u'' := 26 * (N κ / ‖κ‖)
    have h4 : (u + u' + u'') ^ 2 ≤ 3 * u ^ 2 + 3 * u' ^ 2 + 3 * u'' ^ 2 := by
      nlinarith [sq_nonneg (u - u'), sq_nonneg (u - u''), sq_nonneg (u' - u'')]
    have h5 : u ^ 2 ≤ ε' ^ 2 * (9 * ∑ i, ∑ j, T i j κ ^ 2) := by
      simp only [u, mul_pow]; exact mul_le_mul_of_nonneg_left hQ2 (sq_nonneg ε')
    have h6 : u'' ^ 2 = 676 * (N κ / ‖κ‖) ^ 2 := by simp only [u'']; ring
    linarith
  have hone : ∀ i j, ∫ κ in B, ‖hatH M κ i j‖ ^ 2 ≤
      27 * ε' ^ 2 * (9 * (A * X)) + 3 * (C * ρ * X) ^ 2 * (ρ ^ 3 * v) +
        2028 * (Λ * (K⁻¹ + s₀) * X) := fun i j => by
    have iS : IntegrableOn (fun κ => ∑ i, ∑ j, T i j κ ^ 2) B :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTi i j
    have iA : IntegrableOn (fun κ => 27 * ε' ^ 2 * (∑ i, ∑ j, T i j κ ^ 2) +
        3 * (C * ρ * X) ^ 2) B := (iS.const_mul _).add hIc
    refine (setIntegral_mono_on (hsq i j).integrableOn (iA.add hNi) hBm (hpp i j)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add iA hNi]
    refine add_le_add ?_ hNt
    rw [integral_add (iS.const_mul _) hIc, integral_const_mul, setIntegral_const, smul_eq_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTi i j]
    have h1 : ∑ i, ∫ κ in B, ∑ j, T i j κ ^ 2 ≤ 9 * (A * X) := by
      calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, A * X := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [integral_finsetSum _ fun j _ => hTi i j]
            exact Finset.sum_le_sum fun j _ => hTb i j
        _ = _ := by simp; ring
    refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hBr (by positivity)
  calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
        (27 * ε' ^ 2 * (9 * (A * X)) + 3 * (C * ρ * X) ^ 2 * (ρ ^ 3 * v) +
          2028 * (Λ * (K⁻¹ + s₀) * X)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hone i j
    _ = 2187 * ε' ^ 2 * A * X + 27 * C ^ 2 * v * ρ ^ 5 * X ^ 2 +
          18252 * Λ * (K⁻¹ + s₀) * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by
        have h1 : 0 ≤ C * ρ ^ 5 * X ^ 2 := by positivity
        have h2 := mul_le_mul_of_nonneg_right hεA hX
        have h3 := mul_le_mul_of_nonneg_right hKΛ hX
        have h4 := mul_le_mul_of_nonneg_right hsΛ hX
        linarith

end MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
