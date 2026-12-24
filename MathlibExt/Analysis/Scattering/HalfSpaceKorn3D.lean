/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
public import MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D

/-!
# Korn's inequality on a coordinate half-space (`AH79B` rung 5, part 2)

Vector fields are families `V : Fin 3 → ℝ³ → ℝ` of components; `str V i m = ∂ₘVᵢ + ∂ᵢVₘ`.

* `korn_compact`: `‖∂ₘWᵢ‖_{L²(ℝ³)} ≤ Σ ‖str W‖_{L²(ℝ³)}` for `C²` compactly supported `W`.
* `str_nitsche`: the reflected field `Uᵢ = extR … (Vᵢ)` with the Nitsche weights satisfies
  `str U i m = Σₖ wₖ ρᵢ ρₘ (str V i m) ∘ refl k` off the half-space.
* `korn_halfSpace` (**capstone**): for every radius `R₀` there is `K < ∞` such that for every
  half-space `H = {0 ≤ σ(xⱼ - c)}` (`σ ≠ 0`) and every `C²` field `V` with `Vᵢ ∈ L²(ℝ³)`,
  `‖Vᵢ‖_{L²(H ∩ B)} , ‖∂ₘVᵢ‖_{L²(H ∩ B)} ≤ K Σ ‖str V‖_{L²(H)}`, `B` the ball of radius `R₀`.
  `K` does not depend on the half-space.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff NNReal InnerProductSpace

namespace MathlibExt.Analysis.Scattering.HalfSpaceKorn3D

open MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D (integral_fderiv_mul_fderiv_swap)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `∂ₘ f`. -/
def pdv (f : R3 → ℝ) (m : Fin 3) (x : R3) : ℝ := fderiv ℝ f x (ej m)

/-- `∂ₘVᵢ + ∂ᵢVₘ`. -/
def str (V : Fin 3 → R3 → ℝ) (i m : Fin 3) (x : R3) : ℝ := pdv (V i) m x + pdv (V m) i x

theorem continuous_pdv {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (m : Fin 3) : Continuous (pdv f m) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_str {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i)) (i m : Fin 3) :
    Continuous (str V i m) :=
  (continuous_pdv (hV i) m).add (continuous_pdv (hV m) i)

/-- Total `L²(A)` strain. -/
def strN (V : Fin 3 → R3 → ℝ) (A : Set R3) : ℝ≥0∞ :=
  ∑ i, ∑ m, eLpNorm (str V i m) 2 (volume.restrict A)

theorem str_le_strN (V : Fin 3 → R3 → ℝ) (A : Set R3) (i m : Fin 3) :
    eLpNorm (str V i m) 2 (volume.restrict A) ≤ strN V A :=
  (Finset.single_le_sum (f := fun m => eLpNorm (str V i m) 2 (volume.restrict A))
    (fun _ _ => zero_le) (Finset.mem_univ m)).trans
    (Finset.single_le_sum (f := fun i => ∑ m, eLpNorm (str V i m) 2 (volume.restrict A))
      (fun _ _ => zero_le) (Finset.mem_univ i))

/-! ## Korn on `ℝ³` for compactly supported fields -/

theorem toReal_eLpNorm_sq {μ : Measure R3} {f : R3 → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

/-- `‖∂ₘWᵢ‖_{L²} ≤ Σ ‖str W‖_{L²}` for compactly supported `C²` fields. -/
theorem korn_compact {W : Fin 3 → R3 → ℝ} (hW : ∀ i, ContDiff ℝ 2 (W i))
    (hc : ∀ i, HasCompactSupport (W i)) (i m : Fin 3) :
    eLpNorm (pdv (W i) m) 2 volume ≤ ∑ i, ∑ m, eLpNorm (str W i m) 2 volume := by
  have hW1 : ∀ i, ContDiff ℝ 1 (W i) := fun i => (hW i).of_le (by norm_num)
  have hpc : ∀ i m, HasCompactSupport (pdv (W i) m) := fun i m => (hc i).fderiv_apply (𝕜 := ℝ) _
  have hsc : ∀ i m, HasCompactSupport (str W i m) := fun i m => (hpc i m).add (hpc m i)
  have hpL : ∀ i m, MemLp (pdv (W i) m) 2 volume := fun i m =>
    (continuous_pdv (hW1 i) m).memLp_of_hasCompactSupport (hpc i m)
  have hsL : ∀ i m, MemLp (str W i m) 2 volume := fun i m =>
    (continuous_str hW1 i m).memLp_of_hasCompactSupport (hsc i m)
  have hI : ∀ i m k l, Integrable fun x => pdv (W i) m x * pdv (W k) l x := fun i m k l =>
    (hpL i m).integrable_mul (hpL k l)
  -- `∫ Σ str² = 2 ∫ Σ (∂W)² + 2 ∫ (div W)²`
  have hswap : ∀ a b : Fin 3, ∫ x, pdv (W a) b x * pdv (W b) a x =
      ∫ x, pdv (W a) a x * pdv (W b) b x := fun a b =>
    integral_fderiv_mul_fderiv_swap (hW a) (hW b) (hc b) _ _
  have hsq : ∀ a b, ∫ x, str W a b x ^ 2 = (∫ x, pdv (W a) b x ^ 2) + (∫ x, pdv (W b) a x ^ 2) +
      2 * ∫ x, pdv (W a) a x * pdv (W b) b x := fun a b => by
    have h1 : Integrable fun x => pdv (W a) b x ^ 2 := (hpL a b).integrable_sq
    have h2 : Integrable fun x => pdv (W b) a x ^ 2 := (hpL b a).integrable_sq
    have h3 : Integrable fun x => 2 * (pdv (W a) b x * pdv (W b) a x) := (hI a b b a).const_mul 2
    have h12 : Integrable fun x => pdv (W a) b x ^ 2 + pdv (W b) a x ^ 2 := h1.add h2
    rw [← hswap a b, ← integral_const_mul, ← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [str]; ring)
  have hdiv : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∫ x, pdv (W a) a x * pdv (W b) b x := by
    have : ∑ a : Fin 3, ∑ b : Fin 3, ∫ x, pdv (W a) a x * pdv (W b) b x =
        ∫ x, (∑ a : Fin 3, pdv (W a) a x) ^ 2 := by
      simp_rw [← integral_finsetSum _ fun b _ => hI _ _ b b]
      rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a a b b]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [sq, Finset.sum_mul_sum]
    rw [this]
    exact integral_nonneg fun x => sq_nonneg _
  set s : Fin 3 → Fin 3 → ℝ := fun a b => (eLpNorm (str W a b) 2 volume).toReal with hs
  have hs0 : ∀ a b, 0 ≤ s a b := fun a b => ENNReal.toReal_nonneg
  have hJ0 : ∀ a b, 0 ≤ ∫ x, pdv (W a) b x ^ 2 := fun a b => integral_nonneg fun x => sq_nonneg _
  have hle : ∫ x, pdv (W i) m x ^ 2 ≤ ∑ a, ∑ b, s a b ^ 2 := by
    have h1 : ∫ x, pdv (W i) m x ^ 2 ≤ ∑ a, ∑ b, ∫ x, pdv (W a) b x ^ 2 :=
      (Finset.single_le_sum (f := fun b => ∫ x, pdv (W i) b x ^ 2) (fun b _ => hJ0 i b)
        (Finset.mem_univ m)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ∫ x, pdv (W a) b x ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => hJ0 a b) (Finset.mem_univ i))
    have h2 : ∑ a, ∑ b, s a b ^ 2 = 2 * (∑ a, ∑ b, ∫ x, pdv (W a) b x ^ 2) +
        2 * ∑ a : Fin 3, ∑ b : Fin 3, ∫ x, pdv (W a) a x * pdv (W b) b x := by
      simp only [hs, toReal_eLpNorm_sq (hsL _ _), hsq, Fin.sum_univ_three]
      ring
    have h3 : 0 ≤ ∑ a, ∑ b, ∫ x, pdv (W a) b x ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hJ0 a b
    linarith
  have hle2 : ∑ a, ∑ b, s a b ^ 2 ≤ (∑ a, ∑ b, s a b) ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => hs0 p.1 p.2
  have hfin : ∑ i, ∑ m, eLpNorm (str W i m) 2 volume ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun a _ => ENNReal.sum_ne_top.2 fun b _ => (hsL a b).eLpNorm_ne_top
  have hsum : (∑ i, ∑ m, eLpNorm (str W i m) 2 volume).toReal = ∑ a, ∑ b, s a b := by
    rw [ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.2 fun b _ => (hsL a b).eLpNorm_ne_top]
    exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_sum fun b _ => (hsL a b).eLpNorm_ne_top
  rw [← ENNReal.toReal_le_toReal (hpL i m).eLpNorm_ne_top hfin, hsum]
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hs0 a b)
  rw [toReal_eLpNorm_sq (hpL i m)]
  exact hle.trans hle2

/-! ## The Nitsche reflection of a vector field -/

/-- `ρ = -(k+1)` for the normal component, `1` for the tangential ones. -/
def rho (j i : Fin 3) (k : Fin 4) : ℝ := if i = j then -((k : ℝ) + 1) else 1

/-- The weights of component `i`. -/
def wC (j i : Fin 3) (k : Fin 4) : ℝ := rho j i k * wN k

theorem isMom_wC (j i : Fin 3) : IsMom (wC j i) := by
  by_cases h : i = j
  · have : wC j i = wNn := funext fun k => by simp [wC, rho, h, wNn]
    rw [this]; exact isMom_wNn
  · have : wC j i = wN := funext fun k => by simp [wC, rho, h]
    rw [this]; exact isMom_wN

theorem reflL_ej (j m : Fin 3) (k : Fin 4) : reflL j k (ej m) = rho j m k • ej m := by
  rw [reflL_apply]
  by_cases h : m = j
  · subst h
    simp only [rho, ↓reduceIte, PiLp.single_apply, mul_one]
    rw [← one_smul ℝ (ej m), smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  · simp [rho, h, Ne.symm h]

/-- The reflected vector field. -/
def nit (j : Fin 3) (c σ : ℝ) (V : Fin 3 → R3 → ℝ) (i : Fin 3) : R3 → ℝ :=
  extR j c σ (wC j i) (V i)

variable {V : Fin 3 → R3 → ℝ} {j : Fin 3} {c σ : ℝ}

theorem contDiff_nit (hσ : σ ≠ 0) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i : Fin 3) :
    ContDiff ℝ 2 (nit j c σ V i) := contDiff_extR (isMom_wC j i) hσ (hV i)

theorem pdv_nit_of_mem (hσ : σ ≠ 0) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i m : Fin 3) {x : R3}
    (hx : x ∈ side j c σ) : pdv (nit j c σ V i) m x = pdv (V i) m x := by
  simp only [pdv, nit]
  rw [(fderiv_extR (isMom_wC j i) hσ (hV i) x).1 hx]

theorem pdv_nit_of_notMem (hσ : σ ≠ 0) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i m : Fin 3) {x : R3}
    (hx : x ∉ side j c σ) : pdv (nit j c σ V i) m x =
      ∑ k, wN k * rho j i k * rho j m k * pdv (V i) m (refl j c k x) := by
  simp only [pdv, nit]
  rw [(fderiv_extR (isMom_wC j i) hσ (hV i) x).2 hx,
    fderiv_rsum_apply j c _ ((hV i).differentiable (by norm_num))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [reflL_ej, map_smul, smul_eq_mul, wC]
  ring

/-- Off the half-space the strain of the reflected field is a sum of reflected strains. -/
theorem str_nitsche (hσ : σ ≠ 0) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i m : Fin 3) {x : R3}
    (hx : x ∉ side j c σ) : str (nit j c σ V) i m x =
      ∑ k, wN k * rho j i k * rho j m k * str V i m (refl j c k x) := by
  simp only [str, pdv_nit_of_notMem hσ hV _ _ hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem abs_weight_le (j i m : Fin 3) (k : Fin 4) : |wN k * rho j i k * rho j m k| ≤ 320 := by
  have h1 : |wN k| ≤ 20 := by fin_cases k <;> simp [wN] <;> norm_num
  have h2 : ∀ i, |rho j i k| ≤ 4 := fun i => by
    have hk : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hk0 : (0 : ℝ) ≤ k := by positivity
    unfold rho
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
    · norm_num
  rw [abs_mul, abs_mul]
  calc |wN k| * |rho j i k| * |rho j m k| ≤ 20 * 4 * 4 := by
        gcongr
        · exact h2 i
        · exact h2 m
    _ = 320 := by norm_num

theorem eLpNorm_str_nit_le (hσ : σ ≠ 0) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i m : Fin 3) :
    eLpNorm (str (nit j c σ V) i m) 2 volume ≤
      1281 * eLpNorm (str V i m) 2 (volume.restrict (side j c σ)) := by
  have hS := measurableSet_side j c σ
  have hcs : Continuous (str V i m) := continuous_str (fun i => (hV i).of_le (by norm_num)) i m
  set N := eLpNorm (str V i m) 2 (volume.restrict (side j c σ))
  refine (eLpNorm_le_add_compl _ hS).trans ?_
  have h1 : eLpNorm (str (nit j c σ V) i m) 2 (volume.restrict (side j c σ)) = N :=
    eLpNorm_congr_ae ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => by
      simp only [str, pdv_nit_of_mem hσ hV _ _ hx]))
  have h2 : eLpNorm (str (nit j c σ V) i m) 2 (volume.restrict (side j c σ)ᶜ) ≤
      ∑ _k : Fin 4, 320 * N := by
    let h : Fin 4 → R3 → ℝ := fun k => (wN k * rho j i k * rho j m k) • (str V i m ∘ refl j c k)
    have hc : eLpNorm (str (nit j c σ V) i m) 2 (volume.restrict (side j c σ)ᶜ) =
        eLpNorm (∑ k, h k) 2 (volume.restrict (side j c σ)ᶜ) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hS.compl).2 (Eventually.of_forall fun x hx => by
        simp [str_nitsche hσ hV i m hx, h]))
    refine hc.trans_le ((eLpNorm_sum_four_le h _).trans (Finset.sum_le_sum fun k _ => ?_))
    refine (eLpNorm_const_smul_le (c := wN k * rho j i k * rho j m k)).trans ?_
    refine mul_le_mul' ?_
      (eLpNorm_comp_refl_le hcs j c k _ _ hS fun x hx => refl_mem_side k hx)
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal (abs_weight_le j i m k)).trans (by simp)
  refine (add_le_add h1.le h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## Cutoffs at scale `n` -/

/-- A fixed smooth cutoff, `1` on the unit ball. -/
def chi0 : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `n + 1`. -/
def chiN (n : ℕ) (x : R3) : ℝ := chi0 (((n : ℝ) + 1)⁻¹ • x)

theorem contDiff_chiN (n : ℕ) {r : ℕ∞} : ContDiff ℝ r (chiN n) :=
  chi0.contDiff.comp (contDiff_const_smul _)

theorem hasCompactSupport_chiN (n : ℕ) : HasCompactSupport (chiN n) :=
  chi0.hasCompactSupport.comp_smul (by positivity)

theorem abs_chiN_le (n : ℕ) (x : R3) : |chiN n x| ≤ 1 := by
  rw [chiN, abs_of_nonneg chi0.nonneg]; exact chi0.le_one

theorem chiN_eq_one {n : ℕ} {x : R3} (hx : ‖x‖ ≤ (n : ℝ) + 1) : chiN n x = 1 := by
  refine chi0.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  change _ ≤ (1 : ℝ)
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa using hx

theorem exists_bound_pdv_chiN : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (m : Fin 3) (x : R3),
    |pdv (chiN n) m x| ≤ B * ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨B, hB⟩ := (chi0.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((chi0.contDiff (n := 1)).continuous_fderiv (by norm_num))
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun n m x => ?_⟩
  have h : fderiv ℝ (chiN n) x = ((n : ℝ) + 1)⁻¹ • fderiv ℝ chi0 (((n : ℝ) + 1)⁻¹ • x) :=
    fderiv_comp_smul _
  rw [pdv, h, _root_.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹), mul_comm]
  gcongr
  calc _ ≤ ‖fderiv ℝ chi0 (((n : ℝ) + 1)⁻¹ • x)‖ * ‖ej m‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B := by simpa using hB _

theorem pdv_mul {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (m : Fin 3)
    (x : R3) : pdv (fun y => f y * g y) m x = f x * pdv g m x + g x * pdv f m x := by
  simp only [pdv]
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp

/-- `‖fderiv f‖_{L²} ≤ Σ ‖∂ₘ f‖_{L²}`. -/
theorem norm_fderiv_le_sum (f : R3 → ℝ) (x : R3) : ‖fderiv ℝ f x‖ ≤ ∑ m, ‖pdv f m x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv : v = ∑ m, v m • ej m := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp
  conv_lhs => rw [hv, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v m) (norm_nonneg _)

theorem eLpNorm_fderiv_le_sum {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (μ : Measure R3) :
    eLpNorm (fderiv ℝ f) 2 μ ≤ ∑ m, eLpNorm (pdv f m) 2 μ := by
  refine (eLpNorm_mono_real (g := fun x => ∑ m, ‖pdv f m x‖)
    (hf.continuous_fderiv (by norm_num)).aestronglyMeasurable (norm_fderiv_le_sum f)).trans ?_
  rw [← Finset.sum_fn]
  refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [eLpNorm_norm (pdv f m) (continuous_pdv hf m).aestronglyMeasurable]

theorem eLpNorm_pdv_le (f : R3 → ℝ) (hf : ContDiff ℝ 1 f) (m : Fin 3) (μ : Measure R3) :
    eLpNorm (pdv f m) 2 μ ≤ eLpNorm (fderiv ℝ f) 2 μ :=
  eLpNorm_mono (continuous_pdv hf m).aestronglyMeasurable fun x => by
    simpa [pdv] using (fderiv ℝ f x).le_opNorm (ej m)

/-! ## Korn on a half-space -/

/-- Korn for `L²` fields on `ℝ³` whose strain is `L²`, localized to a ball. -/
theorem korn_L2 {U : Fin 3 → R3 → ℝ} (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hU2 : ∀ i, eLpNorm (U i) 2 volume ≠ ⊤) (R₀ : ℝ) (i m : Fin 3) :
    eLpNorm (pdv (U i) m) 2 (volume.restrict (Metric.closedBall 0 R₀)) ≤
        ∑ i, ∑ m, eLpNorm (str U i m) 2 volume ∧
    eLpNorm (U i) 2 (volume.restrict (Metric.closedBall 0 R₀)) ≤
      (volume (Metric.closedBall (0 : R3) R₀) ^ (1 / 2 - 1 / 6 : ℝ) *
        (3 * SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2)) *
        ∑ i, ∑ m, eLpNorm (str U i m) 2 volume := by
  set Bl := Metric.closedBall (0 : R3) R₀ with hBl
  have hBm : MeasurableSet Bl := Metric.isClosed_closedBall.measurableSet
  have hU1 : ∀ i, ContDiff ℝ 1 (U i) := fun i => (hU i).of_le (by norm_num)
  have hUd : ∀ i, Differentiable ℝ (U i) := fun i => (hU i).differentiable (by norm_num)
  obtain ⟨B, hB0, hB⟩ := exists_bound_pdv_chiN
  set E := ∑ i, ∑ m, eLpNorm (str U i m) 2 volume with hE
  set N := ∑ i, eLpNorm (U i) 2 volume with hN
  have hNt : N ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hU2 i
  let W : ℕ → Fin 3 → R3 → ℝ := fun n i x => chiN n x * U i x
  have hχd : ∀ n, Differentiable ℝ (chiN n) := fun n =>
    (contDiff_chiN n (r := 1)).differentiable (by norm_num)
  have hW : ∀ n i, ContDiff ℝ 2 (W n i) := fun n i => (contDiff_chiN n (r := 2)).mul (hU i)
  have hWc : ∀ n i, HasCompactSupport (W n i) := fun n i => (hasCompactSupport_chiN n).mul_right
  -- strain of the cut-off field
  have hstr : ∀ n a b, eLpNorm (str (W n) a b) 2 volume ≤
      eLpNorm (str U a b) 2 volume + ENNReal.ofReal (B * ((n : ℝ) + 1)⁻¹) * (2 * N) := by
    intro n a b
    have hpt : str (W n) a b = (fun x => chiN n x * str U a b x) +
        ((fun x => pdv (chiN n) b x * U a x) + fun x => pdv (chiN n) a x * U b x) := by
      funext x
      simp only [str, W, Pi.add_apply, pdv_mul (hχd n) (hUd a), pdv_mul (hχd n) (hUd b)]
      ring
    have hc1 : ∀ m, Continuous (pdv (chiN n) m) := fun m => continuous_pdv (contDiff_chiN n) m
    have ht : ∀ a b, eLpNorm (fun x => pdv (chiN n) b x * U a x) 2 volume ≤
        ENNReal.ofReal (B * ((n : ℝ) + 1)⁻¹) * N := fun a b => by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := U a)
        ((hc1 b).mul (hU a).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2).trans
        (mul_le_mul_right (Finset.single_le_sum (f := fun i => eLpNorm (U i) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ a)) _)
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB n b x) (norm_nonneg _)
    rw [hpt]
    refine (eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono ((contDiff_chiN n (r := 0)).continuous.mul
        (continuous_str hU1 a b)).aestronglyMeasurable fun x => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_chiN_le n x)
    · refine (eLpNorm_add_le (p := 2) one_le_two).trans ((add_le_add (ht a b) (ht b a)).trans
        (le_of_eq ?_))
      ring
  set err : ℕ → ℝ≥0∞ := fun n => 9 * (ENNReal.ofReal (B * ((n : ℝ) + 1)⁻¹) * (2 * N)) with herr
  have hstrS : ∀ n, ∑ a, ∑ b, eLpNorm (str (W n) a b) 2 volume ≤ E + err n := fun n => by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hstr n a b).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hE, herr]
    push_cast
    ring
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (B * ((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      simp only [one_div, mul_zero] at h
      simpa using ENNReal.tendsto_ofReal h
    have h2 := ENNReal.Tendsto.mul_const h1 (b := 2 * N)
      (Or.inr (ENNReal.mul_ne_top (by simp) hNt))
    have h3 := ENNReal.Tendsto.const_mul (a := 9) h2 (Or.inr (by simp))
    simpa using h3
  -- on the ball the cut-off field is `U`
  have hev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Metric.ball (0 : R3) (R₀ + 1), chiN n x = 1 := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (R₀ + 1)
    filter_upwards [eventually_ge_atTop n₀] with n hn x hx
    refine chiN_eq_one ?_
    have h1 : ‖x‖ < R₀ + 1 := by simpa using hx
    have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsub : ∀ x ∈ Bl, x ∈ Metric.ball (0 : R3) (R₀ + 1) := fun x hx => by
    have : ‖x‖ ≤ R₀ := by simpa [hBl] using hx
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hgrad : ∀ n i m, eLpNorm (pdv (W n i) m) 2 volume ≤ E + err n := fun n i m =>
    (korn_compact (hW n) (hWc n) i m).trans (hstrS n)
  have hcst : ∀ C : ℝ≥0∞, C ≠ ⊤ → Tendsto (fun n => C * (E + err n)) atTop (𝓝 (C * E)) :=
    fun C hC => by
      have := (tendsto_const_nhds (x := E)).add herr0
      rw [add_zero] at this
      exact ENNReal.Tendsto.const_mul this (Or.inr hC)
  constructor
  · have h := hcst 1 (by simp)
    simp only [one_mul] at h
    refine ge_of_tendsto h ?_
    filter_upwards [hev] with n hn
    refine le_trans (le_of_eq (eLpNorm_congr_ae ((ae_restrict_iff' hBm).2
      (Eventually.of_forall fun x hx => ?_)))) ((eLpNorm_mono_measure _
        Measure.restrict_le_self).trans (hgrad n i m))
    have he : W n i =ᶠ[𝓝 x] U i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hsub x hx)] with y hy
      simp [W, hn y hy]
    simp only [pdv]
    rw [he.fderiv_eq]
  · refine ge_of_tendsto (hcst _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top))) ?_
    filter_upwards [hev] with n hn
    have hW1 : ContDiff ℝ 1 (W n i) := (hW n i).of_le (by norm_num)
    have h6 : eLpNorm (W n i) 6 volume ≤
        SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2 * (3 * (E + err n)) := by
      have h := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure R3)) hW1 (hWc n i)
        (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
      refine (by simpa using h : eLpNorm (W n i) 6 volume ≤ _).trans (mul_le_mul_right ?_ _)
      refine (eLpNorm_fderiv_le_sum hW1 _).trans ((Finset.sum_le_sum fun m _ =>
        hgrad n i m).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 6)
      (μ := volume.restrict Bl) (by norm_num) (hW n i).continuous.aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at h2
    have h3 : eLpNorm (U i) 2 (volume.restrict Bl) = eLpNorm (W n i) 2 (volume.restrict Bl) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hBm).2 (Eventually.of_forall fun x hx => by
        simp [W, hn x (hsub x hx)]))
    rw [h3]
    refine h2.trans ?_
    calc _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2 * (3 * (E + err n))) *
          volume Bl ^ (1 / 2 - 1 / 6 : ℝ) := by
          refine mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h6)
            (le_of_eq ?_)
          simp
      _ = _ := by ring

/-- **Korn on a half-space**, localized to a ball, with a constant independent of the
half-space. -/
theorem korn_halfSpace (R₀ : ℝ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (j : Fin 3) (c σ : ℝ), σ ≠ 0 →
    ∀ V : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 2 (V i)) → (∀ i, eLpNorm (V i) 2 volume ≠ ⊤) →
    ∀ i, eLpNorm (V i) 2 (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) ≤
        K * strN V (side j c σ) ∧
      eLpNorm (fderiv ℝ (V i)) 2 (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) ≤
        K * strN V (side j c σ) := by
  set K₁ : ℝ≥0∞ := volume (Metric.closedBall (0 : R3) R₀) ^ (1 / 2 - 1 / 6 : ℝ) *
        (3 * SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2) with hK₁
  have hK₁t : K₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  refine ⟨(K₁ + 3) * 1281, ENNReal.mul_ne_top (by simp [hK₁t]) (by simp),
    fun j c σ hσ V hV hV2 i => ?_⟩
  have hS := measurableSet_side j c σ
  have hU := fun i => contDiff_nit (j := j) (c := c) hσ hV i
  have hU2 : ∀ i, eLpNorm (nit j c σ V i) 2 volume ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (wtot_ne_top _)
      (ne_top_of_le_ne_top (hV2 i) (eLpNorm_mono_measure _ Measure.restrict_le_self)))
      (eLpNorm_extR_le (hV i))
  have hE : ∑ a, ∑ b, eLpNorm (str (nit j c σ V) a b) 2 volume ≤
      1281 * strN V (side j c σ) := by
    simp only [strN, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => eLpNorm_str_nit_le hσ hV a b
  have hsub : side j c σ ∩ Metric.closedBall 0 R₀ ⊆ Metric.closedBall 0 R₀ := inter_subset_right
  have hSB : MeasurableSet (side j c σ ∩ Metric.closedBall (0 : R3) R₀) :=
    hS.inter Metric.isClosed_closedBall.measurableSet
  have hk := fun m => korn_L2 hU hU2 R₀ i m
  constructor
  · have h1 : eLpNorm (V i) 2 (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) =
        eLpNorm (nit j c σ V i) 2 (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hSB).2 (Eventually.of_forall fun x hx =>
        (extR_of_mem hx.1).symm))
    rw [h1]
    calc _ ≤ K₁ * ∑ a, ∑ b, eLpNorm (str (nit j c σ V) a b) 2 volume :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hk 0).2
      _ ≤ (K₁ + 3) * (1281 * strN V (side j c σ)) := mul_le_mul' le_self_add hE
      _ = _ := by ring
  · have h1 : eLpNorm (fderiv ℝ (V i)) 2
          (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) =
        eLpNorm (fderiv ℝ (nit j c σ V i)) 2
          (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hSB).2 (Eventually.of_forall fun x hx =>
        ((fderiv_extR (isMom_wC j i) hσ (hV i) x).1 hx.1).symm))
    rw [h1]
    calc _ ≤ ∑ m, eLpNorm (pdv (nit j c σ V i) m) 2
            (volume.restrict (side j c σ ∩ Metric.closedBall 0 R₀)) :=
          eLpNorm_fderiv_le_sum ((hU i).of_le (by norm_num)) _
      _ ≤ ∑ _m : Fin 3, ∑ a, ∑ b, eLpNorm (str (nit j c σ V) a b) 2 volume :=
          Finset.sum_le_sum fun m _ => (eLpNorm_mono_measure _
            (Measure.restrict_mono hsub le_rfl)).trans (hk m).1
      _ = 3 * ∑ a, ∑ b, eLpNorm (str (nit j c σ V) a b) 2 volume := by simp
      _ ≤ (K₁ + 3) * (1281 * strN V (side j c σ)) := mul_le_mul' le_add_self hE
      _ = _ := by ring

end MathlibExt.Analysis.Scattering.HalfSpaceKorn3D
