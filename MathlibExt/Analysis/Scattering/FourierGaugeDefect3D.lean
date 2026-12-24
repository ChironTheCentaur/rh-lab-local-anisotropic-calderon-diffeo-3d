/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierGaugePotential3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.CubeKornCorrection3D

/-!
# Stability of the Fourier gauge form on a cube, smooth case (`AH79B` rung 5, part 4)

For a matrix field `S` let `w = Ŝ ξ / |ξ|²` (`wv`) and `defect S = Ŝ - G_ξ w`, the part of `Ŝ`
that is not of the linearized gauge form.

* `exists_potential_residual`: for smooth compactly supported `T` there is a `C²` field
  `V ∈ L²(ℝ³)` with `‖T - Φ(DV)‖_{L²(ℝ³)} ≤ ‖defect T‖_{L²(ℝ³)}` entrywise (Plancherel).
* `exists_gauge_approx_smooth` (**capstone**): for `0 < a₀` and `R` there is `C < ∞` such that,
  whenever `T` vanishes on `outer a`, `a ≥ a₀`, some `C²` field `V⁰` vanishing on `outer a` has
  `‖T - Φ(DV⁰)‖_{L²(B_R)} ≤ C Σ ‖defect T‖_{L²(ℝ³)}`. This is the quantitative form of the
  exact statement that a compactly supported field with zero defect is a gauge direction.
* `eLpNorm_defect_le`: `‖defect S‖₂ ≤ ‖Sᵢⱼ‖₂ + 5 Σ ‖S‖₂` for `S ∈ L¹ ∩ L²`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Complex
open scoped FourierTransform InnerProductSpace Real ContDiff ENNReal

namespace MathlibExt.Analysis.Scattering.FourierGaugeDefect3D

open MathlibExt.Analysis.Scattering.HalfSpaceReflection3D
open MathlibExt.Analysis.Scattering.HalfSpaceKorn3D
open MathlibExt.Analysis.Scattering.CubeKornCorrection3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The part of `Ŝ(ξ)` that is not of the gauge form `G_ξ w`. -/
def defect (S : Fin 3 → Fin 3 → R3 → ℂ) (i j : Fin 3) (ξ : R3) : ℂ :=
  𝓕 (S i j) ξ - gaugeSym ξ (wv S ξ) i j

/-- `Φ(DV)ᵢⱼ = ∂ⱼVᵢ + ∂ᵢVⱼ - δᵢⱼ div V`. -/
def phi (V : Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  str V i j x - if i = j then ∑ m, pdv (V m) m x else 0

theorem norm_coord_mul_wv_le (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) (k m : Fin 3) :
    ‖(ξ m : ℂ) * wv S ξ k‖ ≤ ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa using Finset.sum_nonneg fun j _ => norm_nonneg (𝓕 (S k j) (0 : R3))
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 : ‖(ξ m : ℂ)‖ ≤ ‖ξ‖ := by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le ξ m
  rw [norm_mul]
  calc ‖(ξ m : ℂ)‖ * ‖wv S ξ k‖ ≤ ‖ξ‖ * (‖ξ‖⁻¹ * ∑ j : Fin 3, ‖𝓕 (S k j) ξ‖) :=
        mul_le_mul h1 (norm_wv_le S ξ k) (norm_nonneg _) hpos.le
    _ = _ := by field_simp

/-- `|G_ξ w(ξ)| ≤ 5 Σ |Ŝ(ξ)|`. -/
theorem norm_gaugeSym_wv_le (S : Fin 3 → Fin 3 → R3 → ℂ) (ξ : R3) (i j : Fin 3) :
    ‖gaugeSym ξ (wv S ξ) i j‖ ≤ 5 * ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖ := by
  set N := ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖
  have h : ∀ k m, ‖(ξ m : ℂ) * wv S ξ k‖ ≤ N := fun k m =>
    (norm_coord_mul_wv_le S ξ k m).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖𝓕 (S a b) ξ‖)
        (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ k))
  have hN : 0 ≤ N := (norm_nonneg _).trans (h 0 0)
  have hd : ‖if i = j then ∑ m : Fin 3, (ξ m : ℂ) * wv S ξ m else 0‖ ≤ 3 * N := by
    split_ifs
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => h m m).trans (le_of_eq ?_))
      simp
    · simpa using hN
  have h1 := norm_sub_le ((ξ i : ℂ) * wv S ξ j + (ξ j : ℂ) * wv S ξ i)
    (if i = j then ∑ m : Fin 3, (ξ m : ℂ) * wv S ξ m else 0)
  have h2 := norm_add_le ((ξ i : ℂ) * wv S ξ j) ((ξ j : ℂ) * wv S ξ i)
  have h3 := h j i
  have h4 := h i j
  unfold gaugeSym
  linarith

theorem continuous_fourier {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem aestronglyMeasurable_gaugeSym {S : Fin 3 → Fin 3 → R3 → ℂ}
    (hS : ∀ i j, Continuous (𝓕 (S i j))) (i j : Fin 3) :
    AEStronglyMeasurable (fun ξ => gaugeSym ξ (wv S ξ) i j) := by
  have hc : ∀ m : Fin 3, AEStronglyMeasurable fun ξ : R3 => (ξ m : ℂ) := fun m =>
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous
      |>.aestronglyMeasurable)
  have hw := aestronglyMeasurable_wv hS
  unfold gaugeSym
  refine (((hc i).mul (hw j)).add ((hc j).mul (hw i))).sub ?_
  split_ifs
  · exact Finset.aestronglyMeasurable_fun_sum _ fun m _ => (hc m).mul (hw m)
  · exact aestronglyMeasurable_const

theorem eLpNorm_gaugeSym_le {S : Fin 3 → Fin 3 → R3 → ℂ} (h1 : ∀ i j, Integrable (S i j))
    (h2 : ∀ i j, MemLp (S i j) 2) (i j : Fin 3) :
    eLpNorm (fun ξ => gaugeSym ξ (wv S ξ) i j) 2 volume ≤
      5 * ∑ a, ∑ b, eLpNorm (S a b) 2 volume := by
  have hc := fun i j => continuous_fourier (h1 i j)
  refine (eLpNorm_mono_real (g := fun ξ => 5 * ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖)
    (aestronglyMeasurable_gaugeSym hc i j) fun ξ => norm_gaugeSym_wv_le S ξ i j).trans ?_
  have e1 : (fun ξ => 5 * ∑ a, ∑ b, ‖𝓕 (S a b) ξ‖) =
      (5 : ℝ) • ∑ a, ∑ b, fun ξ => ‖𝓕 (S a b) ξ‖ := by
    funext ξ; simp
  rw [e1]
  refine (eLpNorm_const_smul_le (c := (5 : ℝ))).trans ?_
  have e5 : ‖(5 : ℝ)‖ₑ = 5 := by rw [Real.eNorm_eq_ofReal (by norm_num)]; simp
  rw [e5]
  refine mul_le_mul_right ?_ _
  refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (eLpNorm_sum_le (p := 2) one_le_two).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [eLpNorm_norm _ (hc a b).aestronglyMeasurable, eLpNorm_two_fourier (h1 a b) (h2 a b)]

theorem eLpNorm_defect_le {S : Fin 3 → Fin 3 → R3 → ℂ} (h1 : ∀ i j, Integrable (S i j))
    (h2 : ∀ i j, MemLp (S i j) 2) (i j : Fin 3) :
    eLpNorm (defect S i j) 2 volume ≤
      eLpNorm (S i j) 2 volume + 5 * ∑ a, ∑ b, eLpNorm (S a b) 2 volume := by
  have e : defect S i j = 𝓕 (S i j) - fun ξ => gaugeSym ξ (wv S ξ) i j := rfl
  rw [e]
  refine (eLpNorm_sub_le (p := 2) one_le_two).trans (add_le_add ?_ (eLpNorm_gaugeSym_le h1 h2 i j))
  rw [eLpNorm_two_fourier (h1 i j) (h2 i j)]

/-- `defect` is additive on integrable fields. -/
theorem defect_sub {S T : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i j, Integrable (S i j))
    (hT : ∀ i j, Integrable (T i j)) (i j : Fin 3) :
    defect (fun a b x => S a b x - T a b x) i j = defect S i j - defect T i j := by
  have hF : ∀ a b, 𝓕 (fun x => S a b x - T a b x) = 𝓕 (S a b) - 𝓕 (T a b) := fun a b => by
    funext ξ
    simp only [Real.fourier_eq, smul_sub, Pi.sub_apply]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 (hS a b))
      ((Real.fourierIntegral_convergent_iff ξ).2 (hT a b))
  funext ξ
  have hw : wv (fun a b x => S a b x - T a b x) ξ = fun k => wv S ξ k - wv T ξ k := by
    funext k
    simp only [wv, hF, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div]
  simp only [defect, hF, Pi.sub_apply, hw, gaugeSym, mul_sub, Finset.sum_sub_distrib]
  split_ifs <;> ring

/-! ## The inverse Fourier transform of the defect -/

theorem fourierInv_eq_comp (f : R3 → ℂ) : 𝓕⁻ f = 𝓕 (f ∘ Neg.neg) :=
  Real.fourierInv_eq_fourier_comp_neg f

theorem eLpNorm_fourierInv {f : R3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  have hmp : MeasurePreserving (Neg.neg : R3 → R3) volume volume :=
    Measure.measurePreserving_neg volume
  have he : eLpNorm (f ∘ Neg.neg) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving h1.aestronglyMeasurable hmp
  have h2' : MemLp (f ∘ Neg.neg) 2 := h2.comp_measurePreserving hmp
  have h1' : Integrable (f ∘ Neg.neg) := h1.comp_neg
  rw [fourierInv_eq_comp, eLpNorm_two_fourier h1' h2', he]

section Smooth

variable {S : Fin 3 → Fin 3 → R3 → ℂ}
variable (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) (hSc : ∀ i j, HasCompactSupport (S i j))
include hS hSc

theorem integrable_gaugeSym (i j : Fin 3) : Integrable fun ξ => gaugeSym ξ (wv S ξ) i j := by
  have hI := fun k m => integrable_coord_mul_wv hS hSc k m
  unfold gaugeSym
  refine ((hI j i).add (hI i j)).sub ?_
  split_ifs
  · exact integrable_finsetSum _ fun m _ => hI m m
  · exact integrable_zero _ _ _

theorem memLp_qv (k : Fin 3) : MemLp (qv S k) 2 := by
  have hF := fun i j => fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have hm := aestronglyMeasurable_qv (fun i j => (hF i j).1) k
  have hq1 := integrable_qv hS hSc k
  set M := (2 * π)⁻¹ * ∑ j : Fin 3, ∫ x, ‖S k j x‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ ξ, ‖qv S k ξ‖ ≤ ‖ξ‖⁻¹ * M := fun ξ => (norm_qv_le k ξ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => (hF k j).2.2.1 ξ) (by positivity))
      (inv_nonneg.2 (norm_nonneg _)))
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hm2 : AEStronglyMeasurable fun ξ => ‖qv S k ξ‖ ^ 2 := hm.norm.pow 2
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R3) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by simp) (C := M ^ 2) (α := 2)
      (by simp; norm_num) ?_ hm2
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.norm_of_nonneg (by positivity)]
    calc ‖qv S k ξ‖ ^ 2 ≤ (‖ξ‖⁻¹ * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb ξ) 2
      _ = _ := by rw [mul_pow, inv_pow, mul_comm]
  · refine Integrable.mono' (hq1.norm.const_mul M).integrableOn hm2.restrict ?_
    refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.compl)).2
      (Eventually.of_forall fun ξ hξ => ?_)
    have h1 : 1 ≤ ‖ξ‖ := by simpa using hξ
    have h2 : ‖qv S k ξ‖ ≤ M := (hb ξ).trans
      (mul_le_of_le_one_left hM0 (inv_le_one_of_one_le₀ h1))
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem memLp_Vc (k : Fin 3) : MemLp (Vc S k) 2 := by
  have h := eLpNorm_fourierInv (integrable_qv hS hSc k) (memLp_qv hS hSc k)
  exact h.trans_lt (memLp_qv hS hSc k).eLpNorm_lt_top

/-- `S - Φ(D Vc) = 𝓕⁻(defect S)`. -/
theorem sub_symTr_fderiv_Vc (x : R3) (i j : Fin 3) :
    S i j x - (fderiv ℝ (Vc S i) x (EuclideanSpace.single j 1) +
      fderiv ℝ (Vc S j) x (EuclideanSpace.single i 1) -
      (if i = j then ∑ m : Fin 3, fderiv ℝ (Vc S m) x (EuclideanSpace.single m 1) else 0)) =
      𝓕⁻ (defect S i j) x := by
  have hF := fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have hF1 : Integrable (𝓕 (S i j)) := by
    have := hF.2.1 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff hF.1.aestronglyMeasurable).1 this
  have hI := fun k m => integrable_coord_mul_wv hS hSc k m
  have e : defect S i j = fun ξ => 𝓕 (S i j) ξ - gaugeSym ξ (wv S ξ) i j := rfl
  rw [e, fourierInv_sub_apply hF1 (integrable_gaugeSym hS hSc i j), hF.2.2.2]
  congr 1
  simp only [fderiv_Vc_apply hS hSc]
  unfold gaugeSym
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [fourierInv_sub_apply (f := fun ξ => (ξ i : ℂ) * wv S ξ i + (ξ i : ℂ) * wv S ξ i)
      ((hI i i).add (hI i i)) (integrable_finsetSum _ fun m _ => hI m m),
      fourierInv_add_apply (hI i i) (hI i i), fourierInv_sum_apply (fun m => hI m m)]
  · simp only [hij, ite_false, sub_zero]
    rw [fourierInv_add_apply (hI j i) (hI i j), add_comm]

theorem eLpNorm_fourierInv_defect (i j : Fin 3) :
    eLpNorm (𝓕⁻ (defect S i j)) 2 volume = eLpNorm (defect S i j) 2 volume := by
  have h1 : ∀ i j, Integrable (S i j) := fun i j =>
    (hS i j).continuous.integrable_of_hasCompactSupport (hSc i j)
  have h2 : ∀ i j, MemLp (S i j) 2 := fun i j =>
    (hS i j).continuous.memLp_of_hasCompactSupport (hSc i j)
  have hF := fourier_facts_of_compactSupport (hS i j) (hSc i j)
  have hF1 : Integrable (𝓕 (S i j)) := by
    have := hF.2.1 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff hF.1.aestronglyMeasurable).1 this
  refine eLpNorm_fourierInv (hF1.sub (integrable_gaugeSym hS hSc i j)) ?_
  refine (eLpNorm_defect_le h1 h2 i j).trans_lt ?_
  refine ENNReal.add_lt_top.2 ⟨(h2 i j).eLpNorm_lt_top, ENNReal.mul_lt_top (by simp) ?_⟩
  exact ENNReal.sum_lt_top.2 fun a _ => ENNReal.sum_lt_top.2 fun b _ => (h2 a b).eLpNorm_lt_top

end Smooth

/-- The complexification of a real matrix field. -/
def cast3 (T : Fin 3 → Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) : ℂ := (T i j x : ℂ)

/-- **A potential whose residual is the defect.** -/
theorem exists_potential_residual {T : Fin 3 → Fin 3 → R3 → ℝ} (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    (hTc : ∀ i j, HasCompactSupport (T i j)) :
    ∃ V : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 2 (V i)) ∧ (∀ i, eLpNorm (V i) 2 volume ≠ ⊤) ∧
      ∀ i j, eLpNorm (fun x => T i j x - phi V i j x) 2 volume ≤
        eLpNorm (defect (cast3 T) i j) 2 volume := by
  have hS : ∀ i j, ContDiff ℝ ∞ (cast3 T i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hT i j)
  have hSc : ∀ i j, HasCompactSupport (cast3 T i j) := fun i j =>
    (hTc i j).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hV : ∀ k, ContDiff ℝ 2 (Vc (cast3 T) k) := fun k => contDiff_Vc hS hSc k
  have hVr : ∀ k, ContDiff ℝ 2 fun x => (Vc (cast3 T) k x).re := fun k =>
    Complex.reCLM.contDiff.comp (hV k)
  have hd : ∀ k m x, pdv (fun x => (Vc (cast3 T) k x).re) m x =
      (fderiv ℝ (Vc (cast3 T) k) x (EuclideanSpace.single m 1)).re := fun k m x => by
    have h := Complex.reCLM.hasFDerivAt.comp x
      ((hV k).differentiable (by norm_num) x).hasFDerivAt
    have h' : fderiv ℝ (fun x => (Vc (cast3 T) k x).re) x = _ := h.fderiv
    rw [pdv, h']
    rfl
  refine ⟨fun k x => (Vc (cast3 T) k x).re, hVr, fun k => ?_, fun i j => ?_⟩
  · refine ne_top_of_le_ne_top (memLp_Vc hS hSc k).eLpNorm_ne_top
      (eLpNorm_mono (hVr k).continuous.aestronglyMeasurable fun x => ?_)
    exact Complex.abs_re_le_norm _
  · rw [← eLpNorm_fourierInv_defect hS hSc i j]
    have hm : Continuous fun x => T i j x - phi (fun k x => (Vc (cast3 T) k x).re) i j x := by
      have h1 := fun k => (hVr k).of_le (m := 1) (by norm_num)
      refine (hT i j).continuous.sub ((continuous_str h1 i j).sub ?_)
      split_ifs
      · exact continuous_finsetSum _ fun m _ => continuous_pdv (h1 m) m
      · exact continuous_const
    refine eLpNorm_mono hm.aestronglyMeasurable fun x => ?_
    have he : T i j x - phi (fun k x => (Vc (cast3 T) k x).re) i j x =
        (𝓕⁻ (defect (cast3 T) i j) x).re := by
      rw [← sub_symTr_fderiv_Vc hS hSc x i j]
      simp only [phi, str, hd, cast3, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      split_ifs <;> simp
    rw [he]
    exact Complex.abs_re_le_norm _

/-! ## Passing to a field supported in the cube -/

/-- `Σᵢⱼ ‖fᵢⱼ‖_{L²(ℝ³)}`. -/
def eN (f : Fin 3 → Fin 3 → R3 → ℂ) : ℝ≥0∞ := ∑ a, ∑ b, eLpNorm (f a b) 2 volume

theorem le_eN (f : Fin 3 → Fin 3 → R3 → ℂ) (i j : Fin 3) : eLpNorm (f i j) 2 volume ≤ eN f :=
  (Finset.single_le_sum (f := fun b => eLpNorm (f i b) 2 volume) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, eLpNorm (f a b) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ i))

theorem continuous_phi {V : Fin 3 → R3 → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i)) (i j : Fin 3) :
    Continuous (phi V i j) := by
  refine (continuous_str hV i j).sub ?_
  split_ifs
  · exact continuous_finsetSum _ fun m _ => continuous_pdv (hV m) m
  · exact continuous_const

/-- The strain in terms of `Φ(DV)`: `str = Φ - δ tr Φ`. -/
theorem str_eq_phi (V : Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) :
    str V i j x = phi V i j x - if i = j then ∑ m, phi V m m x else 0 := by
  by_cases h : i = j
  · subst h
    simp only [phi, str, ↓reduceIte, Fin.sum_univ_three]
    ring
  · simp [phi, h]

theorem norm_phi_sub_le (V W : Fin 3 → R3 → ℝ) (x : R3) (i j : Fin 3) :
    |phi V i j x - phi W i j x| ≤ 5 * ∑ k, ‖fderiv ℝ (V k) x - fderiv ℝ (W k) x‖ := by
  set N := ∑ k, ‖fderiv ℝ (V k) x - fderiv ℝ (W k) x‖
  have h : ∀ k m, |pdv (V k) m x - pdv (W k) m x| ≤ N := fun k m => by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k => ‖fderiv ℝ (V k) x - fderiv ℝ (W k) x‖) (fun k _ => norm_nonneg _)
      (Finset.mem_univ k))
    have := (fderiv ℝ (V k) x - fderiv ℝ (W k) x).le_opNorm (ej m)
    simpa [pdv] using this
  have hij := abs_le.1 (h i j)
  have hji := abs_le.1 (h j i)
  have h0 := abs_le.1 (h 0 0)
  have h1 := abs_le.1 (h 1 1)
  have h2 := abs_le.1 (h 2 2)
  simp only [phi, str, Fin.sum_univ_three]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **Stability of the Fourier gauge form, smooth case.** -/
theorem exists_gauge_approx_smooth {a₀ R : ℝ} (h0 : 0 < a₀) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a, a₀ ≤ a → ∀ T : Fin 3 → Fin 3 → R3 → ℝ,
      (∀ i j, ContDiff ℝ ∞ (T i j)) → (∀ i j, HasCompactSupport (T i j)) →
      (∀ i j, ∀ x ∈ outer a, T i j x = 0) →
      ∃ V0 : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 2 (V0 i)) ∧ (∀ i, ∀ x ∈ outer a, V0 i x = 0) ∧
        ∀ i j, eLpNorm (fun x => T i j x - phi V0 i j x) 2 (volume.restrict (Metric.ball 0 R)) ≤
          C * eN (defect (cast3 T)) := by
  obtain ⟨C, hC, hcor⟩ := exists_cube_correction h0 hR
  refine ⟨1 + 5 * (3 * (C * 36)), ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hC (by simp)))⟩, fun a ha T hT hTc hTz => ?_⟩
  obtain ⟨V, hV, hV2, hres⟩ := exists_potential_residual hT hTc
  obtain ⟨V0, hV0, hV0z, hVV⟩ := hcor a ha V hV hV2
  refine ⟨V0, hV0, hV0z, fun i j => ?_⟩
  set η := eN (defect (cast3 T))
  have hV1 : ∀ i, ContDiff ℝ 1 (V i) := fun i => (hV i).of_le (by norm_num)
  have hV01 : ∀ i, ContDiff ℝ 1 (V0 i) := fun i => (hV0 i).of_le (by norm_num)
  have hr : ∀ i j, eLpNorm (fun x => T i j x - phi V i j x) 2 volume ≤ η := fun i j =>
    (hres i j).trans (le_eN _ i j)
  have hO := measurableSet_outer a
  -- the strain outside the cube
  have hph : ∀ i j, eLpNorm (phi V i j) 2 (volume.restrict (outer a)) ≤ η := fun i j => by
    refine le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _
      (Measure.restrict_le_self (s := outer a))).trans (hr i j))
    rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae ((ae_restrict_iff' hO).2 (Eventually.of_forall fun x hx => by
      simp [hTz i j x hx]))
  have hst : ∀ i j, eLpNorm (str V i j) 2 (volume.restrict (outer a)) ≤ 4 * η := fun i j => by
    have e : str V i j = phi V i j - fun x => if i = j then ∑ m, phi V m m x else 0 := by
      funext x; exact str_eq_phi V i j x
    rw [e]
    refine (eLpNorm_sub_le (p := 2) one_le_two).trans ?_
    have h2 : eLpNorm (fun x => if i = j then ∑ m, phi V m m x else 0) 2
        (volume.restrict (outer a)) ≤ 3 * η := by
      split_ifs
      · rw [← Finset.sum_fn]
        refine (eLpNorm_sum_le (p := 2) one_le_two).trans
          ((Finset.sum_le_sum fun m _ => hph m m).trans (le_of_eq ?_))
        simp
      · simp
    refine (add_le_add (hph i j) h2).trans (le_of_eq ?_)
    ring
  have hstN : strN V (outer a) ≤ 36 * η := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hst i j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- the correction
  have hc : eLpNorm (fun x => phi V i j x - phi V0 i j x) 2
      (volume.restrict (Metric.ball 0 R)) ≤ 5 * (3 * (C * 36)) * η := by
    refine (eLpNorm_mono_real (g := fun x => 5 * ∑ k, ‖fderiv ℝ (V k) x - fderiv ℝ (V0 k) x‖)
      ((continuous_phi hV1 i j).sub (continuous_phi hV01 i j)).aestronglyMeasurable
      fun x => norm_phi_sub_le V V0 x i j).trans ?_
    have e1 : (fun x => 5 * ∑ k, ‖fderiv ℝ (V k) x - fderiv ℝ (V0 k) x‖) =
        (5 : ℝ) • ∑ k, fun x => ‖fderiv ℝ (V k) x - fderiv ℝ (V0 k) x‖ := by
      funext x; simp
    rw [e1]
    refine (eLpNorm_const_smul_le (c := (5 : ℝ))).trans ?_
    have e5 : ‖(5 : ℝ)‖ₑ = 5 := by rw [Real.eNorm_eq_ofReal (by norm_num)]; simp
    rw [e5, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_sum_le (p := 2) one_le_two).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (le_of_eq (b := 3 * (C * 36) * η) (a := ∑ _k : Fin 3, C * (36 * η)) ?_))
    · rw [eLpNorm_norm (fun x => fderiv ℝ (V k) x - fderiv ℝ (V0 k) x)
        (((hV1 k).continuous_fderiv (by norm_num)).sub
          ((hV01 k).continuous_fderiv (by norm_num))).aestronglyMeasurable]
      exact (hVV k).trans (mul_le_mul_right hstN _)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hs : (fun x => T i j x - phi V0 i j x) =
      (fun x => T i j x - phi V i j x) + fun x => phi V i j x - phi V0 i j x := by
    funext x; simp
  rw [hs, add_mul, one_mul]
  exact (eLpNorm_add_le (p := 2) one_le_two).trans (add_le_add
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hr i j)) hc)

end MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
