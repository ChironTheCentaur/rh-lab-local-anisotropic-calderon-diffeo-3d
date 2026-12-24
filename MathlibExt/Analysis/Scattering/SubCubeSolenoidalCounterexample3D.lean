/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D

/-!
# Sub-cube solenoidal injectivity fails without symmetry (`AH79B` rung 5, correction)

Drop the symmetry hypothesis from `SubCubeSolenoidalInjective` and the statement, here
`SubCubeSolenoidalInjectiveNoSymm` (the original form of rung 4a's hypothesis), is **false** for
every `C¹`, globally Lipschitz, uniformly elliptic background `A₀` and all `0 < L' < L`
(`not_subCubeSolenoidalInjectiveNoSymm`). The witness is the antisymmetric field
`curlMat φ = (εᵢⱼₖ ∂ₖφ)ᵢⱼ`, `φ` a smooth bump supported in the open sub-cube:

* it is pointwise orthogonal to every (symmetric) gauge direction (`frob_symm_curlMat`);
* `Σᵢⱼ (curlMat φ)ᵢⱼ ∂ᵢu ∂ⱼv = ∇φ · (∇u × ∇v)` integrates to `0` for all `C²` functions `u, v`
  (`integral_curlMat_eq_zero`, one integration by parts), and then for all weak Dirichlet lifts of
  `C²` data by `H¹` continuity (`curlForm_lift_eq_zero`).

The kernel characterization fails too without symmetry: some `Z` has vanishing data and is not a
weak gauge direction (`exists_kernel_not_mem_gaugeClosure`). For a.e. symmetric fields use
`subCube_kernel_eq_gaugeClosure`, and at `A₀ = 1` the unconditional `subCube_sym_kernel_*`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix
open scoped InnerProductSpace ENNReal ContDiff NNReal

namespace MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D (openBox3 inner_b3 isOpen_openBox3
  openBox3_subset)
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D

/-! ## The antisymmetric field `εᵢⱼₖ ∂ₖφ` -/

/-- `∂ₖ φ (x)`. -/
def pd (φ : R3 → ℝ) (k : Fin 3) (x : R3) : ℝ := fderiv ℝ φ x (EuclideanSpace.single k 1)

/-- The antisymmetric matrix field `(εᵢⱼₖ ∂ₖφ)ᵢⱼ`. -/
def curlMat (φ : R3 → ℝ) (x : R3) : M3 :=
  !![0, pd φ 2 x, -pd φ 1 x; -pd φ 2 x, 0, pd φ 0 x; pd φ 1 x, -pd φ 0 x, 0]

theorem frob_symm_curlMat {G : M3} (hG : G.IsSymm) (φ : R3 → ℝ) (x : R3) :
    frob G (curlMat φ x) = 0 := by
  have h01 := hG.apply 0 1
  have h02 := hG.apply 0 2
  have h12 := hG.apply 1 2
  simp only [frob, curlMat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h01, h02, h12]
  ring

theorem contDiff_pd {φ : R3 → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ (n + 1) φ) (k : Fin 3) :
    ContDiff ℝ n (pd φ k) :=
  (hφ.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem continuous_curlMat {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (i j : Fin 3) :
    Continuous fun x => curlMat φ x i j := by
  have h : ∀ k, Continuous (pd φ k) := fun k =>
    (contDiff_pd (n := 0) (by simpa using hφ) k).continuous
  fin_cases i <;> fin_cases j <;> simp [curlMat, continuous_const, h]

/-! ## The form vanishes on `C²` pairs -/

theorem pd_pd_comm {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (a b : Fin 3) (x : R3) :
    pd (pd u a) b x = pd (pd u b) a x := by
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ u y _) x _ = fderiv ℝ (fun y => fderiv ℝ u y _) x _
  rw [fderiv_fderiv_apply_const hd, fderiv_fderiv_apply_const hd]
  exact hsym _ _

/-- One integration by parts: `∫ ∂ₖφ ∂ᵢu ∂ⱼv = -∫ (∂ⱼ∂ₖφ ∂ᵢu + ∂ₖφ ∂ⱼ∂ᵢu) v`. -/
theorem integral_pd_mul_pd_mul_pd {φ u v : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (i j k : Fin 3) :
    ∫ x, pd φ k x * pd u i x * pd v j x =
      -∫ x, (pd (pd φ k) j x * pd u i x + pd φ k x * pd (pd u i) j x) * v x := by
  have h1 : ContDiff ℝ 1 (pd φ k) := contDiff_pd (n := 1) (by exact_mod_cast hφ) k
  have h2 : ContDiff ℝ 1 (pd u i) := contDiff_pd (n := 1) (by exact_mod_cast hu) i
  have h12 : ContDiff ℝ 1 (fun x => pd φ k x * pd u i x) := h1.mul h2
  have hcφ : HasCompactSupport (pd φ k) := hc.fderiv_apply (𝕜 := ℝ) _
  have hc12 : HasCompactSupport (fun x => pd φ k x * pd u i x) := hcφ.mul_right
  have hcd : Continuous fun x => fderiv ℝ (fun x => pd φ k x * pd u i x) x
      (EuclideanSpace.single j 1) :=
    (h12.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x => pd φ k x * pd u i x) (g := v) (v := EuclideanSpace.single j (1 : ℝ))
    ((hcd.mul hv.continuous).integrable_of_hasCompactSupport
      (hc12.fderiv_apply (𝕜 := ℝ) _).mul_right)
    ((h12.continuous.mul ((hv.continuous_fderiv (by norm_num)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc12.mul_right)
    ((h12.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc12.mul_right)
    (fun x _ => h12.differentiable (by norm_num) x) (fun x _ => hv.differentiable (by norm_num) x)
  refine key.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  simp only
  rw [fderiv_fun_mul (h1.differentiable (by norm_num) x) (h2.differentiable (by norm_num) x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, pd]
  ring

theorem integrable_pd_mul_pd_mul_pd {φ u v : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (i j k : Fin 3) :
    Integrable fun x => pd φ k x * pd u i x * pd v j x := by
  have h : ∀ {w : R3 → ℝ}, ContDiff ℝ 1 w → ∀ k, Continuous (pd w k) := fun hw k =>
    (contDiff_pd (n := 0) (by simpa using hw) k).continuous
  exact (((h hφ k).mul (h hu i)).mul (h hv j)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (HasCompactSupport.mul_right (hc.fderiv_apply (𝕜 := ℝ) _)))

/-- `∫ ∇φ · (∇u × ∇v) = 0` for `C²` functions, `φ` compactly supported. -/
theorem integral_curlMat_eq_zero {φ u v : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, curlMat φ x i j * (pd u i x * pd v j x) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hI := fun i j k => integrable_pd_mul_pd_mul_pd hφ1 hc hu1 hv1 i j k
  have hsplit : (fun x => ∑ i : Fin 3, ∑ j : Fin 3, curlMat φ x i j * (pd u i x * pd v j x)) =
      fun x => (pd φ 2 x * pd u 0 x * pd v 1 x - pd φ 2 x * pd u 1 x * pd v 0 x) +
        (pd φ 0 x * pd u 1 x * pd v 2 x - pd φ 0 x * pd u 2 x * pd v 1 x) +
        (pd φ 1 x * pd u 2 x * pd v 0 x - pd φ 1 x * pd u 0 x * pd v 2 x) := by
    funext x
    simp only [curlMat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hJ : ∀ i j k, Integrable fun x =>
      (pd (pd φ k) j x * pd u i x + pd φ k x * pd (pd u i) j x) * v x := fun i j k => by
    have h1 : ContDiff ℝ 1 (pd φ k) := contDiff_pd (n := 1) (by exact_mod_cast hφ) k
    have h2 : ContDiff ℝ 1 (pd u i) := contDiff_pd (n := 1) (by exact_mod_cast hu) i
    have hcφ : HasCompactSupport (pd φ k) := hc.fderiv_apply (𝕜 := ℝ) _
    have c1 : Continuous (pd (pd φ k) j) := (contDiff_pd (n := 0) (by simpa using h1) j).continuous
    have c2 : Continuous (pd (pd u i) j) := (contDiff_pd (n := 0) (by simpa using h2) j).continuous
    exact (((c1.mul h2.continuous).add (h1.continuous.mul c2)).mul
      hv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (HasCompactSupport.add
        (HasCompactSupport.mul_right (hcφ.fderiv_apply (𝕜 := ℝ) _)) hcφ.mul_right))
  have hsix : ∀ {f₁ f₂ f₃ f₄ f₅ f₆ : R3 → ℝ}, Integrable f₁ → Integrable f₂ → Integrable f₃ →
      Integrable f₄ → Integrable f₅ → Integrable f₆ →
      ∫ x, ((f₁ x - f₂ x) + (f₃ x - f₄ x) + (f₅ x - f₆ x)) =
        (∫ x, f₁ x) - (∫ x, f₂ x) + ((∫ x, f₃ x) - ∫ x, f₄ x) + ((∫ x, f₅ x) - ∫ x, f₆ x) :=
    fun h₁ h₂ h₃ h₄ h₅ h₆ => by
    have e₁ := integral_sub h₁ h₂
    have e₂ := integral_sub h₃ h₄
    have e₃ := integral_sub h₅ h₆
    have e₄ := integral_add (h₁.sub h₂) (h₃.sub h₄)
    have e₅ := integral_add ((h₁.sub h₂).add (h₃.sub h₄)) (h₅.sub h₆)
    simp only [Pi.add_apply, Pi.sub_apply] at e₁ e₂ e₃ e₄ e₅
    rw [e₅, e₄, e₁, e₂, e₃]
  rw [hsplit, hsix (hI 0 1 2) (hI 1 0 2) (hI 1 2 0) (hI 2 1 0) (hI 2 0 1) (hI 0 2 1)]
  simp only [integral_pd_mul_pd_mul_pd hφ hc hu hv1]
  have h6 := hsix (hJ 1 0 2) (hJ 0 1 2) (hJ 2 1 0) (hJ 1 2 0) (hJ 0 2 1) (hJ 2 0 1)
  have h0 : ∫ x, (((pd (pd φ 2) 0 x * pd u 1 x + pd φ 2 x * pd (pd u 1) 0 x) * v x -
      (pd (pd φ 2) 1 x * pd u 0 x + pd φ 2 x * pd (pd u 0) 1 x) * v x) +
      ((pd (pd φ 0) 1 x * pd u 2 x + pd φ 0 x * pd (pd u 2) 1 x) * v x -
      (pd (pd φ 0) 2 x * pd u 1 x + pd φ 0 x * pd (pd u 1) 2 x) * v x) +
      ((pd (pd φ 1) 2 x * pd u 0 x + pd φ 1 x * pd (pd u 0) 2 x) * v x -
      (pd (pd φ 1) 0 x * pd u 2 x + pd φ 1 x * pd (pd u 2) 0 x) * v x)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.zero_apply]
    rw [pd_pd_comm hφ 2 0, pd_pd_comm hφ 2 1, pd_pd_comm hφ 1 0, pd_pd_comm hu 1 0,
      pd_pd_comm hu 2 0, pd_pd_comm hu 2 1]
    ring
  linarith [h6.symm.trans h0]

/-! ## Extension to weak lifts -/

/-- The form `∫_{Q_L} Σᵢⱼ (curlMat φ)ᵢⱼ ∂ᵢu ∂ⱼv` on `H¹(Q_L)`. -/
def curlForm (φ : R3 → ℝ) {L : ℝ} (u v : H1Box3 L) : ℝ :=
  ∫ x, frob (curlMat φ x) (gradOuter u v x) ∂(μBox3 L)

theorem memLp_comp {L : ℝ} (w : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) := by
  simpa using (Lp.memLp (w.1 : H1Ambient L)).continuousLinearMap_comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k)

/-- `u ↦ ∫ b ∂ᵢu f` is continuous on `H¹(Q_L)` for `b f ∈ L²`. -/
theorem continuous_integral_comp_mul {L : ℝ} {f : R3 → ℝ} (hf : MemLp f 2 (μBox3 L)) (k : Fin 4) :
    Continuous fun u : H1Box3 L =>
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) k * f x ∂(μBox3 L) := by
  let P : H1Ambient L →L[ℝ] Lp ℝ 2 (μBox3 L) :=
    ContinuousLinearMap.compLpL 2 (μBox3 L) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k)
  have he : (fun u : H1Box3 L => ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) k * f x ∂(μBox3 L)) =
      fun u => ⟪hf.toLp f, P u.1⟫_ℝ := by
    funext u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, ContinuousLinearMap.coeFn_compLpL
      (p := 2) (μ := μBox3 L) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k) u.1] with x h1 h2
    rw [h1, h2]
    simp
  rw [he]
  exact continuous_const.inner (P.continuous.comp continuous_subtype_val)

theorem exists_bound_curlMat {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (i j : Fin 3) : ∃ M, ∀ x, ‖curlMat φ x i j‖ ≤ M := by
  refine (HasCompactSupport.intro (K := tsupport φ) hc fun x hx => ?_ :
    HasCompactSupport fun x => curlMat φ x i j).exists_bound_of_continuous
      (continuous_curlMat hφ i j)
  have h0 : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  fin_cases i <;> fin_cases j <;> simp [curlMat, pd, h0]

theorem memLp_curlMat_mul {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {L : ℝ}
    (w : H1Box3 L) (i j : Fin 3) (k : Fin 4) :
    MemLp (fun x => curlMat φ x i j * (w.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) := by
  obtain ⟨M, hM⟩ := exists_bound_curlMat hφ hc i j
  exact MemLp.mul (r := 2) (q := 2) (p := ⊤)
    (memLp_top_of_bound (μ := μBox3 L) (continuous_curlMat hφ i j).aestronglyMeasurable M
      (Eventually.of_forall hM)) (memLp_comp w k)

theorem curlForm_eq_sum {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {L : ℝ}
    (u v : H1Box3 L) : curlForm φ u v = ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (curlMat φ x i j * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) ∂(μBox3 L) := by
  have hI : ∀ i j : Fin 3, Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
      (curlMat φ x i j * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) (μBox3 L) := fun i j =>
    (memLp_comp u i.succ).integrable_mul (memLp_curlMat_mul hφ hc v i j j.succ)
  simp_rw [curlForm, ← integral_finsetSum _ fun j _ => hI _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [frob, gradOuter, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuous_curlForm_left {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {L : ℝ} (v : H1Box3 L) : Continuous fun u : H1Box3 L => curlForm φ u v := by
  simp_rw [curlForm_eq_sum hφ hc]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_integral_comp_mul (memLp_curlMat_mul hφ hc v i j j.succ) _

theorem continuous_curlForm_right {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {L : ℝ} (u : H1Box3 L) : Continuous fun v : H1Box3 L => curlForm φ u v := by
  simp_rw [curlForm_eq_sum hφ hc]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine (continuous_integral_comp_mul (memLp_curlMat_mul hφ hc u i j i.succ) j.succ).congr
    fun v => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- The form vanishes on embedded `C²` functions when `φ` is supported in the open cube. -/
theorem curlForm_embH1 {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ x ∉ boxSetND b3 L, fderiv ℝ φ x = 0) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    curlForm φ (embH1 L hL u (hu.of_le (by norm_num))) (embH1 L hL v (hv.of_le (by norm_num)))
      = 0 := by
  have hae : ∀ {w : R3 → ℝ} (hw : ContDiff ℝ 1 w),
      ∀ᵐ x ∂(μBox3 L), ((embH1 L hL w hw).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x :=
    fun hw => (memLp_two_μBox3_of_continuous L (continuous_jet4 hw)).coeFn_toLp
  have h1 : curlForm φ (embH1 L hL u (hu.of_le (by norm_num)))
      (embH1 L hL v (hv.of_le (by norm_num))) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, curlMat φ x i j * (pd u i x * pd v j x) := by
    refine integral_congr_ae ?_
    filter_upwards [hae (hu.of_le (by norm_num)), hae (hv.of_le (by norm_num))] with x hx1 hx2
    simp only [frob, gradOuter, Matrix.of_apply, hx1, hx2]
    rfl
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    integral_curlMat_eq_zero hφ hc hu hv]
  have h0 := hsupp x hx
  simp [Fin.sum_univ_three, curlMat, pd, h0]

/-- A functional on `H¹` vanishing on embedded `C²` functions vanishes on `embH1 g + H¹₀`. -/
theorem eq_zero_of_sub_mem_H10 {L : ℝ} (hL : 0 < L) {F : H1Box3 L → ℝ} (hF : Continuous F)
    (h0 : ∀ (w : R3 → ℝ) (hw : ContDiff ℝ 2 w), F (embH1 L hL w (hw.of_le (by norm_num))) = 0)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) {u : H1Box3 L}
    (hu : u - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL) : F u = 0 := by
  set g' := embH1 L hL g (hg.of_le (by norm_num))
  have hcl : IsClosed {e : H1Box3 L | F (e + g') = 0} :=
    isClosed_eq (hF.comp (continuous_id.add continuous_const)) continuous_const
  have hsub : (h10Pre L hL : Set (H1Box3 L)) ⊆ {e : H1Box3 L | F (e + g') = 0} := by
    rintro _ ⟨e, he, hb, rfl⟩
    change F (_ + _) = 0
    rw [← embH1_add hL (he.of_le (by norm_num)) (hg.of_le (by norm_num))]
    exact h0 _ (he.add hg)
  have := hcl.closure_subset_iff.2 hsub hu
  simpa using this

theorem curlForm_lift_eq_zero {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ x ∉ boxSetND b3 L, fderiv ℝ φ x = 0) {g h : R3 → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) {u v : H1Box3 L}
    (hu : u - embH1 L hL h (hh.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hv : v - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL) : curlForm φ u v = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  refine eq_zero_of_sub_mem_H10 hL (F := fun u => curlForm φ u v)
    (continuous_curlForm_left hφ1 hc v) (fun w hw => ?_) hh hu
  exact eq_zero_of_sub_mem_H10 hL (F := fun v => curlForm φ (embH1 L hL w _) v)
    (continuous_curlForm_right hφ1 hc _)
    (fun w' hw' => curlForm_embH1 hφ hc hL hsupp hw hw') hg hv

/-! ## The counterexample -/

/-- Solenoidal injectivity on the sub-cube **without** the symmetry hypothesis: the original form
of rung 4a's `SubCubeSolenoidalInjective`. It is false (`not_subCubeSolenoidalInjectiveNoSymm`)
and is kept only to state that. -/
def SubCubeSolenoidalInjectiveNoSymm (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) : Prop :=
  ∀ S ∈ (gaugeClosure L' A₀)ᗮ,
    (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) → S = 0

/-- A nonzero field orthogonal to all weak gauge directions with vanishing linearized data. -/
theorem exists_solenoidal_kernel_ne_zero {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀) :
    ∃ S ∈ (gaugeClosure L' A₀)ᗮ, (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ∧ S ≠ 0 := by
  let φ : ContDiffBump (0 : R3) := ⟨L' / 8, L' / 4, by positivity, by linarith⟩
  have hφ : ContDiff ℝ 2 φ := φ.contDiff
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff
  have hcs : HasCompactSupport φ := φ.hasCompactSupport
  have hball : ∀ x : R3, x ∈ tsupport φ → ∀ i, |x i| < L' / 2 := fun x hx i => by
    rw [φ.tsupport_eq, mem_closedBall_zero_iff] at hx
    have h1 : |x i| ≤ ‖x‖ := by simpa using EuclideanSpace.norm_eq x ▸ PiLp.norm_apply_le x i
    have h2 : ‖x‖ ≤ L' / 4 := hx
    linarith
  have hfd : ∀ x : R3, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  have hbox : ∀ {ℓ : ℝ}, L' ≤ ℓ → ∀ x ∉ boxSetND b3 ℓ, fderiv ℝ φ x = 0 := fun hℓ x hx =>
    hfd x fun h => hx (by
      intro j
      rw [inner_b3]
      have := abs_lt.mp (hball x h j)
      constructor <;> linarith)
  have hm : MemLp (fun x => toE9 (curlMat φ x)) 2 (μBox3 L') :=
    memLp_toE9_of_entries fun i j =>
      memLp_two_μBox3_of_continuous L' (continuous_curlMat hφ1 i j)
  -- orthogonal to the gauge directions
  have horth : hm.toLp _ ∈ (gaugeClosure L' A₀)ᗮ := by
    have hle : gaugeClosure L' A₀ ≤ (ℝ ∙ hm.toLp _)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      refine Submodule.span_le.mpr fun Y hY => ?_
      obtain ⟨V, K, hF, hYV⟩ := hY
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hYV, hm.coeFn_toLp] with x h1 h2
      rw [h1, h2, inner_toE9]
      exact frob_symm_curlMat (gaugeDir_isSymm (fun x => (hE x).1) V x) φ x
    exact (Submodule.mem_orthogonal _ _).2 fun Y hY =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hY)
  -- vanishing data
  have hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪hm.toLp _, liftData L' hL hc hA hE hg hh⟫_ℝ = 0 := by
    intro g h hg hh
    have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
    rw [liftData, inner_subCubeData_eq (memLp_liftData hL hL'L hc hA hAL hE _ _)]
    set uh := weakAnisoDirichletLift hL hc hAc hE (embH1 L hL h (hh.of_le (by norm_num))) with huh
    set ug := weakAnisoDirichletLift hL hc hAc hE (embH1 L hL g (hg.of_le (by norm_num))) with hug
    have h1 : ∫ x, frob (ofE9 (hm.toLp _ x)) (gradOuter uh ug x) ∂(μBox3 L') =
        ∫ x in boxSetND b3 L', frob (curlMat φ x) (gradOuter uh ug x) := by
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, ofE9_toE9]
    have hvan : ∀ {ℓ : ℝ}, L' ≤ ℓ → ∀ x ∉ boxSetND b3 ℓ,
        frob (curlMat φ x) (gradOuter uh ug x) = 0 := fun hℓ x hx => by
      have h0 := hbox hℓ x hx
      simp [frob, Fin.sum_univ_three, curlMat, pd, h0]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero (hvan le_rfl),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hvan hL'L.le)]
    exact curlForm_lift_eq_zero hφ hcs hL (hbox hL'L.le) hg hh
      (weakAnisoDirichletLift_sub_mem hL hc hAc hE _)
      (weakAnisoDirichletLift_sub_mem hL hc hAc hE _)
  -- so the field would vanish, forcing `φ` to be constant
  refine ⟨_, horth, hdata, fun hzero => ?_⟩
  have hae : ∀ᵐ x ∂(volume.restrict (openBox3 L')), fderiv ℝ φ x = 0 := by
    have h1 : ∀ᵐ x ∂(μBox3 L'), curlMat φ x = 0 := by
      have h2 := hm.coeFn_toLp
      rw [hzero] at h2
      filter_upwards [h2, Lp.coeFn_zero E9 2 (μBox3 L')] with x hx hx0
      rw [hx0] at hx
      ext i j
      exact (congrArg (fun v : E9 => v (i, j)) hx).symm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox3_subset L') h1] with x hx
    have e0 : pd φ 0 x = 0 := by simpa [curlMat] using congrFun (congrFun hx 1) 2
    have e1 : pd φ 1 x = 0 := by simpa [curlMat] using congrFun (congrFun hx 2) 0
    have e2 : pd φ 2 x = 0 := by simpa [curlMat] using congrFun (congrFun hx 0) 1
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
    fin_cases i <;> simpa [pd] using ‹_›
  have hopen : IsOpen (openBox3 L') := isOpen_openBox3 L'
  have hall : ∀ x, fderiv ℝ φ x = 0 := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have hxo : x ∈ openBox3 L' := fun j => by
        have := abs_lt.mp (hball x hx j)
        constructor <;> linarith
      exact (Measure.eqOn_open_of_ae_eq hae hopen
        (hφ1.continuous_fderiv (by norm_num)).continuousOn continuousOn_const) hxo
    · exact hfd x hx
  have hconst := is_const_of_fderiv_eq_zero (hφ1.differentiable (by norm_num)) hall 0
    (EuclideanSpace.single 0 L')
  rw [φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])] at hconst
  rw [φ.zero_of_le_dist] at hconst
  · exact one_ne_zero hconst
  · simp only [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hL']
    change L' / 4 ≤ L'
    linarith

/-- **Solenoidal injectivity without symmetry is false**, for every `C¹`, globally Lipschitz,
uniformly elliptic background and all `0 < L' < L`. -/
theorem not_subCubeSolenoidalInjectiveNoSymm {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀) :
    ¬ SubCubeSolenoidalInjectiveNoSymm L' hL hc hA hE := fun hinj => by
  obtain ⟨S, hS, hdata, hne⟩ := exists_solenoidal_kernel_ne_zero hL hL' hL'L hc hA hAL hE
  exact hne (hinj S hS hdata)

/-- **The kernel characterization also fails without symmetry**: some `Z` has vanishing linearized
data and is not a weak gauge direction. -/
theorem exists_kernel_not_mem_gaugeClosure {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : ℝ≥0} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀) :
    ∃ Z : L2M L', (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ∧ Z ∉ gaugeClosure L' A₀ := by
  obtain ⟨S, hS, hdata, hne⟩ := exists_solenoidal_kernel_ne_zero hL hL' hL'L hc hA hAL hE
  exact ⟨S, hdata, fun hmem => hne
    (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem hS))⟩

end MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D
