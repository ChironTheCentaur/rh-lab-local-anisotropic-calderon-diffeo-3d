/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D

/-!
# Exponential solutions as data for an isotropic background (`AH79B` rung 5)

For `A₀ = γ² · 1` with `γ > 0` of class `C²`, `Δγ = Qγ` and `Δw = Qw` at a point give
`div(γ² ∇(w/γ)) = 0` there (`divAnisoOpR_iso_div`). So the real and imaginary parts of
`γ⁻¹ e^{ζ·x}(1 + ψ)` are classical solutions on the cube when
`Δψ + 2ζ·∇ψ = Q(1 + ψ)` and `ζ·ζ = 0`; they are their own weak Dirichlet lifts, and zero linearized
data give the exact complex pairing `integral_symEntry_complex_eq_zero`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real

namespace MathlibExt.Analysis.Scattering.IsotropicExponentialData3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ## Smoothness of partial derivatives -/

theorem contDiff_one_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    (hf : ContDiff ℝ 2 f) (v : R3) : ContDiff ℝ 1 fun y => fderiv ℝ f y v :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-! ## The isotropic operator -/

/-- `div(γ² ∇(w/γ)) = γ Δw - w Δγ`, hence `0` when `Δγ = Qγ` and `Δw = Qw`. -/
theorem divAnisoOpR_iso_div {γ w : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hw : ContDiff ℝ 2 w)
    (hpos : ∀ x, 0 < γ x) {x : R3} {Q : ℝ}
    (h1 : ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) = Q * γ x)
    (h2 : ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y 𝐞(i)) x 𝐞(i) = Q * w x) :
    divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3)) (fun y => w y / γ y) x = 0 := by
  have dγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hterm : ∀ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun z => ((γ z) ^ 2 • (1 : M3)) i j *
      gradVec (fun y => w y / γ y) z j) x 𝐞(i) =
      γ x * fderiv ℝ (fun y => fderiv ℝ w y 𝐞(i)) x 𝐞(i) -
        w x * fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) := fun i => by
    rw [Finset.sum_eq_single i]
    · have hfun : (fun z => ((γ z) ^ 2 • (1 : M3)) i i * gradVec (fun y => w y / γ y) z i) =
          fun z => γ z * fderiv ℝ w z 𝐞(i) - w z * fderiv ℝ γ z 𝐞(i) := by
        funext z
        have hz := (hpos z).ne'
        have hd := ((dw z).hasFDerivAt.mul
          ((hasDerivAt_inv hz).comp_hasFDerivAt z (dγ z).hasFDerivAt)).fderiv
        have hd' : fderiv ℝ (fun y => w y / γ y) z 𝐞(i) =
            (γ z ^ 2)⁻¹ * (γ z * fderiv ℝ w z 𝐞(i) - w z * fderiv ℝ γ z 𝐞(i)) := by
          have hf : (fun y => w y / γ y) = w * ((fun t : ℝ => t⁻¹) ∘ γ) := by
            funext y; simp [div_eq_mul_inv]
          rw [hf, hd]
          simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
          field_simp
          ring
        rw [gradVec, hd']
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        field_simp
      have pw := ((contDiff_one_pd hw 𝐞(i)).differentiable (by norm_num)) x
      have pγ := ((contDiff_one_pd hγ 𝐞(i)).differentiable (by norm_num)) x
      rw [hfun]
      have hd := (((dγ x).hasFDerivAt.mul pw.hasFDerivAt).sub
        ((dw x).hasFDerivAt.mul pγ.hasFDerivAt)).fderiv
      have hd' := congrArg (fun T : R3 →L[ℝ] ℝ => T 𝐞(i)) hd
      refine hd'.trans ?_
      simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul]
      ring
    · intro j _ hji
      simp [Matrix.one_apply_ne' hji]
    · simp
  rw [divAnisoOpR]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-! ## Classical solutions are their own weak lifts -/

section Lift

variable {L c C : ℝ} {A₀ : AnisoMatR 3}

/-- A `C²` classical solution of `div(A₀∇v) = 0` on `Q_L` is the weak lift of its own trace. -/
theorem weakAnisoDirichletLift_embH1_of_solution (hL : 0 < L) (hc : 0 < c)
    (hA2 : ∀ i j, ContDiff ℝ 2 fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    (hAc : ∀ i j : Fin 3, Continuous fun x => A₀ x i j) {v : R3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ v x = 0) :
    weakAnisoDirichletLift hL hc hAc hE (embH1 L hL v (hv.of_le (by norm_num))) =
      embH1 L hL v (hv.of_le (by norm_num)) := by
  refine (weakAnisoDirichletLift_unique hL hc _ hE (by simp) fun e he => ?_).symm
  rw [h1AnisoBilin_embH1_eq_neg_div hL hc hA2 hE hv he, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
  simp [hΔ x hx]

/-- For classical solutions the data vector is `∇h ⊗ ∇g`. -/
theorem inner_liftData_eq_integral {L' : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hA2 : ∀ i j, ContDiff ℝ 2 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hgΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ g x = 0)
    (hhΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ h x = 0) (Z : L2M L') :
    ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ofE9 (Z x) i j * gradVec h x i * gradVec g x j
        ∂(μBox3 L') := by
  have hlh := weakAnisoDirichletLift_embH1_of_solution hL hc hA2 hE
    (fun i j => (hA i j).continuous) hh hhΔ
  have hlg := weakAnisoDirichletLift_embH1_of_solution hL hc hA2 hE
    (fun i j => (hA i j).continuous) hg hgΔ
  have hsub : μBox3 L' ≤ μBox3 L :=
    Measure.restrict_mono (boxSetND_b3_mono hL'L.le) le_rfl
  have hae : ∀ {u : R3 → ℝ} (hu : ContDiff ℝ 1 u),
      ∀ᵐ x ∂(μBox3 L'), ((embH1 L hL u hu).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 u x :=
    fun hu => ae_mono hsub
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hm : MemLp (fun x => toE9 (gradOuter (embH1 L hL h hh1) (embH1 L hL g hg1) x)) 2
      (μBox3 L') := by
    refine memLp_toE9_of_entries fun i j => ?_
    refine MemLp.ae_eq ?_ (memLp_two_μBox3_of_continuous L'
      ((continuous_gradVec hh1 i).mul (continuous_gradVec hg1 j)))
    filter_upwards [hae hh1, hae hg1] with x hx1 hx2
    simp only [gradOuter, Matrix.of_apply]
    rw [hx1, hx2]
    simp [jet4]
  rw [liftData, hlh, hlg, inner_subCubeData_eq hm]
  refine integral_congr_ae ?_
  filter_upwards [hae hh1, hae hg1] with x hx1 hx2
  simp only [frob, gradOuter, Matrix.of_apply] at hx1 hx2 ⊢
  rw [hx1, hx2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [jet4]
  ring

/-- Zero data give zero real pairings of the symmetric part on classical solutions. -/
theorem integral_symPair_eq_zero_of_solution {L' : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hA2 : ∀ i j, ContDiff ℝ 2 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) (Z : L2M L')
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ f x = 0)
    (hgΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ g x = 0) :
    ∫ x, symPair Z f g x ∂(μBox3 L') = 0 := by
  have h1 := hdata g f hg hf
  have h2 := hdata f g hf hg
  rw [inner_liftData_eq_integral hL hL'L hc hA hA2 hE hg hf hgΔ hfΔ] at h1
  rw [inner_liftData_eq_integral hL hL'L hc hA hA2 hE hf hg hfΔ hgΔ] at h2
  have hP : ∀ {a b : R3 → ℝ}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      Integrable (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        ofE9 (Z x) i j * gradVec a x i * gradVec b x j) (μBox3 L') := fun ha hb =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_entry_mul Z i j ((continuous_gradVec ha i).mul
        (continuous_gradVec hb j))).congr (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]; ring)
  have hsplit : symPair Z f g = fun x =>
      (∑ i : Fin 3, ∑ j : Fin 3, ofE9 (Z x) i j * gradVec f x i * gradVec g x j) / 2 +
      (∑ i : Fin 3, ∑ j : Fin 3, ofE9 (Z x) i j * gradVec g x i * gradVec f x j) / 2 := by
    funext x
    simp only [symPair, symEntry, Fin.sum_univ_three]
    ring
  rw [hsplit, integral_add ((hP (hf.of_le (by norm_num)) (hg.of_le (by norm_num))).div_const 2)
    ((hP (hg.of_le (by norm_num)) (hf.of_le (by norm_num))).div_const 2),
    integral_div, integral_div, h1, h2]
  simp

/-- **The complex pairing.** Zero data give zero pairing for complex `C²` functions whose real and
imaginary parts are classical solutions on the cube. -/
theorem integral_symEntry_complex_eq_zero {L' : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hA2 : ∀ i j, ContDiff ℝ 2 fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) (Z : L2M L')
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (r₁ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ (fun y => (u₁ y).re) x = 0)
    (i₁ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ (fun y => (u₁ y).im) x = 0)
    (r₂ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ (fun y => (u₂ y).re) x = 0)
    (i₂ : ∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ (fun y => (u₂ y).im) x = 0) :
    ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ((symEntry Z x i j : ℝ) : ℂ) * fderiv ℝ u₁ x 𝐞(i) *
      fderiv ℝ u₂ x 𝐞(j) ∂(μBox3 L') = 0 := by
  have hd1 := hu₁.differentiable (by norm_num)
  have hd2 := hu₂.differentiable (by norm_num)
  have hre : ∀ {u : R3 → ℂ}, ContDiff ℝ 2 u → ContDiff ℝ 2 (fun z => (u z).re) :=
    fun hu => Complex.reCLM.contDiff.comp hu
  have him : ∀ {u : R3 → ℂ}, ContDiff ℝ 2 u → ContDiff ℝ 2 (fun z => (u z).im) :=
    fun hu => Complex.imCLM.contDiff.comp hu
  have hQ : ∀ {f g : R3 → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      (∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ f x = 0) →
      (∀ x ∈ boxSetND b3 L, divAnisoOpR A₀ g x = 0) → ∫ x, symPair Z f g x ∂(μBox3 L') = 0 :=
    fun hf hg h1 h2 => integral_symPair_eq_zero_of_solution hL hL'L hc hA hA2 hE Z hdata hf hg h1 h2
  have hI : ∀ {f g : R3 → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      Integrable (symPair Z f g) (μBox3 L') :=
    fun hf hg => integrable_symPair Z (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  set a₁ := fun z => (u₁ z).re
  set b₁ := fun z => (u₁ z).im
  set a₂ := fun z => (u₂ z).re
  set b₂ := fun z => (u₂ z).im
  have hpt : (fun x => ∑ i : Fin 3, ∑ j : Fin 3, ((symEntry Z x i j : ℝ) : ℂ) *
      fderiv ℝ u₁ x 𝐞(i) * fderiv ℝ u₂ x 𝐞(j)) = fun x =>
      ((symPair Z a₁ a₂ x - symPair Z b₁ b₂ x : ℝ) : ℂ) +
        Complex.I * ((symPair Z a₁ b₂ x + symPair Z b₁ a₂ x : ℝ) : ℂ) := by
    funext x
    simp only [fderiv_complex_eq hd1, fderiv_complex_eq hd2, symPair, gradVec, Fin.sum_univ_three]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hpt]
  have hint1 : Integrable (fun x => ((symPair Z a₁ a₂ x - symPair Z b₁ b₂ x : ℝ) : ℂ))
      (μBox3 L') := ((hI (hre hu₁) (hre hu₂)).sub (hI (him hu₁) (him hu₂))).ofReal
  have hint2 : Integrable (fun x => Complex.I *
      ((symPair Z a₁ b₂ x + symPair Z b₁ a₂ x : ℝ) : ℂ)) (μBox3 L') :=
    (((hI (hre hu₁) (him hu₂)).add (hI (him hu₁) (hre hu₂))).ofReal).const_mul _
  rw [integral_add hint1 hint2, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_sub (hI (hre hu₁) (hre hu₂)) (hI (him hu₁) (him hu₂)),
    integral_add (hI (hre hu₁) (him hu₂)) (hI (him hu₁) (hre hu₂)),
    hQ (hre hu₁) (hre hu₂) r₁ r₂, hQ (him hu₁) (him hu₂) i₁ i₂,
    hQ (hre hu₁) (him hu₂) r₁ i₂, hQ (him hu₁) (hre hu₂) i₁ r₂]
  simp

end Lift

/-! ## The exponential solutions -/

/-- `e^{ζ·x}`. -/
def ez (ζ : Fin 3 → ℂ) (x : R3) : ℂ := Complex.exp (∑ i : Fin 3, ζ i * (x i : ℂ))

/-- `x ↦ ζ·x` as a real-linear map. -/
def ezL (ζ : Fin 3 → ℂ) : R3 →L[ℝ] ℂ :=
  ∑ i : Fin 3, (ζ i) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ))

theorem ezL_apply (ζ : Fin 3 → ℂ) (x : R3) : ezL ζ x = ∑ i : Fin 3, ζ i * (x i : ℂ) := by
  simp [ezL]

theorem ez_eq (ζ : Fin 3 → ℂ) : ez ζ = fun x => Complex.exp (ezL ζ x) := by
  funext x; rw [ezL_apply, ez]

theorem contDiff_ez (ζ : Fin 3 → ℂ) : ContDiff ℝ 2 (ez ζ) := by
  rw [ez_eq]; exact (ezL ζ).contDiff.cexp

theorem ez_ne_zero (ζ : Fin 3 → ℂ) (x : R3) : ez ζ x ≠ 0 := Complex.exp_ne_zero _

/-- `∂ᵢ(e^{ζ·x} f) = e^{ζ·x}(ζᵢ f + ∂ᵢ f)`. -/
theorem fderiv_ez_mul (ζ : Fin 3 → ℂ) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : fderiv ℝ (fun y => ez ζ y * f y) x 𝐞(i) =
      ez ζ x * (ζ i * f x + fderiv ℝ f x 𝐞(i)) := by
  have h1 : HasFDerivAt (ez ζ) (Complex.exp (ezL ζ x) • ezL ζ) x := by
    rw [ez_eq]; exact (ezL ζ).hasFDerivAt.cexp
  have h := congrArg (fun T : R3 →L[ℝ] ℂ => T 𝐞(i)) (h1.mul hf.hasFDerivAt).fderiv
  refine h.trans ?_
  have hL : ezL ζ 𝐞(i) = ζ i := by
    rw [ezL_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [add_apply, smul_apply, smul_eq_mul, hL,
    ez_eq]
  ring

/-- `Δ(e^{ζ·x}(1+ψ)) = Q e^{ζ·x}(1+ψ)` from the conjugated equation, for `ζ·ζ = 0`. -/
theorem laplace_ez_mul {ζ : Fin 3 → ℂ} (hζ : ∑ i, ζ i ^ 2 = 0) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ)
    {x : R3} {Q : ℂ}
    (heq : ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) +
      2 * ∑ i, ζ i * fderiv ℝ ψ x 𝐞(i) = Q * (1 + ψ x)) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => ez ζ z * (1 + ψ z)) y 𝐞(i)) x 𝐞(i) =
      Q * (ez ζ x * (1 + ψ x)) := by
  have dψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have d1 : ∀ y, fderiv ℝ (fun z => 1 + ψ z) y = fderiv ℝ ψ y := fun y => by
    rw [fderiv_const_add]
  have ht : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun z => ez ζ z * (1 + ψ z)) y 𝐞(i)) x 𝐞(i) =
      ez ζ x * (ζ i ^ 2 * (1 + ψ x) + 2 * (ζ i * fderiv ℝ ψ x 𝐞(i)) +
        fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i)) := fun i => by
    have e1 : (fun y => fderiv ℝ (fun z => ez ζ z * (1 + ψ z)) y 𝐞(i)) =
        fun y => ez ζ y * (ζ i * (1 + ψ y) + fderiv ℝ ψ y 𝐞(i)) := by
      funext y
      rw [fderiv_ez_mul ζ ((dψ y).const_add 1), d1]
    have pψ := ((contDiff_one_pd hψ 𝐞(i)).differentiable (by norm_num)) x
    have pf : DifferentiableAt ℝ (fun y => ζ i * (1 + ψ y)) x := ((dψ x).const_add 1).const_mul _
    rw [e1, fderiv_ez_mul ζ (f := fun y => ζ i * (1 + ψ y) + fderiv ℝ ψ y 𝐞(i)) (pf.add pψ)]
    have e2 : fderiv ℝ (fun y => ζ i * (1 + ψ y) + fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) =
        ζ i * fderiv ℝ ψ x 𝐞(i) + fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i) := by
      have h := congrArg (fun T : R3 →L[ℝ] ℂ => T 𝐞(i))
        ((((dψ x).hasFDerivAt.const_add 1).const_mul (ζ i)).add pψ.hasFDerivAt).fderiv
      exact h.trans (by simp)
    rw [e2]; ring
  simp only [ht, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hζ]
  rw [zero_mul, zero_add, add_comm, heq]; ring

/-- Real and imaginary parts of a second derivative. -/
theorem fderiv_fderiv_clm {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (T : ℂ →L[ℝ] ℝ) (x e : R3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => T (v z)) y e) x e =
      T (fderiv ℝ (fun y => fderiv ℝ v y e) x e) := by
  have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
  have e1 : (fun y => fderiv ℝ (fun z => T (v z)) y e) = fun y => T (fderiv ℝ v y e) := by
    funext y
    have h := (T.hasFDerivAt.comp y (dv y).hasFDerivAt).fderiv
    exact congrArg (fun S : R3 →L[ℝ] ℝ => S e) h
  rw [e1]
  have pv := ((contDiff_one_pd hv e).differentiable (by norm_num)) x
  exact congrArg (fun S : R3 →L[ℝ] ℝ => S e) (T.hasFDerivAt.comp x pv.hasFDerivAt).fderiv

/-- **The exponential solutions of the isotropic equation.** Real and imaginary parts of
`v/γ` solve `div(γ²∇u) = 0` where `Δv = Qv` and `Δγ = Qγ`. -/
theorem divAnisoOpR_iso_complex {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) {x : R3} {Q : ℂ}
    (h1 : ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) = γ x * Q)
    (h2 : ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ v y 𝐞(i)) x 𝐞(i) = Q * v x) :
    divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3)) (fun y => (v y / (γ y : ℂ)).re) x = 0 ∧
      divAnisoOpR (fun y => (γ y) ^ 2 • (1 : M3)) (fun y => (v y / (γ y : ℂ)).im) x = 0 := by
  have hx : (γ x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
  set q : ℝ := (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i)) / γ x with hq
  have hQ : Q = (q : ℂ) := by
    rw [hq, Complex.ofReal_div, h1]; field_simp
  have h1' : ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) = q * γ x := by
    rw [hq, div_mul_cancel₀ _ (hpos x).ne']
  have key : ∀ T : ℂ →L[ℝ] ℝ,
      ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun z => T (v z)) y 𝐞(i)) x 𝐞(i) =
        q * T (v x) := fun T => by
    simp only [fderiv_fderiv_clm hv T]
    rw [← map_sum, h2, hQ, ← Complex.real_smul, map_smul, smul_eq_mul]
  have er : (fun y => (v y / (γ y : ℂ)).re) = fun y => (v y).re / γ y :=
    funext fun y => Complex.div_ofReal_re _ _
  have ei : (fun y => (v y / (γ y : ℂ)).im) = fun y => (v y).im / γ y :=
    funext fun y => Complex.div_ofReal_im _ _
  rw [er, ei]
  exact ⟨divAnisoOpR_iso_div hγ (Complex.reCLM.contDiff.comp hv) hpos h1' (key Complex.reCLM),
    divAnisoOpR_iso_div hγ (Complex.imCLM.contDiff.comp hv) hpos h1' (key Complex.imCLM)⟩

/-- `∂ₐ(e^{ζ·x} f/γ) = γ⁻¹ e^{ζ·x}(ζₐ f + ∂ₐ f - (∂ₐγ/γ) f)`. -/
theorem fderiv_ez_mul_div (ζ : Fin 3 → ℂ) {f : R3 → ℂ} {γ : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hγ : DifferentiableAt ℝ γ x) (hx : γ x ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun y => ez ζ y * f y / (γ y : ℂ)) x 𝐞(i) =
      ez ζ x * (ζ i * f x + fderiv ℝ f x 𝐞(i) -
        ((fderiv ℝ γ x 𝐞(i) / γ x : ℝ) : ℂ) * f x) / (γ x : ℂ) := by
  have hx' : (γ x : ℂ) ≠ 0 := by exact_mod_cast hx
  have dE : DifferentiableAt ℝ (fun y => ez ζ y * f y) x :=
    ((contDiff_ez ζ).differentiable (by norm_num) x).mul hf
  have dg : HasFDerivAt (fun y => (γ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ γ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hγ.hasFDerivAt
  have hinv := (hasDerivAt_inv hx').hasFDerivAt.restrictScalars ℝ |>.comp x dg
  have hprod := (dE.hasFDerivAt.mul hinv).fderiv
  have hfun : (fun y => ez ζ y * f y / (γ y : ℂ)) =
      (fun y => ez ζ y * f y) * ((fun z : ℂ => z⁻¹) ∘ fun y => (γ y : ℂ)) := by
    funext y; simp [div_eq_mul_inv]
  rw [hfun]
  refine (congrArg (fun T : R3 →L[ℝ] ℂ => T 𝐞(i)) hprod).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_ez_mul ζ hf, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply]
  push_cast
  field_simp
  ring

end MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
