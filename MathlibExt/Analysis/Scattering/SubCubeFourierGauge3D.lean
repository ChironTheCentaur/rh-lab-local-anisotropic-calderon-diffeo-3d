/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
public import MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/-!
# Sub-cube linearized data at `A₀ = 1` force the Fourier gauge form (`AH79B` rung 4b)

Let `Z ∈ L²(Q_{L'})^{3×3}` have vanishing linearized data at the Euclidean background on the
sub-cube, `⟪Z, ∇u_h ⊗ ∇u_g⟫ = 0` for all `C²` boundary data `g, h` (`liftData1`, rung 4a). Then
the symmetric part of `Z`, extended by `0` off `Q_{L'}` (`symExt`), has the Fourier gauge form
`𝓕 S (ξ) = fourierAnisoGauge ξ w` at every `ξ ≠ 0` (`exists_fourierAnisoGauge_symExt`).

* `exists_fourierAnisoGauge_of_cgoProbe`: AH62's converse needs only the harmonic CGO probe pairs.
* `weakAnisoDirichletLift_one_embH1_of_harmonic`: at `A₀ = 1` the weak Dirichlet lift of a
  classical `C²` harmonic function is the function itself, so the real and imaginary parts of the
  CGO waves are admissible boundary data, and the data condition reaches the AH62 pairing
  (`integral_symPair_eq_zero`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Real Complex Matrix
open scoped BigOperators FourierTransform InnerProductSpace ENNReal ComplexConjugate Matrix

namespace MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.IntegralGeometry.TensorTomography3D
open MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/-! ## The AH62 converse from the CGO probe pairs alone -/

/-- AH62's converse (`linearized_aniso_calderon_kernel_characterization_3D`, part 2) uses only the
harmonic CGO probe pairs. This restates it with exactly that hypothesis: if
`Λ'(H)[u₁, u₂] = 0` for the CGO pair `cgoHarmWave1 ξ η, cgoHarmWave2 ξ η` whenever `ξ ≠ 0`,
`‖η‖ = 1`, `η ⊥ ξ`, then `𝓕 H ξ = fourierAnisoGauge ξ w` at every `ξ ≠ 0`. -/
theorem exists_fourierAnisoGauge_of_cgoProbe {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    (hprobe : ∀ ξ η : R3, ξ ≠ 0 → ‖η‖ = 1 → ⟪ξ, η⟫_ℝ = 0 →
      linCalderonPair L H (cgoHarmWave1 ξ η) (cgoHarmWave2 ξ η) = 0)
    (ξ : R3) (hξ : ξ ≠ 0) :
    ∃ w : Fin 3 → ℂ, (fun idx => 𝓕 (fun x => H x idx) ξ) = fourierAnisoGauge ξ w := by
  let u : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => u)) := by
    refine ⟨fun _ => by simpa using hu, fun i j hij => ?_⟩
    exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
  obtain ⟨b, hb2_raw⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ := hb2_raw 2 (Set.mem_singleton 2)
  have hpair0 : ∀ r : Fin 3,
      linCalderonPair L H
        (cgoHarmWave1 ξ (probeOrthDir b r))
        (cgoHarmWave2 ξ (probeOrthDir b r)) = 0 := fun r => by
    have horth_r : ⟪ξ, probeOrthDir b r⟫_ℝ = 0 := by
      rw [show ξ = ‖ξ‖ • b 2 by
        rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
        inner_smul_left, inner_probeOrthDir_b2 b r, mul_zero]
    exact hprobe ξ _ hξ (norm_probeOrthDir b r) horth_r
  have hsol0 : solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 := by
    rw [← linearized_aniso_calderon_exact_recon_3D hH1 hHsym hHsupp hξ b hb2]
    have hfn : (fun r : Fin 3 =>
        (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
          linCalderonPair L H
            (cgoHarmWave1 ξ (probeOrthDir b r))
            (cgoHarmWave2 ξ (probeOrthDir b r))) = 0 :=
      funext fun r => by rw [hpair0 r, mul_zero]; rfl
    rw [hfn]
    ext idx
    unfold sharafutdinovRecon3D sharafutdinovReconFrame tensorMap
    simp
  have hFtr_sym : IsSymTensor (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) := fun σ idx => by
    dsimp only
    have hfun : (fun x => traceRev3 (H x) (idx ∘ σ)) = fun x => traceRev3 (H x) idx :=
      funext fun x => isSymTensor_traceRev3 (hHsym x) σ idx
    rw [hfun]
  obtain ⟨w1, _, hw1⟩ := ((saintVenantM_eq_zero_iff_potential_3D 1 hξ hFtr_sym).2).mp hsol0
  refine ⟨fun j => -(2 : ℂ)⁻¹ * w1 ![j], ?_⟩
  have h1 := fourier_traceRev3_eq hH1 ξ
  rw [hw1] at h1
  have h2 := congrArg traceRev3Inv h1.symm
  rw [traceRev3Inv_traceRev3, traceRev3Inv_symProd_eq] at h2
  exact h2

/-! ## Classical harmonic data: the weak lift at `A₀ = 1` is the function itself -/

section HarmonicLift

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-- `div(1 · ∇v) = ∑ᵢ ∂ᵢ(∂ᵢ v)`. -/
theorem divAnisoOpR_one (v : R3 → ℝ) (x : R3) :
    divAnisoOpR (fun _ => (1 : M3)) v x =
      ∑ i : Fin 3, fderiv ℝ (fun z => gradVec v z i) x (EuclideanSpace.single i 1) := by
  unfold divAnisoOpR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply_ne' hji]
  · simp

/-- **Classical harmonic ⇒ its own weak lift (`A₀ = 1`).** A `C²` function with `Δv = 0` on
`Q_L` is the weak `1`-harmonic Dirichlet lift of its own trace. -/
theorem weakAnisoDirichletLift_one_embH1_of_harmonic {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hΔ : ∀ x ∈ boxSetND b3 L, divAnisoOpR (fun _ => (1 : M3)) v x = 0) :
    weakAnisoDirichletLift hL one_pos (A := fun _ => (1 : M3)) (fun _ _ => continuous_const)
        isAnisoElliptic_one' (embH1 L hL v (hv.of_le (by norm_num))) =
      embH1 L hL v (hv.of_le (by norm_num)) := by
  refine (weakAnisoDirichletLift_unique hL one_pos _ isAnisoElliptic_one' (by simp)
    fun e he => ?_).symm
  rw [h1AnisoBilin_embH1_eq_neg_div hL one_pos (A := fun _ => (1 : M3))
    (fun _ _ => contDiff_const) isAnisoElliptic_one' hv he, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
  simp [hΔ x hx]

end HarmonicLift

/-! ## Real harmonic pairs: the data functional is the classical pairing -/

section RealPairing

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

theorem boxSetND_b3_mono {L' L : ℝ} (h : L' ≤ L) : boxSetND b3 L' ⊆ boxSetND b3 L :=
  fun x hx j => by
    have := hx j
    rw [inner_b3] at this ⊢
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The `A₀ = 1` data vector of the lifts of `C²` data. -/
abbrev liftData1 (L' : ℝ) {L : ℝ} (hL : 0 < L) {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) : L2M L' :=
  liftData L' hL one_pos (A₀ := fun _ => (1 : M3)) (fun _ _ => contDiff_const)
    isAnisoElliptic_one' hg hh

/-- `Δ v = 0` on `Q_L` in the `divAnisoOpR` form. -/
def IsHarmonicOnBox (L : ℝ) (v : R3 → ℝ) : Prop :=
  ∀ x ∈ boxSetND b3 L, divAnisoOpR (fun _ => (1 : M3)) v x = 0

/-- **Data on classical harmonic pairs.** For `C²` functions `h, g` harmonic on the big cube,
`⟪Z, liftData1 L' h g⟫ = ∫_{Q_{L'}} Σᵢⱼ Zᵢⱼ ∂ᵢh ∂ⱼg`. -/
theorem inner_liftData1_eq_integral {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hgΔ : IsHarmonicOnBox L g) (hhΔ : IsHarmonicOnBox L h) (Z : L2M L') :
    ⟪Z, liftData1 L' hL hg hh⟫_ℝ =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ofE9 (Z x) i j * gradVec h x i * gradVec g x j
        ∂(μBox3 L') := by
  have hm := memLp_liftData hL hL'L one_pos (A₀ := fun _ => (1 : M3))
    (fun _ _ => contDiff_const) (KA := 0) (fun _ _ => LipschitzWith.const _)
    isAnisoElliptic_one' (embH1 L hL h (hh.of_le (by norm_num)))
    (embH1 L hL g (hg.of_le (by norm_num)))
  have hlh := weakAnisoDirichletLift_one_embH1_of_harmonic hL hh hhΔ
  have hlg := weakAnisoDirichletLift_one_embH1_of_harmonic hL hg hgΔ
  rw [hlh, hlg] at hm
  rw [liftData1, liftData, hlh, hlg, inner_subCubeData_eq hm]
  have hsub : μBox3 L' ≤ μBox3 L :=
    Measure.restrict_mono (boxSetND_b3_mono hL'L.le) le_rfl
  have hae : ∀ {u : R3 → ℝ} (hu : ContDiff ℝ 1 u),
      ∀ᵐ x ∂(μBox3 L'), ((embH1 L hL u hu).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 u x :=
    fun hu => ae_mono hsub
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hae (hh.of_le (by norm_num)), hae (hg.of_le (by norm_num))] with x hx1 hx2
  simp only [frob, gradOuter, Matrix.of_apply, embH1] at hx1 hx2 ⊢
  rw [hx1, hx2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [jet4]
  ring

end RealPairing

/-! ## The CGO probes from real harmonic pairs -/

section Probes

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

theorem memLp_entry {L : ℝ} (Z : L2M L) (i j : Fin 3) :
    MemLp (fun x => ofE9 (Z x) i j) 2 (μBox3 L) := by
  have := (Lp.memLp Z).continuousLinearMap_comp
    (EuclideanSpace.proj ((i, j) : Fin 3 × Fin 3) : E9 →L[ℝ] ℝ)
  simpa [ofE9] using this

theorem integrable_entry_mul {L : ℝ} (Z : L2M L) (i j : Fin 3) {c : R3 → ℝ}
    (hc : Continuous c) : Integrable (fun x => ofE9 (Z x) i j * c x) (μBox3 L) :=
  (memLp_entry Z i j).integrable_mul (memLp_two_μBox3_of_continuous L hc)

/-- Real and imaginary parts of a complex derivative. -/
theorem fderiv_complex_eq {u : R3 → ℂ} (hu : Differentiable ℝ u) (x v : R3) :
    fderiv ℝ u x v = (fderiv ℝ (fun z => (u z).re) x v : ℂ) +
      Complex.I * (fderiv ℝ (fun z => (u z).im) x v : ℂ) := by
  have hre : fderiv ℝ (fun z => (u z).re) x v = (fderiv ℝ u x v).re := by
    have := (Complex.reCLM.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    exact congrArg (fun T : R3 →L[ℝ] ℝ => T v) this
  have him : fderiv ℝ (fun z => (u z).im) x v = (fderiv ℝ u x v).im := by
    have := (Complex.imCLM.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    exact congrArg (fun T : R3 →L[ℝ] ℝ => T v) this
  rw [hre, him, mul_comm]
  exact (Complex.re_add_im _).symm

/-- The real part of a `C³` complex function with `Σᵢ ∂ᵢ∂ᵢ u = 0` is harmonic. -/
theorem isHarmonicOnBox_re {u : R3 → ℂ} (hu : ContDiff ℝ 3 u)
    (hΔ : ∀ x : R3, ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u) x = 0)
    (L : ℝ) : IsHarmonicOnBox L (fun z => (u z).re) := by
  intro x _
  rw [divAnisoOpR_one]
  have hd1 : ∀ i : Fin 3, (fun z => gradVec (fun z => (u z).re) z i) =
      fun z => (dirDeriv stdBasis3D i u z).re := fun i => by
    funext z
    have := (Complex.reCLM.hasFDerivAt.comp z
      ((hu.differentiable (by norm_num)) z).hasFDerivAt).fderiv
    simp only [gradVec, dirDeriv, EuclideanSpace.basisFun_apply]
    exact congrArg (fun T : R3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) this
  have hd2 : ∀ i : Fin 3, Differentiable ℝ (dirDeriv stdBasis3D i u) := fun i => by
    have h2 : ContDiff ℝ 2 (fun z => fderiv ℝ u z) := hu.fderiv_right (m := 2) (by norm_num)
    exact ((h2.clm_apply contDiff_const).differentiable (by norm_num))
  have := congrArg Complex.re (hΔ x)
  rw [Complex.re_sum, Complex.zero_re] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun z => (dirDeriv stdBasis3D i u z).re) =
      Complex.reCLM ∘ dirDeriv stdBasis3D i u := rfl
  have := (Complex.reCLM.hasFDerivAt.comp x (hd2 i x).hasFDerivAt).fderiv
  rw [hd1 i, hfun, this]
  simp [dirDeriv]

/-- The imaginary part, likewise. -/
theorem isHarmonicOnBox_im {u : R3 → ℂ} (hu : ContDiff ℝ 3 u)
    (hΔ : ∀ x : R3, ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u) x = 0)
    (L : ℝ) : IsHarmonicOnBox L (fun z => (u z).im) := by
  have hu' : ContDiff ℝ 3 (fun z => -Complex.I * u z) := contDiff_const.mul hu
  have hΔ' : ∀ x : R3, ∑ i : Fin 3, dirDeriv stdBasis3D i
      (dirDeriv stdBasis3D i (fun z => -Complex.I * u z)) x = 0 := fun x => by
    have hd : ∀ i : Fin 3, dirDeriv stdBasis3D i (fun z => -Complex.I * u z) =
        fun z => -Complex.I * dirDeriv stdBasis3D i u z := fun i => by
      funext z
      simp only [dirDeriv]
      rw [fderiv_const_mul ((hu.differentiable (by norm_num)) z)]
      rfl
    have h2 : ∀ i : Fin 3, Differentiable ℝ (dirDeriv stdBasis3D i u) := fun i => by
      have h2 : ContDiff ℝ 2 (fun z => fderiv ℝ u z) := hu.fderiv_right (m := 2) (by norm_num)
      exact ((h2.clm_apply contDiff_const).differentiable (by norm_num))
    simp only [hd]
    have : ∀ i : Fin 3, dirDeriv stdBasis3D i (fun z => -Complex.I * dirDeriv stdBasis3D i u z) x =
        -Complex.I * dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u) x := fun i => by
      change fderiv ℝ (fun z => -Complex.I * dirDeriv stdBasis3D i u z) x (stdBasis3D i) = _
      rw [fderiv_const_mul (h2 i x)]
      rfl
    simp only [this, ← Finset.mul_sum, hΔ x, mul_zero]
  have := isHarmonicOnBox_re hu' hΔ' L
  have he : (fun z => (-Complex.I * u z).re) = fun z => (u z).im := by
    funext z; simp
  rwa [he] at this

end Probes

/-! ## Data vanish ⇒ the Fourier gauge form -/

section Main

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-- The symmetric part of `Z ∈ L²(Q_{L'})`, entry `(i, j)`. -/
def symEntry {L' : ℝ} (Z : L2M L') (x : R3) (i j : Fin 3) : ℝ :=
  (ofE9 (Z x) i j + ofE9 (Z x) j i) / 2

/-- The symmetric part of `Z`, extended by `0` off `Q_{L'}`, as an AH62 tensor field. -/
def symExt (L' : ℝ) (Z : L2M L') : SymTensor 2 3 := fun x idx =>
  (boxSetND stdBasis3D L').indicator (fun y => ((symEntry Z y (idx 0) (idx 1) : ℝ) : ℂ)) x

/-- The real pairing of the symmetric part with `∇f ⊗ ∇g`. -/
def symPair {L' : ℝ} (Z : L2M L') (f g : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, symEntry Z x i j * gradVec f x i * gradVec g x j

theorem continuous_gradVec {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous fun x => gradVec f x i :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integrable_symPair {L' : ℝ} (Z : L2M L') {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : Integrable (symPair Z f g) (μBox3 L') := by
  unfold symPair symEntry
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hc := (continuous_gradVec hf i).mul (continuous_gradVec hg j)
  have h1 := integrable_entry_mul Z i j hc
  have h2 := integrable_entry_mul Z j i hc
  refine ((h1.add h2).div_const 2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- **Symmetric data vanish on harmonic pairs.** -/
theorem integral_symPair_eq_zero {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L) (Z : L2M L')
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData1 L' hL hg hh⟫_ℝ = 0)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfΔ : IsHarmonicOnBox L f) (hgΔ : IsHarmonicOnBox L g) :
    ∫ x, symPair Z f g x ∂(μBox3 L') = 0 := by
  have h1 := hdata g f hg hf
  have h2 := hdata f g hf hg
  rw [inner_liftData1_eq_integral hL hL'L hg hf hgΔ hfΔ] at h1
  rw [inner_liftData1_eq_integral hL hL'L hf hg hfΔ hgΔ] at h2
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

theorem isSymTensor_of_symm {F : Fin 3 → Fin 3 → ℂ} (hF : ∀ i j, F i j = F j i) :
    IsSymTensor (fun idx : Fin 2 → Fin 3 => F (idx 0) (idx 1)) := by
  intro σ idx
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  simp only [Function.comp_apply]
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · rw [h0, h1]
  · rw [h0, h1, hF]
  · exact absurd (h0.trans h1.symm) h01

/-- **Rung 4b: vanishing sub-cube data at `A₀ = 1` force the Fourier gauge form.** If the
linearized data `⟪Z, liftData1 L' g h⟫` of `Z ∈ L²(Q_{L'})` vanish for all `C²` boundary data,
then the zero extension of the symmetric part of `Z` has
`𝓕 (symExt Z)(ξ) = fourierAnisoGauge ξ w` for some `w` at every `ξ ≠ 0`. -/
theorem exists_fourierAnisoGauge_symExt {L' L : ℝ} (hL : 0 < L) (hL'L : L' < L) (Z : L2M L')
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData1 L' hL hg hh⟫_ℝ = 0)
    (ξ : R3) (hξ : ξ ≠ 0) :
    ∃ w : Fin 3 → ℂ,
      (fun idx => 𝓕 (fun x => symExt L' Z x idx) ξ) = fourierAnisoGauge ξ w := by
  have hmeas : MeasurableSet (boxSetND stdBasis3D L') := measurableSet_boxSetND _ _
  refine exists_fourierAnisoGauge_of_cgoProbe (L := L') ?_ ?_ ?_ ?_ ξ hξ
  · intro idx
    refine (integrable_indicator_iff hmeas).2 ?_
    have h1 := ((memLp_entry Z (idx 0) (idx 1)).integrable one_le_two).add
      ((memLp_entry Z (idx 1) (idx 0)).integrable one_le_two)
    exact ((h1.div_const 2).ofReal).congr (Eventually.of_forall fun x => by
      simp [symEntry])
  · intro x
    by_cases hx : x ∈ boxSetND stdBasis3D L'
    · have := isSymTensor_of_symm (F := fun i j => ((symEntry Z x i j : ℝ) : ℂ))
        (fun i j => by simp only [symEntry, add_comm])
      have heq : symExt L' Z x = fun idx => ((symEntry Z x (idx 0) (idx 1) : ℝ) : ℂ) :=
        funext fun idx => Set.indicator_of_mem hx _
      rw [heq]
      exact this
    · intro σ idx; simp [symExt, Set.indicator_of_notMem hx]
  · intro x hx idx
    simp [symExt, Set.indicator_of_notMem hx]
  · intro ξ η _ hη horth
    obtain ⟨hc1, hc2, hh1, hh2⟩ := cgoHarmWave_smooth_and_harmonic hη horth
    set u₁ := cgoHarmWave1 ξ η
    set u₂ := cgoHarmWave2 ξ η
    have hd1 := hc1.differentiable (by norm_num)
    have hd2 := hc2.differentiable (by norm_num)
    have hre : ∀ {u : R3 → ℂ}, ContDiff ℝ 3 u → ContDiff ℝ 2 (fun z => (u z).re) :=
      fun hu => (Complex.reCLM.contDiff.comp hu).of_le (by norm_num)
    have him : ∀ {u : R3 → ℂ}, ContDiff ℝ 3 u → ContDiff ℝ 2 (fun z => (u z).im) :=
      fun hu => (Complex.imCLM.contDiff.comp hu).of_le (by norm_num)
    have hQ : ∀ {f g : R3 → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g → IsHarmonicOnBox L f →
        IsHarmonicOnBox L g → ∫ x, symPair Z f g x ∂(μBox3 L') = 0 :=
      fun hf hg hfΔ hgΔ => integral_symPair_eq_zero hL hL'L Z hdata hf hg hfΔ hgΔ
    have hI : ∀ {f g : R3 → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
        Integrable (symPair Z f g) (μBox3 L') :=
      fun hf hg => integrable_symPair Z (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    set a₁ := fun z => (u₁ z).re
    set b₁ := fun z => (u₁ z).im
    set a₂ := fun z => (u₂ z).re
    set b₂ := fun z => (u₂ z).im
    have hpt : ∀ x ∈ boxSetND stdBasis3D L',
        ∑ i : Fin 3, ∑ j : Fin 3, symExt L' Z x ![i, j] * dirDeriv stdBasis3D i u₁ x *
          dirDeriv stdBasis3D j u₂ x =
        ((symPair Z a₁ a₂ x - symPair Z b₁ b₂ x : ℝ) : ℂ) +
          Complex.I * ((symPair Z a₁ b₂ x + symPair Z b₁ a₂ x : ℝ) : ℂ) := by
      intro x hx
      simp only [symExt, Set.indicator_of_mem hx, dirDeriv, EuclideanSpace.basisFun_apply,
        fderiv_complex_eq hd1, fderiv_complex_eq hd2, symPair, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simp only [gradVec, Fin.sum_univ_three]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    unfold linCalderonPair
    rw [setIntegral_congr_fun hmeas hpt]
    have hint1 : Integrable (fun x => ((symPair Z a₁ a₂ x - symPair Z b₁ b₂ x : ℝ) : ℂ))
        (volume.restrict (boxSetND stdBasis3D L')) :=
      ((hI (hre hc1) (hre hc2)).sub (hI (him hc1) (him hc2))).ofReal
    have hint2 : Integrable (fun x => Complex.I *
        ((symPair Z a₁ b₂ x + symPair Z b₁ a₂ x : ℝ) : ℂ))
        (volume.restrict (boxSetND stdBasis3D L')) :=
      (((hI (hre hc1) (him hc2)).add (hI (him hc1) (hre hc2))).ofReal).const_mul _
    rw [integral_add hint1 hint2, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal,
      integral_sub (hI (hre hc1) (hre hc2)) (hI (him hc1) (him hc2)),
      integral_add (hI (hre hc1) (him hc2)) (hI (him hc1) (hre hc2))]
    have r1 := isHarmonicOnBox_re hc1 hh1 L
    have r2 := isHarmonicOnBox_re hc2 hh2 L
    have i1 := isHarmonicOnBox_im hc1 hh1 L
    have i2 := isHarmonicOnBox_im hc2 hh2 L
    rw [hQ (hre hc1) (hre hc2) r1 r2, hQ (him hc1) (him hc2) i1 i2,
      hQ (hre hc1) (him hc2) r1 i2, hQ (him hc1) (hre hc2) i1 r2]
    simp

end Main

end MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
