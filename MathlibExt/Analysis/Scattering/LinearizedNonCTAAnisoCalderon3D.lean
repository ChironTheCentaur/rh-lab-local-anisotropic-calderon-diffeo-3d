/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-!
# Infinitesimal diffeomorphism gauge in the kernel of the linearized anisotropic DtN map (`AH79B`)

This file works with the weak `H¹(Q_L)` Dirichlet-to-Neumann pairing of the cube
`Q_L = (-L/2, L/2]³` for real symmetric uniformly elliptic matrix conductivities, as set up in
`BoxSobolevH1DtNMeasurable3D` and differentiated in `SmoothAnisotropicFrechetAndGaugeBdry3D`.
The first variation `t ↦ ⟨Λ_{A₀ + t H} g, h⟩` at a general bounded measurable background `A₀` is
`hasDerivAt_dtnPairing` there; this file shows that the infinitesimal diffeomorphism directions lie
in its kernel at every `C¹` background, with no CTA, product or analyticity assumption.

## Main results

* `gaugeDir_mem_ker_linearized_dtn_3D_H1`: for a `C¹` symmetric uniformly elliptic `A₀` on `R3`
  and a `C²` vector field `V` supported in a compact subset of the open cube, the direction
  `H_V = DV A₀ + A₀ DVᵀ - (div V) A₀ - (V · ∇) A₀` (`gaugeDir`, equal to `-L_V A₀` for the
  conductivity viewed as a tensor density) satisfies `∫ ∇u_h · H_V ∇u_g = 0` for the weak
  `A₀`-harmonic lifts of all `C²` boundary data `g, h`.
* `hasDerivAt_dtnPairing_gaugeDir_eq_zero`: equivalently, `t ↦ ⟨Λ_{A₀ + t H_V} g, h⟩` has derivative
  `0` at `t = 0`.
* `nonvacuous_linearized_gauge_kernel_3D_H1`: an explicit smooth conductivity
  `I + (sin x₀ / 4)(e₀e₁ᵀ + e₁e₀ᵀ)`, which is not a scalar multiple of a constant matrix, and an
  explicit bump field with `H_V(0) ≠ 0`.

Supporting results: `abs_dtnPairing_sub_le_of_entry_bound` (the pairing is Lipschitz in the
conductivity), `hasDerivAt_dtnPairing_of_tangent` (derivative along any curve uniformly tangent to
`A₀ + t H`), `hasEqualWeakH1AnisoDtN_flowMat` (the pushed conductivities `(Ψ_t⁻¹)_* A₀` have the
same DtN map), `eventually_unif_taylor` and `hasDerivAt_flowMat` (the pushed conductivities are
uniformly tangent to `A₀ - t H_V`).

## Method

The flow `Ψ_t = id + t V` is a global `C²` diffeomorphism of `R3` for small `t`
(`ApproximatesLinearOn.toHomeomorph`, `Homeomorph.contDiff_symm`), it fixes `∂Q_L` pointwise and
maps the cube onto itself. Tartar's invariance `hasEqualWeakH1AnisoDtN_pushforward` makes
`t ↦ ⟨Λ_{(Ψ_t⁻¹)_* A₀} g, h⟩` constant. The pushed conductivity is written explicitly as
`|det E| E⁻¹ A₀(Ψ_t y) E⁻ᵀ` with `E = 1 + t DV(y)`, which is `A₀ - t H_V + o(t)` uniformly in `y`.
The Lipschitz bound then transfers the derivative of the affine path `A₀ - t H_V` to the constant
function. The weak lifts are never differentiated: no interior or boundary regularity of solutions
is used.

## Scope

* `V` is supported in a compact subset of the open cube. Fields that only vanish on `∂Q_L` are not
  covered.
* Boundary data are `C²`, as in `HasEqualWeakH1AnisoDtN`. `H¹(Q_L)` here is the full weak space and
  density of smooth functions is not available in this development.
* Only `gauge ⊆ kernel` is proved. That the kernel of the linearized map consists only of gauge
  directions at a non-CTA background is open and is not claimed.
* Not attacked: the `L²`-orthogonal solenoidal/potential splitting `H = Hˢ + d_{A₀} V` (it needs a
  vector elliptic solve) and any tensor-tomography bridge at non-CTA metrics.
* The non-CTA witness is a proxy: `wavyMat` is not of the form `f(x) M`. No proof is given that it
  carries no conformally transversally anisotropic structure in any coordinates.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-! ### Section 1: Lipschitz bound and derivative along tangent curves -/

section Tangent

/-- **Lipschitz bound.** If two measurable uniformly elliptic conductivities differ entrywise by at
most `δ` almost everywhere, their weak DtN pairings differ by at most
`3 δ (C_max / c_min) ‖∇g‖ ‖∇h‖`. -/
theorem abs_dtnPairing_sub_le_of_entry_bound {L c_min C_max δ : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) (hδ : 0 ≤ δ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hbd : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, |A₁ x i j - A₂ x i j| ≤ δ) (g h : H1Box3 L) :
    |dtnPairing L A₁ g h - dtnPairing L A₂ g h| ≤
      3 * δ * (C_max / c_min) * ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by
  have hCc : 0 ≤ C_max / c_min :=
    div_nonneg (hc.le.trans (c_min_le_C_max_of_measurable hL hE₁)) hc.le
  rw [dtnPairing_eq hL hc hE₁, dtnPairing_eq hL hc hE₂,
    weak_aniso_alessandrini_H1_meas hL hc hE₁ hE₂ g h,
    h1AnisoBilin_sub_mat_meas hL hc hE₁ hE₂, h1AnisoBilin_eq_inner_meas hL hc hE₁,
    h1AnisoBilin_eq_inner_meas hL hc hE₂, ← inner_sub_right]
  set uh := weakAnisoDirichletLiftMeas hL hc hE₂ h
  set ug := weakAnisoDirichletLiftMeas hL hc hE₁ g
  have h1 : ‖h1GradLp L uh‖ ≤ Real.sqrt (C_max / c_min) * ‖h1GradLp L h‖ :=
    (weakAnisoDirichletLiftMeas_grad_le hL hc hE₂ h).2
  have h2 : ‖h1GradLp L ug‖ ≤ Real.sqrt (C_max / c_min) * ‖h1GradLp L g‖ :=
    (weakAnisoDirichletLiftMeas_grad_le hL hc hE₁ g).2
  have h3 := norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound hL hc hδ hE₁ hE₂ hbd (h1GradLp L ug)
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖h1GradLp L uh‖ * ‖mulAnisoLpMeas hL hc hE₁ (h1GradLp L ug) -
        mulAnisoLpMeas hL hc hE₂ (h1GradLp L ug)‖
      ≤ (Real.sqrt (C_max / c_min) * ‖h1GradLp L h‖) *
          (3 * δ * (Real.sqrt (C_max / c_min) * ‖h1GradLp L g‖)) :=
        mul_le_mul h1 (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = 3 * δ * (Real.sqrt (C_max / c_min) * Real.sqrt (C_max / c_min)) *
          ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hCc]

/-- A curve of conductivities `A_t` is *tangent to `A₀ + t H` at `0`* if the entrywise error
`A_t - A₀ - t H` is `o(t)` uniformly on `Q_L`. -/
def IsTangentCurve (L : ℝ) (A : ℝ → AnisoMatR 3) (A₀ H : AnisoMatR 3) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
    |A t x i j - (A₀ x + t • H x) i j| ≤ ε * |t|

/-- **Derivative along a tangent curve.** If `A_t` is measurable and uniformly elliptic for small
`t`, with the constants `c_min / 2` and `C_max + c_min / 2`, and is tangent to `A₀ + t H` at `0`,
then `t ↦ ⟨Λ_{A_t} g, h⟩` has derivative `∫ ∇u_h · H ∇u_g` at `0`. -/
theorem hasDerivAt_dtnPairing_of_tangent {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) {A : ℝ → AnisoMatR 3}
    (hAE : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsMeasurableAnisoElliptic L (c_min / 2) (C_max + c_min / 2) (A t))
    (hT : IsTangentCurve L A A₀ H) (g h : H1Box3 L) :
    HasDerivAt (fun t : ℝ => dtnPairing L (A t) g h)
      (h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
        (weakAnisoDirichletLiftMeas hL hc hE g)) 0 := by
  have hlin := hasDerivAt_dtnPairing hL hc hE hM hH g h
  set D := h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
    (weakAnisoDirichletLiftMeas hL hc hE g)
  have hc2 : 0 < c_min / 2 := by positivity
  set K := 3 * ((C_max + c_min / 2) / (c_min / 2)) * ‖h1GradLp L g‖ * ‖h1GradLp L h‖
  have hK : 0 ≤ K := by
    have : 0 ≤ (C_max + c_min / 2) / (c_min / 2) :=
      div_nonneg (by linarith [c_min_le_C_max_of_measurable hL hE]) hc2.le
    positivity
  have hsmall : (fun t : ℝ => dtnPairing L (A t) g h -
      dtnPairing L (fun x => A₀ x + t • H x) g h) =o[𝓝 0] fun t : ℝ => t := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    have hε' : 0 < ε / (K + 1) := by positivity
    have hev : ∀ᶠ t : ℝ in 𝓝 0, 6 * M * |t| ≤ c_min := by
      have hcont : Continuous fun t : ℝ => 6 * M * |t| := by fun_prop
      exact (hcont.continuousAt.eventually_lt_const (by simpa using hc)).mono fun _ h => h.le
    filter_upwards [hAE, hT _ hε', hev] with t hAt hTt ht
    have hBt := isMeasurableAnisoElliptic_add_smul hE hH ht
    have hb := abs_dtnPairing_sub_le_of_entry_bound hL hc2 (by positivity) hAt hBt hTt g h
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine hb.trans ?_
    calc 3 * (ε / (K + 1) * |t|) * ((C_max + c_min / 2) / (c_min / 2)) * ‖h1GradLp L g‖ *
          ‖h1GradLp L h‖ = ε * |t| * (K / (K + 1)) := by
          simp only [K]; field_simp
      _ ≤ ε * |t| * 1 := by
          gcongr
          rw [div_le_one (by linarith)]; linarith
      _ = ε * |t| := mul_one _
  have h00 : dtnPairing L (A 0) g h = dtnPairing L (fun x => A₀ x + (0 : ℝ) • H x) g h := by
    have hz : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
        |A 0 x i j - (A₀ x + (0 : ℝ) • H x) i j| ≤ 0 := by
      filter_upwards [(hT 1 one_pos).self_of_nhds] with x hx i j
      simpa using hx i j
    have hb := abs_dtnPairing_sub_le_of_entry_bound hL hc2 le_rfl hAE.self_of_nhds
      (isMeasurableAnisoElliptic_add_smul hE hH (by simpa using hc.le)) hz g h
    have : |dtnPairing L (A 0) g h - dtnPairing L (fun x => A₀ x + (0 : ℝ) • H x) g h| ≤ 0 := by
      simpa using hb
    linarith [abs_nonneg (dtnPairing L (A 0) g h -
      dtnPairing L (fun x => A₀ x + (0 : ℝ) • H x) g h), abs_nonpos_iff.mp this]
  rw [hasDerivAt_iff_isLittleO] at hlin ⊢
  simp only [sub_zero] at hlin ⊢
  rw [h00]
  refine (hsmall.add hlin).congr_left fun t => ?_
  ring

end Tangent


/-! ### Section 2: the flow `Ψ_t = id + t V` and the pushed conductivities -/

section Flow

/-- A `C²` vector field on `R3` vanishing outside a compact set `K` of the open cube. -/
structure IsGaugeField (L : ℝ) (V : R3 → R3) (K : Set R3) : Prop where
  smooth : ContDiff ℝ 2 V
  compact : IsCompact K
  inside : ∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2
  vanish : ∀ x, x ∉ K → V x = 0

/-- Jacobian matrix `DV(y)` of a vector field. -/
noncomputable def gaugeJac (V : R3 → R3) (y : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  clmToMat (fderiv ℝ V y)

/-- The flow map `Ψ_t(y) = y + t V(y)`. -/
def flowMap (V : R3 → R3) (t : ℝ) (y : R3) : R3 := y + t • V y

/-- The conductivity `(Ψ_t⁻¹)_* A₀`, written in terms of `Ψ_t` only:
`y ↦ |det E| E⁻¹ A₀(Ψ_t y) E⁻ᵀ` with `E = 1 + t DV(y)`. -/
noncomputable def flowMat (V : R3 → R3) (A₀ : AnisoMatR 3) (t : ℝ) : AnisoMatR 3 :=
  fun y => pushforwardMatAt (1 + t • gaugeJac V y)⁻¹ (A₀ (flowMap V t y))

/-- The infinitesimal diffeomorphism gauge direction
`H_V = DV A₀ + A₀ DVᵀ - (div V) A₀ - (V · ∇) A₀`, that is `-L_V A₀` for the conductivity viewed as
a tensor density. -/
noncomputable def gaugeDir (V : R3 → R3) (A₀ : AnisoMatR 3) : AnisoMatR 3 :=
  fun y => gaugeJac V y * A₀ y + A₀ y * (gaugeJac V y)ᵀ - (gaugeJac V y).trace • A₀ y -
    Matrix.of fun i j => fderiv ℝ (fun z => A₀ z i j) y (V y)

theorem clmToMat_comp' (L₂ L₁ : R3 →L[ℝ] R3) :
    clmToMat (L₂.comp L₁) = clmToMat L₂ * clmToMat L₁ := by
  ext i j
  simp only [clmToMat, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hdec : L₁ (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3, (L₁ (EuclideanSpace.single j 1) k) • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    fin_cases m <;>
      simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [hdec, map_sum]
  simp only [Fin.sum_univ_three, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem clmToMat_id_add_smul (t : ℝ) (D : R3 →L[ℝ] R3) :
    clmToMat (ContinuousLinearMap.id ℝ R3 + t • D) = 1 + t • clmToMat D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clmToMat, EuclideanSpace.single]

namespace IsGaugeField

variable {L : ℝ} {V : R3 → R3} {K : Set R3}

theorem hasCompactSupport (hF : IsGaugeField L V K) : HasCompactSupport V :=
  HasCompactSupport.intro hF.compact hF.vanish

theorem eventuallyEq_zero (hF : IsGaugeField L V K) {x : R3} (hx : x ∉ K) :
    V =ᶠ[𝓝 x] fun _ => 0 := by
  have hopen : IsOpen Kᶜ := hF.compact.isClosed.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact hF.vanish y hy

theorem fderiv_eq_zero (hF : IsGaugeField L V K) {x : R3} (hx : x ∉ K) : fderiv ℝ V x = 0 := by
  rw [(hF.eventuallyEq_zero hx).fderiv_eq]
  exact fderiv_const_apply _

theorem gaugeJac_eq_zero (hF : IsGaugeField L V K) {x : R3} (hx : x ∉ K) : gaugeJac V x = 0 := by
  ext i j
  simp [gaugeJac, clmToMat, hF.fderiv_eq_zero hx]

theorem continuous_fderiv (hF : IsGaugeField L V K) : Continuous (fderiv ℝ V) :=
  hF.smooth.continuous_fderiv (by norm_num)

theorem exists_fderiv_bound (hF : IsGaugeField L V K) : ∃ B, ∀ y, ‖fderiv ℝ V y‖ ≤ B :=
  (hF.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hF.continuous_fderiv

theorem exists_lipschitz (hF : IsGaugeField L V K) : ∃ C, LipschitzWith C V :=
  hF.smooth.lipschitzWith_of_hasCompactSupport hF.hasCompactSupport (by norm_num)

end IsGaugeField

/-- Smallness of the time `t`: the derivative of `t V` has norm `< 1` everywhere and `t V` is
`1/2`-Lipschitz. -/
def FlowSmall (V : R3 → R3) (t : ℝ) : Prop :=
  (∀ y, ‖t • fderiv ℝ V y‖ < 1) ∧ ∀ x y, ‖t • V x - t • V y‖ ≤ 1 / 2 * ‖x - y‖

theorem IsGaugeField.eventually_flowSmall {L : ℝ} {V : R3 → R3} {K : Set R3}
    (hF : IsGaugeField L V K) : ∀ᶠ t in 𝓝 (0 : ℝ), FlowSmall V t := by
  obtain ⟨B, hB⟩ := hF.exists_fderiv_bound
  obtain ⟨C, hC⟩ := hF.exists_lipschitz
  have hcont : Continuous fun t : ℝ => |t| * (|B| + C + 1) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * (|B| + C + 1) < 1 / 2 :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [hev] with t ht
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hpos : 0 ≤ |B| + C + 1 := by positivity
  refine ⟨fun y => ?_, fun x y => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖fderiv ℝ V y‖ ≤ |t| * (|B| + C + 1) := by
          gcongr; linarith [hB y, le_abs_self B]
      _ < 1 := by linarith
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hl : ‖V x - V y‖ ≤ C * ‖x - y‖ := by
      simpa [dist_eq_norm] using hC.dist_le_mul x y
    calc |t| * ‖V x - V y‖ ≤ |t| * (C * ‖x - y‖) := by gcongr
      _ ≤ (|t| * (|B| + C + 1)) * ‖x - y‖ := by
          rw [← mul_assoc]; gcongr
          nlinarith [abs_nonneg t, abs_nonneg B]
      _ ≤ 1 / 2 * ‖x - y‖ := by gcongr

theorem flowMap_approximatesLinearOn {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) :
    ApproximatesLinearOn (flowMap V t)
      ((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) Set.univ (1 / 2) := by
  intro x _ y _
  have h : flowMap V t x - flowMap V t y -
      ((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) (x - y) =
      t • V x - t • V y := by
    simp only [flowMap, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    abel
  rw [h]
  simpa using ht.2 x y

lemma flowSmall_hc :
    Subsingleton R3 ∨ (1 / 2 : NNReal) <
      ‖(((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3).symm : R3 ≃L[ℝ] R3) :
        R3 →L[ℝ] R3)‖₊⁻¹ := by
  right
  have : ‖(((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3).symm : R3 ≃L[ℝ] R3) :
      R3 →L[ℝ] R3)‖₊ = 1 := by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.nnNorm_id
  rw [this, inv_one]
  exact NNReal.half_lt_self one_ne_zero

/-- The flow `Ψ_t` as a homeomorphism of `R3`, for small `t`. -/
noncomputable def flowHomeo {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) : R3 ≃ₜ R3 :=
  (flowMap_approximatesLinearOn ht).toHomeomorph (flowMap V t) flowSmall_hc

theorem flowHomeo_apply {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) (x : R3) :
    flowHomeo ht x = flowMap V t x := rfl

theorem hasFDerivAt_flowMap {V : R3 → R3} (hV : Differentiable ℝ V) (t : ℝ) (y : R3) :
    HasFDerivAt (flowMap V t) (ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V y) y :=
  (hasFDerivAt_id y).add ((hV y).hasFDerivAt.const_smul t)

theorem contDiff_flowMap {V : R3 → R3} (hV : ContDiff ℝ 2 V) (t : ℝ) :
    ContDiff ℝ 2 (flowMap V t) :=
  contDiff_id.add (hV.const_smul t)

/-- The operator algebra of `R3` is complete. -/
instance instCompleteSpaceFlow : CompleteSpace (R3 →L[ℝ] R3) :=
  FiniteDimensional.completeSpace ℝ (R3 →L[ℝ] R3)

/-- Geometric series converge in the (complete) operator algebra of `R3`. -/
instance instHasSummableGeomSeriesFlow : HasSummableGeomSeries (R3 →L[ℝ] R3) := inferInstance

/-- The derivative of `Ψ_t` as a unit of the operator algebra. -/
noncomputable def flowJacUnit {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) (y : R3) :
    (R3 →L[ℝ] R3)ˣ :=
  Units.oneSub (-(t • fderiv ℝ V y)) (by rw [norm_neg]; exact ht.1 y)

theorem flowJacUnit_val {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) (y : R3) :
    ((flowJacUnit ht y : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) =
      ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V y := by
  rw [flowJacUnit, Units.val_oneSub, sub_neg_eq_add]
  rfl

/-- The inverse flow `Ψ_t⁻¹`. -/
noncomputable def flowInv {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) : R3 → R3 :=
  (flowHomeo ht).symm

theorem flowInv_flowMap {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) (x : R3) :
    flowInv ht (flowMap V t x) = x :=
  (flowHomeo ht).symm_apply_apply x

theorem flowMap_flowInv {V : R3 → R3} {t : ℝ} (ht : FlowSmall V t) (x : R3) :
    flowMap V t (flowInv ht x) = x :=
  (flowHomeo ht).apply_symm_apply x

theorem contDiff_flowInv {V : R3 → R3} (hV : ContDiff ℝ 2 V) {t : ℝ} (ht : FlowSmall V t) :
    ContDiff ℝ 2 (flowInv ht) := by
  refine (flowHomeo ht).contDiff_symm
    (f₀' := fun y => ContinuousLinearEquiv.unitsEquiv ℝ R3 (flowJacUnit ht y)) (fun y => ?_)
    (contDiff_flowMap hV t)
  have hcoe : ((ContinuousLinearEquiv.unitsEquiv ℝ R3 (flowJacUnit ht y) : R3 ≃L[ℝ] R3) :
      R3 →L[ℝ] R3) = ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V y := by
    ext1 x
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply, flowJacUnit_val]
  rw [hcoe]
  exact hasFDerivAt_flowMap (hV.differentiable (by norm_num)) t y

/-- The Jacobian of the inverse flow at `Ψ_t y` is `(1 + t DV(y))⁻¹`, and `1 + t DV(y)` is
invertible. -/
theorem clmToMat_fderiv_flowInv {V : R3 → R3} (hV : ContDiff ℝ 2 V) {t : ℝ}
    (ht : FlowSmall V t) (y : R3) :
    clmToMat (fderiv ℝ (flowInv ht) (flowMap V t y)) = (1 + t • gaugeJac V y)⁻¹ ∧
      (1 + t • gaugeJac V y).det ≠ 0 := by
  have hΦ : DifferentiableAt ℝ (flowInv ht) (flowMap V t y) :=
    (contDiff_flowInv hV ht).differentiable (by norm_num) _
  have hΨ := hasFDerivAt_flowMap (hV.differentiable (by norm_num)) t y
  have hcomp := hΦ.hasFDerivAt.comp y hΨ
  have hid : (flowInv ht ∘ flowMap V t) = id := funext fun x => flowInv_flowMap ht x
  rw [hid] at hcomp
  have huniq := hcomp.unique (hasFDerivAt_id y)
  have hmat : clmToMat (fderiv ℝ (flowInv ht) (flowMap V t y)) * (1 + t • gaugeJac V y) = 1 := by
    rw [gaugeJac, ← clmToMat_id_add_smul, ← clmToMat_comp', huniq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [clmToMat, EuclideanSpace.single]
  refine ⟨(Matrix.inv_eq_left_inv hmat).symm, fun h0 => ?_⟩
  have := congrArg Matrix.det hmat
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem flowMat_eq_pushforward {V : R3 → R3} (hV : ContDiff ℝ 2 V) {t : ℝ}
    (ht : FlowSmall V t) (A₀ : AnisoMatR 3) :
    flowMat V A₀ t = pushforwardAniso (flowMap V t)
      (fun z => clmToMat (fderiv ℝ (flowInv ht) z)) A₀ := by
  funext y
  simp only [flowMat, pushforwardAniso, (clmToMat_fderiv_flowInv hV ht y).1]

end Flow


/-! ### Section 3: the flow preserves the cube and the weak DtN map -/

section Invariance

variable {L : ℝ} {V : R3 → R3} {K : Set R3}

private lemma mem_box_iff' {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  have h : ∀ j : Fin 3, ⟪b3 j, x⟫ = x j := fun j => by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [boxSetND, Set.mem_ofPred_eq, h, Set.mem_Ioc]

private lemma boxPoint_apply_self' (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 j t y j = t := by
  have h := boxCoordEquiv_inner b3 (j.insertNth t y) j
  have h' : ⟪b3 j, boxPoint b3 j t y⟫ = boxPoint b3 j t y j := by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [← h']
  unfold boxPoint
  rw [h, Fin.insertNth_apply_same]

theorem IsGaugeField.subset_box (hF : IsGaugeField L V K) {x : R3} (hx : x ∈ K) :
    x ∈ boxSetND b3 L := by
  rw [mem_box_iff']
  intro j
  have := abs_lt.mp (hF.inside x hx j)
  constructor <;> linarith

theorem IsGaugeField.boxPoint_not_mem (hF : IsGaugeField L V K) (hL : 0 < L) (j : Fin 3)
    (y : Fin 2 → ℝ) : boxPoint b3 j (L / 2) y ∉ K ∧ boxPoint b3 j (-L / 2) y ∉ K := by
  constructor
  · intro hx
    have := hF.inside _ hx j
    rw [boxPoint_apply_self', abs_of_pos (by linarith)] at this
    exact lt_irrefl _ this
  · intro hx
    have := hF.inside _ hx j
    rw [boxPoint_apply_self', abs_of_neg (by linarith)] at this
    linarith

theorem IsGaugeField.flowMap_of_not_mem (hF : IsGaugeField L V K) (t : ℝ) {x : R3}
    (hx : x ∉ K) : flowMap V t x = x := by
  simp [flowMap, hF.vanish x hx]

theorem IsGaugeField.flowInv_of_not_mem (hF : IsGaugeField L V K) {t : ℝ} (ht : FlowSmall V t)
    {x : R3} (hx : x ∉ K) : flowInv ht x = x := by
  conv_lhs => rw [← hF.flowMap_of_not_mem t hx]
  exact flowInv_flowMap ht x

theorem IsGaugeField.flowInv_mem (hF : IsGaugeField L V K) {t : ℝ} (ht : FlowSmall V t)
    {x : R3} (hx : x ∈ K) : flowInv ht x ∈ K := by
  by_contra h
  have h1 := hF.flowMap_of_not_mem t h
  rw [flowMap_flowInv] at h1
  exact h (h1 ▸ hx)

theorem IsGaugeField.flowInv_mem_box_iff (hF : IsGaugeField L V K) {t : ℝ}
    (ht : FlowSmall V t) (x : R3) :
    flowInv ht x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L := by
  by_cases hx : x ∈ K
  · exact ⟨fun _ => hF.subset_box hx, fun _ => hF.subset_box (hF.flowInv_mem ht hx)⟩
  · rw [hF.flowInv_of_not_mem ht hx]

/-- **The pushed conductivities have the same weak DtN map.** For small `t`, the conductivity
`flowMat V A₀ t = (Ψ_t⁻¹)_* A₀` has the same weak `H¹(Q_L)` DtN pairing as `A₀` on all `C²`
boundary data. -/
theorem hasEqualWeakH1AnisoDtN_flowMat {c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hF : IsGaugeField L V K) {t : ℝ} (ht : FlowSmall V t) {A₀ : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀)
    (hAt : ∀ i j : Fin 3, Continuous (fun x => flowMat V A₀ t x i j))
    (hEt : IsAnisoElliptic c C (flowMat V A₀ t)) :
    HasEqualWeakH1AnisoDtN hL hc hAt hA hEt hE := by
  have hfix : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      flowInv ht (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      flowInv ht (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y := fun j y _ =>
    ⟨hF.flowInv_of_not_mem ht (hF.boxPoint_not_mem hL j y).1,
      hF.flowInv_of_not_mem ht (hF.boxPoint_not_mem hL j y).2⟩
  refine hasEqualWeakH1AnisoDtN_pushforward hL hc hA hE (contDiff_flowInv hF.smooth ht)
    (contDiff_flowMap hF.smooth t) ?_ ((flowHomeo ht).symm.injective.injOn)
    (fun x _ => flowMap_flowInv ht x) (fun x _ => flowInv_flowMap ht x) (fun x _ => ?_) hfix
    (fun j y _ => ⟨hF.flowMap_of_not_mem t (hF.boxPoint_not_mem hL j y).1,
      hF.flowMap_of_not_mem t (hF.boxPoint_not_mem hL j y).2⟩)
    (flowMat_eq_pushforward hF.smooth ht A₀) hAt hEt
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hF.flowInv_mem_box_iff ht x).mpr hx
    · intro hy
      refine ⟨flowMap V t y, ?_, flowInv_flowMap ht y⟩
      rw [← hF.flowInv_mem_box_iff ht, flowInv_flowMap]
      exact hy
  · have h := clmToMat_fderiv_flowInv hF.smooth ht (flowInv ht x)
    rw [flowMap_flowInv] at h
    rw [← clmToMat_det_eq, h.1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero h.2

end Invariance


/-! ### Section 4: uniform tangency of the pushed conductivities -/

section Tangency

/-- **Uniform first-order Taylor bound.** If `F : ℝ × R3 → ℝ` is `C¹` near every point of
`{0} × K` with `K` compact, then `F(t, y) - F(0, y) - t ∂ₜF(0, y) = o(t)` uniformly in `y ∈ K`. -/
theorem eventually_unif_taylor {F : ℝ × R3 → ℝ} {K : Set R3} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffAt ℝ 1 F (0, y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |F (t, y) - F (0, y) - t * fderiv ℝ F (0, y) (1, 0)| ≤ ε * |t| := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have hd : ∀ᶠ z in 𝓝 ((0 : ℝ), y), DifferentiableAt ℝ F z :=
    ((hF y hy).eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fderiv ℝ F) (0, y) :=
    ((hF y hy).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hc2 : ∀ᶠ z in 𝓝 ((0 : ℝ), y), ‖fderiv ℝ F z - fderiv ℝ F (0, y)‖ < ε / 2 := by
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with z hz
    simpa [dist_eq_norm] using hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hc2)
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), y) hr] with z hz
  obtain ⟨t, y'⟩ := z
  have hseg : ∀ s ∈ Set.uIcc 0 t, ((s, y') : ℝ × R3) ∈ Metric.ball ((0 : ℝ), y) r := by
    intro s hs
    have hst : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    rw [Metric.mem_ball, Prod.dist_eq] at hz ⊢
    refine lt_of_le_of_lt (max_le_max ?_ le_rfl) hz
    simpa [Real.dist_eq] using hst
  have h0mem : ((0 : ℝ), y') ∈ Metric.ball ((0 : ℝ), y) r := hseg 0 Set.left_mem_uIcc
  set c := fderiv ℝ F (0, y') (1, 0)
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt (fun s : ℝ => F (s, y') - s * c)
      (fderiv ℝ F (s, y') (1, 0) - c) (Set.uIcc 0 t) s := by
    intro s hs
    have hdiff := (hball _ (hseg s hs)).1
    have hp : HasDerivAt (fun s : ℝ => ((s, y') : ℝ × R3)) ((1 : ℝ), (0 : R3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y')
    have h1 : HasDerivAt (fun s : ℝ => F (s, y')) (fderiv ℝ F (s, y') (1, 0)) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s hp
    exact (h1.sub (hasDerivAt_mul_const c)).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.uIcc 0 t, ‖fderiv ℝ F (s, y') (1, 0) - c‖ ≤ ε := by
    intro s hs
    have hA := (hball _ (hseg s hs)).2
    have hB := (hball _ h0mem).2
    have hn : ‖(((1 : ℝ), (0 : R3)) : ℝ × R3)‖ = 1 := by simp [Prod.norm_def]
    calc ‖fderiv ℝ F (s, y') (1, 0) - c‖
        = ‖(fderiv ℝ F (s, y') - fderiv ℝ F (0, y')) ((1 : ℝ), (0 : R3))‖ := by
          simp [c]
      _ ≤ ‖fderiv ℝ F (s, y') - fderiv ℝ F (0, y')‖ * ‖(((1 : ℝ), (0 : R3)) : ℝ × R3)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F (s, y') - fderiv ℝ F (0, y')‖ := by rw [hn, mul_one]
      _ ≤ ‖fderiv ℝ F (s, y') - fderiv ℝ F (0, y)‖ + ‖fderiv ℝ F (0, y) - fderiv ℝ F (0, y')‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε := by rw [norm_sub_rev (fderiv ℝ F (0, y))]; linarith
  have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    hbound Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [zero_mul, sub_zero, Real.norm_eq_abs] at hmvt
  calc |F (t, y') - F (0, y') - t * c| = |F (t, y') - t * c - F (0, y')| := by ring_nf
    _ ≤ ε * |t| := hmvt

end Tangency


/-! ### Section 5: smoothness and time derivative of the pushed conductivities -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_det3 {n : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : X}
    (hM : ∀ i j, ContDiffAt ℝ n (fun x => M x i j) x₀) :
    ContDiffAt ℝ n (fun x => (M x).det) x₀ := by
  simp only [Matrix.det_fin_three]
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  fun_prop

theorem contDiffAt_inv3 {n : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : X}
    (hM : ∀ i j, ContDiffAt ℝ n (fun x => M x i j) x₀) (hdet : (M x₀).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ n (fun x => (M x)⁻¹ i j) x₀ := by
  have hd := contDiffAt_det3 hM
  have hinv : ContDiffAt ℝ n (fun x => Ring.inverse (M x).det) x₀ := by
    simp only [Ring.inverse_eq_inv']
    exact hd.inv hdet
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine hinv.mul ?_
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, Fin.isValue, Fin.mk_one,
      Fin.zero_eta, Fin.reduceFinMk] <;> fun_prop

theorem contDiff_gaugeJac {V : R3 → R3} (hV : ContDiff ℝ 2 V) (a b : Fin 3) :
    ContDiff ℝ 1 (fun y => gaugeJac V y a b) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun y => fderiv ℝ V y (EuclideanSpace.single b 1)) :=
    h1.clm_apply contDiff_const
  exact (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp h2

/-- Entry formula: `flowMat V A₀ t y i j = |det E| ∑ₗ (∑ₖ N i k A k l) N j l`, `N = E⁻¹`. -/
theorem flowMat_apply (V : R3 → R3) (A₀ : AnisoMatR 3) (t : ℝ) (y : R3) (i j : Fin 3) :
    flowMat V A₀ t y i j = |(1 + t • gaugeJac V y).det| *
      ∑ l : Fin 3, (∑ k : Fin 3, (1 + t • gaugeJac V y)⁻¹ i k * A₀ (flowMap V t y) k l) *
        (1 + t • gaugeJac V y)⁻¹ j l := by
  simp only [flowMat, pushforwardMatAt, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
    inv_inv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]

theorem contDiffAt_flowMat {V : R3 → R3} (hV : ContDiff ℝ 2 V) {A₀ : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) {T : X → ℝ} {Y : X → R3} {x₀ : X}
    (hT : ContDiffAt ℝ 1 T x₀) (hY : ContDiffAt ℝ 1 Y x₀)
    (hdet : (1 + T x₀ • gaugeJac V (Y x₀)).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun x => flowMat V A₀ (T x) (Y x) i j) x₀ := by
  simp only [flowMat_apply]
  have hE : ∀ a b : Fin 3,
      ContDiffAt ℝ 1 (fun x => (1 + T x • gaugeJac V (Y x)) a b) x₀ := fun a b => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiffAt_const.add (hT.mul ((contDiff_gaugeJac hV a b).contDiffAt.comp x₀ hY))
  have hN := contDiffAt_inv3 hE hdet
  have hflow : ContDiffAt ℝ 1 (fun x => flowMap V (T x) (Y x)) x₀ := by
    unfold flowMap
    exact hY.add (hT.smul ((hV.of_le (by norm_num)).contDiffAt.comp x₀ hY))
  have hAk : ∀ k l : Fin 3, ContDiffAt ℝ 1 (fun x => A₀ (flowMap V (T x) (Y x)) k l) x₀ :=
    fun k l => (hA k l).contDiffAt.comp x₀ hflow
  have habs : ContDiffAt ℝ 1 (fun x => |(1 + T x • gaugeJac V (Y x)).det|) x₀ :=
    ContDiffAt.comp (f := fun x => (1 + T x • gaugeJac V (Y x)).det) x₀ (contDiffAt_abs hdet)
      (contDiffAt_det3 hE)
  refine habs.mul (ContDiffAt.sum fun l _ => (ContDiffAt.sum fun k _ =>
    (hN i k).mul (hAk k l)).mul (hN j l))

theorem flowMat_zero (V : R3 → R3) (A₀ : AnisoMatR 3) : flowMat V A₀ 0 = A₀ := by
  funext y
  simp [flowMat, flowMap, pushforwardMatAt]

/-- The entries of `(1 + s D)⁻¹` have derivative `-D` at `s = 0`. -/
theorem hasDerivAt_inv_one_add_smul (D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => (1 + s • D)⁻¹ i j) (-D i j) 0 := by
  have hE : ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun s : ℝ => (1 + s • D) a b) 0 := fun a b => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hdet0 : (1 + (0 : ℝ) • D).det ≠ 0 := by simp
  have hN : ∀ a b : Fin 3, HasDerivAt (fun s : ℝ => (1 + s • D)⁻¹ a b)
      (deriv (fun s : ℝ => (1 + s • D)⁻¹ a b) 0) 0 := fun a b =>
    ((contDiffAt_inv3 hE hdet0 a b).differentiableAt (by norm_num)).hasDerivAt
  have hEd : ∀ a b : Fin 3, HasDerivAt (fun s : ℝ => (1 + s • D) a b) (D a b) 0 := fun a b => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D a b)).const_add ((1 : Matrix _ _ ℝ) a b)
  have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin 3, (1 + s • D)⁻¹ i k * (1 + s • D) k j)
      (∑ k : Fin 3, (deriv (fun s : ℝ => (1 + s • D)⁻¹ i k) 0 * (1 + (0 : ℝ) • D) k j +
        (1 + (0 : ℝ) • D)⁻¹ i k * D k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (hN i k).mul (hEd k j)
  have hdetev : ∀ᶠ s in 𝓝 (0 : ℝ), (1 + s • D).det ≠ 0 :=
    (contDiffAt_det3 hE).continuousAt.eventually_ne hdet0
  have hconst : (fun s : ℝ => ∑ k : Fin 3, (1 + s • D)⁻¹ i k * (1 + s • D) k j) =ᶠ[𝓝 0]
      fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    filter_upwards [hdetev] with s hs
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)]
  have h0 := hsum.congr_of_eventuallyEq hconst.symm
  have hz := h0.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
  simp only [zero_smul, add_zero, inv_one, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul] at hz
  rw [Finset.sum_add_distrib] at hz
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  have : deriv (fun s : ℝ => (1 + s • D)⁻¹ i j) 0 = -D i j := by linarith
  rw [← this]
  exact hN i j

/-- The determinant `det (1 + s D)` has derivative `trace D` at `s = 0`. -/
theorem hasDerivAt_det_one_add_smul (D : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => (1 + s • D).det) D.trace 0 := by
  set q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • D.map Polynomial.C)).divX.divX
  have heq : (fun s : ℝ => (1 + s • D).det) = fun s : ℝ => 1 + D.trace * s + q.eval s * s ^ 2 := by
    funext s; exact Matrix.det_one_add_smul s D
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => 1 + D.trace * s) (D.trace * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul D.trace).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => q.eval s * s ^ 2)
      (q.derivative.eval 0 * 0 ^ 2 + q.eval 0 * ((2 : ℕ) * 0 ^ (2 - 1))) 0 :=
    (q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))
  have h3 : HasDerivAt (fun s : ℝ => 1 + D.trace * s + q.eval s * s ^ 2)
      (D.trace * 1 + (q.derivative.eval 0 * 0 ^ 2 + q.eval 0 * ((2 : ℕ) * 0 ^ (2 - 1)))) 0 :=
    h1.add h2
  convert h3 using 1
  simp

/-- Time derivative at `0` of `|det E| E⁻¹ a(s) E⁻ᵀ`, `E = 1 + s D`, entrywise. -/
theorem hasDerivAt_pushforward_aux (D : Matrix (Fin 3) (Fin 3) ℝ)
    (a : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (a' : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : ∀ k l, HasDerivAt (fun s => a s k l) (a' k l) 0) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => |(1 + s • D).det| *
        ∑ l : Fin 3, (∑ k : Fin 3, (1 + s • D)⁻¹ i k * a s k l) * (1 + s • D)⁻¹ j l)
      (D.trace * a 0 i j - (D * a 0) i j - (a 0 * Dᵀ) i j + a' i j) 0 := by
  have hdet := hasDerivAt_det_one_add_smul D
  have habs : HasDerivAt (fun s : ℝ => |(1 + s • D).det|) D.trace 0 := by
    have h1 : (0 : ℝ) < (fun s : ℝ => (1 + s • D).det) 0 := by simp
    have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (1 + s • D).det :=
      hdet.continuousAt.eventually (lt_mem_nhds h1)
    exact hdet.congr_of_eventuallyEq (hpos.mono fun s hs => abs_of_pos hs)
  have hN := hasDerivAt_inv_one_add_smul D
  have hS : HasDerivAt (fun s : ℝ =>
      ∑ l : Fin 3, (∑ k : Fin 3, (1 + s • D)⁻¹ i k * a s k l) * (1 + s • D)⁻¹ j l)
      (∑ l : Fin 3, ((∑ k : Fin 3, (-D i k * a 0 k l + (1 + (0 : ℝ) • D)⁻¹ i k * a' k l)) *
          (1 + (0 : ℝ) • D)⁻¹ j l +
        (∑ k : Fin 3, (1 + (0 : ℝ) • D)⁻¹ i k * a 0 k l) * -D j l)) 0 :=
    HasDerivAt.fun_sum fun l _ =>
      (HasDerivAt.fun_sum fun k _ => (hN i k).mul (ha k l)).mul (hN j l)
  have hF := habs.mul hS
  convert hF using 1
  simp only [zero_smul, add_zero, inv_one, Matrix.det_one, abs_one, one_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Time derivative of the pushed conductivity at `t = 0`.** -/
theorem hasDerivAt_flowMat {V : R3 → R3} {A₀ : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (y : R3) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => flowMat V A₀ s y i j) (-gaugeDir V A₀ y i j) 0 := by
  have hpath : HasDerivAt (fun s : ℝ => flowMap V s y) (V y) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (V y)).const_add y
    simpa [flowMap] using h
  have hAk : ∀ k l : Fin 3, HasDerivAt (fun s : ℝ => A₀ (flowMap V s y) k l)
      (Matrix.of (fun k l => fderiv ℝ (fun z => A₀ z k l) y (V y)) k l) 0 := fun k l => by
    have h0 : flowMap V 0 y = y := by simp [flowMap]
    have hd : HasFDerivAt (fun z => A₀ z k l) (fderiv ℝ (fun z => A₀ z k l) y)
        (flowMap V 0 y) := by
      rw [h0]; exact (((hA k l).differentiable (by norm_num)) y).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hpath
  have h := hasDerivAt_pushforward_aux (gaugeJac V y) (fun s => A₀ (flowMap V s y)) _ hAk i j
  have hfun : (fun s : ℝ => flowMat V A₀ s y i j) = fun s : ℝ =>
      |(1 + s • gaugeJac V y).det| * ∑ l : Fin 3, (∑ k : Fin 3,
        (1 + s • gaugeJac V y)⁻¹ i k * A₀ (flowMap V s y) k l) * (1 + s • gaugeJac V y)⁻¹ j l :=
    funext fun s => flowMat_apply V A₀ s y i j
  rw [hfun]
  convert h using 1
  have h0 : flowMap V 0 y = y := by simp [flowMap]
  simp only [gaugeDir, h0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  ring

end Smooth


/-! ### Section 6: the gauge direction lies in the kernel of the linearized DtN map -/

section Kernel

variable {L : ℝ} {V : R3 → R3} {K : Set R3} {A₀ : AnisoMatR 3}

theorem IsGaugeField.flowMat_of_not_mem (hF : IsGaugeField L V K) (t : ℝ) {y : R3}
    (hy : y ∉ K) : flowMat V A₀ t y = A₀ y := by
  simp [flowMat, hF.gaugeJac_eq_zero hy, hF.flowMap_of_not_mem t hy, pushforwardMatAt]

theorem IsGaugeField.gaugeDir_of_not_mem (hF : IsGaugeField L V K) {y : R3} (hy : y ∉ K) :
    gaugeDir V A₀ y = 0 := by
  ext i j
  simp [gaugeDir, hF.gaugeJac_eq_zero hy, hF.vanish y hy]

/-- **Pointwise uniform tangency.** The pushed conductivities satisfy
`flowMat V A₀ t = A₀ - t H_V + o(t)` uniformly on `R3`. -/
theorem IsGaugeField.eventually_flowMat_close (hF : IsGaugeField L V K)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y : R3, ∀ i j : Fin 3,
      |flowMat V A₀ t y i j - (A₀ y + t • (-gaugeDir V A₀ y)) i j| ≤ ε * |t| := by
  have hloc : ∀ i j : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |flowMat V A₀ t y i j - (A₀ y + t • (-gaugeDir V A₀ y)) i j| ≤ ε * |t| := by
    intro i j
    have hC : ∀ y ∈ K,
        ContDiffAt ℝ 1 (fun p : ℝ × R3 => flowMat V A₀ p.1 p.2 i j) ((0 : ℝ), y) :=
      fun y _ => contDiffAt_flowMat hF.smooth hA contDiffAt_fst contDiffAt_snd (by simp) i j
    filter_upwards [eventually_unif_taylor hF.compact hC hε] with t ht y hy
    have hval : fderiv ℝ (fun p : ℝ × R3 => flowMat V A₀ p.1 p.2 i j) ((0 : ℝ), y)
        ((1 : ℝ), (0 : R3)) = -gaugeDir V A₀ y i j := by
      have hp : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × R3)) ((1 : ℝ), (0 : R3)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      have hd := ((hC y hy).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
      exact hd.unique (hasDerivAt_flowMat hA y i j)
    have h0 : flowMat V A₀ 0 y i j = A₀ y i j := by rw [flowMat_zero]
    have := ht y hy
    simp only [hval, h0] at this
    refine (le_of_eq ?_).trans this
    congr 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hloc i j]
    with t ht y i j
  by_cases hy : y ∈ K
  · exact ht i j y hy
  · rw [hF.flowMat_of_not_mem t hy, hF.gaugeDir_of_not_mem hy]
    simp only [neg_zero, smul_zero, add_zero, sub_self, abs_zero]
    positivity

theorem IsGaugeField.continuous_gaugeDir (hF : IsGaugeField L V K)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (i j : Fin 3) :
    Continuous (fun y => gaugeDir V A₀ y i j) := by
  have hJ : ∀ a b : Fin 3, Continuous (fun y => gaugeJac V y a b) := fun a b =>
    (contDiff_gaugeJac hF.smooth a b).continuous
  have hAc : ∀ a b : Fin 3, Continuous (fun y => A₀ y a b) := fun a b => (hA a b).continuous
  have hD : Continuous (fun y => fderiv ℝ (fun z => A₀ z i j) y (V y)) :=
    ((hA i j).continuous_fderiv (by norm_num)).clm_apply hF.smooth.continuous
  simp only [gaugeDir, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three]
  have := hJ 0 0; have := hJ 1 1; have := hJ 2 2
  have := hJ i 0; have := hJ i 1; have := hJ i 2; have := hJ j 0; have := hJ j 1; have := hJ j 2
  have := hAc 0 j; have := hAc 1 j; have := hAc 2 j; have := hAc i 0; have := hAc i 1
  have := hAc i 2; have := hAc i j
  fun_prop

theorem IsGaugeField.exists_gaugeDir_bound (hF : IsGaugeField L V K)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : R3, ∀ i j : Fin 3, |gaugeDir V A₀ y i j| ≤ M := by
  have hcont : Continuous (fun y => ∑ i : Fin 3, ∑ j : Fin 3, |gaugeDir V A₀ y i j|) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hF.continuous_gaugeDir hA i j).abs
  obtain ⟨M₀, hM₀⟩ := hF.compact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun y i j => ?_⟩
  by_cases hy : y ∈ K
  · have h1 := hM₀ y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h2 : |gaugeDir V A₀ y i j| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |gaugeDir V A₀ y i j| :=
      (Finset.single_le_sum (f := fun j => |gaugeDir V A₀ y i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i => ∑ j : Fin 3, |gaugeDir V A₀ y i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact h2.trans (h1.trans (le_max_left _ _))
  · rw [hF.gaugeDir_of_not_mem hy]
    simp

theorem gaugeDir_isSymm {A₀ : AnisoMatR 3} (hS : ∀ x, (A₀ x).IsSymm) (V : R3 → R3) (y : R3) :
    (gaugeDir V A₀ y).IsSymm := by
  have hS' : ∀ x i j, A₀ x j i = A₀ x i j := fun x i j => by
    have := congrFun (congrFun (hS x) i) j
    simpa [Matrix.transpose_apply] using this
  have hfun : ∀ i j, (fun z => A₀ z j i) = fun z => A₀ z i j := fun i j => funext fun z => hS' z i j
  ext i j
  simp only [gaugeDir, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hfun i j, hS' y,
    Fin.sum_univ_three]
  ring

theorem flowMat_isSymm {A₀ : AnisoMatR 3} (hS : ∀ x, (A₀ x).IsSymm) (V : R3 → R3) (t : ℝ)
    (y : R3) : (flowMat V A₀ t y).IsSymm := by
  unfold flowMat pushforwardMatAt
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hS _).eq, Matrix.mul_assoc]

private lemma abs_quad_le_of_entry_bound' {B : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ}
    (hB : ∀ i j, |B i j| ≤ M) (v : Fin 3 → ℝ) :
    |dotProduct v (B.mulVec v)| ≤ 3 * M * ∑ i : Fin 3, v i ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0 0)
  have h1 : |dotProduct v (B.mulVec v)| ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (|v i| * |v j|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |v i| * (|B i j| * |v j|) = |B i j| * (|v i| * |v j|) := by ring
      _ ≤ M * (|v i| * |v j|) := mul_le_mul_of_nonneg_right (hB i j) (by positivity)
  refine h1.trans ?_
  simp only [Fin.sum_univ_three]
  have h2 : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ 3 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|)]
  simp only [sq_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hM]

/-- Ellipticity survives an entrywise perturbation of size `δ` with `6 δ ≤ c_min`. -/
theorem isAnisoElliptic_of_entry_close {c C δ : ℝ} {A₀ B : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A₀) (hB : ∀ y, (B y).IsSymm) (hδ : 6 * δ ≤ c)
    (hbd : ∀ y i j, |B y i j - A₀ y i j| ≤ δ) :
    IsAnisoElliptic (c / 2) (C + c / 2) B := fun y => by
  refine ⟨hB y, fun v => ?_⟩
  have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq := abs_quad_le_of_entry_bound' (B := B y - A₀ y) (fun i j => by
    simpa [Matrix.sub_apply] using hbd y i j) v
  have hsplit : dotProduct v ((B y).mulVec v) =
      dotProduct v ((A₀ y).mulVec v) + dotProduct v ((B y - A₀ y).mulVec v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hb : 3 * δ * ∑ i : Fin 3, v i ^ 2 ≤ c / 2 * ∑ i : Fin 3, v i ^ 2 := by
    gcongr; linarith
  obtain ⟨h1, h2⟩ := abs_le.mp (hq.trans hb)
  obtain ⟨h3, h4⟩ := (hE y).2 v
  rw [hsplit]
  constructor <;> nlinarith

private lemma h1AnisoBilin_neg_mat (H : AnisoMatR 3) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => -H x) u v = -h1AnisoBilin L H u v := by
  unfold h1AnisoBilin
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Matrix.neg_mulVec, dotProduct_neg]

/-- **Infinitesimal diffeomorphism gauge in the kernel of the linearized DtN map.**
Let `A₀` be a `C¹` symmetric uniformly elliptic conductivity on `R3` (no CTA, product or
analyticity assumption) and `V` a `C²` vector field supported in a compact subset of the open cube.
Then for every pair of `C²` boundary data `g, h`, the weak `A₀`-harmonic lifts `u_g`, `u_h` in
`H¹(Q_L)` satisfy `∫ ∇u_h · H_V ∇u_g = 0`, with
`H_V = DV A₀ + A₀ DVᵀ - (div V) A₀ - (V · ∇) A₀`. No regularity of `u_g`, `u_h` is used. -/
theorem gaugeDir_mem_ker_linearized_dtn_3D_H1 {c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀)
    (hF : IsGaugeField L V K) {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    h1AnisoBilin L (gaugeDir V A₀)
      (weakAnisoDirichletLiftMeas hL hc
        (isMeasurableAnisoElliptic_of_continuous (fun i j => (hA i j).continuous) hE)
        (embH1 L hL h (hh.of_le (by norm_num))))
      (weakAnisoDirichletLiftMeas hL hc
        (isMeasurableAnisoElliptic_of_continuous (fun i j => (hA i j).continuous) hE)
        (embH1 L hL g (hg.of_le (by norm_num)))) = 0 := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  have hc2 : 0 < c / 2 := by positivity
  have hS : ∀ x, (A₀ x).IsSymm := fun x => (hE x).1
  obtain ⟨M, hM0, hMb⟩ := hF.exists_gaugeDir_bound hA
  set G := embH1 L hL g (hg.of_le (by norm_num))
  set Hh := embH1 L hL h (hh.of_le (by norm_num))
  have hH : IsBddSymmPert L M (fun y => -gaugeDir V A₀ y) := by
    refine ⟨fun i j => ?_, Eventually.of_forall fun y => ⟨?_, fun i j => ?_⟩⟩
    · exact ((hF.continuous_gaugeDir hA i j).neg).aestronglyMeasurable
    · exact (gaugeDir_isSymm hS V y).neg
    · simpa [Matrix.neg_apply, abs_neg] using hMb y i j
  -- ellipticity and continuity of the pushed conductivities for small `t`
  have hsmallt : ∀ᶠ t : ℝ in 𝓝 0, 6 * ((M + 1) * |t|) ≤ c := by
    have hcont : Continuous fun t : ℝ => 6 * ((M + 1) * |t|) := by fun_prop
    exact (hcont.continuousAt.eventually_lt_const (by simpa using hc)).mono fun _ h => h.le
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, FlowSmall V t ∧
      (∀ i j : Fin 3, Continuous (fun x => flowMat V A₀ t x i j)) ∧
      IsAnisoElliptic (c / 2) (C + c / 2) (flowMat V A₀ t) := by
    filter_upwards [hF.eventually_flowSmall, hF.eventually_flowMat_close hA one_pos, hsmallt]
      with t ht hclose hst
    refine ⟨ht, fun i j => continuous_iff_continuousAt.2 fun y => ?_, ?_⟩
    · exact (contDiffAt_flowMat hF.smooth hA contDiffAt_const contDiffAt_id
        (clmToMat_fderiv_flowInv hF.smooth ht y).2 i j).continuousAt
    · refine isAnisoElliptic_of_entry_close hE (flowMat_isSymm hS V t) hst fun y i j => ?_
      have h1 := hclose y i j
      have h2 := hMb y i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      have h3 : |t * -gaugeDir V A₀ y i j| ≤ M * |t| := by
        rw [abs_mul, abs_neg, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg t)
      calc |flowMat V A₀ t y i j - A₀ y i j|
          = |(flowMat V A₀ t y i j - (A₀ y i j + t * -gaugeDir V A₀ y i j)) +
              t * -gaugeDir V A₀ y i j| := by ring_nf
        _ ≤ 1 * |t| + M * |t| := (abs_add_le _ _).trans (add_le_add h1 h3)
        _ = (M + 1) * |t| := by ring
  have hAE : ∀ᶠ t : ℝ in 𝓝 0,
      IsMeasurableAnisoElliptic L (c / 2) (C + c / 2) (flowMat V A₀ t) :=
    hgood.mono fun t ht => isMeasurableAnisoElliptic_of_continuous ht.2.1 ht.2.2
  have hT : IsTangentCurve L (flowMat V A₀) A₀ (fun y => -gaugeDir V A₀ y) := fun ε hε =>
    (hF.eventually_flowMat_close hA hε).mono fun t ht => Eventually.of_forall fun y => ht y
  have hder := hasDerivAt_dtnPairing_of_tangent hL hc hEm hM0 hH hAE hT G Hh
  have hconst : (fun t : ℝ => dtnPairing L (flowMat V A₀ t) G Hh) =ᶠ[𝓝 0]
      fun _ => dtnPairing L A₀ G Hh := by
    filter_upwards [hgood] with t ⟨ht, hcont, hEt⟩
    have hE2 : IsAnisoElliptic (c / 2) (C + c / 2) A₀ :=
      isAnisoElliptic_mono (by linarith) (by linarith) hE
    have heq := hasEqualWeakH1AnisoDtN_flowMat hL hc2 hF ht hAc hE2 hcont hEt g h hg hh
    rw [dtnPairing_eq hL hc2 (isMeasurableAnisoElliptic_of_continuous hcont hEt),
      dtnPairing_eq hL hc2 (isMeasurableAnisoElliptic_of_continuous hAc hE2),
      weakAnisoDtNPairingMeas_eq_continuous, weakAnisoDtNPairingMeas_eq_continuous]
    exact heq
  have hzero := (hasDerivAt_const (0 : ℝ) (dtnPairing L A₀ G Hh)).congr_of_eventuallyEq hconst
  have := hder.unique hzero
  rw [h1AnisoBilin_neg_mat] at this
  linarith

/-- **Linearized DtN map along the gauge direction.** Under the hypotheses of
`gaugeDir_mem_ker_linearized_dtn_3D_H1`, `t ↦ ⟨Λ_{A₀ + t H_V} g, h⟩` has derivative `0` at
`t = 0`. -/
theorem hasDerivAt_dtnPairing_gaugeDir_eq_zero {c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀)
    (hF : IsGaugeField L V K) {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • gaugeDir V A₀ x)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) 0 0 := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  obtain ⟨M, hM0, hMb⟩ := hF.exists_gaugeDir_bound hA
  have hH : IsBddSymmPert L M (gaugeDir V A₀) :=
    ⟨fun i j => (hF.continuous_gaugeDir hA i j).aestronglyMeasurable,
      Eventually.of_forall fun y => ⟨gaugeDir_isSymm (fun x => (hE x).1) V y, hMb y⟩⟩
  have hd := hasDerivAt_dtnPairing hL hc hEm hM0 hH (embH1 L hL g (hg.of_le (by norm_num)))
    (embH1 L hL h (hh.of_le (by norm_num)))
  rwa [gaugeDir_mem_ker_linearized_dtn_3D_H1 hL hc hA hE hF hg hh] at hd

end Kernel


/-! ### Section 7: a non-CTA witness with a non-zero gauge direction -/

section Witness

/-- The symmetric off-diagonal unit `e₀ e₁ᵀ + e₁ e₀ᵀ`. -/
def offDiag01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- A smooth, non-constant, non-diagonal conductivity `I + (sin x₀ / 4) (e₀ e₁ᵀ + e₁ e₀ᵀ)`. -/
noncomputable def wavyMat : AnisoMatR 3 := fun x => 1 + (Real.sin (x 0) / 4) • offDiag01

private lemma contDiff_coord0 : ContDiff ℝ 1 (fun x : R3 => x 0) :=
  (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff

theorem contDiff_wavyMat (i j : Fin 3) : ContDiff ℝ 1 (fun x => wavyMat x i j) := by
  have h0 := contDiff_coord0
  have hs : ContDiff ℝ 1 (fun x : R3 => Real.sin (x 0) / 4) :=
    (Real.contDiff_sin.comp h0).div_const 4
  have hfun : (fun x => wavyMat x i j) =
      fun x => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + Real.sin (x 0) / 4 * offDiag01 i j := by
    funext x
    simp only [wavyMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  exact contDiff_const.add (hs.mul contDiff_const)

theorem isAnisoElliptic_wavyMat : IsAnisoElliptic (1 / 2) 2 wavyMat := fun x => by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [wavyMat, offDiag01, Matrix.transpose_apply]
  · have hs := Real.sin_le_one (x 0)
    have hs' := Real.neg_one_le_sin (x 0)
    simp only [wavyMat, offDiag01, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (v 0 + v 1)),
        mul_nonneg (neg_le_iff_add_nonneg.mp hs') (sq_nonneg (v 0 - v 1)),
        sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1), sq_nonneg (v 2)]

/-- `wavyMat` is not a scalar multiple `f(x) M` of a constant matrix, so it is not conformally
flat-constant. This is a proxy for non-CTA, not a proof that no CTA structure exists. -/
theorem wavyMat_not_conformal_const :
    ¬ ∃ (f : R3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), ∀ x, wavyMat x = f x • M := by
  rintro ⟨f, M, hfM⟩
  have h0 := hfM 0
  have h1 := hfM (EuclideanSpace.single 0 (π / 2))
  have e00 := congrFun (congrFun h0 0) 0
  have e01 := congrFun (congrFun h0 0) 1
  have e01' := congrFun (congrFun h1 0) 1
  have w : ∀ x : R3, wavyMat x 0 0 = 1 ∧ wavyMat x 0 1 = Real.sin (x 0) / 4 := fun x => by
    simp [wavyMat, offDiag01]
  rw [(w 0).1, Matrix.smul_apply, smul_eq_mul] at e00
  rw [(w 0).2, Matrix.smul_apply, smul_eq_mul, PiLp.zero_apply, Real.sin_zero, zero_div] at e01
  rw [(w _).2, Matrix.smul_apply, smul_eq_mul, PiLp.single_eq_same, Real.sin_pi_div_two] at e01'
  rcases zero_eq_mul.mp e01 with h | h
  · rw [h, zero_mul] at e00
    exact one_ne_zero e00
  · rw [h, mul_zero] at e01'
    norm_num at e01'

/-- An explicit gauge field: a bump times the constant field `e₀`. -/
noncomputable def bumpField (β : ContDiffBump (0 : R3)) : R3 → R3 :=
  fun x => β x • EuclideanSpace.single 0 1

theorem isGaugeField_bumpField {L : ℝ} (β : ContDiffBump (0 : R3)) (hβ : β.rOut < L / 2) :
    IsGaugeField L (bumpField β) (Metric.closedBall 0 β.rOut) where
  smooth := β.contDiff.smul contDiff_const
  compact := isCompact_closedBall _ _
  inside x hx i := by
    have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have h2 : ‖x‖ ≤ β.rOut := by simpa using hx
    linarith
  vanish x hx := by
    have : β.rOut ≤ dist x 0 := by
      simp only [Metric.mem_closedBall, not_le] at hx; exact hx.le
    simp [bumpField, β.zero_of_le_dist this]

theorem bumpField_zero (β : ContDiffBump (0 : R3)) :
    bumpField β 0 = EuclideanSpace.single 0 1 := by
  simp [bumpField, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]

theorem gaugeJac_bumpField_zero (β : ContDiffBump (0 : R3)) : gaugeJac (bumpField β) 0 = 0 := by
  have hev : bumpField β =ᶠ[𝓝 0] fun _ => EuclideanSpace.single 0 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : R3) β.rIn_pos] with x hx
    simp [bumpField, β.one_of_mem_closedBall hx]
  have : fderiv ℝ (bumpField β) 0 = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  ext i j
  simp [gaugeJac, clmToMat, this]

theorem gaugeDir_bumpField_wavyMat (β : ContDiffBump (0 : R3)) :
    gaugeDir (bumpField β) wavyMat 0 0 1 = -(1 / 4) := by
  have hfun : (fun z : R3 => wavyMat z 0 1) = fun z => Real.sin (z 0) / 4 := by
    funext z; simp [wavyMat, offDiag01]
  have h1 : HasFDerivAt (fun z : R3 => Real.sin (z 0))
      (Real.cos ((0 : R3) 0) • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)) 0 := by
    have h := (Real.hasDerivAt_sin ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) 0))
      |>.comp_hasFDerivAt (0 : R3) (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
    exact h
  have h2 : HasFDerivAt (fun z : R3 => Real.sin (z 0) / 4)
      ((4 : ℝ)⁻¹ • (Real.cos ((0 : R3) 0) •
        (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ))) 0 := by
    simpa only [div_eq_mul_inv] using h1.mul_const (4 : ℝ)⁻¹
  have hJ := gaugeJac_bumpField_zero β
  simp only [gaugeDir, hJ, Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero,
    Matrix.trace_zero, zero_smul, add_zero, zero_sub, Matrix.neg_apply, Matrix.of_apply,
    bumpField_zero, Matrix.sub_apply, Matrix.zero_apply]
  rw [hfun, h2.fderiv]
  simp

/-- **Non-vacuity.** There are a `C¹` uniformly elliptic conductivity that is not a scalar multiple
of a constant matrix and a gauge field `V` with `H_V ≠ 0`; for them the kernel theorem applies. -/
theorem nonvacuous_linearized_gauge_kernel_3D_H1 {L : ℝ} (hL : 0 < L) :
    ∃ (A₀ : AnisoMatR 3) (V : R3 → R3) (K : Set R3),
      (∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) ∧ IsAnisoElliptic (1 / 2) 2 A₀ ∧
      (¬ ∃ (f : R3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), ∀ x, A₀ x = f x • M) ∧
      IsGaugeField L V K ∧ gaugeDir V A₀ 0 ≠ 0 := by
  let β : ContDiffBump (0 : R3) :=
    ⟨L / 8, L / 4, by positivity, by linarith⟩
  refine ⟨wavyMat, bumpField β, Metric.closedBall 0 β.rOut, contDiff_wavyMat,
    isAnisoElliptic_wavyMat, wavyMat_not_conformal_const,
    isGaugeField_bumpField β (by change L / 4 < L / 2; linarith), fun h => ?_⟩
  have := gaugeDir_bumpField_wavyMat β
  rw [h] at this
  norm_num at this

end Witness

end MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
