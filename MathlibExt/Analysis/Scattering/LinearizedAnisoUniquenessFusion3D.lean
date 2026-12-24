/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
public import MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
public import MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

/-!
# `AH92` wiring: linearized anisotropic uniqueness up to gauge + DKSU conformal closure

**Status: CONDITIONAL.** Every theorem here is proved, but the two capstones take the unfinished
pieces of the `AH92` fusion as named, documented hypotheses (`Prop`-valued definitions below).
Nothing here asserts any of those hypotheses. Each is swapped for the corresponding theorem as
the piece lands.

## The pieces and the gap

Part 1 (linearized uniqueness at a general background `A₀`, metric `g₀ = adjugate A₀`):

| step | statement | where | status |
| --- | --- | --- | --- |
| 0 | linearized data = `∫ ∇u_h · H ∇u_g` vanishes | `linDtNVanishesAt_iff_bilin` | proved |
| 1 | data vanish ⇒ ray transform of `dAdj A₀ H` vanishes | `LinDataToRayTransform` | **GAP** |
| 2 | ray transform of `h` vanishes ⇒ `h = L_V g₀` | `TensorTomographyPotential` | `AH84` |
| 3 | `dAdj A₀ (condGauge V A₀) = -L_V g₀`; `dAdj A₀` injective | `dAdj_condGauge` | proved |
| 4 | `condGauge V A₀` is in the kernel | `gaugeInKernel_of_ah79b` | proved (`AH79B`) |

**The gap (step 1) is open for general 3D metrics.** Going from the linearized boundary data to
the geodesic ray transform needs special solutions of `div (A₀ ∇u) = 0` whose products
concentrate on `g₀`-geodesics. Such solutions are built from a limiting Carleman weight, which
exists only for conformally transversally anisotropic (CTA) metrics; for a general 3D metric no
construction is known, and the linearized anisotropic Calderón problem at a general background
is open. At the Euclidean background `A₀ = 1` the step is true (the harmonic exponentials of
`LinearizedAnisotropicCalderonTensorTomography3D`, `AH62`), and `dAdj 1 H` is the trace
reversal used there (`dAdj_one`). The ray-transform predicate `RT` is a parameter so that the
wiring does not commit to a definition before `AH84` fixes one.

`AH84` works on conformally Euclidean metrics `g₀ = e^{2μ} δ` with `K ≤ 0` on a simple domain.
In 3D these are CTA (`e^{2μ}(dx₀² ⊕ flat)`), so with `AH84` as planned Part 1 covers conformally
Euclidean backgrounds, not non-CTA ones. `AH84` delivers its conclusion as `f = ∇^s w` for a
covector `w` vanishing on `∂M`; that is `f = L_V g₀` with `V = ½ g₀⁻¹ w`, a conversion still to be
added when its statement lands.

Part 2 (DKSU curved conformal closure): `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1`
(`AH58`) already proves `c₁ = c₂` from equal weak `H¹` DtN maps **and** the vanishing attenuated
X-ray integrals `hxray`. The missing step, delivered by the `#997`/`#1001` CGO chain (`AH79a`),
is `DKSUDtNToAttenuatedXRay`: equal DtN maps ⇒ those integrals vanish.

## Main results

* `linDtNVanishesAt_iff_bilin`: step 0 at any bounded measurable elliptic background.
* `linDtNVanishesAt_one_iff`: at `A₀ = 1` the data predicate is `DtNFirstOrderVanishes` (`AH69`).
* `linearized_aniso_kernel_subset_gauge_3D`: **conditional** on steps 1-2, every perturbation
  with vanishing linearized data is a gauge direction `condGauge V A₀` on `M`.
* `linearized_aniso_kernel_eq_gauge_3D`: **conditional** on steps 1, 2, 4, the kernel is exactly
  the gauge directions (when the two classes of vector fields are the same).
* `dksu_conformal_closure_of_xray`: **conditional** on `DKSUDtNToAttenuatedXRay`,
  `DKSUConformalClosure` (the `AH58` conclusion with `hxray` removed).
* `ah92_capstone`: both parts together.
* `gaugeInKernel_of_ah79b`, `ah92_capstone_of_ah79b`: step 4 swapped in from `AH79B`
  (`hasDerivAt_dtnPairing_gaugeDir_eq_zero`), via `condGauge_eq_gaugeDir`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace ENNReal NNReal
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
  (IsGaugeField gaugeJac gaugeDir hasDerivAt_dtnPairing_gaugeDir_eq_zero)

/-! ## Part 1, step 0: the linearized data at a general background -/

/-- The weak `H¹(Q_L)` DtN maps of `A₀ + t H` agree with that of `A₀` to first order at `t = 0`,
tested on all real `C²` boundary data. At `A₀ = 1` this is `DtNFirstOrderVanishes`. -/
def LinDtNVanishesAt (L : ℝ) (hL : 0 < L) (A₀ H : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) 0 0

theorem linDtNVanishesAt_one_iff {L : ℝ} (hL : 0 < L) (H : AnisoMatR 3) :
    LinDtNVanishesAt L hL (fun _ => 1) H ↔ DtNFirstOrderVanishes L hL H := Iff.rfl

/-- **Step 0.** At a bounded measurable uniformly elliptic background, vanishing linearized data
is vanishing of the bilinear form `∫ ∇u_h · H ∇u_g` on the weak `A₀`-harmonic lifts of all `C²`
boundary data. -/
theorem linDtNVanishesAt_iff_bilin {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀) (hM : 0 ≤ M)
    (hH : IsBddSymmPert L M H) :
    LinDtNVanishesAt L hL A₀ H ↔
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        h1AnisoBilin L H
          (weakAnisoDirichletLiftMeas hL hc hE (embH1 L hL h (hh.of_le (by norm_num))))
          (weakAnisoDirichletLiftMeas hL hc hE (embH1 L hL g (hg.of_le (by norm_num)))) = 0 := by
  constructor
  · intro hv g h hg hh
    exact (hasDerivAt_dtnPairing hL hc hE hM hH _ _).unique (hv g h hg hh)
  · intro hb g h hg hh
    have hd := hasDerivAt_dtnPairing hL hc hE hM hH (embH1 L hL g (hg.of_le (by norm_num)))
      (embH1 L hL h (hh.of_le (by norm_num)))
    rwa [hb g h hg hh] at hd

/-! ## Part 1: the named hypotheses -/

/-- **GAP (step 1), open for general 3D metrics.** For every perturbation `H` in the class
`Hclass` whose linearized DtN data at `A₀` vanish, the ray-transform predicate `RT` holds for its
linearized metric `x ↦ dAdj (A₀ x) (H x)`. Intended reading of `RT f`: the geodesic ray transform
of the symmetric 2-tensor field `f` along unit-speed `g₀`-geodesics (`g₀ = adjugate ∘ A₀`) of a
simple domain vanishes. Known at `A₀ = 1` (`AH62`); its proof needs special solutions
concentrating on geodesics, known only with a limiting Carleman weight (CTA). Not claimed by any
current piece. -/
def LinDataToRayTransform (L : ℝ) (hL : 0 < L) (A₀ : AnisoMatR 3)
    (Hclass : AnisoMatR 3 → Prop) (RT : (R3 → M3) → Prop) : Prop :=
  ∀ H, Hclass H → LinDtNVanishesAt L hL A₀ H → RT fun x => dAdj (A₀ x) (H x)

/-- **Piece `AH84` (step 2): solenoidal injectivity of the 2-tensor ray transform.** Every
metric perturbation `f` with `RT f` is, on the domain `M`, the Lie derivative `L_V g₀` of the
background metric `g₀` along a vector field `V` of the class `Vclass` (vanishing on `∂M`).
`AH84` plans this for `g₀ = e^{2μ} δ`, `K ≤ 0`, `M` simple, in the form `f = ∇^s w`. -/
def TensorTomographyPotential (g₀ : R3 → M3) (M : Set R3) (Vclass : (R3 → R3) → Prop)
    (RT : (R3 → M3) → Prop) : Prop :=
  ∀ f, RT f → ∃ V, Vclass V ∧ ∀ x ∈ M, f x = metricLie V g₀ x

/-- **Piece `AH79B` (step 4): the gauge directions are in the kernel.** For every `V` in the
class `Vclass`, the linearized DtN data of the gauge direction `condGauge V A₀` vanish. `AH79B`
proves this as `hasDerivAt_dtnPairing_gaugeDir_eq_zero` for `C¹` elliptic `A₀` and `C²` fields
`V` vanishing off a compact subset of the open box (`IsGaugeField`); its `gaugeDir` is
`condGauge` (same sign, same Jacobian convention). -/
def GaugeInKernel (L : ℝ) (hL : 0 < L) (A₀ : AnisoMatR 3) (Vclass : (R3 → R3) → Prop) : Prop :=
  ∀ V, Vclass V → LinDtNVanishesAt L hL A₀ (condGauge V A₀)

/-! ## Part 1: the glue -/

/-- **Conditional kernel ⊆ gauge.** Given the gap (step 1) and `AH84` (step 2), a perturbation in
`Hclass` with vanishing linearized data at `A₀` equals a gauge direction `condGauge V A₀` at every
point of `M` where `A₀` is differentiable and invertible, with `-V` in the tomography class. -/
theorem linearized_aniso_kernel_subset_gauge_3D {L : ℝ} {hL : 0 < L} {A₀ : AnisoMatR 3}
    {M : Set R3} {Hclass : AnisoMatR 3 → Prop} {Vclass : (R3 → R3) → Prop}
    {RT : (R3 → M3) → Prop}
    (hgap : LinDataToRayTransform L hL A₀ Hclass RT)
    (htomo : TensorTomographyPotential (fun z => Matrix.adjugate (A₀ z)) M Vclass RT)
    (hdiff : ∀ x ∈ M, ∀ i j, DifferentiableAt ℝ (fun z => A₀ z i j) x)
    (hdet : ∀ x ∈ M, (A₀ x).det ≠ 0)
    {H : AnisoMatR 3} (hH : Hclass H) (hdata : LinDtNVanishesAt L hL A₀ H) :
    ∃ V : R3 → R3, Vclass (fun z => -V z) ∧ ∀ x ∈ M, H x = condGauge V A₀ x := by
  obtain ⟨W, hW, hWeq⟩ := htomo _ (hgap H hH hdata)
  refine ⟨fun z => -W z, by simpa using hW, fun x hx => ?_⟩
  refine eq_condGauge_of_dAdj_eq (hdiff x hx) (hdet x hx) ?_
  rw [metricLie_neg, neg_neg]
  exact hWeq x hx

/-- **Conditional kernel = gauge.** If moreover the tomography class is closed under negation, is
contained in the `AH79B` class, and `H` is in `Hclass`, then vanishing linearized data is the same
as being a gauge direction (on all of `ℝ³` when `M = Set.univ`; in general the reverse direction
needs `H = condGauge V A₀` everywhere). -/
theorem linearized_aniso_kernel_eq_gauge_3D {L : ℝ} {hL : 0 < L} {A₀ : AnisoMatR 3}
    {Hclass : AnisoMatR 3 → Prop} {Vclass : (R3 → R3) → Prop}
    {RT : (R3 → M3) → Prop}
    (hgap : LinDataToRayTransform L hL A₀ Hclass RT)
    (htomo : TensorTomographyPotential (fun z => Matrix.adjugate (A₀ z)) Set.univ Vclass RT)
    (hker : GaugeInKernel L hL A₀ Vclass)
    (hneg : ∀ V, Vclass V → Vclass fun z => -V z)
    (hdiff : ∀ x, ∀ i j, DifferentiableAt ℝ (fun z => A₀ z i j) x)
    (hdet : ∀ x, (A₀ x).det ≠ 0)
    {H : AnisoMatR 3} (hH : Hclass H) :
    LinDtNVanishesAt L hL A₀ H ↔ ∃ V, Vclass V ∧ H = condGauge V A₀ := by
  constructor
  · intro hdata
    obtain ⟨V, hV, hVeq⟩ := linearized_aniso_kernel_subset_gauge_3D hgap htomo
      (fun x _ => hdiff x) (fun x _ => hdet x) hH hdata
    refine ⟨V, by simpa using hneg _ hV, funext fun x => hVeq x (Set.mem_univ x)⟩
  · rintro ⟨V, hV, rfl⟩
    exact hker V hV

/-! ## Part 2: DKSU curved conformal closure -/

/-- **GAP (Part 2), delivered by the `#997`/`#1001` CGO chain (`AH79a`).** Under the hypotheses of
`nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` other than `hxray`, equal weak `H¹` DtN maps
force the attenuated geodesic X-ray integrals of `q₁ - q₂` (`hxray` of `AH58`) to vanish. The
chain may arrive with extra margin hypotheses (CGOs on a larger box); this statement is then
weakened to match. -/
def DKSUDtNToAttenuatedXRay : Prop :=
  ∀ {L T c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (_hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (_hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (_hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (_hesc : HasUniformEscapeTime L T hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (_hc₁pos : ∀ x, 0 < c₁ x) (_hc₂pos : ∀ x, 0 < c₂ x)
    (_hext_trans : ∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (_hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂),
    ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
          (xy2 (geodesicFlow2D hM hK t p)) = 0

/-- **The DKSU curved conformal closure**: the conclusion of
`nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` with the hypothesis `hxray` removed. -/
def DKSUConformalClosure : Prop :=
  ∀ {L T c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (_hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (_hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (_hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (_hesc : HasUniformEscapeTime L T hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (_hc₁pos : ∀ x, 0 < c₁ x) (_hc₂pos : ∀ x, 0 < c₂ x)
    (_hext_trans : ∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (_hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂),
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x

/-- **Conditional DKSU closure**: the X-ray step plus `AH58` give the closure. -/
theorem dksu_conformal_closure_of_xray (hxr : DKSUDtNToAttenuatedXRay) :
    DKSUConformalClosure := by
  intro L T c_min C_max hL hc_min μ hμ hK_curv M K hM hK hW_c3 hconv hesc c₁ c₂ hc₁ hc₂
    hc₁pos hc₂pos hext_trans hE₁ hE₂ hdtn
  exact nonvacuous_dksu_curved_anisotropic_calderon_3D_H1 hL hc_min hμ hK_curv hM hK hW_c3
    hconv hesc hc₁ hc₂ hc₁pos hc₂pos hext_trans hE₁ hE₂ hdtn
    (hxr hL hc_min hμ hK_curv hM hK hW_c3 hconv hesc hc₁ hc₂ hc₁pos hc₂pos hext_trans hE₁ hE₂
      hdtn)

/-! ## The `AH92` capstone (conditional) -/

/-- **`AH92` capstone, CONDITIONAL on the gap, `AH84`, `AH79B` and the DKSU X-ray step.**
(1) At a background `A₀` that is differentiable and invertible everywhere, vanishing linearized
DtN data is exactly being a gauge direction `condGauge V A₀`; (2) the DKSU curved conformal
closure holds. -/
theorem ah92_capstone {L : ℝ} {hL : 0 < L} {A₀ : AnisoMatR 3}
    {Hclass : AnisoMatR 3 → Prop} {Vclass : (R3 → R3) → Prop} {RT : (R3 → M3) → Prop}
    (hgap : LinDataToRayTransform L hL A₀ Hclass RT)
    (htomo : TensorTomographyPotential (fun z => Matrix.adjugate (A₀ z)) Set.univ Vclass RT)
    (hker : GaugeInKernel L hL A₀ Vclass)
    (hneg : ∀ V, Vclass V → Vclass fun z => -V z)
    (hdiff : ∀ x, ∀ i j, DifferentiableAt ℝ (fun z => A₀ z i j) x)
    (hdet : ∀ x, (A₀ x).det ≠ 0)
    (hxr : DKSUDtNToAttenuatedXRay) :
    (∀ H, Hclass H → (LinDtNVanishesAt L hL A₀ H ↔ ∃ V, Vclass V ∧ H = condGauge V A₀)) ∧
      DKSUConformalClosure :=
  ⟨fun _ hH => linearized_aniso_kernel_eq_gauge_3D hgap htomo hker hneg hdiff hdet hH,
    dksu_conformal_closure_of_xray hxr⟩

/-! ## Swap-in: step 4 from `AH79B` -/

theorem jacMat_eq_gaugeJac {V : R3 → R3} {y : R3} (hV : DifferentiableAt ℝ V y) :
    jacMat V y = gaugeJac V y := by
  ext i j
  have hcomp : HasFDerivAt (fun z => V z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ V y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hV.hasFDerivAt
  simp only [jacMat, gaugeJac, clmToMat, Matrix.of_apply, hcomp.fderiv]
  rfl

/-- `condGauge` is `AH79B`'s `gaugeDir` for differentiable `V`. -/
theorem condGauge_eq_gaugeDir {V : R3 → R3} (hV : Differentiable ℝ V) (A₀ : AnisoMatR 3) :
    condGauge V A₀ = gaugeDir V A₀ := by
  funext y
  simp only [condGauge, gaugeDir, jacMat_eq_gaugeJac (hV y)]
  rfl

theorem isGaugeField_neg {L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K) :
    IsGaugeField L (fun z => -V z) K :=
  ⟨hF.smooth.neg, hF.compact, hF.inside, fun x hx => by simp [hF.vanish x hx]⟩

/-- **Step 4, proved by `AH79B`.** At a `C¹` uniformly elliptic background, every gauge direction
of a `C²` field compactly supported in the open cube has vanishing linearized data. -/
theorem gaugeInKernel_of_ah79b {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A₀ : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀) :
    GaugeInKernel L hL A₀ (fun V => ∃ K, IsGaugeField L V K) := by
  rintro V ⟨K, hF⟩ g h hg hh
  rw [condGauge_eq_gaugeDir (hF.smooth.differentiable (by norm_num))]
  exact hasDerivAt_dtnPairing_gaugeDir_eq_zero hL hc hA hE hF hg hh

/-- **`AH92` capstone with `AH79B` swapped in**, CONDITIONAL on the gap, `AH84` (with output class
the `AH79B` gauge fields) and the DKSU X-ray step. -/
theorem ah92_capstone_of_ah79b {L c C : ℝ} {hL : 0 < L} (hc : 0 < c) {A₀ : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀)
    (hdet : ∀ x, (A₀ x).det ≠ 0)
    {Hclass : AnisoMatR 3 → Prop} {RT : (R3 → M3) → Prop}
    (hgap : LinDataToRayTransform L hL A₀ Hclass RT)
    (htomo : TensorTomographyPotential (fun z => Matrix.adjugate (A₀ z)) Set.univ
      (fun V => ∃ K, IsGaugeField L V K) RT)
    (hxr : DKSUDtNToAttenuatedXRay) :
    (∀ H, Hclass H → (LinDtNVanishesAt L hL A₀ H ↔
        ∃ V, (∃ K, IsGaugeField L V K) ∧ H = gaugeDir V A₀)) ∧
      DKSUConformalClosure := by
  have hcap := ah92_capstone hgap htomo (gaugeInKernel_of_ah79b hL hc hA hE)
    (fun V ⟨K, hF⟩ => ⟨K, isGaugeField_neg hF⟩)
    (fun x i j => ((hA i j).differentiable one_ne_zero) x) hdet hxr
  refine ⟨fun H hH => (hcap.1 H hH).trans ?_, hcap.2⟩
  constructor
  · rintro ⟨V, ⟨K, hF⟩, rfl⟩
    exact ⟨V, ⟨K, hF⟩, condGauge_eq_gaugeDir (hF.smooth.differentiable (by norm_num)) A₀⟩
  · rintro ⟨V, ⟨K, hF⟩, rfl⟩
    exact ⟨V, ⟨K, hF⟩, (condGauge_eq_gaugeDir (hF.smooth.differentiable (by norm_num)) A₀).symm⟩

end MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D
