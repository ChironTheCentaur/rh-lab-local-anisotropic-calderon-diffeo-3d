/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D

/-!
# Gauge/solenoidal splitting for the linearized anisotropic DtN map (`AH79B` rung 2c)

**Status: PARTIAL.** Uniqueness of the splitting and the reduction "kernel = gauge ⇔ solenoidal
injectivity" are proved. **Existence** of the splitting is not proved: it is the hypothesis
`HasGaugeSolenoidalSplit` of the reduction theorem, see *Obstacle* below.

Fix a `C¹` symmetric uniformly elliptic conductivity `A₀` on `ℝ³` and the cube `Q_L`. A
symmetric perturbation `S` is **gauge-solenoidal** (`IsGaugeSolenoidal`) when it is
`L²`-orthogonal (Frobenius pairing) to every gauge direction
`H_V = DV A₀ + A₀ DVᵀ - (div V) A₀ - (V · ∇) A₀` (`gaugeDir`, `AH79B`) of a `C²` field `V`
supported in a compact subset of the open cube. This is the weak form of
`δ_{A₀} S = 0`, with `δ_{A₀}` the formal adjoint of `V ↦ H_V`; no integration by parts or
regularity of `S` is needed to state it.

## Main results

* `gaugeDir_eq_zero_of_isGaugeSolenoidal`: a gauge direction that is gauge-solenoidal is `0`.
* `gaugeSolenoidal_split_unique`: the splitting `H = S + H_V` (`S` gauge-solenoidal) is unique:
  `H_V` and `S` are determined by `H`.
* `h1AnisoBilin_add_mat_bdd`: the weak energy form is additive in bounded measurable matrices.
* `linDtNVanishesAt_add_gaugeDir_iff`: (`AH79B` + linearity) adding a gauge direction does not
  change whether the linearized data vanish.
* `linearized_kernel_eq_gauge_of_split`: **conditional** on the existence of the splitting for
  `H` and on solenoidal injectivity (`SolenoidalInjective`: a bounded gauge-solenoidal `S` with
  vanishing linearized data is `0` a.e. on `Q_L`), the linearized data of `H` vanish iff `H` is
  a.e. a gauge direction on `Q_L`.
* `solenoidalInjective_of_kernel_eq_gauge`: conversely, "every kernel element is a.e. a gauge
  direction" implies solenoidal injectivity. So, where the splitting exists, the
  kernel-equals-gauge problem is exactly solenoidal injectivity.

## Obstacle (why existence is not proved)

Existence of the splitting is a vector elliptic boundary value problem: find `V` with
`V = 0` on `∂Q_L` and `δ_{A₀}(H_V) = δ_{A₀} H`, a second-order elliptic system (of Lamé type) in
`V`. Lax–Milgram would give `V ∈ H¹₀` only, so `H_V ∈ L²` only. The linearized data
`∫ ∇u_h · H ∇u_g` are defined here for `H ∈ L^∞` (the lifts `u` have `∇u ∈ L²` only), and the
`AH79B` kernel statement is for `C²` fields with compact support. Closing the gap needs either
`W^{1,∞}` (or `C¹`) regularity of `V` for the elliptic system up to the boundary, or `L^p`,
`p > 2`, bounds on `∇u` (Meyers) together with an `H¹₀` density version of `AH79B`. This
repository has neither. The available regularity (`#1001`, `#1015`, `#1058`: mollifiers,
Caccioppoli, Friedrichs commutators, interior `H¹` for very weak solutions of scalar diagonal
equations) does not reach either one. Fields supported in a compact subset of the open cube also
cannot match `V = 0` on `∂Q_L` only.

## Scope

* Nothing here asserts the splitting exists or that the kernel equals the gauge directions. The
  latter is the linearized anisotropic Calderón problem at a general (non-CTA) background and is
  open.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

open MeasureTheory Filter Topology Real Matrix
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

/-! ### The Frobenius pairing and gauge-solenoidal fields -/

/-- The Frobenius pairing `A : B = Σ_{ij} A_{ij} B_{ij}`. -/
def frob (A B : M3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

theorem frob_sub_right (A B C : M3) : frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]

theorem frob_self_nonneg (A : M3) : 0 ≤ frob A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem eq_zero_of_frob_self_eq_zero {A : M3} (h : frob A A = 0) : A = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)).1 h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (A i j)).1
    (hi i (Finset.mem_univ _)) j (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 hj

/-- **Gauge-solenoidal perturbations.** `S` is `L²`-orthogonal (Frobenius) on `ℝ³` to every
gauge direction `gaugeDir V A₀` of a `C²` field `V` vanishing off a compact subset of the open
cube: the weak form of `δ_{A₀} S = 0`. Integrability of the pairing is part of the
definition. -/
def IsGaugeSolenoidal (L : ℝ) (A₀ S : AnisoMatR 3) : Prop :=
  ∀ (V : R3 → R3) (K : Set R3), IsGaugeField L V K →
    Integrable (fun x => frob (gaugeDir V A₀ x) (S x)) ∧
      ∫ x, frob (gaugeDir V A₀ x) (S x) = 0

theorem IsGaugeSolenoidal.sub {L : ℝ} {A₀ S T : AnisoMatR 3} (hS : IsGaugeSolenoidal L A₀ S)
    (hT : IsGaugeSolenoidal L A₀ T) : IsGaugeSolenoidal L A₀ (fun x => S x - T x) := by
  intro V K hF
  obtain ⟨hSi, hSz⟩ := hS V K hF
  obtain ⟨hTi, hTz⟩ := hT V K hF
  simp only [frob_sub_right]
  exact ⟨hSi.sub hTi, by rw [integral_sub hSi hTi, hSz, hTz, sub_zero]⟩

/-- Gauge-solenoidality only sees `S` almost everywhere on the cube: the test directions vanish
off a compact subset of the open cube. -/
theorem IsGaugeSolenoidal.congr_ae_box {L : ℝ} {A₀ S T : AnisoMatR 3}
    (hS : IsGaugeSolenoidal L A₀ S) (hae : S =ᵐ[μBox3 L] T) : IsGaugeSolenoidal L A₀ T := by
  intro V K hF
  have hvol : ∀ᵐ x ∂volume, x ∈ boxSetND b3 L → S x = T x :=
    (ae_restrict_iff' (measurableSet_boxSetND b3 L)).1 hae
  have heq : (fun x => frob (gaugeDir V A₀ x) (S x)) =ᵐ[volume]
      fun x => frob (gaugeDir V A₀ x) (T x) := by
    filter_upwards [hvol] with x hx
    by_cases hxK : x ∈ K
    · rw [hx (hF.subset_box hxK)]
    · simp [frob, hF.gaugeDir_of_not_mem hxK]
  obtain ⟨hi, hz⟩ := hS V K hF
  exact ⟨hi.congr heq, by rw [← integral_congr_ae heq, hz]⟩

/-! ### Uniqueness of the splitting -/

theorem integrable_frob_gaugeDir {L : ℝ} {A₀ : AnisoMatR 3} {V : R3 → R3}
    {K : Set R3} (hF : IsGaugeField L V K)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) :
    Integrable (fun x => frob (gaugeDir V A₀ x) (gaugeDir V A₀ x)) := by
  have hc : Continuous fun x => frob (gaugeDir V A₀ x) (gaugeDir V A₀ x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hF.continuous_gaugeDir hA i j).mul (hF.continuous_gaugeDir hA i j)
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hF.compact fun x hx => ?_)
  simp [frob, hF.gaugeDir_of_not_mem hx]

/-- **A gauge-solenoidal gauge direction vanishes.** Test the orthogonality against `V` itself. -/
theorem gaugeDir_eq_zero_of_isGaugeSolenoidal {L : ℝ} {A₀ : AnisoMatR 3} {V : R3 → R3}
    {K : Set R3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hF : IsGaugeField L V K) (hsol : IsGaugeSolenoidal L A₀ (gaugeDir V A₀)) :
    gaugeDir V A₀ = 0 := by
  have hz := (hsol V K hF).2
  have hc : Continuous fun x => frob (gaugeDir V A₀ x) (gaugeDir V A₀ x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hF.continuous_gaugeDir hA i j).mul (hF.continuous_gaugeDir hA i j)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => frob_self_nonneg _)
    (integrable_frob_gaugeDir hF hA)).1 hz
  have hall : (fun x => frob (gaugeDir V A₀ x) (gaugeDir V A₀ x)) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  funext x
  exact eq_zero_of_frob_self_eq_zero (congr_fun hall x)

theorem gaugeJac_sub {V W : R3 → R3} {y : R3} (hV : DifferentiableAt ℝ V y)
    (hW : DifferentiableAt ℝ W y) :
    gaugeJac (fun z => V z - W z) y = gaugeJac V y - gaugeJac W y := by
  ext i j
  simp only [gaugeJac, clmToMat, Matrix.sub_apply]
  rw [fderiv_fun_sub hV hW]
  simp

theorem gaugeDir_sub {V W : R3 → R3} (hV : Differentiable ℝ V) (hW : Differentiable ℝ W)
    (A₀ : AnisoMatR 3) (y : R3) :
    gaugeDir (fun z => V z - W z) A₀ y = gaugeDir V A₀ y - gaugeDir W A₀ y := by
  simp only [gaugeDir, gaugeJac_sub (hV y) (hW y), Matrix.sub_mul, Matrix.mul_sub,
    Matrix.transpose_sub, Matrix.trace_sub, sub_smul, map_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  ring

theorem isGaugeField_sub {L : ℝ} {V W : R3 → R3} {K K' : Set R3} (hV : IsGaugeField L V K)
    (hW : IsGaugeField L W K') : IsGaugeField L (fun z => V z - W z) (K ∪ K') := by
  refine ⟨hV.smooth.sub hW.smooth, hV.compact.union hW.compact, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · exact hV.inside x hx
    · exact hW.inside x hx
  · simp only [Set.mem_union, not_or] at hx
    simp [hV.vanish x hx.1, hW.vanish x hx.2]

/-- **The splitting is unique.** If `H = S₁ + H_{V₁} = S₂ + H_{V₂}` with `S₁`, `S₂`
gauge-solenoidal, then `H_{V₁} = H_{V₂}` and `S₁ = S₂`. -/
theorem gaugeSolenoidal_split_unique {L : ℝ} {A₀ H S₁ S₂ : AnisoMatR 3} {V₁ V₂ : R3 → R3}
    {K₁ K₂ : Set R3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hF₁ : IsGaugeField L V₁ K₁) (hF₂ : IsGaugeField L V₂ K₂)
    (hS₁ : IsGaugeSolenoidal L A₀ S₁) (hS₂ : IsGaugeSolenoidal L A₀ S₂)
    (h₁ : ∀ x, H x = S₁ x + gaugeDir V₁ A₀ x) (h₂ : ∀ x, H x = S₂ x + gaugeDir V₂ A₀ x) :
    gaugeDir V₁ A₀ = gaugeDir V₂ A₀ ∧ S₁ = S₂ := by
  have hd₁ := hF₁.smooth.differentiable (by norm_num)
  have hd₂ := hF₂.smooth.differentiable (by norm_num)
  have heq : gaugeDir (fun z => V₁ z - V₂ z) A₀ = fun x => S₂ x - S₁ x := by
    funext x
    rw [gaugeDir_sub hd₁ hd₂]
    have := (h₁ x).symm.trans (h₂ x)
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact this
  have hz := gaugeDir_eq_zero_of_isGaugeSolenoidal hA (isGaugeField_sub hF₁ hF₂)
    (heq ▸ hS₂.sub hS₁)
  have hS : S₁ = S₂ := by
    funext x
    have := congr_fun (heq.symm.trans hz) x
    simpa [sub_eq_zero, eq_comm] using this
  refine ⟨?_, hS⟩
  funext x
  have := (h₁ x).symm.trans (h₂ x)
  rw [hS] at this
  exact add_left_cancel this

/-! ### Linearity of the weak energy form in bounded matrices -/

theorem integrable_h1AnisoBilin_integrand {L M : ℝ} {H : AnisoMatR 3}
    (hH : IsBddSymmPert L M H) (u v : H1Box3 L) :
    Integrable (fun x => dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((H x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) := by
  have hcomp : ∀ (w : H1Box3 L) (k : Fin 4),
      MemLp (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) := by
    intro w k
    have h := (Lp.memLp (w.1 : H1Ambient L)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k)
    simpa using h
  have heq : (fun x => dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((H x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, H x i j *
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) := by
    funext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hprod := (hcomp u i.succ).integrable_mul (hcomp v j.succ)
  refine hprod.bdd_mul (c := M) (hH.1 i j) ?_
  filter_upwards [hH.2] with x hx
  exact (Real.norm_eq_abs _).trans_le (hx.2 i j)

/-- The weak energy form is additive in essentially bounded measurable matrices. -/
theorem h1AnisoBilin_add_mat_bdd {L M₁ M₂ : ℝ} {H₁ H₂ : AnisoMatR 3}
    (hH₁ : IsBddSymmPert L M₁ H₁) (hH₂ : IsBddSymmPert L M₂ H₂) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => H₁ x + H₂ x) u v = h1AnisoBilin L H₁ u v + h1AnisoBilin L H₂ u v := by
  unfold h1AnisoBilin
  rw [← integral_add (integrable_h1AnisoBilin_integrand hH₁ u v)
    (integrable_h1AnisoBilin_integrand hH₂ u v)]
  congr 1
  funext x
  rw [Matrix.add_mulVec, dotProduct_add]

theorem bddSymmPert_add {L M₁ M₂ : ℝ} {H₁ H₂ : AnisoMatR 3} (hH₁ : IsBddSymmPert L M₁ H₁)
    (hH₂ : IsBddSymmPert L M₂ H₂) : IsBddSymmPert L (M₁ + M₂) (fun x => H₁ x + H₂ x) := by
  refine ⟨fun i j => ?_, ?_⟩
  · refine ((hH₁.1 i j).add (hH₂.1 i j)).congr (Eventually.of_forall fun x => ?_)
    simp [Matrix.add_apply]
  · filter_upwards [hH₁.2, hH₂.2] with x hx₁ hx₂
    refine ⟨hx₁.1.add hx₂.1, fun i j => ?_⟩
    simp only [Matrix.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hx₁.2 i j) (hx₂.2 i j))

theorem bddSymmPert_neg {L M : ℝ} {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) :
    IsBddSymmPert L M (fun x => -H x) := by
  refine ⟨fun i j => ((hH.1 i j).neg).congr (Eventually.of_forall fun x => by simp), ?_⟩
  filter_upwards [hH.2] with x hx
  exact ⟨hx.1.neg, fun i j => by simpa [Matrix.neg_apply, abs_neg] using hx.2 i j⟩

theorem isBddSymmPert_gaugeDir {L c C : ℝ} {A₀ : AnisoMatR 3} {V : R3 → R3}
    {K : Set R3} (hF : IsGaugeField L V K)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hE : IsAnisoElliptic c C A₀) :
    ∃ M, 0 ≤ M ∧ IsBddSymmPert L M (gaugeDir V A₀) := by
  obtain ⟨M, hM0, hMb⟩ := hF.exists_gaugeDir_bound hA
  exact ⟨M, hM0, fun i j => (hF.continuous_gaugeDir hA i j).aestronglyMeasurable,
    Eventually.of_forall fun y => ⟨gaugeDir_isSymm (fun x => (hE x).1) V y, hMb y⟩⟩

/-! ### Adding a gauge direction does not change the linearized data -/

/-- **`AH79B` + linearity.** For a bounded symmetric `S` and a gauge field `V`, the linearized
data of `S + H_V` vanish iff those of `S` do. -/
theorem linDtNVanishesAt_add_gaugeDir_iff {L c C M : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ S : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hE : IsAnisoElliptic c C A₀) (hM : 0 ≤ M) (hS : IsBddSymmPert L M S) {V : R3 → R3}
    {K : Set R3} (hF : IsGaugeField L V K) :
    LinDtNVanishesAt L hL A₀ (fun x => S x + gaugeDir V A₀ x) ↔ LinDtNVanishesAt L hL A₀ S := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  obtain ⟨M', hM', hG⟩ := isBddSymmPert_gaugeDir hF hA hE
  rw [linDtNVanishesAt_iff_bilin hL hc hEm (add_nonneg hM hM') (bddSymmPert_add hS hG),
    linDtNVanishesAt_iff_bilin hL hc hEm hM hS]
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun hg =>
    forall_congr' fun hh => ?_
  rw [h1AnisoBilin_add_mat_bdd hS hG, gaugeDir_mem_ker_linearized_dtn_3D_H1 hL hc hA hE hF hg hh,
    add_zero]

/-- The linearized data only see `H` almost everywhere on `Q_L`. -/
theorem linDtNVanishesAt_congr_ae {L c C M₁ M₂ : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ H₁ H₂ : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c C A₀) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hH₁ : IsBddSymmPert L M₁ H₁) (hH₂ : IsBddSymmPert L M₂ H₂)
    (hae : H₁ =ᵐ[μBox3 L] H₂) :
    LinDtNVanishesAt L hL A₀ H₁ ↔ LinDtNVanishesAt L hL A₀ H₂ := by
  rw [linDtNVanishesAt_iff_bilin hL hc hE hM₁ hH₁, linDtNVanishesAt_iff_bilin hL hc hE hM₂ hH₂]
  simp only [h1AnisoBilin_congr_ae_mat hae]

/-! ### The reduction: kernel = gauge ⇔ solenoidal injectivity -/

/-- **Existence of the splitting for `H`** (not proved here; see *Obstacle*): `H = S + H_V` with
`V` an `AH79B` gauge field and `S = H - H_V` gauge-solenoidal. -/
def HasGaugeSolenoidalSplit (L : ℝ) (A₀ H : AnisoMatR 3) : Prop :=
  ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧
    IsGaugeSolenoidal L A₀ (fun x => H x - gaugeDir V A₀ x)

/-- **Solenoidal injectivity of the linearized DtN map** (open off CTA): a bounded symmetric
gauge-solenoidal perturbation with vanishing linearized data is `0` a.e. on `Q_L`. -/
def SolenoidalInjective (L : ℝ) (hL : 0 < L) (A₀ : AnisoMatR 3) : Prop :=
  ∀ (S : AnisoMatR 3) (M : ℝ), 0 ≤ M → IsBddSymmPert L M S → IsGaugeSolenoidal L A₀ S →
    LinDtNVanishesAt L hL A₀ S → S =ᵐ[μBox3 L] 0

/-- **Conditional kernel = gauge.** If `H` (bounded, symmetric) has a gauge-solenoidal splitting
and the linearized map is solenoidally injective, then the linearized data of `H` vanish iff
`H` is a.e. on `Q_L` an `AH79B` gauge direction. -/
theorem linearized_kernel_eq_gauge_of_split {L c C M : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ H : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hE : IsAnisoElliptic c C A₀) (hM : 0 ≤ M) (hH : IsBddSymmPert L M H)
    (hsplit : HasGaugeSolenoidalSplit L A₀ H) (hinj : SolenoidalInjective L hL A₀) :
    LinDtNVanishesAt L hL A₀ H ↔
      ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧ H =ᵐ[μBox3 L] gaugeDir V A₀ := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A₀ x i j) := fun i j => (hA i j).continuous
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  constructor
  · intro hdata
    obtain ⟨V, K, hF, hsol⟩ := hsplit
    obtain ⟨M', hM', hG⟩ := isBddSymmPert_gaugeDir hF hA hE
    have hSb : IsBddSymmPert L (M + M') (fun x => H x - gaugeDir V A₀ x) := by
      simpa [sub_eq_add_neg] using bddSymmPert_add hH (bddSymmPert_neg hG)
    have hHeq : (fun x => (fun x => H x - gaugeDir V A₀ x) x + gaugeDir V A₀ x) = H := by
      funext x; simp
    have hSdata : LinDtNVanishesAt L hL A₀ (fun x => H x - gaugeDir V A₀ x) := by
      rw [← linDtNVanishesAt_add_gaugeDir_iff hL hc hA hE (add_nonneg hM hM') hSb hF, hHeq]
      exact hdata
    have hz := hinj _ _ (add_nonneg hM hM') hSb hsol hSdata
    refine ⟨V, K, hF, ?_⟩
    filter_upwards [hz] with x hx
    simpa [sub_eq_zero] using hx
  · rintro ⟨V, K, hF, hae⟩
    obtain ⟨M', hM', hG⟩ := isBddSymmPert_gaugeDir hF hA hE
    rw [linDtNVanishesAt_congr_ae hL hc hEm hM hM' hH hG hae]
    have := gaugeInKernel_of_ah79b hL hc hA hE V ⟨K, hF⟩
    rwa [condGauge_eq_gaugeDir (hF.smooth.differentiable (by norm_num))] at this

/-- **Converse.** If every bounded symmetric kernel element is a.e. on `Q_L` a gauge direction,
the linearized map is solenoidally injective. So, where the splitting exists, kernel = gauge is
exactly solenoidal injectivity. -/
theorem solenoidalInjective_of_kernel_eq_gauge {L : ℝ} (hL : 0 < L)
    {A₀ : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hker : ∀ (H : AnisoMatR 3) (M : ℝ), 0 ≤ M → IsBddSymmPert L M H →
      LinDtNVanishesAt L hL A₀ H →
        ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧ H =ᵐ[μBox3 L] gaugeDir V A₀) :
    SolenoidalInjective L hL A₀ := by
  intro S M hM hS hsol hdata
  obtain ⟨V, K, hF, hae⟩ := hker S M hM hS hdata
  have hz := gaugeDir_eq_zero_of_isGaugeSolenoidal hA hF (hsol.congr_ae_box hae)
  rw [hz] at hae
  exact hae

end MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
