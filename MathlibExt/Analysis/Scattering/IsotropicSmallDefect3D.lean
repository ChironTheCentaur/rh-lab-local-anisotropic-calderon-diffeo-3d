/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DefectFromProbes3D
public import MathlibExt.Analysis.Scattering.IsotropicExponentialData3D
public import MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
public import MathlibExt.Analysis.Scattering.WienerCGO3D

/-!
# Small Fourier defect for isotropic backgrounds near the identity (`AH79B` rung 5, estimate (E1))

`smallFourierDefect_isotropic` (**capstone**): let `0 < L' < L`, `θ > 0` with `θ L/2 < π`, and
`ρ > 0`. There is `ε > 0`, depending on `L', L, θ, ρ` only, such that `SmallFourierDefect` holds
with constant `ρ` for every background `A₀ = γ² · 1` with

* `γ > 0` of class `C²` on `ℝ³`,
* `|γ - 1| ≤ ε` and `|∂ᵢγ| ≤ ε` on the closed sub-cube `Q̄_{L'}`,
* `Δγ = γ Q` on the closed cube `Q̄_L`, where `Q = Σ_k q_k e^{iθk·x}` has weighted Wiener norm
  `wn q ≤ ε`.

## The closeness hypothesis is needed

Smallness of `Δγ/γ` alone does not suffice (paper remark, not formalized): a positive nonconstant
harmonic `γ` has `Q = 0`, while its gauge directions have zero data and a Fourier defect
proportional to `∇γ`.

## Route

For `|ξ| ≥ r`, `exists_cgo` gives exact solutions `γ⁻¹e^{ζ·x}(1+ψ)`, `ζ_{1,2} = ±η - πiξ`, with
coefficient majorants independent of `ζ`; the exact pairing and `enorm_pair_sub_le` bound the defect
of `F = γ⁻² S` by lattice majorants of `F`, `F∇γ/γ`, whose `L²` norms are `O(ε)‖S‖`. On `|ξ| < r`
the defect is at most `C‖S‖`, which contributes `O(r^{3/2})‖S‖`. Choose `r`, then `ε`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped FourierTransform InnerProductSpace ENNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.SubCubeFourierGauge3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3 isCompact_closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D
open MathlibExt.Analysis.Scattering.DefectFromProbes3D
open MathlibExt.Analysis.Scattering.IsotropicExponentialData3D

/-! ## The weighted field and its size -/

/-- `F = γ⁻² S`. -/
def wF (L' : ℝ) (S : L2M L') (γ : R3 → ℝ) (a b : Fin 3) (x : R3) : ℝ := ent L' S a b x / γ x ^ 2

/-- `∂ₐγ/γ`, as a complex function. -/
def lg (γ : R3 → ℝ) (a : Fin 3) (x : R3) : ℂ := ((fderiv ℝ γ x 𝐞(a) / γ x : ℝ) : ℂ)

theorem ent_eq_zero {L' : ℝ} (S : L2M L') (a b : Fin 3) {x : R3} (hx : x ∉ boxSetND b3 L') :
    ent L' S a b x = 0 := by simp [ent, symMat, Set.indicator_of_notMem hx]

theorem ent_symm {L' : ℝ} (S : L2M L') (a b : Fin 3) (x : R3) : ent L' S a b x = ent L' S b a x :=
  congrFun (congrFun (symMat_transpose S x) b) a

theorem aesm_ent {L' : ℝ} (S : L2M L') (a b : Fin 3) :
    AEStronglyMeasurable (ent L' S a b) volume := (memLp_symMat S a b).aestronglyMeasurable

theorem volume_box_lt_top (L' : ℝ) : volume (boxSetND b3 L') < ⊤ :=
  (measure_mono (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L')).trans_lt
    (InteriorGaugeKernelSubCube3D.isCompact_closedBox3 L').measure_lt_top

/-- A function dominated on `ℝ³` by an entry of `S` is `L²`, integrable, and small. -/
theorem dominated_facts {L' : ℝ} (S : L2M L') (a b : Fin 3) {g : R3 → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hgm : AEStronglyMeasurable g volume) (hg : ∀ x, ‖g x‖ ≤ c * ‖ent L' S a b x‖) :
    Integrable g ∧ MemLp g 2 ∧ eLpNorm g 2 volume ≤ ENNReal.ofReal (c * ‖S‖) ∧
      eLpNorm g 1 volume ≤ ENNReal.ofReal (c * ‖S‖) * volume (boxSetND b3 L') ^ (1 / 2 : ℝ) := by
  have h2 : eLpNorm g 2 volume ≤ ENNReal.ofReal (c * ‖S‖) := by
    rw [ENNReal.ofReal_mul hc]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgm (Eventually.of_forall hg) 2).trans
      (mul_le_mul_right (eLpNorm_ent_le S a b) _)
  have hsupp : g.support ⊆ boxSetND b3 L' := fun x hx => by
    by_contra hxb
    refine hx (norm_le_zero_iff.1 ((hg x).trans ?_))
    rw [ent_eq_zero S a b hxb]; simp
  have h1 : eLpNorm g 1 volume ≤
      ENNReal.ofReal (c * ‖S‖) * volume (boxSetND b3 L') ^ (1 / 2 : ℝ) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hgm hsupp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      hgm.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
    rw [e]
    exact mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2) _
  have htop : ENNReal.ofReal (c * ‖S‖) * volume (boxSetND b3 L') ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (volume_box_lt_top L').ne)
  exact ⟨memLp_one_iff_integrable.1 (h1.trans_lt htop), h2.trans_lt ENNReal.ofReal_lt_top, h2, h1⟩

/-! ## The high-frequency majorant -/

/-- The majorant of one entry. -/
def pairMaj (θ : ℝ) (D : K3 → ℝ) (ε : ℝ) (f h k : R3 → ℂ) (ξ : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ε) * maj θ (one_add D) (one_add D) f ξ +
    maj θ (one_add D) (one_add D) (fun x => f x * h x) ξ +
    maj θ (one_add D) (one_add D) (fun x => f x * k x) ξ +
    maj θ (one_add D) (one_add D) (fun x => f x * h x * k x) ξ

/-- The box on which the series converge. -/
def bigBox (L : ℝ) : Set R3 := {x | ∀ i, |x i| ≤ L / 2}

theorem mem_bigBox {L' L : ℝ} (h : L' ≤ L) {x : R3} (hx : x ∈ boxSetND b3 L') : x ∈ bigBox L :=
  fun i => by
    have := InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L' hx i
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

theorem ez_mul_ez (ξ η x : R3) :
    ez (fun a => ((η a : ℝ) : ℂ) + (((-π) • ξ : R3) a : ℂ) * Complex.I) x *
      ez (fun a => (((-η : R3) a : ℝ) : ℂ) + (((-π) • ξ : R3) a : ℂ) * Complex.I) x = osc ξ x := by
  rw [ez, ez, osc, ← Complex.exp_add]
  congr 1
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  push_cast
  ring

/-- **The probe bound**: zero data control `ηᵀ M η`, `M` the defect of `F̂(ξ)`. -/
theorem enorm_bil_le {L' L c C θ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3))
    {q : K3 → ℂ}
    (hq : ∀ x ∈ bigBox L, ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
      γ x * ser θ 0 q x)
    {S : L2M L'} (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪S, liftData L' hL hc hA hE hg hh⟫_ℝ = 0)
    {D : K3 → ℝ} (hD : ∀ k, 0 ≤ D k) (hDs : Summable D) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {r : ℝ}
    (hcgo : ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → r ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ ψ : R3 → ℂ, ContDiff ℝ 2 ψ ∧
        (∀ x ∈ bigBox L, ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y 𝐞(i)) x 𝐞(i)
            + 2 * ∑ i, ((σ i : ℂ) + τ i * Complex.I) * fderiv ℝ ψ x 𝐞(i)
            = ser θ 0 q x * (1 + ψ x)) ∧
        IsSer θ (bigBox L) (fun k => ε * D k) ψ ∧
        ∀ i, IsSer θ (bigBox L) (fun k => ε * D k) fun x => fderiv ℝ ψ x 𝐞(i))
    (hf : ∀ a b, Integrable (cast3 (wF L' S γ) a b))
    (hfh : ∀ a b, Integrable fun x => cast3 (wF L' S γ) a b x * lg γ a x)
    (hfk : ∀ a b, Integrable fun x => cast3 (wF L' S γ) a b x * lg γ b x)
    (hfhk : ∀ a b, Integrable fun x => cast3 (wF L' S γ) a b x * lg γ a x * lg γ b x)
    {ξ η : R3} (hξ : ξ ≠ 0) (hξr : r ≤ π * ‖ξ‖) (horth : ⟪ξ, η⟫_ℝ = 0) (hη : ‖η‖ = π * ‖ξ‖) :
    ‖bil (gdef (fun a b => 𝓕 (cast3 (wF L' S γ) a b) ξ) ξ) η η‖ₑ ≤
      ENNReal.ofReal ((2 * (π * ‖ξ‖) + 1) ^ 2) *
        ∑ a, ∑ b, pairMaj θ D ε (cast3 (wF L' S γ) a b) (lg γ a) (lg γ b) ξ := by
  set τ : R3 := (-π) • ξ with hτ
  have hτn : ‖τ‖ = π * ‖ξ‖ := by
    rw [hτ, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos]
  obtain ⟨ψ₁, cψ₁, eψ₁, sψ₁, sd₁⟩ := hcgo η τ (by rw [hη, hτn]) (by rw [hη]; exact hξr)
    (by rw [hτ, inner_smul_right, real_inner_comm, horth, mul_zero])
  obtain ⟨ψ₂, cψ₂, eψ₂, sψ₂, sd₂⟩ := hcgo (-η) τ (by rw [norm_neg, hη, hτn])
    (by rw [norm_neg, hη]; exact hξr)
    (by rw [hτ, inner_smul_right, inner_neg_left, real_inner_comm, horth, neg_zero, mul_zero])
  set z₁ : Fin 3 → ℂ := fun a => ((η a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I with hz₁
  set z₂ : Fin 3 → ℂ := fun a => (((-η : R3) a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I with hz₂
  have hnull : ∀ σ : R3, ‖σ‖ = ‖τ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∑ i, ((σ i : ℂ) + (τ i : ℂ) * Complex.I) ^ 2 = 0 := fun σ h1 h2 => by
    have e1 : σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 := by
      have := congrArg (· ^ 2) h1
      simpa [norm_sq_eq_sum, Fin.sum_univ_three] using this
    have e2 : σ 0 * τ 0 + σ 1 * τ 1 + σ 2 * τ 2 = 0 := by
      rw [← h2, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    have e1' : (σ 0 : ℂ) ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 := by
      exact_mod_cast e1
    have e2' : (σ 0 : ℂ) * τ 0 + σ 1 * τ 1 + σ 2 * τ 2 = 0 := by exact_mod_cast e2
    rw [Fin.sum_univ_three]
    linear_combination e1' + 2 * Complex.I * e2' +
      ((τ 0 : ℂ) ^ 2 + τ 1 ^ 2 + τ 2 ^ 2) * Complex.I_sq
  have hn1 := hnull η (by rw [hη, hτn]) (by
    rw [hτ, inner_smul_right, real_inner_comm, horth, mul_zero])
  have hn2 := hnull (-η) (by rw [norm_neg, hη, hτn]) (by
    rw [hτ, inner_smul_right, inner_neg_left, real_inner_comm, horth, neg_zero, mul_zero])
  -- the solutions
  have hγc : ContDiff ℝ 2 fun y => (γ y : ℂ) := Complex.ofRealCLM.contDiff.comp hγ
  have hγ0 : ∀ y, (γ y : ℂ) ≠ 0 := fun y => by exact_mod_cast (hpos y).ne'
  have hv : ∀ (z : Fin 3 → ℂ) {ψ : R3 → ℂ}, ContDiff ℝ 2 ψ →
      ContDiff ℝ 2 fun y => ez z y * (1 + ψ y) := fun z _ h =>
    (contDiff_ez z).mul (contDiff_const.add h)
  have hu : ∀ (z : Fin 3 → ℂ) {ψ : R3 → ℂ}, ContDiff ℝ 2 ψ →
      ContDiff ℝ 2 fun y => ez z y * (1 + ψ y) / (γ y : ℂ) := fun z _ h => by
    simp only [div_eq_mul_inv]; exact (hv z h).mul (hγc.inv hγ0)
  have hsol := fun x (hx : x ∈ boxSetND b3 L) => divAnisoOpR_iso_complex hγ hpos (hv z₁ cψ₁)
    (hq x (mem_bigBox le_rfl hx)) (laplace_ez_mul hn1 cψ₁ (eψ₁ x (mem_bigBox le_rfl hx)))
  have hsol' := fun x (hx : x ∈ boxSetND b3 L) => divAnisoOpR_iso_complex hγ hpos (hv z₂ cψ₂)
    (hq x (mem_bigBox le_rfl hx)) (laplace_ez_mul hn2 cψ₂ (eψ₂ x (mem_bigBox le_rfl hx)))
  have hA2 : ∀ i j, ContDiff ℝ 2 fun x => ((γ x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hγ.pow 2).mul contDiff_const
  have hzero := integral_symEntry_complex_eq_zero hL hL'L hc hA hA2 hE S hdata (hu z₁ cψ₁)
    (hu z₂ cψ₂) (fun x hx => (hsol x hx).1) (fun x hx => (hsol x hx).2)
    (fun x hx => (hsol' x hx).1) (fun x hx => (hsol' x hx).2)
  -- the pairing as an integral over `ℝ³`
  set f : Fin 3 → Fin 3 → R3 → ℂ := cast3 (wF L' S γ) with hfdef
  set J : Fin 3 → Fin 3 → R3 → ℂ := fun a b x => f a b x * osc ξ x *
    ((z₁ a * (1 + ψ₁ x) + fderiv ℝ ψ₁ x 𝐞(a) - lg γ a x * (1 + ψ₁ x)) *
      (z₂ b * (1 + ψ₂ x) + fderiv ℝ ψ₂ x 𝐞(b) - lg γ b x * (1 + ψ₂ x))) with hJ
  have dψ₁ := cψ₁.differentiable (by norm_num)
  have dψ₂ := cψ₂.differentiable (by norm_num)
  have dγ := hγ.differentiable (by norm_num)
  have hfd : ∀ (z : Fin 3 → ℂ) {ψ : R3 → ℂ}, Differentiable ℝ ψ → ∀ x a,
      fderiv ℝ (fun y => ez z y * (1 + ψ y) / (γ y : ℂ)) x 𝐞(a) =
        ez z x * (z a * (1 + ψ x) + fderiv ℝ ψ x 𝐞(a) - lg γ a x * (1 + ψ x)) / (γ x : ℂ) :=
    fun z ψ h x a => by
      rw [fderiv_ez_mul_div z ((h x).const_add 1) (dγ x) (hpos x).ne', fderiv_const_add, lg]
  have hJ0 : ∫ x, ∑ a, ∑ b, J a b x = 0 := by
    rw [← hzero, ← integral_indicator (measurableSet_boxSetND b3 L')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L'
    · simp only [Set.indicator_of_mem hx, hfd z₁ dψ₁, hfd z₂ dψ₂]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have he : ent L' S a b x = symEntry S x a b := by
        simp [ent, symMat, Set.indicator_of_mem hx]
      have hz := hγ0 x
      have hE : ez z₁ x * ez z₂ x = osc ξ x := ez_mul_ez ξ η x
      simp only [hJ, hfdef, cast3, wF, he]
      push_cast
      rw [← hE]
      field_simp
    · simp only [Set.indicator_of_notMem hx, hJ, hfdef, cast3, wF, ent_eq_zero S _ _ hx]
      simp
  have hbd1 : ∀ a, ‖z₁ a‖ + 1 ≤ 2 * (π * ‖ξ‖) + 1 := fun a => by
    have h1 : ‖((η a : ℝ) : ℂ)‖ ≤ π * ‖ξ‖ := by
      rw [Complex.norm_real, ← hη]; exact PiLp.norm_apply_le η a
    have h2 : ‖(τ a : ℂ) * Complex.I‖ ≤ π * ‖ξ‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, ← hτn]; exact PiLp.norm_apply_le τ a
    have := norm_add_le ((η a : ℝ) : ℂ) ((τ a : ℂ) * Complex.I)
    linarith
  have hbd2 : ∀ a, ‖z₂ a‖ + 1 ≤ 2 * (π * ‖ξ‖) + 1 := fun a => by
    have h1 : ‖(((-η : R3) a : ℝ) : ℂ)‖ ≤ π * ‖ξ‖ := by
      rw [Complex.norm_real, ← hη, ← norm_neg η]; exact PiLp.norm_apply_le (-η) a
    have h2 : ‖(τ a : ℂ) * Complex.I‖ ≤ π * ‖ξ‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, ← hτn]; exact PiLp.norm_apply_le τ a
    have := norm_add_le (((-η : R3) a : ℝ) : ℂ) ((τ a : ℂ) * Complex.I)
    linarith
  have hf0 : ∀ a b, ∀ x ∉ bigBox L, f a b x = 0 := fun a b x hx => by
    have : x ∉ boxSetND b3 L' := fun h => hx (mem_bigBox hL'L.le h)
    simp [hfdef, cast3, wF, ent_eq_zero S a b this]
  have hpair := fun a b => enorm_pair_sub_le hD hDs hε hε1 (hbd1 a) (hbd2 b) cψ₁.continuous
    cψ₂.continuous (contDiff_one_pd cψ₁ 𝐞(a)).continuous (contDiff_one_pd cψ₂ 𝐞(b)).continuous
    sψ₁ sψ₂ (sd₁ a) (sd₂ b) (hf a b) (hfh a b) (hfk a b) (hfhk a b) (hf0 a b) ξ
  have hJi : ∀ a b, Integrable (J a b) := fun a b => (hpair a b).1
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hJi a b] at hJ0
  simp_rw [integral_finsetSum _ fun b (_ : b ∈ Finset.univ) => hJi _ b] at hJ0
  have hT : ∀ a b, 𝓕 (f a b) ξ = 𝓕 (f b a) ξ := fun a b => by
    refine congrArg (fun g : R3 → ℂ => 𝓕 g ξ) (funext fun x => ?_)
    simp only [hfdef, cast3, wF, ent_symm S a b]
  have hprobe := sum_probe_eq (T := fun a b => 𝓕 (f a b) ξ) hT hξ horth hη
  have hbil : bil (gdef (fun a b => 𝓕 (f a b) ξ) ξ) η η =
      ∑ a, ∑ b, ((∫ x, J a b x) - z₁ a * z₂ b * 𝓕 (f a b) ξ) := by
    simp only [Finset.sum_sub_distrib, hJ0, zero_sub]
    rw [← neg_neg (bil _ η η), ← hprobe]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    simp only [hz₁, hz₂, hτ, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    push_cast; ring
  rw [hbil, Finset.mul_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (hpair a b).2)

/-- The pointwise bound of the whole defect at high frequency. -/
theorem enorm_gdef_le {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) {ξ : R3} {r : ℝ}
    (hr : 0 < r) (hξr : r ≤ ‖ξ‖) {P : ℝ≥0∞}
    (hP : ∀ η : R3, ⟪ξ, η⟫_ℝ = 0 → ‖η‖ = π * ‖ξ‖ →
      ‖bil (gdef T ξ) η η‖ₑ ≤ ENNReal.ofReal ((2 * (π * ‖ξ‖) + 1) ^ 2) * P) (i j : Fin 3) :
    ‖gdef T ξ i j‖ₑ ≤ ENNReal.ofReal ((2 + 1 / (π * r)) ^ 2) * P := by
  have hpi := Real.pi_pos
  have hξ0 : 0 < ‖ξ‖ := hr.trans_le hξr
  set K := (2 + 1 / (π * r)) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  by_cases hPt : P = ⊤
  · rw [hPt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK0).ne']; exact le_top
  have hfin : ENNReal.ofReal K * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPt
  set s := π * ‖ξ‖ with hs
  have hs0 : 0 < s := by positivity
  have hle : (2 * s + 1) ^ 2 ≤ s ^ 2 * K := by
    rw [hK, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : 1 ≤ s * (1 / (π * r)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left hξr hpi.le
    linarith
  have hmain : ‖gdef T ξ i j‖ ≤ (ENNReal.ofReal K * P).toReal := by
    refine norm_gdef_le hT (norm_pos_iff.1 hξ0) (fun η h1 h2 => ?_) i j
    have h3 : ‖bil (gdef T ξ) η η‖ₑ ≤ ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal K * P) := by
      refine (hP η h1 h2).trans ?_
      rw [← mul_assoc (ENNReal.ofReal (s ^ 2)), ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_of_le_toReal hmain

/-- The low-frequency region contributes little. -/
theorem exists_radius {A : ℝ≥0∞} (hA : A ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ A * volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal t := by
  set b := volume (Metric.ball (0 : R3) 1) ^ (1 / 2 : ℝ) with hb
  have hbt : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  set M := (A * b).toReal with hM
  have hMe : A * b = ENNReal.ofReal M := (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hA hbt)).symm
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set r := min 1 (t / (M + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  refine ⟨r, hr0, ?_⟩
  have hv : volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal r * b := by
    rw [Measure.addHaar_ball _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← hb]
    refine mul_le_mul_left ?_ _
    have h3 : Module.finrank ℝ R3 = 3 := by simp
    rw [h3]
    calc ENNReal.ofReal (r ^ 3) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
          exact pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_pow hr0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  calc A * volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) ≤ A * (ENNReal.ofReal r * b) :=
        mul_le_mul_right hv _
    _ = ENNReal.ofReal (r * M) := by
        rw [ENNReal.ofReal_mul hr0.le, ← hMe]; ring
    _ ≤ ENNReal.ofReal t := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : r ≤ t / (M + 1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith

/-- `L²` bound of the majorant of one entry. -/
theorem eLpNorm_pairMaj_le {θ : ℝ} {D : K3 → ℝ} (hD : ∀ k, 0 ≤ D k) (hDs : Summable D)
    {ε n : ℝ} (hε : 0 ≤ ε) (hn : 0 ≤ n) {f h k : R3 → ℂ} (i1 : Integrable f) (m1 : MemLp f 2)
    (b1 : eLpNorm f 2 volume ≤ ENNReal.ofReal (4 * n))
    (i2 : Integrable fun x => f x * h x) (m2 : MemLp (fun x => f x * h x) 2)
    (b2 : eLpNorm (fun x => f x * h x) 2 volume ≤ ENNReal.ofReal (8 * ε * n))
    (i3 : Integrable fun x => f x * k x) (m3 : MemLp (fun x => f x * k x) 2)
    (b3 : eLpNorm (fun x => f x * k x) 2 volume ≤ ENNReal.ofReal (8 * ε * n))
    (i4 : Integrable fun x => f x * h x * k x) (m4 : MemLp (fun x => f x * h x * k x) 2)
    (b4 : eLpNorm (fun x => f x * h x * k x) 2 volume ≤ ENNReal.ofReal (8 * ε * n)) :
    eLpNorm (pairMaj θ D ε f h k) 2 volume ≤
      ENNReal.ofReal ((∑' k, one_add D k) * (∑' k, one_add D k) * (32 * ε * n)) := by
  have hB0 := one_add_nonneg hD
  have hBs := summable_one_add hDs
  set W := (∑' k, one_add D k) * (∑' k, one_add D k) with hW
  have hW0 : 0 ≤ W := mul_self_nonneg _
  have key : ∀ {g : R3 → ℂ} {t : ℝ}, Integrable g → MemLp g 2 →
      eLpNorm g 2 volume ≤ ENNReal.ofReal t →
      eLpNorm (maj θ (one_add D) (one_add D) g) 2 volume ≤ ENNReal.ofReal (W * t) :=
    fun hi hm hb => by
      rw [ENNReal.ofReal_mul hW0]
      exact (eLpNorm_maj_le hB0 hB0 hBs hBs hi hm).trans (mul_le_mul_right hb _)
  have e1 : eLpNorm (fun ξ => ENNReal.ofReal (2 * ε) * maj θ (one_add D) (one_add D) f ξ) 2
      volume ≤ ENNReal.ofReal (2 * ε * (W * (4 * n))) := by
    rw [ENNReal.ofReal_mul (p := 2 * ε) (by positivity)]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal (2 * ε))
      (g := maj θ (one_add D) (one_add D) f) 2
      ((measurable_maj i1).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)).trans (mul_le_mul_right (key i1 m1 b1) _)
    simp
  have hsum : pairMaj θ D ε f h k =
      (((fun ξ => ENNReal.ofReal (2 * ε) * maj θ (one_add D) (one_add D) f ξ) +
        maj θ (one_add D) (one_add D) (fun x => f x * h x)) +
        maj θ (one_add D) (one_add D) (fun x => f x * k x)) +
        maj θ (one_add D) (one_add D) (fun x => f x * h x * k x) := rfl
  rw [hsum]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add e1 (key i2 m2 b2)))
      (key i3 m3 b3))) (key i4 m4 b4)).trans ?_)
  have e : W * (32 * ε * n) = 2 * ε * (W * (4 * n)) + W * (8 * ε * n) + W * (8 * ε * n) +
      W * (8 * ε * n) := by ring
  rw [e, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity

/-! ## The capstone -/

/-- **Small Fourier defect for isotropic backgrounds near the identity.** For `0 < L' < L`, `θ > 0`
with `θ (L/2) < π` and `ρ > 0` there is `ε > 0` such that `SmallFourierDefect` holds with constant
`ρ` at `A₀ = γ² · 1` whenever `γ > 0` is `C²`, `ε`-close to `1` in `C¹(Q̄_{L'})`, and `Δγ = γ Q` on
`Q̄_L` with `Q = ser θ 0 q`, `wn q ≤ ε`. The number `ε` does not depend on `γ`, `q` or on the
ellipticity constants. -/
theorem smallFourierDefect_isotropic {L' L θ ρ : ℝ} (hL : 0 < L) (hL'L : L' < L) (hθ : 0 < θ)
    (hθL : θ * (L / 2) < π) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c C : ℝ} (hc : 0 < c) {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      ∀ (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
        (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)),
      (∀ x ∈ closedCube3 L', |γ x - 1| ≤ ε) →
      (∀ x ∈ closedCube3 L', ∀ i, |fderiv ℝ γ x 𝐞(i)| ≤ ε) →
      ∀ q : K3 → ℂ, wn q ≤ ENNReal.ofReal ε →
      (∀ x : R3, (∀ i, |x i| ≤ L / 2) →
        ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
          γ x * ser θ 0 q x) →
      SmallFourierDefect L' hL hc hA hE ρ := by
  have hpi := Real.pi_pos
  -- low frequencies fix `r`
  set V : ℝ≥0∞ := volume (boxSetND b3 L') ^ (1 / 2 : ℝ) with hV
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_box_lt_top L').ne
  obtain ⟨r, hr, hrb⟩ := exists_radius (A := 216 * V) (ENNReal.mul_ne_top (by simp) hVt)
    (show 0 < ρ / 3 by positivity)
  -- high frequencies fix `ε₀, D`
  obtain ⟨ε₀, hε₀, D, hD, hDs, hcgo⟩ := exists_cgo hθ hθL (mul_pos hpi hr)
  set W := (∑' k, one_add D k) * (∑' k, one_add D k) with hW
  have hW0 : 0 ≤ W := mul_self_nonneg _
  set K := (2 + 1 / (π * r)) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min (min ε₀ (1 / 2)) (min (ρ / 1380) (ρ / (864 * (K * W + 1)))) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ (by norm_num)) (lt_min (by positivity) (by positivity))
  have hε₀' : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεh : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hερ : 460 * ε ≤ ρ / 3 := by
    have : ε ≤ ρ / 1380 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεK : 288 * (K * W) * ε ≤ ρ / 3 := by
    have h : ε ≤ ρ / (864 * (K * W + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hKW : 0 ≤ K * W := mul_nonneg hK0.le hW0
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ε, hε, fun {c C} hc {γ} hγ hpos hA hE hγ1 hγ2 q hq hγq S hsym hdata i j => ?_⟩
  set n := ‖S‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have dγ := hγ.differentiable (by norm_num)
  have hbox : boxSetND b3 L' ⊆ closedCube3 L' :=
    InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L'
  have hγl : ∀ x ∈ boxSetND b3 L', 1 / 2 ≤ γ x ∧ γ x ≤ 3 / 2 := fun x hx => by
    have := abs_le.1 (hγ1 x (hbox hx))
    constructor <;> linarith [this.1, this.2]
  have hinv : ∀ x ∈ boxSetND b3 L', 1 / γ x ^ 2 ≤ 4 := fun x hx => by
    have := (hγl x hx).1
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- sizes of `F`, `F h`, `F h h`, `S - F`
  set f : Fin 3 → Fin 3 → R3 → ℂ := cast3 (wF L' S γ) with hf
  have hfn : ∀ a b x, ‖f a b x‖ ≤ 4 * ‖ent L' S a b x‖ := fun a b x => by
    by_cases hx : x ∈ boxSetND b3 L'
    · have h1 := hinv x hx
      have h2 : ‖f a b x‖ = 1 / γ x ^ 2 * ‖ent L' S a b x‖ := by
        simp only [hf, cast3, wF, Complex.norm_real, norm_div, norm_pow,
          Real.norm_of_nonneg (hpos x).le]
        ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · simp [hf, cast3, wF, ent_eq_zero S a b hx]
  have hlgn : ∀ a, ∀ x ∈ boxSetND b3 L', ‖lg γ a x‖ ≤ 2 * ε := fun a x hx => by
    have h1 := (hγl x hx).1
    have h2 := hγ2 x (hbox hx) a
    rw [lg, Complex.norm_real, norm_div, Real.norm_of_nonneg (hpos x).le, Real.norm_eq_abs,
      div_le_iff₀ (hpos x)]
    nlinarith
  have hfl : ∀ a b c' x, ‖f a b x * lg γ c' x‖ ≤ (8 * ε) * ‖ent L' S a b x‖ := fun a b c' x => by
    by_cases hx : x ∈ boxSetND b3 L'
    · rw [norm_mul]
      calc ‖f a b x‖ * ‖lg γ c' x‖ ≤ (4 * ‖ent L' S a b x‖) * (2 * ε) :=
            mul_le_mul (hfn a b x) (hlgn c' x hx) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [hf, cast3, wF, ent_eq_zero S a b hx]
  have hfll : ∀ a b x, ‖f a b x * lg γ a x * lg γ b x‖ ≤ (8 * ε) * ‖ent L' S a b x‖ :=
    fun a b x => by
      by_cases hx : x ∈ boxSetND b3 L'
      · rw [norm_mul]
        calc ‖f a b x * lg γ a x‖ * ‖lg γ b x‖ ≤ ((8 * ε) * ‖ent L' S a b x‖) * (2 * ε) :=
              mul_le_mul (hfl a b a x) (hlgn b x hx) (norm_nonneg _) (by positivity)
          _ ≤ ((8 * ε) * ‖ent L' S a b x‖) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := mul_one _
      · simp [hf, cast3, wF, ent_eq_zero S a b hx]
  have mE : ∀ a b, AEStronglyMeasurable (cast3 (ent L' S) a b) volume := fun a b =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aesm_ent S a b)
  have mf : ∀ a b, AEStronglyMeasurable (f a b) volume := fun a b => by
    have hc1 : Continuous fun x => 1 / γ x ^ 2 :=
      continuous_const.div (hγ.continuous.pow 2) fun x => pow_ne_zero 2 (hpos x).ne'
    refine Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((aesm_ent S a b).mul hc1.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_))
    simp only [Pi.mul_apply, wF]; ring
  have ml : ∀ a, AEStronglyMeasurable (lg γ a) volume := fun a =>
    (Complex.continuous_ofReal.comp ((contDiff_one_pd hγ 𝐞(a)).continuous.div hγ.continuous
      fun x => (hpos x).ne')).aestronglyMeasurable
  have F1 := fun a b => dominated_facts S a b (by norm_num : (0 : ℝ) ≤ 4) (mf a b) (hfn a b)
  have F2 := fun a b c' => dominated_facts S a b (by positivity : 0 ≤ 8 * ε)
    ((mf a b).mul (ml c')) (hfl a b c')
  have F3 := fun a b => dominated_facts S a b (by positivity : 0 ≤ 8 * ε)
    (((mf a b).mul (ml a)).mul (ml b)) (hfll a b)
  have FE := fun a b => dominated_facts S a b (by norm_num : (0 : ℝ) ≤ 1) (mE a b)
    (fun x => by simp [cast3])
  have FD := fun a b => dominated_facts S a b (g := fun x => cast3 (ent L' S) a b x - f a b x)
    (c := 10 * ε) (by positivity) ((mE a b).sub (mf a b)) (fun x => by
      by_cases hx : x ∈ boxSetND b3 L'
      · have h1 := hinv x hx
        have h2 := (hγl x hx)
        have h3 := abs_le.1 (hγ1 x (hbox hx))
        have hg := hpos x
        have e : cast3 (ent L' S) a b x - f a b x =
            (((γ x - 1) * (γ x + 1) * (1 / γ x ^ 2) * ent L' S a b x : ℝ) : ℂ) := by
          simp only [hf, cast3, wF]
          rw [← Complex.ofReal_sub]
          congr 1; field_simp; ring
        rw [e, Complex.norm_real, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ γ x + 1),
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / γ x ^ 2)]
        calc |γ x - 1| * (γ x + 1) * (1 / γ x ^ 2) ≤ ε * (5 / 2) * 4 :=
              mul_le_mul (mul_le_mul (hγ1 x (hbox hx)) (by linarith [h2.2]) (by positivity) hε.le)
                h1 (by positivity) (by positivity)
          _ = 10 * ε := by ring
      · simp [hf, cast3, wF, ent_eq_zero S a b hx])
  -- the high-frequency bound
  set P : R3 → ℝ≥0∞ := fun ξ => ∑ a, ∑ b, pairMaj θ D ε (f a b) (lg γ a) (lg γ b) ξ with hP
  have hT : ∀ ξ a b, 𝓕 (f a b) ξ = 𝓕 (f b a) ξ := fun ξ a b => by
    refine congrArg (fun g : R3 → ℂ => 𝓕 g ξ) (funext fun x => ?_)
    simp only [hf, cast3, wF, ent_symm S a b]
  have hhigh : ∀ ξ : R3, r ≤ ‖ξ‖ → ‖defect f i j ξ‖ₑ ≤ ENNReal.ofReal K * P ξ := fun ξ hξ => by
    refine enorm_gdef_le (hT ξ) hr hξ (fun η h1 h2 => ?_) i j
    refine enorm_bil_le hL hL'L hc hγ hpos hA hE hγq hdata hD hDs hε.le (by linarith)
      (r := π * r) (fun σ τ h1 h2 h3 => ?_) (fun a b => (F1 a b).1) (fun a b => (F2 a b a).1)
      (fun a b => (F2 a b b).1) (fun a b => (F3 a b).1)
      (norm_pos_iff.1 (hr.trans_le hξ)) (mul_le_mul_of_nonneg_left hξ hpi.le) h1 h2
    obtain ⟨ψ, cψ, eψ, d, d', hd, hd', hs⟩ := hcgo ε hε.le hε₀' q hq σ τ h1 h2 h3
    exact ⟨ψ, cψ, eψ, ⟨d, hd, fun x hx => (hs x hx).1⟩,
      fun i => ⟨d' i, hd' i, fun x hx => (hs x hx).2 i⟩⟩
  -- the low-frequency bound
  set c₀ : ℝ≥0∞ := 54 * (ENNReal.ofReal (4 * n) * V) with hc₀
  have hlow : ∀ ξ : R3, ‖defect f i j ξ‖ₑ ≤ c₀ := fun ξ => by
    have hF : ∀ a b, ‖𝓕 (f a b) ξ‖ₑ ≤ ENNReal.ofReal (4 * n) * V := fun a b => by
      refine le_trans ?_ (F1 a b).2.2.2
      rw [eLpNorm_one_eq_lintegral_eNorm (mf a b), ← ofReal_integral_norm_eq_lintegral_eNorm
        (F1 a b).1, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Real.norm_fourier_le_integral_norm (f a b) ξ)
    have hN : ‖∑ a, ∑ b, ‖𝓕 (f a b) ξ‖‖ₑ ≤ 9 * (ENNReal.ofReal (4 * n) * V) := by
      refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => (?_ : _ ≤ ENNReal.ofReal (4 * n) * V))).trans (le_of_eq ?_))
      · rw [eNorm_norm]; exact hF a b
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    have hg : ‖gaugeSym ξ (wv f ξ) i j‖ₑ ≤ 5 * ‖∑ a, ∑ b, ‖𝓕 (f a b) ξ‖‖ₑ := by
      have h := norm_gaugeSym_wv_le f ξ i j
      have h0 : 0 ≤ ∑ a, ∑ b, ‖𝓕 (f a b) ξ‖ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
      rw [← ofReal_norm, Real.eNorm_eq_ofReal h0]
      refine (ENNReal.ofReal_le_ofReal h).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    calc ‖defect f i j ξ‖ₑ ≤ ‖𝓕 (f i j) ξ‖ₑ + ‖gaugeSym ξ (wv f ξ) i j‖ₑ := eNorm_sub_le
      _ ≤ ENNReal.ofReal (4 * n) * V + 5 * (9 * (ENNReal.ofReal (4 * n) * V)) :=
          add_le_add (hF i j) (hg.trans (mul_le_mul_right hN _))
      _ = 46 * (ENNReal.ofReal (4 * n) * V) := by ring
      _ ≤ c₀ := mul_le_mul_left (by norm_num) _
  -- `L²` norm of the defect of `F`
  have mP : Measurable P := by
    refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
    exact ((((measurable_maj (F1 a b).1).const_mul _).add (measurable_maj (F2 a b a).1)).add
      (measurable_maj (F2 a b b).1)).add (measurable_maj (F3 a b).1)
  have hPn : eLpNorm P 2 volume ≤ ENNReal.ofReal (9 * (W * (32 * ε * n))) := by
    have e : P = ∑ a, ∑ b, pairMaj θ D ε (f a b) (lg γ a) (lg γ b) := by
      funext ξ; simp [hP]
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun a _ =>
      (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun b _ =>
        (?_ : _ ≤ ENNReal.ofReal (W * (32 * ε * n))))).trans (le_of_eq ?_))
    · exact eLpNorm_pairMaj_le hD hDs hε.le hn0 (F1 a b).1 (F1 a b).2.1 (F1 a b).2.2.1
        (F2 a b a).1 (F2 a b a).2.1 (F2 a b a).2.2.1 (F2 a b b).1 (F2 a b b).2.1 (F2 a b b).2.2.1
        (F3 a b).1 (F3 a b).2.1 (F3 a b).2.2.1
    · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_ofNat]
      push_cast
      rw [← mul_assoc]; norm_num
  have mdef : AEStronglyMeasurable (defect f i j) volume := by
    have hc' := fun a b => continuous_fourier (F1 a b).1
    exact (hc' i j).aestronglyMeasurable.sub (aestronglyMeasurable_gaugeSym hc' i j)
  set I : R3 → ℝ≥0∞ := (Metric.ball (0 : R3) r).indicator fun _ => 1 with hI
  have mI : Measurable I := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hIn : eLpNorm I 2 volume = volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      mI.aestronglyMeasurable]
    have e : ∀ x, ‖I x‖ₑ ^ (2 : ℝ≥0∞).toReal = I x := fun x => by
      by_cases hx : x ∈ Metric.ball (0 : R3) r
      · simp [hI, Set.indicator_of_mem hx]
      · simp [hI, Set.indicator_of_notMem hx]
    have hl : ∫⁻ x, I x = volume (Metric.ball (0 : R3) r) :=
      lintegral_indicator_one Metric.isOpen_ball.measurableSet
    simp only [e, hl]
    norm_num
  have hF2 : eLpNorm (defect f i j) 2 volume ≤ ENNReal.ofReal (2 * (ρ / 3) * n) := by
    have hpt : ∀ ξ, ‖defect f i j ξ‖ₑ ≤
        ‖((fun ξ => ENNReal.ofReal K * P ξ) + fun ξ => c₀ * I ξ) ξ‖ₑ := fun ξ => by
      rw [eNorm_eq_self, Pi.add_apply]
      by_cases hξ : r ≤ ‖ξ‖
      · exact (hhigh ξ hξ).trans le_self_add
      · have : ξ ∈ Metric.ball (0 : R3) r := by simpa using hξ
        simp only [hI, Set.indicator_of_mem this, mul_one]
        exact (hlow ξ).trans le_add_self
    refine (eLpNorm_mono_eNorm mdef hpt).trans ((eLpNorm_add_le one_le_two).trans ?_)
    have a1 : eLpNorm (fun ξ => ENNReal.ofReal K * P ξ) 2 volume ≤ ENNReal.ofReal (ρ / 3 * n) := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal K) (g := P) 2
        (mP.const_mul _).aestronglyMeasurable (Eventually.of_forall fun ξ => by simp)).trans
        ((mul_le_mul_right hPn _).trans ?_)
      rw [← ENNReal.ofReal_mul hK0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc K * (9 * (W * (32 * ε * n))) = 288 * (K * W) * ε * n := by ring
        _ ≤ ρ / 3 * n := mul_le_mul_of_nonneg_right hεK hn0
    have a2 : eLpNorm (fun ξ => c₀ * I ξ) 2 volume ≤ ENNReal.ofReal (ρ / 3 * n) := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := c₀) (g := I) 2
        (mI.const_mul _).aestronglyMeasurable (Eventually.of_forall fun ξ => by simp)).trans ?_
      rw [hIn, ENNReal.ofReal_mul (by positivity : 0 ≤ ρ / 3)]
      calc c₀ * volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) =
            216 * V * volume (Metric.ball (0 : R3) r) ^ (1 / 2 : ℝ) * ENNReal.ofReal n := by
              rw [hc₀, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
              ring
        _ ≤ _ := mul_le_mul_left hrb _
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- replacing `F` by `S`
  have hDn : eLpNorm (defect (fun a b x => cast3 (ent L' S) a b x - f a b x) i j) 2 volume ≤
      ENNReal.ofReal (ρ / 3 * n) := by
    refine (eLpNorm_defect_le (fun a b => (FD a b).1) (fun a b => (FD a b).2.1) i j).trans
      ((add_le_add (FD i j).2.2.1 (mul_le_mul_right (Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => (FD a b).2.2.1) _)).trans ?_)
    calc _ = ENNReal.ofReal (460 * ε * n) := by
          have e : 460 * ε * n = 46 * (10 * ε * n) := by ring
          rw [e, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 46)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_ofNat]
          push_cast; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hερ hn0)
  have hsplit : defect (cast3 (ent L' S)) i j =
      defect (fun a b x => cast3 (ent L' S) a b x - f a b x) i j + defect f i j := by
    rw [defect_sub (fun a b => (FE a b).1) (fun a b => (F1 a b).1), sub_add_cancel]
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add hDn hF2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
