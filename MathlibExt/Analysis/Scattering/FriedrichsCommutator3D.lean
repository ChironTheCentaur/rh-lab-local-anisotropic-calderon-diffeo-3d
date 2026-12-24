/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Friedrichs commutator lemma on `ℝᵈ`

DKSU rung 2, piece (c). For a real coefficient `a`, a direction `e` and `s ∈ L²(ℝᵈ)`, the
Friedrichs commutator of the mollifier `J_ε = moll ε ⋆ ·` of the shared module
`BoxMollifierCaccioppoli3D` is
`T_ε s (x) = ∫ (a x - a y) ∂_e(moll ε)(x - y) s(y) dy = a x ∂_e(J_ε s)(x) - ∂_e(J_ε (a s))(x)`.

## Main results

* `friedrichsComm_eq`: the kernel form equals `a · ∂_e J_ε s - ∂_e J_ε (a s)`, `s, a s ∈ L¹_loc`.
* `young_kernel`: `L²` Young inequality `‖F‖₂² ≤ (∫ k)² ‖f‖₂²` for any pointwise bound
  `‖F z‖ ≤ ∫ k(w) ‖f(z - w)‖ dw` by a nonnegative continuous compactly supported kernel `k`.
* `integral_norm_mul_abs_fderiv_moll`: `∫ ‖w‖ |∂_e moll ε w| dw = friedConst d e`, independent
  of `ε` (scaling).
* `friedrichsComm_L2_bound`: **uniform bound**, `a` `K`-Lipschitz:
  `∫ ‖T_ε s‖² ≤ (K · friedConst d e)² ∫ ‖s‖²` for every `ε > 0`.
* `tendsto_friedrichsComm`: **limit**, `a ∈ C¹` bounded with bounded derivative:
  `∫ ‖T_ε s + (∂_e a) s‖² → 0` as `ε → 0⁺`. The limit is `-(∂_e a) s`, not `0`.

## Honest scope

Standard real analysis (Friedrichs 1944), not new mathematics. Global on `ℝᵈ`: the coefficient
is assumed globally Lipschitz (bound) and globally `C¹`, bounded, with bounded derivative
(limit); a local application cuts `a` off first, which is harmless by locality of `J_ε`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.FriedrichsCommutator3D

open MeasureTheory Metric Real Set Topology Filter
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D

variable {d : ℕ}

/-- `ℝᵈ` as Euclidean space. -/
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### 1. `L²` Young inequality for a nonnegative continuous compactly supported kernel -/

section Young

lemma integrable_kernel_mul_sq {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f : Rd → ℂ} (hf : MemLp f 2 volume) (z : Rd) :
    Integrable (fun w : Rd ↦ k w * ‖f (z - w)‖ ^ 2) volume := by
  have hf_sub : MemLp (fun w : Rd ↦ f (z - w)) 2 volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
  obtain ⟨M, hM⟩ := hk.bounded_above_of_compact_support hkc
  refine (hf_sub.norm.integrable_sq.const_mul M).mono'
    (hk.aestronglyMeasurable.mul (hf_sub.aestronglyMeasurable.norm.pow 2)) ?_
  refine Eventually.of_forall fun w ↦ ?_
  rw [norm_mul, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_right (hM w) (by positivity)

lemma integrable_kernel_mul_norm {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f : Rd → ℂ} (hf : MemLp f 2 volume) (z : Rd) :
    Integrable (fun w : Rd ↦ k w * ‖f (z - w)‖) volume := by
  have hf_sub : MemLp (fun w : Rd ↦ f (z - w)) 2 volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
  have hdom : Integrable (fun w : Rd ↦ |k w| + |k w| * ‖f (z - w)‖ ^ 2) volume :=
    (hk.integrable_of_hasCompactSupport hkc).abs.add
      (by simpa using (integrable_kernel_mul_sq hk.abs hkc.abs hf z))
  refine hdom.mono' (hk.aestronglyMeasurable.mul hf_sub.aestronglyMeasurable.norm) ?_
  refine Eventually.of_forall fun w ↦ ?_
  rw [norm_mul, norm_norm, Real.norm_eq_abs]
  have h1 : ‖f (z - w)‖ ≤ 1 + ‖f (z - w)‖ ^ 2 := by nlinarith [norm_nonneg (f (z - w))]
  nlinarith [abs_nonneg (k w)]

/-- Pointwise Cauchy–Schwarz against the measure `k(w) dw`. -/
lemma sq_integral_kernel_le {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ w, 0 ≤ k w) {f : Rd → ℂ} (hf : MemLp f 2 volume) (z : Rd) :
    (∫ w : Rd, k w * ‖f (z - w)‖) ^ 2 ≤
      (∫ w : Rd, k w) * ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2 := by
  set A := ∫ w : Rd, k w
  set B := ∫ w : Rd, k w * ‖f (z - w)‖
  set C := ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2
  have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have h1 := integrable_kernel_mul_norm hk hkc hf z
  have h2 := integrable_kernel_mul_sq hk hkc hf z
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ w : Rd, k w * (t + ‖f (z - w)‖) ^ 2 :=
      integral_nonneg fun w ↦ mul_nonneg (hk0 w) (sq_nonneg _)
    have hexp : (fun w : Rd ↦ k w * (t + ‖f (z - w)‖) ^ 2) =
        fun w : Rd ↦ ((t * t) * k w + 2 * t * (k w * ‖f (z - w)‖)) +
          k w * ‖f (z - w)‖ ^ 2 := by
      ext w; ring
    have ha1 : Integrable (fun w : Rd ↦ (t * t) * k w) volume := hkI.const_mul _
    have ha2 : Integrable (fun w : Rd ↦ 2 * t * (k w * ‖f (z - w)‖)) volume := h1.const_mul _
    have ha12 : Integrable (fun w : Rd ↦
        (t * t) * k w + 2 * t * (k w * ‖f (z - w)‖)) volume := ha1.add ha2
    rw [hexp, integral_add ha12 h2, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- Fubini for the kernel: `∫_z ∫_w k(w) ‖f(z - w)‖² = (∫ k) ∫ ‖f‖²`. -/
lemma integral_integral_kernel {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ w, 0 ≤ k w) {f : Rd → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun z : Rd ↦ ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2) volume ∧
      (∫ z : Rd, ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2) = (∫ w : Rd, k w) * ∫ z : Rd, ‖f z‖ ^ 2 := by
  have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have hprod_int : Integrable (fun p : Rd × Rd ↦ k p.2 * ‖f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Rd × Rd ↦ k p.2 * ‖f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : Rd × Rd ↦ k p.2) (volume.prod volume) :=
        (hk.comp continuous_snd).aestronglyMeasurable
      have hmp_sub : MeasurePreserving (fun p : Rd × Rd ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have h2 : AEStronglyMeasurable (fun p : Rd × Rd ↦ ‖f (p.1 - p.2)‖ ^ 2)
          (volume.prod volume) := by
        have hbase : AEStronglyMeasurable (fun p : Rd × Rd ↦ ‖f p.1‖ ^ 2) (volume.prod volume) :=
          (hf.aestronglyMeasurable.norm.pow 2).comp_fst
        exact hbase.comp_measurePreserving hmp_sub
      exact h1.mul h2
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (fun z : Rd ↦ z - w) volume volume :=
        measurePreserving_sub_right volume w
      exact (hf.comp_measurePreserving hmp).norm.integrable_sq.const_mul (k w)
    · have heq : (fun w : Rd ↦ ∫ z : Rd, ‖k w * ‖f (z - w)‖ ^ 2‖) =
          fun w : Rd ↦ k w * ∫ z : Rd, ‖f z‖ ^ 2 := by
        ext w
        have hpt : (fun z : Rd ↦ ‖k w * ‖f (z - w)‖ ^ 2‖) =
            fun z : Rd ↦ k w * ‖f (z - w)‖ ^ 2 := by
          ext z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 w) (sq_nonneg _))]
        rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun z : Rd ↦ ‖f z‖ ^ 2) w]
      rw [heq]
      exact hkI.mul_const _
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod_int]
  have hinner : (fun w : Rd ↦ ∫ z : Rd, k w * ‖f (z - w)‖ ^ 2) =
      fun w : Rd ↦ k w * ∫ z : Rd, ‖f z‖ ^ 2 := by
    ext w
    rw [integral_const_mul, integral_sub_right_eq_self (fun z : Rd ↦ ‖f z‖ ^ 2) w]
  rw [hinner, integral_mul_const]

/-- **`L²` Young inequality for a kernel bound.** If `‖F z‖ ≤ ∫ k(w) ‖f(z - w)‖ dw` with `k ≥ 0`
continuous and compactly supported and `f ∈ L²`, then `F ∈ L²` and
`∫ ‖F‖² ≤ (∫ k)² ∫ ‖f‖²`. -/
theorem young_kernel {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ w, 0 ≤ k w)
    {f F : Rd → ℂ} (hf : MemLp f 2 volume) (hF : AEStronglyMeasurable F volume)
    (hb : ∀ z, ‖F z‖ ≤ ∫ w : Rd, k w * ‖f (z - w)‖) :
    MemLp F 2 volume ∧ (∫ z : Rd, ‖F z‖ ^ 2) ≤ (∫ w : Rd, k w) ^ 2 * ∫ z : Rd, ‖f z‖ ^ 2 := by
  obtain ⟨hI, hEq⟩ := integral_integral_kernel hk hkc hk0 hf
  have hA0 : 0 ≤ ∫ w : Rd, k w := integral_nonneg hk0
  have hpt : ∀ z, ‖F z‖ ^ 2 ≤ (∫ w : Rd, k w) * ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2 := fun z ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2).trans (sq_integral_kernel_le hk hkc hk0 hf z)
  have hdom : Integrable (fun z ↦ (∫ w : Rd, k w) * ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2) volume :=
    hI.const_mul _
  have hsq : Integrable (fun z ↦ ‖F z‖ ^ 2) volume := by
    refine hdom.mono' (hF.norm.pow 2) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt z
  refine ⟨(memLp_two_iff_integrable_sq_norm hF).mpr hsq, ?_⟩
  calc (∫ z : Rd, ‖F z‖ ^ 2)
      ≤ ∫ z : Rd, (∫ w : Rd, k w) * ∫ w : Rd, k w * ‖f (z - w)‖ ^ 2 :=
        integral_mono hsq hdom hpt
    _ = (∫ w : Rd, k w) ^ 2 * ∫ z : Rd, ‖f z‖ ^ 2 := by
        rw [integral_const_mul, hEq]; ring

end Young

/-! ### 2. Scaling of the derivative of the mollifier -/

lemma fderiv_moll_apply (ε : ℝ) (w e : Rd) :
    fderiv ℝ (moll ε) w e =
      (ε ^ d * bumpMass d)⁻¹ * (ε⁻¹ * fderiv ℝ bumpRaw (ε⁻¹ • w) e) := by
  have hb : DifferentiableAt ℝ (bumpRaw (d := d)) (ε⁻¹ • w) :=
    (contDiff_bumpRaw.differentiable (by simp)) _
  have h1 : HasFDerivAt (fun z : Rd ↦ bumpRaw (ε⁻¹ • z))
      ((fderiv ℝ bumpRaw (ε⁻¹ • w)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ Rd)) w :=
    hb.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul ε⁻¹)
  have h2 := h1.const_mul ((ε ^ d * bumpMass d)⁻¹)
  have hm : moll (d := d) ε = fun z ↦ (ε ^ d * bumpMass d)⁻¹ * bumpRaw (ε⁻¹ • z) := rfl
  rw [hm, h2.fderiv]
  simp [smul_eq_mul]

/-- The scale-free constant `∫ ‖u‖ |∂_e bumpRaw u| du / bumpMass d` of the commutator bound. -/
noncomputable def friedConst (d : ℕ) (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * |fderiv ℝ bumpRaw u e|) / bumpMass d

/-- **Scaling:** `∫ ‖w‖ |∂_e moll ε w| dw = friedConst d e` for every `ε > 0`. -/
theorem integral_norm_mul_abs_fderiv_moll {ε : ℝ} (hε : 0 < ε) (e : Rd) :
    (∫ w : Rd, ‖w‖ * |fderiv ℝ (moll ε) w e|) = friedConst d e := by
  have hm0 : 0 < bumpMass d := bumpMass_pos d
  have hc : 0 < ε ^ d * bumpMass d := mul_pos (pow_pos hε d) hm0
  have hpt : (fun w : Rd ↦ ‖w‖ * |fderiv ℝ (moll ε) w e|) = fun w : Rd ↦
      (ε ^ d * bumpMass d)⁻¹ * (‖ε⁻¹ • w‖ * |fderiv ℝ bumpRaw (ε⁻¹ • w) e|) := by
    funext w
    rw [fderiv_moll_apply, abs_mul, abs_mul, abs_inv, abs_of_pos hc, abs_inv, abs_of_pos hε,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    field_simp
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Rd))
      (fun u : Rd ↦ ‖u‖ * |fderiv ℝ bumpRaw u e|) ε⁻¹ (hR := inv_nonneg.mpr hε.le),
    inv_pow, inv_inv, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]
  unfold friedConst
  field_simp

lemma friedConst_nonneg (e : Rd) : 0 ≤ friedConst d e :=
  div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (bumpMass_pos d).le

/-! ### 3. The Friedrichs commutator -/

lemma continuous_fderiv_moll_apply (ε : ℝ) (e : Rd) :
    Continuous fun w : Rd ↦ fderiv ℝ (moll ε) w e :=
  (contDiff_fderiv_apply (contDiff_moll ε) e).continuous

lemma hasCompactSupport_fderiv_moll_sub {ε : ℝ} (hε : 0 < ε) (e x : Rd) :
    HasCompactSupport fun y : Rd ↦ fderiv ℝ (moll ε) (x - y) e :=
  (hasCompactSupport_fderiv_apply (hasCompactSupport_moll hε) e).comp_homeomorph
    (Homeomorph.subLeft x)

lemma integrable_ofReal_mul {g : Rd → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {s : Rd → ℂ} (hs : LocallyIntegrable s volume) :
    Integrable (fun y ↦ (g y : ℂ) * s y) volume := by
  have := hs.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ)
    (Complex.continuous_ofReal.comp hg) (hgc.comp_left Complex.ofReal_zero)
  simpa [smul_eq_mul] using this

/-- **Friedrichs commutator** `T_ε s (x) = ∫ (a x - a y) ∂_e(moll ε)(x - y) s(y) dy`, which is
`a · ∂_e (J_ε s) - ∂_e (J_ε (a s))` (`friedrichsComm_eq`). -/
noncomputable def friedrichsComm (ε : ℝ) (a : Rd → ℝ) (e : Rd) (s : Rd → ℂ) (x : Rd) : ℂ :=
  ∫ y : Rd, (((a x - a y) * fderiv ℝ (moll ε) (x - y) e : ℝ) : ℂ) * s y

lemma integrable_friedrichs_integrand {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} (ha : Continuous a)
    (e : Rd) {s : Rd → ℂ} (hs : LocallyIntegrable s volume) (x : Rd) :
    Integrable (fun y : Rd ↦ (((a x - a y) * fderiv ℝ (moll ε) (x - y) e : ℝ) : ℂ) * s y)
      volume :=
  integrable_ofReal_mul ((continuous_const.sub ha).mul
    ((continuous_fderiv_moll_apply ε e).comp (continuous_const.sub continuous_id)))
    ((hasCompactSupport_fderiv_moll_sub hε e x).mul_left) hs

/-- The kernel form is the commutator `a · ∂_e (J_ε s) - ∂_e (J_ε (a s))`. -/
theorem friedrichsComm_eq {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} (e : Rd)
    {s : Rd → ℂ} (hs : LocallyIntegrable s volume)
    (has : LocallyIntegrable (fun y ↦ (a y : ℂ) * s y) volume) (x : Rd) :
    friedrichsComm ε a e s x =
      (a x : ℂ) * fderiv ℝ (mollify ε s) x e -
        fderiv ℝ (mollify ε fun y ↦ (a y : ℂ) * s y) x e := by
  have hD := continuous_fderiv_moll_apply (d := d) ε e
  have hDc := hasCompactSupport_fderiv_moll_sub hε e x
  have hDs : Continuous fun y : Rd ↦ fderiv ℝ (moll ε) (x - y) e :=
    hD.comp (continuous_const.sub continuous_id)
  rw [fderiv_mollify_apply hε hs, fderiv_mollify_apply hε has, ← integral_const_mul,
    ← integral_sub ((integrable_ofReal_mul hDs hDc hs).const_mul _)
      (integrable_ofReal_mul hDs hDc has)]
  unfold friedrichsComm
  congr 1
  funext y
  push_cast
  ring

theorem friedrichsComm_sub {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} (ha : Continuous a) (e : Rd)
    {s g : Rd → ℂ} (hs : LocallyIntegrable s volume) (hg : LocallyIntegrable g volume)
    (x : Rd) :
    friedrichsComm ε a e (fun y ↦ s y - g y) x =
      friedrichsComm ε a e s x - friedrichsComm ε a e g x := by
  unfold friedrichsComm
  rw [← integral_sub (integrable_friedrichs_integrand hε ha e hs x)
    (integrable_friedrichs_integrand hε ha e hg x)]
  congr 1
  funext y
  ring

lemma aestronglyMeasurable_friedrichsComm (ε : ℝ) {a : Rd → ℝ} (ha : Continuous a) (e : Rd)
    {s : Rd → ℂ} (hs : AEStronglyMeasurable s volume) :
    AEStronglyMeasurable (friedrichsComm ε a e s) volume := by
  have hk : Continuous fun p : Rd × Rd ↦
      (((a p.1 - a p.2) * fderiv ℝ (moll ε) (p.1 - p.2) e : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((ha.comp continuous_fst).sub (ha.comp continuous_snd)).mul
      ((continuous_fderiv_moll_apply ε e).comp (continuous_fst.sub continuous_snd)))
  have hprod : AEStronglyMeasurable (fun p : Rd × Rd ↦
      (((a p.1 - a p.2) * fderiv ℝ (moll ε) (p.1 - p.2) e : ℝ) : ℂ) * s p.2)
      (volume.prod volume) :=
    hk.aestronglyMeasurable.mul hs.comp_snd
  exact hprod.integral_prod_right'

/-- Pointwise kernel bound: `‖T_ε s x‖ ≤ ∫ K ‖w‖ |∂_e moll ε w| ‖s (x - w)‖ dw`. -/
theorem norm_friedrichsComm_le {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (e : Rd) {s : Rd → ℂ} (hs : LocallyIntegrable s volume) (x : Rd) :
    ‖friedrichsComm ε a e s x‖ ≤
      ∫ w : Rd, (K * (‖w‖ * |fderiv ℝ (moll ε) w e|)) * ‖s (x - w)‖ := by
  have hD := continuous_fderiv_moll_apply (d := d) ε e
  have hDc := hasCompactSupport_fderiv_moll_sub hε e x
  have hRc : Continuous fun y : Rd ↦ (K : ℝ) * (‖x - y‖ * |fderiv ℝ (moll ε) (x - y) e|) :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.mul
      (hD.comp (continuous_const.sub continuous_id)).abs)
  have hRcs : HasCompactSupport fun y : Rd ↦
      (K : ℝ) * (‖x - y‖ * |fderiv ℝ (moll ε) (x - y) e|) :=
    (hDc.abs.mul_left).mul_left
  have hRi : Integrable (fun y : Rd ↦
      ((K : ℝ) * (‖x - y‖ * |fderiv ℝ (moll ε) (x - y) e|)) * ‖s y‖) volume := by
    refine (integrable_ofReal_mul hRc hRcs hs).norm.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq, abs_norm, abs_abs]
  unfold friedrichsComm
  calc ‖∫ y : Rd, (((a x - a y) * fderiv ℝ (moll ε) (x - y) e : ℝ) : ℂ) * s y‖
      ≤ ∫ y : Rd, ‖(((a x - a y) * fderiv ℝ (moll ε) (x - y) e : ℝ) : ℂ) * s y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Rd, ((K : ℝ) * (‖x - y‖ * |fderiv ℝ (moll ε) (x - y) e|)) * ‖s y‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hRi
          (Eventually.of_forall fun y ↦ ?_)
        have hL : |a x - a y| ≤ K * ‖x - y‖ := by
          have := ha.dist_le_mul x y
          rwa [Real.dist_eq, dist_eq_norm] at this
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h0 := abs_nonneg (fderiv ℝ (moll ε) (x - y) e)
        have h1 := norm_nonneg (s y)
        calc |a x - a y| * |fderiv ℝ (moll ε) (x - y) e| * ‖s y‖
            ≤ (K * ‖x - y‖) * |fderiv ℝ (moll ε) (x - y) e| * ‖s y‖ := by gcongr
          _ = _ := by ring
    _ = ∫ w : Rd, ((K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|)) * ‖s (x - w)‖ := by
        rw [← integral_sub_left_eq_self (μ := volume)
          (fun w : Rd ↦ ((K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|)) * ‖s (x - w)‖) x]
        simp only [sub_sub_cancel]

/-- **Uniform `L²` bound** for the Friedrichs commutator, `a` `K`-Lipschitz, every `ε > 0`:
`∫ ‖T_ε s‖² ≤ (K · friedConst d e)² ∫ ‖s‖²`. -/
theorem friedrichsComm_L2_bound {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (e : Rd) {s : Rd → ℂ} (hs : MemLp s 2 volume) :
    MemLp (friedrichsComm ε a e s) 2 volume ∧
      (∫ x : Rd, ‖friedrichsComm ε a e s x‖ ^ 2) ≤
        ((K : ℝ) * friedConst d e) ^ 2 * ∫ x : Rd, ‖s x‖ ^ 2 := by
  have hD := continuous_fderiv_moll_apply (d := d) ε e
  have hk : Continuous fun w : Rd ↦ (K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|) :=
    continuous_const.mul (continuous_norm.mul hD.abs)
  have hkc : HasCompactSupport fun w : Rd ↦ (K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|) :=
    ((hasCompactSupport_fderiv_apply (hasCompactSupport_moll hε) e).abs.mul_left).mul_left
  have hk0 : ∀ w : Rd, 0 ≤ (K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|) := fun w ↦
    mul_nonneg K.2 (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hint : (∫ w : Rd, (K : ℝ) * (‖w‖ * |fderiv ℝ (moll ε) w e|)) = K * friedConst d e := by
    rw [integral_const_mul, integral_norm_mul_abs_fderiv_moll hε]
  have hY := young_kernel hk hkc hk0 hs
    (aestronglyMeasurable_friedrichsComm ε ha.continuous e hs.aestronglyMeasurable)
    (norm_friedrichsComm_le hε ha e (hs.locallyIntegrable (by norm_num)))
  rwa [hint] at hY

/-! ### 4. The limit `T_ε s → -(∂_e a) s` in `L²` -/

lemma norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

lemma norm_add3_sq_le (u v w : ℂ) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h := (norm_add_le (u + v) w).trans (add_le_add_left (norm_add_le u v) _)
  nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

lemma hasCompactSupport_fderiv_apply_complex {g : Rd → ℂ} (hg : HasCompactSupport g) (e : Rd) :
    HasCompactSupport fun t ↦ fderiv ℝ g t e :=
  (hg.fderiv ℝ).mono fun t ht h0 ↦ ht (by simp [h0])

lemma fderiv_ofReal_mul_apply {a : Rd → ℝ} (ha : ContDiff ℝ 1 a) {g : Rd → ℂ}
    (hg : ContDiff ℝ 1 g) (y e : Rd) :
    fderiv ℝ (fun y ↦ (a y : ℂ) * g y) y e =
      (fderiv ℝ a y e : ℂ) * g y + (a y : ℂ) * fderiv ℝ g y e := by
  have ha' : HasFDerivAt (fun y ↦ (a y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ a y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y ((ha.differentiable one_ne_zero) y).hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g y) y := ((hg.differentiable one_ne_zero) y).hasFDerivAt
  rw [show (fun y ↦ (a y : ℂ) * g y) = (fun y ↦ (a y : ℂ)) * g from rfl, (ha'.mul hg').fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  ring

/-- The limit for a `C¹` compactly supported `g`. -/
theorem tendsto_friedrichsComm_of_contDiff {a : Rd → ℝ} {A : ℝ} (ha : ContDiff ℝ 1 a)
    (hA : ∀ x, |a x| ≤ A) (e : Rd) {g : Rd → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ x : Rd, ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  set ag : Rd → ℂ := fun y ↦ (a y : ℂ) * g y with hag_def
  have haC : ContDiff ℝ 1 fun y ↦ (a y : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  have hag : ContDiff ℝ 1 ag := haC.mul hg
  have hagc : HasCompactSupport ag := hgc.mul_left
  set Dg : Rd → ℂ := fun y ↦ fderiv ℝ g y e
  set h : Rd → ℂ := fun y ↦ fderiv ℝ ag y e
  have hDg : MemLp Dg 2 volume :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply_complex hgc e)
  have hh : MemLp h 2 volume :=
    ((hag.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply_complex hagc e)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * A ^ 2 * (∫ x : Rd, ‖mollify ε Dg x - Dg x‖ ^ 2) +
      2 * ∫ x : Rd, ‖mollify ε h x - h x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_integral_norm_sq_mollify_sub hDg).const_mul (2 * A ^ 2)).add
      ((tendsto_integral_norm_sq_mollify_sub hh).const_mul 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpt : ∀ x, ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2 ≤
      2 * A ^ 2 * ‖mollify ε Dg x - Dg x‖ ^ 2 + 2 * ‖mollify ε h x - h x‖ ^ 2 := by
    intro x
    have hT : friedrichsComm ε a e g x = (a x : ℂ) * mollify ε Dg x - mollify ε h x := by
      rw [friedrichsComm_eq hε e hg.continuous.locallyIntegrable
        hag.continuous.locallyIntegrable, fderiv_mollify_apply_of_contDiff hε hg,
        fderiv_mollify_apply_of_contDiff hε hag]
    have hhx : h x = (fderiv ℝ a x e : ℂ) * g x + (a x : ℂ) * Dg x :=
      fderiv_ofReal_mul_apply ha hg x e
    have hF : friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x =
        (a x : ℂ) * (mollify ε Dg x - Dg x) - (mollify ε h x - h x) := by
      rw [hT, hhx]; ring
    rw [hF]
    refine (norm_sub_sq_le _ _).trans ?_
    have h1 : ‖(a x : ℂ) * (mollify ε Dg x - Dg x)‖ ^ 2 ≤
        A ^ 2 * ‖mollify ε Dg x - Dg x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      gcongr
      exact hA x
    nlinarith
  have hI1 : Integrable (fun x : Rd ↦ ‖mollify ε Dg x - Dg x‖ ^ 2) volume :=
    (((memLp_mollify_and_integral_sq_le hε hDg).1).sub hDg).norm.integrable_sq
  have hI2 : Integrable (fun x : Rd ↦ ‖mollify ε h x - h x‖ ^ 2) volume :=
    (((memLp_mollify_and_integral_sq_le hε hh).1).sub hh).norm.integrable_sq
  calc (∫ x : Rd, ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2)
      ≤ ∫ x : Rd, (2 * A ^ 2 * ‖mollify ε Dg x - Dg x‖ ^ 2 + 2 * ‖mollify ε h x - h x‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hI1.const_mul _).add (hI2.const_mul _)) (Eventually.of_forall hpt)
    _ = 2 * A ^ 2 * (∫ x : Rd, ‖mollify ε Dg x - Dg x‖ ^ 2) +
          2 * ∫ x : Rd, ‖mollify ε h x - h x‖ ^ 2 := by
        rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
          integral_const_mul]

lemma integral_norm_sq_le_of_eLpNorm_le {f : Rd → ℂ} (hf : MemLp f 2 volume) {r : ℝ}
    (hr : 0 ≤ r) (h : eLpNorm f 2 volume ≤ ENNReal.ofReal r) :
    (∫ z : Rd, ‖f z‖ ^ 2) ≤ r ^ 2 := by
  have h1 : (∫ z : Rd, ‖f z‖ ^ 2) = (eLpNorm f 2 volume).toReal ^ 2 := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    have hnn : 0 ≤ ∫ z : Rd, ‖f z‖ ^ (2 : ℝ) :=
      integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
    simp only [ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hnn]
    norm_num
  rw [h1]
  have htoReal : (eLpNorm f 2 volume).toReal ≤ r := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal hr] at this
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2

/-- **Friedrichs' lemma.** For `a ∈ C¹` bounded with `‖Da‖ ≤ K` and `s ∈ L²(ℝᵈ)`,
`T_ε s → -(∂_e a) s` in `L²` as `ε → 0⁺`, where `T_ε s = a ∂_e(J_ε s) - ∂_e J_ε(a s)`. -/
theorem tendsto_friedrichsComm {a : Rd → ℝ} {A : ℝ} {K : ℝ≥0} (ha : ContDiff ℝ 1 a)
    (hA : ∀ x, |a x| ≤ A) (hK : ∀ x, ‖fderiv ℝ a x‖₊ ≤ K) (e : Rd) {s : Rd → ℂ}
    (hs : MemLp s 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x : Rd, ‖friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hLip : LipschitzWith K a :=
    lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable one_ne_zero) hK
  have hDa : Continuous fun x ↦ fderiv ℝ a x e :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDaB : ∀ x, ‖(fderiv ℝ a x e : ℂ)‖ ≤ K * ‖e‖ := fun x ↦ by
    rw [Complex.norm_real]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hK x) (norm_nonneg _))
  set C : ℝ := 3 * ((K : ℝ) * friedConst d e) ^ 2 + 3 * ((K : ℝ) * ‖e‖) ^ 2 + 1
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η : ℝ := Real.sqrt (δ / (4 * C))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hgc, hg, hsg⟩ := hs.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) hη
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hgL : MemLp g 2 volume := hg1.continuous.memLp_of_hasCompactSupport hgc
  have hsgL : MemLp (fun x ↦ s x - g x) 2 volume := hs.sub hgL
  have hsg2 : (∫ x : Rd, ‖s x - g x‖ ^ 2) ≤ δ / (4 * C) := by
    have := integral_norm_sq_le_of_eLpNorm_le hsgL hη.le hsg
    rwa [Real.sq_sqrt (by positivity)] at this
  have hlim := tendsto_friedrichsComm_of_contDiff ha hA e hg1 hgc
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x : Rd, ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2) < δ / 6 :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hεg (hε : 0 < ε)
  have hsL := hs.locallyIntegrable (by norm_num)
  have hgLI := hgL.locallyIntegrable (by norm_num)
  obtain ⟨hT1, hT1b⟩ := friedrichsComm_L2_bound hε hLip e hsgL
  have hDag : MemLp (fun x ↦ (fderiv ℝ a x e : ℂ) * g x) 2 volume :=
    ((Complex.continuous_ofReal.comp hDa).mul hg1.continuous).memLp_of_hasCompactSupport
      hgc.mul_left
  have hT2 : MemLp (fun x ↦ friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x) 2 volume :=
    (friedrichsComm_L2_bound hε hLip e hgL).1.add hDag
  have hpt : ∀ x, ‖friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x‖ ^ 2 ≤
      3 * ‖friedrichsComm ε a e (fun y ↦ s y - g y) x‖ ^ 2 +
      3 * ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2 +
      3 * (((K : ℝ) * ‖e‖) ^ 2 * ‖s x - g x‖ ^ 2) := by
    intro x
    have hsplit : friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x =
        friedrichsComm ε a e (fun y ↦ s y - g y) x +
          (friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x) +
          (fderiv ℝ a x e : ℂ) * (s x - g x) := by
      rw [friedrichsComm_sub hε hLip.continuous e hsL hgLI]; ring
    rw [hsplit]
    refine (norm_add3_sq_le _ _ _).trans ?_
    have h3 : ‖(fderiv ℝ a x e : ℂ) * (s x - g x)‖ ^ 2 ≤
        ((K : ℝ) * ‖e‖) ^ 2 * ‖s x - g x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      gcongr
      exact hDaB x
    linarith
  have hI1 := hT1.norm.integrable_sq
  have hI2 := hT2.norm.integrable_sq
  have hI3 := hsgL.norm.integrable_sq
  have hbound : (∫ x : Rd, ‖friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x‖ ^ 2) ≤
      3 * (∫ x : Rd, ‖friedrichsComm ε a e (fun y ↦ s y - g y) x‖ ^ 2) +
      3 * (∫ x : Rd, ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2) +
      3 * (((K : ℝ) * ‖e‖) ^ 2 * ∫ x : Rd, ‖s x - g x‖ ^ 2) := by
    have hJ1 : Integrable (fun x : Rd ↦
        3 * ‖friedrichsComm ε a e (fun y ↦ s y - g y) x‖ ^ 2) volume := hI1.const_mul 3
    have hJ2 : Integrable (fun x : Rd ↦
        3 * ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2) volume :=
      hI2.const_mul 3
    have hJ3 : Integrable (fun x : Rd ↦
        3 * (((K : ℝ) * ‖e‖) ^ 2 * ‖s x - g x‖ ^ 2)) volume := (hI3.const_mul _).const_mul 3
    have hJ12 : Integrable (fun x : Rd ↦
        3 * ‖friedrichsComm ε a e (fun y ↦ s y - g y) x‖ ^ 2 +
          3 * ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2) volume := hJ1.add hJ2
    have hJ : Integrable (fun x : Rd ↦
        3 * ‖friedrichsComm ε a e (fun y ↦ s y - g y) x‖ ^ 2 +
          3 * ‖friedrichsComm ε a e g x + (fderiv ℝ a x e : ℂ) * g x‖ ^ 2 +
          3 * (((K : ℝ) * ‖e‖) ^ 2 * ‖s x - g x‖ ^ 2)) volume := hJ12.add hJ3
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hJ (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_add hJ12 hJ3, integral_add hJ1 hJ2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hnn : 0 ≤ ∫ x : Rd, ‖friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hS0 : 0 ≤ ∫ x : Rd, ‖s x - g x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hCη : C * (δ / (4 * C)) = δ / 4 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have key : 3 * ((K : ℝ) * friedConst d e) ^ 2 * (∫ x : Rd, ‖s x - g x‖ ^ 2) +
      3 * (((K : ℝ) * ‖e‖) ^ 2 * ∫ x : Rd, ‖s x - g x‖ ^ 2) ≤ δ / 4 := by
    have hle : (3 * ((K : ℝ) * friedConst d e) ^ 2 + 3 * ((K : ℝ) * ‖e‖) ^ 2) *
        (∫ x : Rd, ‖s x - g x‖ ^ 2) ≤ C * (δ / (4 * C)) :=
      mul_le_mul (by linarith) hsg2 hS0 hC.le
    nlinarith
  nlinarith

end MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
