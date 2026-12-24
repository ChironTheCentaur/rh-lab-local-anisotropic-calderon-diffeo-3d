/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierGaugeDefect3D
public import MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D

/-!
# The Fourier gauge defect is controlled by complex probe pairs (`AH79B` rung 5)

For symmetric `T ∈ ℂ^{3×3}` and `ξ ≠ 0`, the part `M = T - G_ξ w`, `w = Tξ/|ξ|²`, that is not of the
gauge form satisfies `Mξ = 0`, and on the null vectors `ζ_{1,2} = ±η - πiξ` (`η ⊥ ξ`, `|η| = π|ξ|`)
`ζ₁ᵀ T ζ₂ = -ηᵀ M η` (`sum_probe_eq`). By polarization a bound
`|ηᵀ M η| ≤ π²|ξ|² m` for all such `η` gives `|Mᵢⱼ| ≤ m` (`norm_gdef_le`).

`enorm_pair_sub_le` is the perturbative estimate: if the exact pairing with the perturbed gradients
`ζ(1+ψ) + ∇ψ - h(1+ψ)` vanishes and `ψ, ∇ψ` are lattice series with small coefficient majorants,
then `ζ₁ᵀ F̂(ξ) ζ₂` is bounded by majorants of `F`, `F h` and `F h h`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ENNReal FourierTransform

namespace MathlibExt.Analysis.Scattering.DefectFromProbes3D

open MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
open MathlibExt.Analysis.Scattering.ShiftedUnitExpansion3D
open MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D
open MathlibExt.Analysis.Scattering.FourierGaugePotential3D
open MathlibExt.Analysis.Scattering.FourierGaugeDefect3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-! ## Algebra -/

/-- `Tξ/|ξ|²`. -/
def gw (T : Fin 3 → Fin 3 → ℂ) (ξ : R3) (k : Fin 3) : ℂ :=
  (∑ j : Fin 3, T k j * (ξ j : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)

/-- `T - G_ξ w`. -/
def gdef (T : Fin 3 → Fin 3 → ℂ) (ξ : R3) (i j : Fin 3) : ℂ := T i j - gaugeSym ξ (gw T ξ) i j

theorem defect_eq_gdef (S : Fin 3 → Fin 3 → R3 → ℂ) (i j : Fin 3) (ξ : R3) :
    defect S i j ξ = gdef (fun a b => 𝓕 (S a b) ξ) ξ i j := rfl

/-- `uᵀ M v` for real vectors. -/
def bil (M : Fin 3 → Fin 3 → ℂ) (u v : R3) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, M a b * (u a : ℂ) * (v b : ℂ)

theorem gaugeSym_symm (ξ : R3) (w : Fin 3 → ℂ) (i j : Fin 3) :
    gaugeSym ξ w i j = gaugeSym ξ w j i := by
  unfold gaugeSym
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]; ring

theorem gdef_symm {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) (ξ : R3) (i j : Fin 3) :
    gdef T ξ i j = gdef T ξ j i := by
  rw [gdef, gdef, hT i j, gaugeSym_symm]

theorem sum_gdef_mul (T : Fin 3 → Fin 3 → ℂ) {ξ : R3} (hξ : ξ ≠ 0) (k : Fin 3) :
    ∑ j : Fin 3, gdef T ξ k j * (ξ j : ℂ) = 0 := by
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  simp only [gdef, sub_mul, Finset.sum_sub_distrib, sum_gaugeSym_mul, gw]
  field_simp
  simp

/-- **The probe identity.** -/
theorem sum_probe_eq {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) {ξ η : R3} (hξ : ξ ≠ 0)
    (horth : ⟪ξ, η⟫_ℝ = 0) (hη : ‖η‖ = π * ‖ξ‖) :
    ∑ a : Fin 3, ∑ b : Fin 3, T a b * ((η a : ℂ) + ((-(π * ξ a) : ℝ) : ℂ) * Complex.I) *
      (((-η b : ℝ) : ℂ) + ((-(π * ξ b) : ℝ) : ℂ) * Complex.I) = -bil (gdef T ξ) η η := by
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have ho : ((ξ 0 : ℂ) * η 0 + ξ 1 * η 1 + ξ 2 * η 2) = 0 := by
    have h : ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2 = 0 := by
      rw [← horth, PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    exact_mod_cast h
  have hq : ((η 0 : ℂ) ^ 2 + η 1 ^ 2 + η 2 ^ 2) = π ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h : η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 = π ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← mul_pow, ← hη, norm_sq_eq_sum, Fin.sum_univ_three]
    exact_mod_cast h
  have hw : ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (∑ m : Fin 3, (ξ m : ℂ) * gw T ξ m) =
      ∑ m : Fin 3, (ξ m : ℂ) * ∑ j : Fin 3, T m j * (ξ j : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [gw]; field_simp
  set w := gw T ξ with hwdef
  set P := ∑ m : Fin 3, (ξ m : ℂ) * w m with hP
  have h1 : bil (fun i j => gaugeSym ξ w i j) η η =
      2 * (ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2) * (w 0 * η 0 + w 1 * η 1 + w 2 * η 2) -
        (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) * P := by
    simp only [bil, gaugeSym, ← hP, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring
  have h2 : bil (gdef T ξ) η η = bil T η η - bil (fun i j => gaugeSym ξ w i j) η η := by
    simp only [bil, gdef, sub_mul, Finset.sum_sub_distrib, hwdef]
  rw [h2, h1, ho, hq, mul_assoc ((π : ℂ) ^ 2), hw]
  simp only [bil, Fin.sum_univ_three, hT 1 0, hT 2 0, hT 2 1]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Polarization.** -/
theorem norm_gdef_le {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) {ξ : R3} (hξ : ξ ≠ 0)
    {m : ℝ} (hm : ∀ η : R3, ⟪ξ, η⟫_ℝ = 0 → ‖η‖ = π * ‖ξ‖ →
      ‖bil (gdef T ξ) η η‖ ≤ (π * ‖ξ‖) ^ 2 * m) (i j : Fin 3) : ‖gdef T ξ i j‖ ≤ m := by
  set M := gdef T ξ with hM
  have hMs : ∀ a b, M a b = M b a := gdef_symm hT ξ
  have hMξ : ∀ k, ∑ b, M k b * (ξ b : ℂ) = 0 := sum_gdef_mul T hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hs : ∀ u : R3, ⟪ξ, u⟫_ℝ = 0 → ‖bil M u u‖ ≤ ‖u‖ ^ 2 * m := fun u hu => by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [bil]
    have hup : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set c := π * ‖ξ‖ / ‖u‖ with hc
    have hcp : 0 < c := by positivity
    have h := hm (c • u) (by rw [inner_smul_right, hu, mul_zero]) (by
      rw [norm_smul, Real.norm_of_nonneg hcp.le, hc]; field_simp)
    have hb : bil M (c • u) (c • u) = ((c ^ 2 : ℝ) : ℂ) * bil M u u := by
      simp only [bil, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
    rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    have e : (π * ‖ξ‖) ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by rw [hc]; field_simp
    rw [e, mul_assoc] at h
    exact le_of_mul_le_mul_left h (by positivity)
  set e : Fin 3 → R3 := fun k => EuclideanSpace.single k 1
  set p : Fin 3 → R3 := fun k => e k - (ξ k / ‖ξ‖ ^ 2) • ξ with hp
  have hξe : ∀ k, ⟪ξ, e k⟫_ℝ = ξ k := fun k => by
    simp [e, EuclideanSpace.inner_single_right]
  have hpo : ∀ k, ⟪ξ, p k⟫_ℝ = 0 := fun k => by
    simp only [hp, inner_sub_right, hξe, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hpn : ∀ k, ‖p k‖ ^ 2 ≤ 1 := fun k => by
    have h : ‖e k‖ ^ 2 = ‖p k‖ ^ 2 + ‖(ξ k / ‖ξ‖ ^ 2) • ξ‖ ^ 2 := by
      have hek : e k = p k + (ξ k / ‖ξ‖ ^ 2) • ξ := by simp [hp]
      rw [hek, norm_add_sq_real, inner_smul_right, real_inner_comm, hpo]; ring
    have h1 : ‖e k‖ = 1 := by simp [e]
    rw [h1] at h
    nlinarith [sq_nonneg ‖(ξ k / ‖ξ‖ ^ 2) • ξ‖]
  have hsub : ∀ u v : R3, ∀ s t : ℝ, bil M (u - s • ξ) (v - t • ξ) = bil M u v := by
    intro u v s t
    have h0 := hMξ 0
    have h1 := hMξ 1
    have h2 := hMξ 2
    simp only [Fin.sum_univ_three, hMs 1 0, hMs 2 0, hMs 2 1] at h0 h1 h2
    simp only [bil, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      hMs 1 0, hMs 2 0, hMs 2 1]
    push_cast
    linear_combination (-(t : ℂ) * u 0 - s * (v 0 - t * ξ 0)) * h0 +
      (-(t : ℂ) * u 1 - s * (v 1 - t * ξ 1)) * h1 + (-(t : ℂ) * u 2 - s * (v 2 - t * ξ 2)) * h2
  have hMp : M i j = bil M (p i) (p j) := by
    rw [hp]; simp only [hsub]
    fin_cases i <;> fin_cases j <;> simp [bil, e, PiLp.single_apply, Fin.sum_univ_three]
  have hpol : bil M (p i) (p j) =
      (bil M (p i + p j) (p i + p j) - bil M (p i - p j) (p i - p j)) / 4 := by
    simp only [bil, PiLp.sub_apply, PiLp.add_apply, Fin.sum_univ_three, hMs 1 0, hMs 2 0, hMs 2 1]
    push_cast; ring
  have hm0 : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have hsum : ∀ k, ‖p k‖ = 0 := fun k => by
      by_contra hk
      have := (norm_nonneg _).trans (hs (p k) (hpo k))
      nlinarith [sq_pos_of_ne_zero hk]
    -- `p k = 0` for all `k` forces every coordinate vector to be parallel to `ξ`
    have hx : ∀ k l, e k l = ξ k / ‖ξ‖ ^ 2 * ξ l := fun k l => by
      have := congrArg (fun v : R3 => v l) (sub_eq_zero.1 (norm_eq_zero.1 (hsum k)))
      simpa using this
    have h00 := hx 0 0
    have h01 := hx 0 1
    have h11 := hx 1 1
    simp only [e, PiLp.single_apply, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide] at *
    have : ξ 0 / ‖ξ‖ ^ 2 ≠ 0 := fun h => by rw [h] at h00; norm_num at h00
    have h1 : ξ 1 = 0 := (mul_eq_zero.1 h01.symm).resolve_left this
    rw [h1] at h11; norm_num at h11
  have a1 := hs (p i + p j) (by rw [inner_add_right, hpo, hpo, add_zero])
  have a2 := hs (p i - p j) (by rw [inner_sub_right, hpo, hpo, sub_zero])
  have hpar := parallelogram_law_with_norm ℝ (p i) (p j)
  rw [hMp, hpol, norm_div]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans ?_)
  have e1 : ‖p i + p j‖ ^ 2 + ‖p i - p j‖ ^ 2 ≤ 4 := by
    nlinarith [hpn i, hpn j]
  nlinarith

/-! ## One entry of the perturbed pairing -/

/-- `e^{-2πi x·ξ}`. -/
def osc (ξ x : R3) : ℂ := Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

/-- The unperturbed majorant plus `D`. -/
def one_add (D : K3 → ℝ) (k : K3) : ℝ := (Pi.single 0 1 : K3 → ℝ) k + D k

section Pair

variable {θ : ℝ} {Ω : Set R3} {D : K3 → ℝ}

theorem single_nonneg (k : K3) : 0 ≤ (Pi.single 0 1 : K3 → ℝ) k := by
  by_cases h : k = 0
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem one_add_nonneg (hD : ∀ k, 0 ≤ D k) (k : K3) : 0 ≤ one_add D k :=
  add_nonneg (single_nonneg k) (hD k)

theorem summable_one_add (hDs : Summable D) : Summable (one_add D) :=
  (hasSum_pi_single (0 : K3) (1 : ℝ)).summable.add hDs

/-- Integrability of `f E p q`. -/
theorem integrable_mul_ser {P Q : K3 → ℝ} {p q : R3 → ℂ} (hpc : Continuous p) (hqc : Continuous q)
    (hP : Summable P) (hQ : Summable Q) (hp : IsSer θ Ω P p) (hq : IsSer θ Ω Q q)
    {f : R3 → ℂ} (hf : Integrable f) (hf0 : ∀ x ∉ Ω, f x = 0) (ξ : R3) :
    Integrable fun x => f x * osc ξ x * (p x * q x) := by
  have hbd : ∀ {P : K3 → ℝ} {p : R3 → ℂ}, Summable P → IsSer θ Ω P p → ∀ x ∈ Ω,
      ‖p x‖ ≤ ∑' k, P k := by
    rintro P p hP ⟨a, ha, hs⟩ x hx
    rw [← (hs x hx).tsum_eq]
    refine tsum_of_norm_bounded hP.hasSum fun k => ?_
    rw [norm_mul, norm_ex, mul_one]; exact ha k
  have hoc : Continuous (osc ξ) := by unfold osc; fun_prop
  refine Integrable.mono' (hf.norm.mul_const ((∑' k, P k) * ∑' k, Q k))
    ((hf.1.mul hoc.aestronglyMeasurable).mul (hpc.mul hqc).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · have ho : ‖osc ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, norm_mul, ho, mul_one]
    have h1 := hbd hP hp x hx
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (hbd hQ hq x hx) (norm_nonneg _)
      ((norm_nonneg _).trans h1)) (norm_nonneg _)
  · simp [hf0 x hx]

/-- Scaling of the majorant. -/
theorem maj_scale (B : K3 → ℝ) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (f : R3 → ℂ) (ξ : R3) :
    maj θ (fun k => c * B k) (fun k => c' * B k) f ξ = ENNReal.ofReal (c * c') * maj θ B B f ξ := by
  rw [maj, maj, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← mul_assoc (ENNReal.ofReal (c * c')), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- **One entry of the perturbed pairing.** With `p = 1 + ψ`,
`∫ f e^{-2πix·ξ} (z₁p₁ + d₁ - h p₁)(z₂p₂ + d₂ - k p₂)` differs from `z₁ z₂ 𝓕 f(ξ)` by majorants that
are small with `ε`, `h` and `k`. -/
theorem enorm_pair_sub_le (hD : ∀ k, 0 ≤ D k) (hDs : Summable D) {ε N : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) {z₁ z₂ : ℂ} (h1 : ‖z₁‖ + 1 ≤ N) (h2 : ‖z₂‖ + 1 ≤ N) {ψ₁ ψ₂ d₁ d₂ : R3 → ℂ}
    (cψ₁ : Continuous ψ₁) (cψ₂ : Continuous ψ₂) (cd₁ : Continuous d₁) (cd₂ : Continuous d₂)
    (sψ₁ : IsSer θ Ω (fun k => ε * D k) ψ₁) (sψ₂ : IsSer θ Ω (fun k => ε * D k) ψ₂)
    (sd₁ : IsSer θ Ω (fun k => ε * D k) d₁) (sd₂ : IsSer θ Ω (fun k => ε * D k) d₂)
    {f h k : R3 → ℂ} (hf : Integrable f) (hfh : Integrable fun x => f x * h x)
    (hfk : Integrable fun x => f x * k x) (hfhk : Integrable fun x => f x * h x * k x)
    (hf0 : ∀ x ∉ Ω, f x = 0) (ξ : R3) :
    Integrable (fun x => f x * osc ξ x * ((z₁ * (1 + ψ₁ x) + d₁ x - h x * (1 + ψ₁ x)) *
        (z₂ * (1 + ψ₂ x) + d₂ x - k x * (1 + ψ₂ x)))) ∧
    ‖(∫ x, f x * osc ξ x * ((z₁ * (1 + ψ₁ x) + d₁ x - h x * (1 + ψ₁ x)) *
        (z₂ * (1 + ψ₂ x) + d₂ x - k x * (1 + ψ₂ x)))) - z₁ * z₂ * 𝓕 f ξ‖ₑ ≤
      ENNReal.ofReal (N ^ 2) * (ENNReal.ofReal (2 * ε) * maj θ (one_add D) (one_add D) f ξ +
        maj θ (one_add D) (one_add D) (fun x => f x * h x) ξ +
        maj θ (one_add D) (one_add D) (fun x => f x * k x) ξ +
        maj θ (one_add D) (one_add D) (fun x => f x * h x * k x) ξ) := by
  set B := one_add D with hB
  have hN1 : 1 ≤ N := by linarith [norm_nonneg z₁]
  have hN0 : 0 ≤ N := by linarith
  have hB0 : ∀ k, 0 ≤ B k := one_add_nonneg hD
  have hBs : Summable B := summable_one_add hDs
  have hDB : ∀ k, D k ≤ B k := fun k => by
    have := single_nonneg k; simp only [hB, one_add]; linarith
  have hδB : ∀ k, (Pi.single 0 1 : K3 → ℝ) k ≤ B k := fun k => by
    have := hD k; simp only [hB, one_add]; linarith
  have hNs : ∀ c : ℝ, Summable fun k => c * B k := fun c => hBs.mul_left c
  -- the series used below
  have sp : ∀ {ψ : R3 → ℂ}, IsSer θ Ω (fun k => ε * D k) ψ →
      IsSer θ Ω (fun k => 1 * B k) fun x => 1 + ψ x := fun hs =>
    ((isSer_one θ Ω).add hs).mono fun k => by
      have := mul_le_of_le_one_left (hD k) hε1
      simp only [hB, one_add]; linarith
  have sE : ∀ {z : ℂ} {ψ d : R3 → ℂ}, ‖z‖ + 1 ≤ N → IsSer θ Ω (fun k => ε * D k) ψ →
      IsSer θ Ω (fun k => ε * D k) d → IsSer θ Ω (fun k => (ε * N) * B k) fun x => z * ψ x + d x :=
    fun {z _ _} hz hs hd => ((hs.const_mul z).add hd).mono fun k => by
      calc ‖z‖ * (ε * D k) + ε * D k = (‖z‖ + 1) * (ε * D k) := by ring
        _ ≤ N * (ε * B k) := mul_le_mul hz (mul_le_mul_of_nonneg_left (hDB k) hε)
            (mul_nonneg hε (hD k)) hN0
        _ = _ := by ring
  have sz : ∀ {z : ℂ}, ‖z‖ + 1 ≤ N → IsSer θ Ω (fun k => N * B k) fun _ => z := fun {z} hz => by
    have := (isSer_one θ Ω).const_mul z
    simp only [mul_one] at this
    exact this.mono fun k => mul_le_mul (by linarith) (hδB k) (single_nonneg k) hN0
  have sA : ∀ {z : ℂ} {ψ d : R3 → ℂ}, ‖z‖ + 1 ≤ N → IsSer θ Ω (fun k => ε * D k) ψ →
      IsSer θ Ω (fun k => ε * D k) d →
      IsSer θ Ω (fun k => N * B k) fun x => z * (1 + ψ x) + d x := fun {z ψ d} hz hs hd => by
    obtain ⟨a, ha, hsa⟩ := (((isSer_one θ Ω).add hs).const_mul z).add hd
    refine ⟨a, fun k => (ha k).trans ?_, hsa⟩
    have t1 : (Pi.single 0 1 : K3 → ℝ) k + ε * D k ≤ B k := by
      have := mul_le_of_le_one_left (hD k) hε1
      simp only [hB, one_add]; linarith
    have t2 : ε * D k ≤ B k := by linarith [single_nonneg k]
    calc ‖z‖ * ((Pi.single 0 1 : K3 → ℝ) k + ε * D k) + ε * D k ≤ ‖z‖ * B k + B k :=
          add_le_add (mul_le_mul_of_nonneg_left t1 (norm_nonneg _)) t2
      _ = (‖z‖ + 1) * B k := by ring
      _ ≤ N * B k := mul_le_mul_of_nonneg_right hz (hB0 k)
  -- the six pieces
  have key : ∀ {c c' : ℝ} {p q g : R3 → ℂ}, 0 ≤ c → 0 ≤ c' → Continuous p → Continuous q →
      IsSer θ Ω (fun k => c * B k) p → IsSer θ Ω (fun k => c' * B k) q → Integrable g →
      (∀ x ∉ Ω, g x = 0) → Integrable (fun x => g x * osc ξ x * (p x * q x)) ∧
        ‖∫ x, g x * osc ξ x * (p x * q x)‖ₑ ≤ ENNReal.ofReal (c * c') * maj θ B B g ξ :=
    fun hc hc' cp cq hp hq hg hg0 =>
      ⟨integrable_mul_ser cp cq (hNs _) (hNs _) hp hq hg hg0 ξ,
        (enorm_integral_mul_le_maj (hNs _) (hNs _) hp hq hg hg0 ξ).trans
          (le_of_eq (maj_scale B hc hc' _ ξ))⟩
  have cA : ∀ {z : ℂ} {ψ d : R3 → ℂ}, Continuous ψ → Continuous d →
      Continuous fun x => z * (1 + ψ x) + d x := fun a b =>
    (continuous_const.mul (continuous_const.add a)).add b
  have cE : ∀ {z : ℂ} {ψ d : R3 → ℂ}, Continuous ψ → Continuous d →
      Continuous fun x => z * ψ x + d x := fun a b => (continuous_const.mul a).add b
  have c1 : ∀ {ψ : R3 → ℂ}, Continuous ψ → Continuous fun x => 1 + ψ x := fun a =>
    continuous_const.add a
  have hz0 : ∀ {g : R3 → ℂ}, ∀ x ∉ Ω, f x * g x = 0 := fun {g} x hx => by rw [hf0 x hx, zero_mul]
  have hεN : 0 ≤ ε * N := mul_nonneg hε hN0
  obtain ⟨i1, b1⟩ := key hεN hN0 (cE cψ₁ cd₁) (cA cψ₂ cd₂) (sE h1 sψ₁ sd₁) (sA h2 sψ₂ sd₂) hf hf0
  obtain ⟨i2, b2⟩ := key hN0 hεN continuous_const (cE cψ₂ cd₂) (sz h1) (sE h2 sψ₂ sd₂) hf hf0
  obtain ⟨i3, b3⟩ := key zero_le_one hN0 (c1 cψ₁) (cA cψ₂ cd₂) (sp sψ₁)
    (sA h2 sψ₂ sd₂) hfh hz0
  obtain ⟨i4, b4⟩ := key hN0 zero_le_one (cA cψ₁ cd₁) (c1 cψ₂) (sA h1 sψ₁ sd₁)
    (sp sψ₂) hfk hz0
  obtain ⟨i5, b5⟩ := key zero_le_one zero_le_one (c1 cψ₁)
    (c1 cψ₂) (sp sψ₁) (sp sψ₂) hfhk
    (fun x hx => by rw [hf0 x hx, zero_mul, zero_mul])
  obtain ⟨i0, -⟩ := key hN0 hN0 continuous_const continuous_const (sz h1) (sz h2) hf hf0
  set g₁ : R3 → ℂ := fun x => f x * osc ξ x * ((z₁ * ψ₁ x + d₁ x) * (z₂ * (1 + ψ₂ x) + d₂ x))
    with hg₁
  set g₂ : R3 → ℂ := fun x => f x * osc ξ x * (z₁ * (z₂ * ψ₂ x + d₂ x)) with hg₂
  set g₃ : R3 → ℂ := fun x => f x * h x * osc ξ x * ((1 + ψ₁ x) * (z₂ * (1 + ψ₂ x) + d₂ x))
    with hg₃
  set g₄ : R3 → ℂ := fun x => f x * k x * osc ξ x * ((z₁ * (1 + ψ₁ x) + d₁ x) * (1 + ψ₂ x))
    with hg₄
  set g₅ : R3 → ℂ := fun x => f x * h x * k x * osc ξ x * ((1 + ψ₁ x) * (1 + ψ₂ x)) with hg₅
  have hsplit : (fun x => f x * osc ξ x * ((z₁ * (1 + ψ₁ x) + d₁ x - h x * (1 + ψ₁ x)) *
        (z₂ * (1 + ψ₂ x) + d₂ x - k x * (1 + ψ₂ x)))) = fun x =>
      f x * osc ξ x * (z₁ * z₂) + (g₁ x + g₂ x - g₃ x - g₄ x + g₅ x) := by
    funext x; simp only [hg₁, hg₂, hg₃, hg₄, hg₅]; ring
  have h0 : ∫ x, f x * osc ξ x * (z₁ * z₂) = z₁ * z₂ * 𝓕 f ξ := by
    rw [integral_mul_const, mul_comm, Real.fourier_eq']
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [osc, mul_comm])
  have i12 : Integrable fun x => g₁ x + g₂ x := i1.add i2
  have i123 : Integrable fun x => g₁ x + g₂ x - g₃ x := i12.sub i3
  have i1234 : Integrable fun x => g₁ x + g₂ x - g₃ x - g₄ x := i123.sub i4
  have iall : Integrable fun x => g₁ x + g₂ x - g₃ x - g₄ x + g₅ x := i1234.add i5
  rw [hsplit]
  refine ⟨i0.add iall, ?_⟩
  rw [integral_add i0 iall, h0, add_sub_cancel_left, integral_add i1234 i5, integral_sub i123 i4,
    integral_sub i12 i3, integral_add i1 i2]
  have hNN : ∀ {c : ℝ}, c ≤ N ^ 2 → ENNReal.ofReal c ≤ ENNReal.ofReal (N ^ 2) :=
    fun h => ENNReal.ofReal_le_ofReal h
  refine (eNorm_add_le _ _).trans ((add_le_add (eNorm_sub_le.trans (add_le_add
    (eNorm_sub_le.trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4))
    b5).trans ?_)
  rw [mul_add, mul_add, mul_add, ← mul_assoc (ENNReal.ofReal (N ^ 2)),
    ← ENNReal.ofReal_mul (by positivity), ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (add_le_add (add_le_add (le_of_eq ?_) ?_) ?_) ?_
  · congr 2; ring
  · exact mul_le_mul_left (hNN (by nlinarith)) _
  · exact mul_le_mul_left (hNN (by nlinarith)) _
  · exact mul_le_mul_left (hNN (by nlinarith)) _

end Pair

end MathlibExt.Analysis.Scattering.DefectFromProbes3D
