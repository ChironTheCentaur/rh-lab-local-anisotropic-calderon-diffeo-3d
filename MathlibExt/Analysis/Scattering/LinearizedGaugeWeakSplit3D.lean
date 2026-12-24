/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

/-!
# Weak existence of the gauge/solenoidal splitting (`AH79B` rung 2d)

`LinearizedGaugeSolenoidalSplit3D` proved that the splitting `H = S + H_V` (`S` gauge-solenoidal,
`H_V = gaugeDir V A₀` a gauge direction) is unique and reduces "kernel = gauge" to solenoidal
injectivity, with **existence** left as the hypothesis `HasGaugeSolenoidalSplit` (which asks for a
`C²` compactly supported `V`). This file proves existence in **weak form**, with the potential part
in `L²` and, at `A₀ = 1`, given by an `H¹₀` field.

All `L²` spaces are over the cube `Q_L` (`μBox3 L`), with matrices stored in
`E9 = EuclideanSpace ℝ (Fin 3 × Fin 3)` so that the inner product is the Frobenius pairing `frob`.

## Main results

* `exists_weak_gaugeSolenoidal_split` (**any** `C¹` background `A₀`): every `H` with
  `H ∈ L²(Q_L)` splits as `H = S + G`, where `G` lies in the `L²(Q_L)`-closure `gaugeClosure L A₀`
  of the gauge directions `H_V` (`V` a `C²` field with compact support in the open cube) and `S` is
  gauge-solenoidal in the sense of `IsGaugeSolenoidal` (orthogonal to every such `H_V`). This is the
  Hilbert projection theorem; no coercivity is needed for this form.
* `integral_frob_gaugeDir_one` (**coercivity identity at `A₀ = 1`**): for a gauge field `V`,
  `∫ |H_V|² = 2 ∫ |DV|² + ∫ (div V)²`, where at `A₀ = 1`, `H_V = DV + DVᵀ - (div V) 1`. The cross
  term `∫ DV : DVᵀ = ∫ (div V)²` is two integrations by parts plus symmetry of second derivatives.
* `two_mul_norm_sq_le_norm_symTrL2_sq`: the identity extends to the closure `h10Jac L` of the
  Jacobians `DV` in `L²(Q_L)`, that is to the weak Jacobians of `H¹₀(Q_L; ℝ³)` fields, with
  `H¹₀` **defined** as the closure of the smooth compactly supported fields (so no separate density
  theorem is needed): `2 ‖D‖² ≤ ‖Φ D‖²`, `Φ D = D + Dᵀ - (tr D) 1`.
* `gaugeClosure_one_le_map_h10Jac` (**closed range at `A₀ = 1`**): the `L²`-closure of the gauge
  directions is exactly `Φ (h10Jac L)`.
* `exists_weak_gaugeSolenoidal_split_one` (**weak split with an `H¹₀` potential at `A₀ = 1`**):
  `H = S + Φ D` with `D ∈ h10Jac L` the weak Jacobian of an `H¹₀` field and `S` gauge-solenoidal,
  with the energy bound `√2 ‖D‖ ≤ ‖Φ D‖ ≤ ‖H‖_{L²}`.

## Scope

* This does **not** discharge `HasGaugeSolenoidalSplit`, which asks for the potential `V` to be
  `C²` with compact support in the open cube. The weak potential is only `H¹₀`; upgrading it needs
  elliptic regularity of the system `δ_{A₀} H_V = δ_{A₀} H` (see the `AH79B` handoff).
* The `A₀ = 1` closed-range statement uses only the coercivity identity. For `A₀` close to `1` in
  `C¹` the zero-order term `-(V · ∇) A₀` needs a Poincaré inequality on `H¹₀(Q_L)`, not done here.
-/

set_option autoImplicit false

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D

open MeasureTheory Filter Topology Real Matrix
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

/-! ### Matrices as a Euclidean space -/

/-- `3 × 3` real matrices with the Frobenius inner product. -/
abbrev E9 : Type := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- A matrix as an element of `E9`. -/
def toE9 (A : M3) : E9 := WithLp.toLp 2 (fun p => A p.1 p.2)

/-- An element of `E9` as a matrix. -/
def ofE9 (v : E9) : M3 := Matrix.of fun i j => v (i, j)

@[simp] theorem toE9_apply (A : M3) (p : Fin 3 × Fin 3) : toE9 A p = A p.1 p.2 := rfl

@[simp] theorem ofE9_apply (v : E9) (i j : Fin 3) : ofE9 v i j = v (i, j) := rfl

theorem inner_toE9_left (A : M3) (v : E9) : ⟪toE9 A, v⟫_ℝ = frob A (ofE9 v) := by
  simp [PiLp.inner_apply, frob, Fintype.sum_prod_type, mul_comm]

theorem inner_toE9 (A B : M3) : ⟪toE9 A, toE9 B⟫_ℝ = frob A B := by
  rw [inner_toE9_left]
  rfl

theorem toE9_eq_sum (A : M3) :
    toE9 A = ∑ p : Fin 3 × Fin 3, A p.1 p.2 • EuclideanSpace.single p (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ).sum_repr (toE9 A)]
  simp

theorem norm_toE9_le {A : M3} {M : ℝ} (hA : ∀ i j, |A i j| ≤ M) : ‖toE9 A‖ ≤ 9 * M := by
  rw [toE9_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p : Fin 3 × Fin 3, ‖A p.1 p.2 • EuclideanSpace.single p (1 : ℝ)‖ ≤ M := fun p => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact hA p.1 p.2
  refine (Finset.sum_le_sum fun p _ => this p).trans ?_
  simp

/-- `L²(Q_L)` of matrix fields. -/
abbrev L2M (L : ℝ) : Type := Lp E9 2 (μBox3 L)

theorem aestronglyMeasurable_toE9 {L : ℝ} {f : R3 → M3}
    (hm : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => f x i j) (μBox3 L)) :
    AEStronglyMeasurable (fun x => toE9 (f x)) (μBox3 L) := by
  simp_rw [toE9_eq_sum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun p _ => (hm p.1 p.2).smul_const _

theorem memLp_toE9 {L M : ℝ} {f : R3 → M3}
    (hm : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => f x i j) (μBox3 L))
    (hb : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, |f x i j| ≤ M) :
    MemLp (fun x => toE9 (f x)) 2 (μBox3 L) :=
  MemLp.of_bound (aestronglyMeasurable_toE9 hm) (9 * M) (hb.mono fun _ hx => norm_toE9_le hx)

/-- An essentially bounded perturbation is in `L²(Q_L)`. -/
theorem memLp_toE9_of_bddSymmPert {L M : ℝ} {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) :
    MemLp (fun x => toE9 (H x)) 2 (μBox3 L) :=
  memLp_toE9 hH.1 (hH.2.mono fun _ hx => hx.2)

theorem memLp_toE9_gaugeDir {L : ℝ} {A₀ : AnisoMatR 3} {V : R3 → R3} {K : Set R3}
    (hF : IsGaugeField L V K) (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) :
    MemLp (fun x => toE9 (gaugeDir V A₀ x)) 2 (μBox3 L) := by
  obtain ⟨M, -, hM⟩ := hF.exists_gaugeDir_bound hA
  exact memLp_toE9 (fun i j => (hF.continuous_gaugeDir hA i j).aestronglyMeasurable)
    (Eventually.of_forall hM)

/-! ### Weak splitting for any `C¹` background -/

/-- The gauge directions of `C²` fields with compact support in the open cube, as elements of
`L²(Q_L)`. -/
def gaugeL2Set (L : ℝ) (A₀ : AnisoMatR 3) : Set (L2M L) :=
  {g | ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧
    (g : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (gaugeDir V A₀ x)}

/-- The `L²(Q_L)`-closure of the gauge directions (the weak potential parts). -/
def gaugeClosure (L : ℝ) (A₀ : AnisoMatR 3) : Submodule ℝ (L2M L) :=
  (Submodule.span ℝ (gaugeL2Set L A₀)).topologicalClosure

instance (L : ℝ) (A₀ : AnisoMatR 3) : CompleteSpace (gaugeClosure L A₀) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **Orthogonality to the closure gives gauge-solenoidality.** If `Z ⊥ gaugeClosure L A₀` and
`S = ofE9 ∘ Z` a.e. on `Q_L`, then `S` is gauge-solenoidal. -/
theorem isGaugeSolenoidal_of_mem_orthogonal {L : ℝ} {A₀ S : AnisoMatR 3} {Z : L2M L}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hZ : Z ∈ (gaugeClosure L A₀)ᗮ)
    (hS : ∀ᵐ x ∂(μBox3 L), S x = ofE9 (Z x)) : IsGaugeSolenoidal L A₀ S := by
  intro V K hF
  have hm := memLp_toE9_gaugeDir hF hA
  set g : L2M L := hm.toLp _
  have hgmem : g ∈ gaugeClosure L A₀ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V, K, hF, hm.coeFn_toLp⟩)
  have horth : ⟪g, Z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hgmem hZ
  rw [L2.inner_def] at horth
  have hae : (fun x => ⟪g x, Z x⟫_ℝ) =ᵐ[μBox3 L] fun x => frob (gaugeDir V A₀ x) (S x) := by
    filter_upwards [hm.coeFn_toLp, hS] with x hx hSx
    rw [hx, hSx, inner_toE9_left]
  have hon : IntegrableOn (fun x => frob (gaugeDir V A₀ x) (S x)) (boxSetND b3 L) :=
    (L2.integrable_inner g Z).congr hae
  have hzero : ∀ x, x ∉ boxSetND b3 L → frob (gaugeDir V A₀ x) (S x) = 0 := fun x hx => by
    have hxK : x ∉ K := fun hxK => hx (hF.subset_box hxK)
    simp [frob, hF.gaugeDir_of_not_mem hxK]
  refine ⟨hon.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_congr_ae hae]
  exact horth

/-- **Weak existence of the splitting (any `C¹` background).** Every `H ∈ L²(Q_L)` splits as
`H = S + G` with `G` in the `L²`-closure of the gauge directions and `S = H - G`
gauge-solenoidal. -/
theorem exists_weak_gaugeSolenoidal_split {L : ℝ} {A₀ H : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j))
    (hH : MemLp (fun x => toE9 (H x)) 2 (μBox3 L)) :
    ∃ G ∈ gaugeClosure L A₀, IsGaugeSolenoidal L A₀ (fun x => H x - ofE9 (G x)) := by
  obtain ⟨G, hG, Z, hZ, hsum⟩ := (gaugeClosure L A₀).exists_add_mem_mem_orthogonal (hH.toLp _)
  refine ⟨G, hG, isGaugeSolenoidal_of_mem_orthogonal hA hZ ?_⟩
  have h1 := hH.coeFn_toLp
  rw [hsum] at h1
  filter_upwards [h1, Lp.coeFn_add G Z] with x h1 h2
  have hx : toE9 (H x) = G x + Z x := by rw [← h1, h2]; rfl
  ext i j
  have := congrArg (fun v : E9 => v (i, j)) hx
  simp only [toE9_apply, PiLp.add_apply] at this
  simp only [Matrix.sub_apply, ofE9_apply]
  linarith

/-- The weak splitting for an essentially bounded `H` (the form used by the linearized data). -/
theorem exists_weak_gaugeSolenoidal_split_of_bdd {L M : ℝ} {A₀ H : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A₀ x i j)) (hH : IsBddSymmPert L M H) :
    ∃ G ∈ gaugeClosure L A₀, IsGaugeSolenoidal L A₀ (fun x => H x - ofE9 (G x)) :=
  exists_weak_gaugeSolenoidal_split hA (memLp_toE9_of_bddSymmPert hH)

/-! ### Integration by parts: `∫ ∂_u h₁ ∂_w h₂ = ∫ ∂_w h₁ ∂_u h₂` -/

theorem fderiv_fderiv_apply_const {h : R3 → ℝ} (hd : Differentiable ℝ (fderiv ℝ h)) (a b x : R3) :
    fderiv ℝ (fun y => fderiv ℝ h y a) x b = fderiv ℝ (fderiv ℝ h) x b a := by
  rw [fderiv_clm_apply (hd x) (differentiableAt_const a)]
  simp

theorem integral_fderiv_mul_fderiv_swap {h₁ h₂ : R3 → ℝ} (h1 : ContDiff ℝ 2 h₁)
    (h2 : ContDiff ℝ 2 h₂) (hc₂ : HasCompactSupport h₂)
    (u w : R3) :
    ∫ x, fderiv ℝ h₁ x u * fderiv ℝ h₂ x w = ∫ x, fderiv ℝ h₁ x w * fderiv ℝ h₂ x u := by
  have hD1 : ContDiff ℝ 1 (fderiv ℝ h₁) := h1.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ h₁) := hD1.differentiable (by norm_num)
  have hD2c : Continuous (fderiv ℝ h₂) := h2.continuous_fderiv (by norm_num)
  have key : ∀ a b : R3, ∫ x, fderiv ℝ h₁ x a * fderiv ℝ h₂ x b =
      - ∫ x, fderiv ℝ (fderiv ℝ h₁) x b a * h₂ x := by
    intro a b
    have hfa : ContDiff ℝ 1 (fun y => fderiv ℝ h₁ y a) := hD1.clm_apply contDiff_const
    have hfc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ h₁ y a) x b :=
      (hfa.continuous_fderiv (by norm_num)).clm_apply continuous_const
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun y => fderiv ℝ h₁ y a)
      (g := h₂) (v := b)]
    · simp only [fderiv_fderiv_apply_const hDd]
    · exact (hfc.mul h2.continuous).integrable_of_hasCompactSupport hc₂.mul_left
    · exact (hfa.continuous.mul (hD2c.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc₂.fderiv_apply (𝕜 := ℝ) b).mul_left
    · exact (hfa.continuous.mul h2.continuous).integrable_of_hasCompactSupport hc₂.mul_left
    · exact fun x _ => (hfa.differentiable (by norm_num)) x
    · exact fun x _ => (h2.differentiable (by norm_num)) x
  rw [key u w, key w u]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hsym := (h1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp only
  rw [hsym w u]

/-! ### The coercivity identity at `A₀ = 1` -/

/-- The trace-modified symmetric gradient `Φ D = D + Dᵀ - (tr D) 1`. -/
def symTr (D : M3) : M3 := D + Dᵀ - D.trace • (1 : M3)

theorem gaugeDir_one (V : R3 → R3) (y : R3) :
    gaugeDir V (fun _ => (1 : M3)) y = symTr (gaugeJac V y) := by
  ext i j
  simp [gaugeDir, symTr]

theorem frob_symTr_self (D : M3) :
    frob (symTr D) (symTr D) = 2 * frob D D + 2 * frob D Dᵀ - D.trace ^ 2 := by
  simp only [frob, symTr, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag, Matrix.one_apply]
  simp
  ring

theorem gaugeJac_apply_eq {V : R3 → R3} (hV : Differentiable ℝ V) (y : R3) (i j : Fin 3) :
    gaugeJac V y i j = fderiv ℝ (fun z => V z i) y (EuclideanSpace.single j 1) := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp y (hV y).hasFDerivAt).fderiv
  have he : (fun z => V z i) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ V := by
    funext z; simp
  rw [he, h]
  simp [gaugeJac, clmToMat]

section GaugeFieldLemmas

variable {L : ℝ} {V : R3 → R3} {K : Set R3}

theorem gaugeField_contDiff_comp (hF : IsGaugeField L V K) (i : Fin 3) :
    ContDiff ℝ 2 (fun z => V z i) := by
  have he : (fun z => V z i) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ V := by
    funext z; simp
  rw [he]
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hF.smooth

theorem gaugeField_hasCompactSupport_comp (hF : IsGaugeField L V K) (i : Fin 3) :
    HasCompactSupport (fun z => V z i) :=
  HasCompactSupport.intro hF.compact fun x hx => by simp [hF.vanish x hx]

theorem gaugeField_continuous_gaugeJac (hF : IsGaugeField L V K) (a b : Fin 3) :
    Continuous (fun y => gaugeJac V y a b) :=
  (contDiff_gaugeJac hF.smooth a b).continuous

theorem gaugeField_integrable_gaugeJac_mul (hF : IsGaugeField L V K) (a b c d : Fin 3) :
    Integrable (fun y => gaugeJac V y a b * gaugeJac V y c d) := by
  refine (((gaugeField_continuous_gaugeJac hF) a b).mul
    ((gaugeField_continuous_gaugeJac hF) c d)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hF.compact fun x hx => ?_)
  simp [hF.gaugeJac_eq_zero hx]

/-- `∫ DV : DVᵀ = ∫ (div V)²` for a gauge field. -/
theorem gaugeField_integral_frob_transpose (hF : IsGaugeField L V K) :
    ∫ x, frob (gaugeJac V x) (gaugeJac V x)ᵀ = ∫ x, (gaugeJac V x).trace ^ 2 := by
  have hd := hF.smooth.differentiable (by norm_num)
  have hfrob : (fun x => frob (gaugeJac V x) (gaugeJac V x)ᵀ) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, gaugeJac V x i j * gaugeJac V x j i := by
    funext x; simp [frob]
  have htr : (fun x => (gaugeJac V x).trace ^ 2) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, gaugeJac V x i i * gaugeJac V x j j := by
    funext x
    simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  rw [hfrob, htr, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (gaugeField_integrable_gaugeJac_mul hF) _ _ _ _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (gaugeField_integrable_gaugeJac_mul hF) _ _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (gaugeField_integrable_gaugeJac_mul hF) _ _ _ _,
    integral_finsetSum _ fun j _ => (gaugeField_integrable_gaugeJac_mul hF) _ _ _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gaugeJac_apply_eq hd]
  exact integral_fderiv_mul_fderiv_swap (gaugeField_contDiff_comp hF i)
    (gaugeField_contDiff_comp hF j)
    ((gaugeField_hasCompactSupport_comp hF) j) _ _

theorem gaugeField_integrable_frob_gaugeJac (hF : IsGaugeField L V K) :
    Integrable (fun x => frob (gaugeJac V x) (gaugeJac V x)) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (gaugeField_integrable_gaugeJac_mul hF) i j i j

theorem gaugeField_integrable_frob_gaugeJac_transpose (hF : IsGaugeField L V K) :
    Integrable (fun x => frob (gaugeJac V x) (gaugeJac V x)ᵀ) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
    simpa using (gaugeField_integrable_gaugeJac_mul hF) i j j i

theorem gaugeField_integrable_trace_sq (hF : IsGaugeField L V K) :
    Integrable (fun x => (gaugeJac V x).trace ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (gaugeField_integrable_gaugeJac_mul hF) i i j j

/-- **Coercivity identity at `A₀ = 1`.** `∫ |H_V|² = 2 ∫ |DV|² + ∫ (div V)²`. -/
theorem gaugeField_integral_frob_gaugeDir_one (hF : IsGaugeField L V K) :
    ∫ x, frob (gaugeDir V (fun _ => (1 : M3)) x) (gaugeDir V (fun _ => (1 : M3)) x) =
      2 * (∫ x, frob (gaugeJac V x) (gaugeJac V x)) + ∫ x, (gaugeJac V x).trace ^ 2 := by
  simp only [gaugeDir_one, frob_symTr_self]
  have ha : Integrable (fun x => 2 * frob (gaugeJac V x) (gaugeJac V x)) :=
    (gaugeField_integrable_frob_gaugeJac hF).const_mul 2
  have hb : Integrable (fun x => 2 * frob (gaugeJac V x) (gaugeJac V x)ᵀ) :=
    (gaugeField_integrable_frob_gaugeJac_transpose hF).const_mul 2
  have hab : Integrable (fun x => 2 * frob (gaugeJac V x) (gaugeJac V x) +
      2 * frob (gaugeJac V x) (gaugeJac V x)ᵀ) := ha.add hb
  rw [integral_sub hab (gaugeField_integrable_trace_sq hF), integral_add ha hb,
    integral_const_mul (2 : ℝ) (fun x => frob (gaugeJac V x) (gaugeJac V x)),
    integral_const_mul (2 : ℝ) (fun x => frob (gaugeJac V x) (gaugeJac V x)ᵀ),
    gaugeField_integral_frob_transpose hF]
  ring

end GaugeFieldLemmas

/-! ### `H¹₀` Jacobians and closed range at `A₀ = 1` -/

theorem isGaugeField_zero (L : ℝ) : IsGaugeField L (fun _ => (0 : R3)) ∅ :=
  ⟨contDiff_const, isCompact_empty, fun _ hx => absurd hx (Set.notMem_empty _), fun _ _ => rfl⟩

theorem isGaugeField_add {L : ℝ} {V W : R3 → R3} {K K' : Set R3} (hV : IsGaugeField L V K)
    (hW : IsGaugeField L W K') : IsGaugeField L (fun z => V z + W z) (K ∪ K') := by
  refine ⟨hV.smooth.add hW.smooth, hV.compact.union hW.compact, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · exact hV.inside x hx
    · exact hW.inside x hx
  · simp only [Set.mem_union, not_or] at hx
    simp [hV.vanish x hx.1, hW.vanish x hx.2]

theorem isGaugeField_smul {L : ℝ} {V : R3 → R3} {K : Set R3} (c : ℝ) (hV : IsGaugeField L V K) :
    IsGaugeField L (fun z => c • V z) K :=
  ⟨hV.smooth.const_smul c, hV.compact, hV.inside, fun x hx => by simp [hV.vanish x hx]⟩

theorem gaugeJac_add {V W : R3 → R3} (hV : Differentiable ℝ V) (hW : Differentiable ℝ W)
    (y : R3) : gaugeJac (fun z => V z + W z) y = gaugeJac V y + gaugeJac W y := by
  ext i j
  simp only [gaugeJac, clmToMat, Matrix.add_apply]
  rw [fderiv_fun_add (hV y) (hW y)]
  simp

theorem gaugeJac_smul {V : R3 → R3} (hV : Differentiable ℝ V) (c : ℝ) (y : R3) :
    gaugeJac (fun z => c • V z) y = c • gaugeJac V y := by
  ext i j
  simp only [gaugeJac, clmToMat, Matrix.smul_apply]
  rw [fderiv_fun_const_smul (hV y)]
  simp

theorem gaugeJac_zero (y : R3) : gaugeJac (fun _ => (0 : R3)) y = 0 := by
  ext i j
  simp [gaugeJac, clmToMat]

theorem memLp_toE9_gaugeJac {L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K) :
    MemLp (fun x => toE9 (gaugeJac V x)) 2 (μBox3 L) := by
  have hc : Continuous fun x => toE9 (gaugeJac V x) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p => gaugeField_continuous_gaugeJac hF p.1 p.2)
  have hcs : HasCompactSupport fun x => toE9 (gaugeJac V x) :=
    HasCompactSupport.intro hF.compact fun x hx => by
      rw [hF.gaugeJac_eq_zero hx]; ext p; simp
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  exact MemLp.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)

/-- The Jacobians `DV` of `C²` fields with compact support in the open cube, as a subspace of
`L²(Q_L)`. -/
def jacSub (L : ℝ) : Submodule ℝ (L2M L) where
  carrier := {d | ∃ (V : R3 → R3) (K : Set R3), IsGaugeField L V K ∧
    (d : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (gaugeJac V x)}
  zero_mem' := ⟨_, _, isGaugeField_zero L, by
    filter_upwards [Lp.coeFn_zero E9 2 (μBox3 L)] with x hx
    rw [hx, gaugeJac_zero]; ext p; simp⟩
  add_mem' := by
    rintro a b ⟨V, K, hV, ha⟩ ⟨W, K', hW, hb⟩
    refine ⟨_, _, isGaugeField_add hV hW, ?_⟩
    filter_upwards [Lp.coeFn_add a b, ha, hb] with x hx hax hbx
    rw [hx, Pi.add_apply, hax, hbx, gaugeJac_add (hV.smooth.differentiable (by norm_num))
      (hW.smooth.differentiable (by norm_num))]
    ext p; simp
  smul_mem' := by
    rintro c a ⟨V, K, hV, ha⟩
    refine ⟨_, _, isGaugeField_smul c hV, ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha] with x hx hax
    rw [hx, Pi.smul_apply, hax, gaugeJac_smul (hV.smooth.differentiable (by norm_num))]
    ext p; simp

/-- **Weak Jacobians of `H¹₀(Q_L; ℝ³)` fields**: the `L²(Q_L)`-closure of the Jacobians of `C²`
fields with compact support in the open cube. (`H¹₀` taken as this closure, so density of smooth
fields holds by definition.) -/
def h10Jac (L : ℝ) : Submodule ℝ (L2M L) := (jacSub L).topologicalClosure

/-- `Φ = symTr` acting on `E9`. -/
def symTrE9 : E9 →ₗ[ℝ] E9 where
  toFun v := toE9 (symTr (ofE9 v))
  map_add' a b := by
    ext p
    simp [symTr, Matrix.trace, Fin.sum_univ_three]
    ring
  map_smul' c a := by
    ext p
    simp [symTr, Matrix.trace, Fin.sum_univ_three]
    ring

/-- `Φ` acting pointwise on `L²(Q_L)`. -/
def symTrL2 (L : ℝ) : L2M L →L[ℝ] L2M L :=
  ContinuousLinearMap.compLpL 2 (μBox3 L) (LinearMap.toContinuousLinearMap symTrE9)

theorem coeFn_symTrL2 {L : ℝ} (d : L2M L) :
    ∀ᵐ x ∂(μBox3 L), symTrL2 L d x = toE9 (symTr (ofE9 (d x))) :=
  ContinuousLinearMap.coeFn_compLp _ d

theorem ofE9_toE9 (A : M3) : ofE9 (toE9 A) = A := by
  ext i j; rfl

theorem norm_sq_eq_integral_frob {L : ℝ} {d : L2M L} {f : R3 → M3}
    (hd : (d : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (f x)) :
    ‖d‖ ^ 2 = ∫ x in boxSetND b3 L, frob (f x) (f x) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hd] with x hx
  rw [hx, inner_toE9]

theorem setIntegral_box_eq {L : ℝ} {V : R3 → R3} {K : Set R3} (hF : IsGaugeField L V K)
    {f : R3 → ℝ} (hf : ∀ x, x ∉ K → f x = 0) :
    ∫ x in boxSetND b3 L, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    hf x fun hxK => hx (hF.subset_box hxK)

/-- **Coercivity on smooth Jacobians.** `2 ‖DV‖² ≤ ‖Φ DV‖²` in `L²(Q_L)`. -/
theorem two_mul_norm_sq_le_of_mem_jacSub {L : ℝ} {d : L2M L} (hd : d ∈ jacSub L) :
    2 * ‖d‖ ^ 2 ≤ ‖symTrL2 L d‖ ^ 2 := by
  obtain ⟨V, K, hF, had⟩ := hd
  have hΦ : (symTrL2 L d : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (symTr (gaugeJac V x)) := by
    filter_upwards [coeFn_symTrL2 d, had] with x hx hdx
    rw [hx, hdx, ofE9_toE9]
  rw [norm_sq_eq_integral_frob had, norm_sq_eq_integral_frob hΦ,
    setIntegral_box_eq hF (f := fun x => frob (gaugeJac V x) (gaugeJac V x))
      (fun x hx => by simp [frob, hF.gaugeJac_eq_zero hx]),
    setIntegral_box_eq hF (f := fun x => frob (symTr (gaugeJac V x)) (symTr (gaugeJac V x)))
      (fun x hx => by simp [frob, symTr, hF.gaugeJac_eq_zero hx])]
  have h := (gaugeField_integral_frob_gaugeDir_one hF)
  simp only [gaugeDir_one] at h
  rw [h]
  have hT : 0 ≤ ∫ x, (gaugeJac V x).trace ^ 2 := integral_nonneg fun x => sq_nonneg _
  exact le_add_of_nonneg_right hT

/-- **Coercivity on `H¹₀` Jacobians.** `2 ‖D‖² ≤ ‖Φ D‖²` for `D ∈ h10Jac L`. -/
theorem two_mul_norm_sq_le_norm_symTrL2_sq {L : ℝ} {d : L2M L} (hd : d ∈ h10Jac L) :
    2 * ‖d‖ ^ 2 ≤ ‖symTrL2 L d‖ ^ 2 := by
  have hclosed : IsClosed {d : L2M L | 2 * ‖d‖ ^ 2 ≤ ‖symTrL2 L d‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (((symTrL2 L).continuous.norm).pow 2)
  exact (hclosed.closure_subset_iff.2 fun d hd => two_mul_norm_sq_le_of_mem_jacSub hd) hd

instance (L : ℝ) : CompleteSpace (h10Jac L) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- `Φ` restricted to `H¹₀` Jacobians. -/
def symTrH10 (L : ℝ) : h10Jac L →L[ℝ] L2M L := (symTrL2 L).comp (h10Jac L).subtypeL

theorem isClosed_range_symTrH10 (L : ℝ) : IsClosed (Set.range (symTrH10 L)) := by
  have hb : ∀ x : h10Jac L, ‖x‖ ≤ (1 : NNReal) * ‖symTrH10 L x‖ := fun x => by
    have h := two_mul_norm_sq_le_norm_symTrL2_sq x.2
    rw [NNReal.coe_one, one_mul]
    have h' : ‖(x : L2M L)‖ ^ 2 ≤ ‖symTrH10 L x‖ ^ 2 := by
      have := sq_nonneg ‖(x : L2M L)‖
      simp only [symTrH10, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'
  exact ((symTrH10 L).antilipschitz_of_bound hb).isClosed_range (symTrH10 L).uniformContinuous

/-- **Closed range at `A₀ = 1`.** The `L²`-closure of the gauge directions is contained in
`Φ (h10Jac L)` (gauge directions of `H¹₀` fields). -/
theorem gaugeClosure_one_le_map_h10Jac (L : ℝ) :
    gaugeClosure L (fun _ => (1 : M3)) ≤ LinearMap.range (symTrH10 L : h10Jac L →ₗ[ℝ] L2M L) := by
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_symTrH10 L)
  rw [Submodule.span_le]
  rintro g ⟨V, K, hF, hg⟩
  have hm := memLp_toE9_gaugeJac hF
  have hmem : hm.toLp _ ∈ h10Jac L :=
    Submodule.le_topologicalClosure _ ⟨V, K, hF, hm.coeFn_toLp⟩
  refine ⟨⟨hm.toLp _, hmem⟩, ?_⟩
  refine Lp.ext_iff.2 ?_
  simp only [ContinuousLinearMap.coe_coe, symTrH10, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  filter_upwards [coeFn_symTrL2 (hm.toLp _), hm.coeFn_toLp, hg] with x hx hdx hgx
  rw [hx, hdx, hgx, ofE9_toE9, gaugeDir_one]

/-- The converse inclusion: `Φ` of an `H¹₀` Jacobian is in the closure of the gauge
directions. -/
theorem map_h10Jac_le_gaugeClosure_one (L : ℝ) :
    LinearMap.range (symTrH10 L : h10Jac L →ₗ[ℝ] L2M L) ≤ gaugeClosure L (fun _ => (1 : M3)) := by
  rintro _ ⟨⟨d, hd⟩, rfl⟩
  have hsub : (jacSub L : Set (L2M L)) ⊆
      symTrL2 L ⁻¹' (gaugeClosure L (fun _ => (1 : M3)) : Set (L2M L)) := by
    rintro d ⟨V, K, hF, had⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V, K, hF, ?_⟩)
    filter_upwards [coeFn_symTrL2 d, had] with x hx hdx
    rw [hx, hdx, ofE9_toE9, gaugeDir_one]
  have hcl : IsClosed (symTrL2 L ⁻¹' (gaugeClosure L (fun _ => (1 : M3)) : Set (L2M L))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (symTrL2 L).continuous
  exact hcl.closure_subset_iff.2 hsub hd

/-- **Weak splitting with an `H¹₀` potential at `A₀ = 1`.** Every `H ∈ L²(Q_L)` splits as
`H = S + Φ D`, with `D` the weak Jacobian of an `H¹₀(Q_L; ℝ³)` field, `Φ D = D + Dᵀ - (tr D) 1`
its gauge direction, and `S` gauge-solenoidal. The potential obeys `√2 ‖D‖ ≤ ‖Φ D‖ ≤ ‖H‖`. -/
theorem exists_weak_gaugeSolenoidal_split_one {L : ℝ} {H : AnisoMatR 3}
    (hH : MemLp (fun x => toE9 (H x)) 2 (μBox3 L)) :
    ∃ D ∈ h10Jac L,
      IsGaugeSolenoidal L (fun _ => (1 : M3)) (fun x => H x - ofE9 (symTrL2 L D x)) ∧
      2 * ‖D‖ ^ 2 ≤ ‖symTrL2 L D‖ ^ 2 ∧ ‖symTrL2 L D‖ ≤ ‖hH.toLp _‖ := by
  have hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun _ : R3 => (1 : M3) i j) := fun _ _ => contDiff_const
  obtain ⟨G, hG, Z, hZ, hsum⟩ :=
    (gaugeClosure L (fun _ => (1 : M3))).exists_add_mem_mem_orthogonal (hH.toLp _)
  obtain ⟨⟨D, hD⟩, hDG⟩ := gaugeClosure_one_le_map_h10Jac L hG
  simp only [ContinuousLinearMap.coe_coe, symTrH10, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] at hDG
  subst hDG
  refine ⟨D, hD, isGaugeSolenoidal_of_mem_orthogonal hA hZ ?_,
    two_mul_norm_sq_le_norm_symTrL2_sq hD, ?_⟩
  · have h1 := hH.coeFn_toLp
    rw [hsum] at h1
    filter_upwards [h1, Lp.coeFn_add (symTrL2 L D) Z] with x h1 h2
    have hx : toE9 (H x) = symTrL2 L D x + Z x := by rw [← h1, h2]; rfl
    ext i j
    have := congrArg (fun v : E9 => v (i, j)) hx
    simp only [toE9_apply, PiLp.add_apply] at this
    simp only [Matrix.sub_apply, ofE9_apply]
    linarith
  · have horth : ⟪symTrL2 L D, Z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hG hZ
    have hpy : ‖hH.toLp _‖ * ‖hH.toLp _‖ = ‖symTrL2 L D‖ * ‖symTrL2 L D‖ + ‖Z‖ * ‖Z‖ := by
      rw [hsum]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    nlinarith [norm_nonneg (hH.toLp _), norm_nonneg (symTrL2 L D), norm_nonneg Z,
      mul_self_nonneg ‖Z‖]

end MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
