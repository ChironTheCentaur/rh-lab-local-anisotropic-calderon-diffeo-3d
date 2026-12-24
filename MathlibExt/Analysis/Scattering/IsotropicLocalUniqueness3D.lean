/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicPush3D
public import MathlibExt.Analysis.Scattering.IsotropicVanishing3D

/-!
# Local uniqueness near a variable isotropic background, up to a change of coordinates

Let `γ > 0` be smooth, with `γ² · 1` elliptic and Lipschitz, and let `y : ℝ³ → ℝ³` be a smooth
diffeomorphism whose three components solve `div (γ² ∇y_l) = 0` on a ball of radius more than `2 ℓ`.
Then a conductivity `γ² · 1 + P` on the cube `Q_ℓ`, with `P` zero off the cube and small in `C¹⁸`,
has the Dirichlet-to-Neumann map of `γ² · 1` if and only if it is the push-forward of `γ² · 1` by a
diffeomorphism that fixes everything off the open cube.

## Route

`IsotropicCoordinates3D` gives solutions `y_l + v_l` for `A = γ² · 1 + P` with `v_l` small and zero
off the open cube. In the coordinates `F = y⁻¹ ∘ (y + v)` of `IsotropicPush3D` the conductivity is
`γ² · 1 + H` with `H` small and `div (H ∇y_l) = 0`. The boundary data are unchanged, so `H` is
unseen, and `H = 0` by `IsotropicVanishing3D.eq_zero_of_unseen`.

## Main results

* `exists_push_eq`: such a `P` is removed by a diffeomorphism.
* `local_uniqueness`: the equivalence.
* `local_uniqueness_prod`: it holds for every background `γ² = a₁(x₁) a₂(x₂) a₃(x₃)` with smooth
  factors that lie between two positive constants and have bounded derivatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicLocalUniqueness3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D
open MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D
open MathlibExt.Analysis.Scattering.IsotropicCoordinates3D
open MathlibExt.Analysis.Scattering.IsotropicPush3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
/-- Real `3 × 3` matrices. -/
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-- The standard basis vector `eᵢ`. -/
local notation "𝐞" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-- A small symmetric perturbation of an elliptic matrix field is elliptic. -/
theorem elliptic_add {c C a : ℝ} {A H : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (hs : ∀ x, (H x).IsSymm) (h : ∀ x i j, |H x i j| ≤ a) :
    IsAnisoElliptic (c - 3 * a) (C + 3 * a) fun x => A x + H x := fun x => by
  refine ⟨(hE x).1.add (hs x), fun v => ?_⟩
  obtain ⟨h1, h2⟩ := (hE x).2 v
  have ha : 0 ≤ a := (abs_nonneg _).trans (h x 0 0)
  have hb : |dotProduct v ((H x).mulVec v)| ≤ 3 * a * ∑ i, v i ^ 2 := by
    have e : dotProduct v ((H x).mulVec v) = ∑ i, ∑ j, v i * (H x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have t : ∀ i j, |v i * (H x i j * v j)| ≤ a * ((v i ^ 2 + v j ^ 2) / 2) := fun i j => by
      have h3 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        rw [← sq_abs (v i), ← sq_abs (v j)]; nlinarith [sq_nonneg (|v i| - |v j|)]
      calc |v i * (H x i j * v j)| = |H x i j| * (|v i| * |v j|) := by
            rw [abs_mul, abs_mul]; ring
        _ ≤ a * ((v i ^ 2 + v j ^ 2) / 2) := by gcongr; exact h x i j
    rw [e]
    calc _ ≤ ∑ i, ∑ j, a * ((v i ^ 2 + v j ^ 2) / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => t i j))
      _ = 3 * a * ∑ i, v i ^ 2 := by simp only [Fin.sum_univ_three]; ring
  rw [Matrix.add_mulVec, dotProduct_add]
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

/-- The components of a map with a differentiable left inverse have spanning gradients. -/
theorem spanning_of_left_inverse {y X : R3 → R3} (hy : ContDiff ℝ ∞ y) (hX : ContDiff ℝ ∞ X)
    (hXy : ∀ x, X (y x) = x) (L : ℝ) : Spanning L fun (l : Fin 3) x => y x l := fun x _ w hw => by
  have hyd := (hy.differentiable (by simp) x).hasFDerivAt
  have hw' : w = ∑ j, w j • 𝐞 j := by ext l; fin_cases l <;> simp [Fin.sum_univ_three]
  have h0 : fderiv ℝ y x w = 0 := by
    ext l
    have hl := ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hyd).fderiv
    have h1 := hw l
    simp only [gradVec] at h1
    rw [show (fun x => y x l) = (EuclideanSpace.proj l : R3 →L[ℝ] ℝ) ∘ y from rfl, hl] at h1
    have h2 : (EuclideanSpace.proj l : R3 →L[ℝ] ℝ) (fderiv ℝ y x w) = 0 := by
      rw [← h1]
      conv_lhs => rw [hw']
      simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
    exact h2
  have hc := ((hX.differentiable (by simp) (y x)).hasFDerivAt.comp x hyd).fderiv
  rw [show X ∘ y = id from funext hXy, fderiv_id] at hc
  have := congrArg (fun T : R3 →L[ℝ] R3 => T w) hc
  simpa [h0] using this

/-- A field that is small in `C⁵` and zero off the cube is small in the norm of the vanishing
theorem. -/
theorem exists_smallNorm {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) : ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (H : R3 → M3), MSmall 5 δ H →
      (∀ x, x ∉ boxSetND b3 ℓ → H x = 0) → SmallNorm γ H (B * δ ^ 2) := by
  have hball := boxSetND_subset_closedBall hℓ
  have hp2 : ∀ x, γ x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hpos x).ne'
  obtain ⟨χ, hχ, hχc, hχ1⟩ := IsotropicSmallComposition3D.exists_cutoff ℓ
  obtain ⟨K, hK⟩ := exists_small (n := 5) (contDiff_infty.mp (hχ.mul
    ((hγ.pow 2).inv hp2)) 5) hχc.mul_right
  obtain ⟨B, hB, h⟩ := weighted_norm_le ℓ
  refine ⟨B * (2 ^ 5 * K) ^ 2 + 1, by positivity, fun δ H hH hH0 => ?_⟩
  have hM : MSmall 5 (2 ^ 5 * (K * δ)) (divSq γ H) := fun i j => by
    have h1 := hK.mul (hH i j)
    have e : (fun x => χ x * (γ x ^ 2)⁻¹ * H x i j) = fun x => divSq γ H x i j := by
      funext x
      by_cases hx : x ∈ boxSetND b3 ℓ
      · simp [divSq, hχ1 x (hball hx), div_eq_inv_mul]
      · simp [divSq, hH0 x hx]
    exact e ▸ h1
  obtain ⟨h1, h2⟩ := h _ _ hM fun x hx => by
    ext i j; simp [divSq, hH0 x fun h => hx (hball h)]
  exact ⟨h1, h2.trans (by nlinarith [sq_nonneg δ])⟩

/-- Finitely many smallness conditions can be met at once. -/
theorem exists_eps {ε₀ : Fin 3 → ℝ} (h0 : ∀ l, 0 < ε₀ l) {δ₀ κ ε₁ : ℝ} (hδ : 0 < δ₀) (hκ : 0 < κ)
    (hε₁ : 0 < ε₁) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ l, ε ≤ ε₀ l) ∧ M * ε ≤ δ₀ ∧ N * ε ≤ κ ∧ N * ε ^ 2 ≤ ε₁ := by
  refine ⟨min (min (ε₀ 0) (min (ε₀ 1) (ε₀ 2))) (min (δ₀ / M) (min (κ / N) (min 1 (ε₁ / N)))),
    by have := h0 0; have := h0 1; have := h0 2; positivity, fun l => ?_, ?_, ?_, ?_⟩
  · fin_cases l
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  all_goals
    set ε := min (min (ε₀ 0) (min (ε₀ 1) (ε₀ 2))) (min (δ₀ / M) (min (κ / N) (min 1 (ε₁ / N))))
    have hε : 0 < ε := by have := h0 0; have := h0 1; have := h0 2; positivity
    have e1 : ε ≤ δ₀ / M := (min_le_right _ _).trans (min_le_left _ _)
    have e2 : ε ≤ κ / N := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have e3 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have e4 : ε ≤ ε₁ / N := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀' (by assumption)] at e1 e2 e4
  · exact e1
  · exact e2
  · nlinarith

/-- **Small perturbations with the boundary data of `γ² · 1` are changes of coordinates.** -/
theorem exists_push_eq {ℓ R₀ c₀ C₀ : ℝ} (hℓ : 0 < ℓ) (hR₀ : 2 * ℓ < R₀) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hE₀ : IsAnisoElliptic c₀ C₀ (isoMat γ)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => isoMat γ x i j) {y X : R3 → R3} (hy : ContDiff ℝ ∞ y)
    (hX : ContDiff ℝ ∞ X) (hXy : ∀ x, X (y x) = x) (hyX : ∀ z, y (X z) = z)
    (hsol : ∀ l : Fin 3, ∀ x ∈ Metric.ball (0 : R3) R₀,
      ∑ j, gradVec (fun z => γ z ^ 2 * gradVec (fun w => y w l) z j) x j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
      (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
      (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
      (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x) (hE0 : IsAnisoElliptic c C (isoMat γ)),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 →
      ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
        D.push (fun x => isoMat γ x + P x) = isoMat γ := by
  have hball := boxSetND_subset_closedBall hℓ
  have hyl : ∀ l : Fin 3, ContDiff ℝ ∞ fun x => y x l := fun l =>
    (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff.comp hy
  have hA1 : ∀ i j, ContDiff ℝ 1 fun x => isoMat γ x i j := fun i j => by
    simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
    exact ((hγ.pow 2).of_le (by simp)).mul contDiff_const
  have h0c' : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j := fun i j => (hA1 i j).continuous
  have hc₁ : 0 < c₀ / 2 := by linarith
  have hE₁ : IsAnisoElliptic (c₀ / 2) (C₀ + 1) (isoMat γ) :=
    elliptic_mono hE₀ (by linarith) (by linarith)
  -- the cubes
  obtain ⟨L', hL'1, hL'2⟩ := exists_between hR₀
  have hL' : 0 < L' := by linarith
  have hL : 0 < L' + 1 := by linarith
  -- the constants
  have hYs : ∀ l : Fin 3, IsRealSol (isoMat γ) R₀ fun x => y x l := fun l =>
    isRealSol_of_pointwise hγ (hyl l) (hsol l)
  choose ε₀ hε₀ B hB hcoord using fun l : Fin 3 =>
    exists_small_coord hℓ (by linarith : ℓ < R₀) hc₁ hγ hpos (hyl l) (hYs l) h0c' hE₁
  obtain ⟨N, hN, δ₀, hδ₀, hnf⟩ := exists_normal_form hℓ hγ hpos hy hX hXy hyX
  obtain ⟨Dd, hDd⟩ := dataBound_of_equal_dtn hℓ (by linarith : ℓ ≤ L') hL
    (by linarith : L' < L' + 1)
    hc₁ hc₀ hA1 hAL hE₁ hE₀ h0c'
  obtain ⟨ε₁, hε₁, hvan⟩ := eq_zero_of_unseen hL hL' (by linarith : L' < L' + 1) hc₀ hγ hpos hA1 hE₀
    hAL hyl (fun l x hx => hsol l x (Metric.closedBall_subset_ball hL'2
      (boxSetND_subset_closedBall hL' hx))) (spanning_of_left_inverse hy hX hXy L') hℓ.le
    (by linarith : ℓ < R₀) hL'1 Dd
  obtain ⟨Bn, hBn, hnorm⟩ := exists_smallNorm hℓ hγ hpos
  set M : ℝ := 1 + ∑ l, B l
  have hBl : ∀ l, B l ≤ M := fun l => by
    have := Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_univ l)
    simp only [M]; linarith
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ l, B l := Finset.sum_nonneg fun l _ => (hB l).le
    simp only [M]; linarith
  have hκ : 0 < min (c₀ / 2) 1 := by positivity
  obtain ⟨ε, hε, eε, eM, eN, eQ⟩ := exists_eps hε₀ hδ₀ hκ hε₁ (M := M)
    (N := 3 + 3 * (N * M) + Bn * (N * M) ^ 2) (by linarith) (by positivity)
  have e3 : 3 * ε ≤ min (c₀ / 2) 1 := le_trans (by
    gcongr; have : 0 < Bn * (N * M) ^ 2 := by positivity
    have : 0 < N * M := by positivity
    linarith) eN
  have e4 : 3 * (N * (M * ε)) ≤ min (c₀ / 2) 1 := by
    rw [show 3 * (N * (M * ε)) = 3 * (N * M) * ε by ring]
    refine le_trans ?_ eN
    gcongr; have : 0 < Bn * (N * M) ^ 2 := by positivity
    linarith
  have e5 : Bn * (N * (M * ε)) ^ 2 ≤ ε₁ := by
    rw [show Bn * (N * (M * ε)) ^ 2 = Bn * (N * M) ^ 2 * ε ^ 2 by ring]
    refine le_trans ?_ eQ
    gcongr; have : 0 < N * M := by positivity
    linarith
  refine ⟨ε, hε, fun c C hc P hPc h0c hE hE0 hP hs hdtn => ?_⟩
  -- ellipticity with the fixed constants
  have hell : ∀ (a : ℝ) (Q : R3 → M3), 3 * a ≤ min (c₀ / 2) 1 → (∀ x, (Q x).IsSymm) →
      (∀ x i j, |Q x i j| ≤ a) → IsAnisoElliptic (c₀ / 2) (C₀ + 1) fun x => isoMat γ x + Q x :=
    fun a Q ha h1 h2 => elliptic_mono (elliptic_add hE₀ h1 h2)
      (by linarith [ha.trans (min_le_left _ _)]) (by linarith [ha.trans (min_le_right _ _)])
  have hsub : ∀ {A₁ A₂ : M3}, A₁.IsSymm → A₂.IsSymm → (A₁ - A₂).IsSymm := fun h1 h2 => h1.sub h2
  have hPE := hell ε P e3 (fun x => by
    have := hsub (hE x).1 (hE0 x).1
    rwa [add_sub_cancel_left] at this) fun x i j => (hP i j).abs_le x
  have hdtn1 := hasEqual_change hℓ hc hc₁ hPE hE₁ hdtn
  -- the new coordinates
  choose v hv hv0 hveq using fun l => hcoord l ε P (eε l) hP hs hPc hPE hdtn1
  have hv' : ∀ l, Small 6 (M * ε) (v l) := fun l => (hv l).mono (by gcongr; exact hBl l)
  have hP5 : MSmall 5 (M * ε) P := fun i j =>
    (IsotropicSmallComposition3D.Small.of_le (hP i j) (by norm_num)).mono
      (le_mul_of_one_le_left hε.le hM)
  obtain ⟨D, hDfix, hDy, hHs, hH0⟩ := hnf (M * ε) v P eM hv' hv0 hP5 hs
  have hP1 : ∀ i j, ContDiff ℝ 1 fun x => (isoMat γ x + P x) i j := fun i j =>
    (hA1 i j).add ((hP i j).1.of_le (by norm_num))
  have hgauge := inGauge_push hℓ (by linarith : ℓ < R₀) D hDfix hγ hP1 hyl
    (fun l => (hv l).1.of_le (by norm_num)) (fun l x => hDy x l) hYs hveq hH0
  set H : R3 → M3 := fun x => D.push (fun x => isoMat γ x + P x) x - isoMat γ x
  have hpush : D.push (fun x => isoMat γ x + P x) = fun x => isoMat γ x + H x := by
    funext x; simp [H]
  have hHc : ∀ i j, Continuous fun x => (isoMat γ x + H x) i j := fun i j => by
    have h := (D.contDiff_push hP1 i j).continuous
    rwa [show (fun y => D.push (fun x => isoMat γ x + P x) y i j) =
      fun x => (isoMat γ x + H x) i j from funext fun y => congrFun₂ (congrFun hpush y) i j] at h
  obtain ⟨c', C', hc', hE'⟩ := D.exists_elliptic_push hc hE
  rw [hpush] at hE'
  have hHsy : ∀ x, (H x).IsSymm := fun x => by
    have := hsub (hE' x).1 (hE0 x).1
    rwa [add_sub_cancel_left] at this
  have hHE := hell _ H e4 hHsy fun x i j => (hHs i j).abs_le x
  -- the boundary data
  have hd1 : ∀ (Y : AnisoMatR 3), Y = D.push (fun x => isoMat γ x + P x) →
      ∀ (hYc : ∀ i j, Continuous fun x => Y x i j) (hYE : IsAnisoElliptic (c₀ / 2) (C₀ + 1) Y),
      HasEqualWeakH1AnisoDtN hℓ hc₁ hYc hPc hYE hPE := by
    rintro Y rfl hYc hYE; exact hasEqual_push hℓ hc₁ D hDfix hPc hPE hYc hYE
  have hd2 := hasEqualWeakH1AnisoDtN_trans hℓ hc₁ (hd1 _ hpush.symm hHc hHE) hdtn1
  have hHcont : Continuous H := continuous_matrix fun i j => (hHs i j).1.continuous
  have hfinal : H = 0 := hvan H
    ⟨hHcont, fun x hx => hH0 x fun h => hx (hball h), hHsy,
      hasCorrectors_of_equal_dtn hℓ (by linarith) hc₁ hγ.continuous hHc h0c hHE hE₁ hH0 hd2⟩
    hgauge ((hnorm _ H hHs hH0).mono e5) (hDd H hHc hHE hHcont hHsy hH0 hd2)
  refine ⟨D, hDfix, ?_⟩
  rw [hpush, hfinal]
  funext x; simp

/-- **Local uniqueness near `γ² · 1`, up to a change of coordinates.** Let `γ > 0` be smooth, with
`γ² · 1` elliptic and Lipschitz, and let `y` be a smooth diffeomorphism of `ℝ³` whose components
solve `div (γ² ∇y_l) = 0` on a ball of radius more than `2 ℓ`. For `P` of class `C¹⁸`, zero off the
cube `Q_ℓ` and small in `C¹⁸`, the conductivity `γ² · 1 + P` has the same Dirichlet-to-Neumann map
as `γ² · 1` if and only if it is the push-forward of `γ² · 1` by a `C³` diffeomorphism that fixes
everything off the open cube. -/
theorem local_uniqueness {ℓ R₀ c₀ C₀ : ℝ} (hℓ : 0 < ℓ) (hR₀ : 2 * ℓ < R₀) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hE₀ : IsAnisoElliptic c₀ C₀ (isoMat γ)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => isoMat γ x i j) {y X : R3 → R3} (hy : ContDiff ℝ ∞ y)
    (hX : ContDiff ℝ ∞ X) (hXy : ∀ x, X (y x) = x) (hyX : ∀ z, y (X z) = z)
    (hsol : ∀ l : Fin 3, ∀ x ∈ Metric.ball (0 : R3) R₀,
      ∑ j, gradVec (fun z => γ z ^ 2 * gradVec (fun w => y w l) z j) x j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
      (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
      (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
      (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x) (hE0 : IsAnisoElliptic c C (isoMat γ)),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      (HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 ↔
        ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
          (fun x => isoMat γ x + P x) = D.push (isoMat γ)) := by
  obtain ⟨ε, hε, h⟩ := exists_push_eq hℓ hR₀ hc₀ hγ hpos hE₀ hAL hy hX hXy hyX hsol
  refine ⟨ε, hε, fun c C hc P hPc h0c hE hE0 hP hs => ⟨fun hdtn => ?_, ?_⟩⟩
  · obtain ⟨D, hD, hD1⟩ := h c C hc P hPc h0c hE hE0 hP hs hdtn
    refine ⟨D.symm, fun x hx => ?_, ?_⟩
    · change D.G x = x
      conv_lhs => rw [← hD x hx]
      exact D.left_inv x
    · conv_rhs => rw [← hD1, D.push_symm_push]
  · rintro ⟨D, hD, hD1⟩
    have key : ∀ (Y : AnisoMatR 3), Y = D.push (isoMat γ) →
        ∀ (hYc : ∀ i j, Continuous fun y => Y y i j) (hYE : IsAnisoElliptic c C Y),
        HasEqualWeakH1AnisoDtN hℓ hc hYc h0c hYE hE0 := by
      rintro Y rfl hYc hYE; exact hasEqual_push hℓ hc D hD h0c hE0 hYc hYE
    exact key _ hD1 hPc hE

/-! ### Product backgrounds -/

section Product

variable {a : Fin 3 → ℝ → ℝ} {m Ma : ℝ}

/-- `t ↦ ∫₀ᵗ 1 / a` is a smooth diffeomorphism of the line, for `a` between positive constants. -/
theorem exists_inverse_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : 0 < m)
    (hfm : ∀ t, m ≤ f t) (hfM : ∀ t, f t ≤ Ma) :
    ContDiff ℝ ∞ (fun s => ∫ t in (0 : ℝ)..s, (f t)⁻¹) ∧ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ s, g (∫ t in (0 : ℝ)..s, (f t)⁻¹) = s) ∧ ∀ r, ∫ t in (0 : ℝ)..(g r), (f t)⁻¹ = r := by
  have hp : ∀ t, 0 < f t := fun t => hm.trans_le (hfm t)
  have hM : 0 < Ma := (hp 0).trans_le (hfM 0)
  have hi : ContDiff ℝ ∞ fun t => (f t)⁻¹ := hf.inv fun t => (hp t).ne'
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, (f t)⁻¹
  have hd : ∀ t, HasDerivAt F (f t)⁻¹ t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hi.continuous.intervalIntegrable _ _)
      (hi.continuous.stronglyMeasurableAtFilter _ _) hi.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, by
      rw [show deriv F = fun t => (f t)⁻¹ from funext fun t => (hd t).deriv]; exact hi⟩
  have hmono : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; exact inv_pos.2 (hp t)
  -- `F s - s / Ma` is monotone
  have hmono2 : Monotone fun s => F s - Ma⁻¹ * s := by
    have hd2 : ∀ s, HasDerivAt (fun s => F s - Ma⁻¹ * s) ((f s)⁻¹ - Ma⁻¹ * 1) s := fun s =>
      (hd s).sub ((hasDerivAt_id s).const_mul Ma⁻¹)
    refine monotone_of_deriv_nonneg (fun s => (hd2 s).differentiableAt) fun s => ?_
    rw [(hd2 s).deriv, mul_one, sub_nonneg]
    exact inv_anti₀ (hp s) (hfM s)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have htop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (inv_pos.2 hM))
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := hmono2 hs
    simp only [hF0, mul_zero, sub_zero] at this
    simp only [id]; linarith
  have hbot : Tendsto F atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot (inv_pos.2 hM))
    filter_upwards [eventually_le_atBot 0] with s hs
    have := hmono2 hs
    simp only [hF0, mul_zero, sub_zero] at this
    simp only [id]; linarith
  have hsurj : Function.Surjective F := hF.continuous.surjective htop hbot
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective F hmono hsurj).toHomeomorph
  refine ⟨hF, e.symm, e.contDiff_symm_deriv (f' := fun t => (f t)⁻¹)
    (fun t => (inv_pos.2 (hp t)).ne') hd hF, fun s => e.symm_apply_apply s,
    fun r => e.apply_symm_apply r⟩

theorem elliptic_isoMat {c C : ℝ} {γ : R3 → ℝ} (h : ∀ x, c ≤ γ x ^ 2 ∧ γ x ^ 2 ≤ C) :
    IsAnisoElliptic c C (isoMat γ) := fun x => by
  refine ⟨by simp [isoMat, Matrix.IsSymm], fun v => ?_⟩
  have e : dotProduct v ((isoMat γ x).mulVec v) = γ x ^ 2 * ∑ i, v i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, sum_isoMat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (h x).1 h0, mul_le_mul_of_nonneg_right (h x).2 h0⟩

/-- **Local uniqueness near a product background.** For `γ² = a₁(x₁) a₂(x₂) a₃(x₃)`, with smooth
Lipschitz factors between two positive constants, the conclusion of `local_uniqueness` holds on
every cube, with no hypothesis on solutions. -/
theorem local_uniqueness_prod {ℓ : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (ham : ∀ k t, m ≤ a k t) (haM : ∀ k t, a k t ≤ Ma) {K : ℝ≥0} (haL : ∀ k, LipschitzWith K (a k))
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hγa : ∀ x, γ x ^ 2 = ∏ k, a k (x k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
      (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
      (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
      (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x) (hE0 : IsAnisoElliptic c C (isoMat γ)),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      (HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 ↔
        ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
          (fun x => isoMat γ x + P x) = D.push (isoMat γ)) := by
  have hp : ∀ k t, 0 < a k t := fun k t => hm.trans_le (ham k t)
  have hM : 0 < Ma := (hp 0 0).trans_le (haM 0 0)
  choose hF g hg hgF hFg using fun k => exists_inverse_primitive (ha k) hm (ham k) (haM k)
  have ha2 : ∀ k, ContDiff ℝ 2 (a k) := fun k => contDiff_infty.mp (ha k) 2
  let y : R3 → R3 := fun x => WithLp.toLp 2 fun l => prodCoord a l x
  let X : R3 → R3 := fun z => WithLp.toLp 2 fun l => g l (z l)
  have hy : ContDiff ℝ ∞ y := contDiff_euclidean.2 fun l =>
    (hF l).comp (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff
  have hX : ContDiff ℝ ∞ X := contDiff_euclidean.2 fun l =>
    (hg l).comp (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff
  have hb : ∀ x, m ^ 3 ≤ γ x ^ 2 ∧ γ x ^ 2 ≤ Ma ^ 3 := fun x => by
    have h0 := hp 0 (x 0)
    have h1 := hp 1 (x 1)
    have h2 := hp 2 (x 2)
    rw [hγa, Fin.prod_univ_three, show m ^ 3 = m * m * m by ring,
      show Ma ^ 3 = Ma * Ma * Ma by ring]
    constructor <;> gcongr
    exacts [ham _ _, ham _ _, ham _ _, haM _ _, haM _ _, haM _ _]
  have hLip : ∀ x z : R3, |γ x ^ 2 - γ z ^ 2| ≤ 3 * Ma ^ 2 * K * dist x z := fun x z => by
    have h1 : ∀ k, |a k (x k) - a k (z k)| ≤ K * dist x z := fun k => by
      have h := (haL k).dist_le_mul (x k) (z k)
      rw [Real.dist_eq] at h
      refine h.trans ?_
      gcongr
      rw [EuclideanSpace.dist_eq]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun i => dist (x i) (z i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ k)
    have ab : ∀ k t, |a k t| ≤ Ma := fun k t => by rw [abs_of_pos (hp k t)]; exact haM k t
    rw [hγa, hγa, Fin.prod_univ_three, Fin.prod_univ_three]
    have e : a 0 (x 0) * a 1 (x 1) * a 2 (x 2) - a 0 (z 0) * a 1 (z 1) * a 2 (z 2) =
        (a 0 (x 0) - a 0 (z 0)) * a 1 (x 1) * a 2 (x 2) +
        a 0 (z 0) * (a 1 (x 1) - a 1 (z 1)) * a 2 (x 2) +
        a 0 (z 0) * a 1 (z 1) * (a 2 (x 2) - a 2 (z 2)) := by ring
    rw [e]
    set d := K * dist x z
    have hd : 0 ≤ d := by positivity
    calc _ ≤ |(a 0 (x 0) - a 0 (z 0)) * a 1 (x 1) * a 2 (x 2)| +
          |a 0 (z 0) * (a 1 (x 1) - a 1 (z 1)) * a 2 (x 2)| +
          |a 0 (z 0) * a 1 (z 1) * (a 2 (x 2) - a 2 (z 2))| := abs_add_three _ _ _
      _ ≤ d * Ma * Ma + Ma * d * Ma + Ma * Ma * d := by
          simp only [abs_mul]
          gcongr
          all_goals first | exact ab _ _ | exact h1 _
      _ = _ := by simp only [d]; ring
  refine local_uniqueness (R₀ := 2 * ℓ + 1) (c₀ := m ^ 3) (C₀ := Ma ^ 3)
    (KA := 3 * Ma.toNNReal ^ 2 * K) hℓ (by linarith) (by positivity) hγ hpos (elliptic_isoMat hb)
    (fun i j => LipschitzWith.of_dist_le_mul fun x z => ?_) hy hX (fun x => ?_) (fun z => ?_)
    fun l x _ => ?_
  · rw [Real.dist_eq]
    simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
    rw [← sub_mul, abs_mul]
    push_cast [Real.coe_toNNReal _ hM.le]
    have h1 : |(1 : M3) i j| ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hLip x z)
  · ext l; exact hgF l (x l)
  · ext l; exact hFg l (z l)
  · have h := div_prodCoord ha2 hp l x
    simpa only [hγa] using h

end Product

end MathlibExt.Analysis.Scattering.IsotropicLocalUniqueness3D
