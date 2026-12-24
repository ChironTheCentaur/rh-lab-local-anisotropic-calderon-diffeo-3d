/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeMap3D
public import MathlibExt.Analysis.Scattering.SpanningSolutions3D
public import MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D

/-!
# Local uniqueness near every smooth isotropic background, on every cube

Let `γ > 0` be smooth, with `γ² · 1` elliptic and Lipschitz, and let `Q_ℓ` be a cube of any size.
A conductivity `γ² · 1 + P`, with `P` zero off the cube and small in `C¹⁸`, has the
Dirichlet-to-Neumann map of `γ² · 1` if and only if it is the push-forward of `γ² · 1` by a
diffeomorphism that fixes everything off the open cube. There is no hypothesis on solutions of the
background equation, and the cube need not be small.

## Route

On a large cube no three solutions need to be coordinates, but `SpanningSolutions3D` gives four
solutions `y_l` whose gradients span everywhere. Let `y_l + v_l` be the solutions for
`γ² · 1 + P` with the same data. Four solutions cannot all be carried back to `y_l` by one map of
space. The map `F` of `GaugeMap3D` leaves an error `w_l = (y_l + v_l) ∘ F⁻¹ - y_l` that is normal to
the gradients: `∑_l a_{kl} w_l = 0` for the dual frame `a`. In the coordinates `F` the conductivity
is `γ² · 1 + H`, with `div (H ∇y_l + (γ² + H) ∇w_l) = 0`. So `(H, w)` is a `WeakPair`, and
`WeakGaugeEstimate3D` bounds the error by a small multiple of `H`. Then
`IsotropicVanishing3D.eq_zero_of_unseen_weak` gives `H = 0`.

## Main results

* `exists_weakPair`: the normal form for any number of solutions.
* `local_uniqueness_any_cube`: the theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicAnyCube3D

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
open MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D
open MathlibExt.Analysis.Scattering.IsotropicCoordinates3D
open MathlibExt.Analysis.Scattering.IsotropicPush3D
open MathlibExt.Analysis.Scattering.IsotropicLocalUniqueness3D
open MathlibExt.Analysis.Scattering.GaugeMap3D
open MathlibExt.Analysis.Scattering.SpanningSolutions3D
open MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)
/-- Real `3 × 3` matrices. -/
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-- The standard basis vector `eᵢ`. -/
local notation "𝐞" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le [Finite ι] {e : ι → ℝ} (he : ∀ l, 0 < e l) :
    ∃ t : ℝ, 0 < t ∧ ∀ l, t ≤ e l := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun l => h.elim l⟩
  · obtain ⟨l, hl⟩ := Finite.exists_min e
    exact ⟨e l, he l, hl⟩

omit [Fintype ι] in
/-- Finitely many numbers have an upper bound that is at least one. -/
theorem exists_one_le_bound [Finite ι] (e : ι → ℝ) : ∃ t : ℝ, 1 ≤ t ∧ ∀ l, e l ≤ t := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, le_rfl, fun l => h.elim l⟩
  · obtain ⟨l, hl⟩ := Finite.exists_max e
    exact ⟨max 1 (e l), le_max_left _ _, fun k => (hl k).trans (le_max_right _ _)⟩

/-- The partial derivatives of a `C¹`-small function are small. -/
theorem abs_pd_le {δ : ℝ} {n : ℕ} {f : R3 → ℝ} (hf : Small n δ f) (hn : 1 ≤ n) (i : Fin 3)
    (x : R3) : |pd f i x| ≤ δ := by
  have h := hf.2 1 hn x
  rw [norm_iteratedFDeriv_one] at h
  refine ((fderiv ℝ f x).le_opNorm (𝐞 i)).trans ?_
  simpa using h

/-- A small perturbation of `γ² · 1` is elliptic, pointwise. -/
theorem flux_lower {γ : R3 → ℝ} {H : M3} {c₀ a : ℝ} {x : R3} (hc : c₀ ≤ γ x ^ 2)
    (hH : ∀ i j, |H i j| ≤ a) (ha : 3 * a ≤ c₀ / 2) (v : Fin 3 → ℝ) :
    c₀ / 2 * ∑ i, v i ^ 2 ≤ ∑ i, (γ x ^ 2 * v i + ∑ j, H i j * v j) * v i := by
  have t : ∀ i j, -(a * ((v i ^ 2 + v j ^ 2) / 2)) ≤ H i j * v j * v i := fun i j => by
    have h3 : |v j| * |v i| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [← sq_abs (v i), ← sq_abs (v j)]; nlinarith [sq_nonneg (|v i| - |v j|)]
    have h4 : |H i j * v j * v i| ≤ a * ((v i ^ 2 + v j ^ 2) / 2) := by
      rw [mul_assoc, abs_mul, abs_mul]
      have := (abs_nonneg _).trans (hH i j)
      gcongr
      exact hH i j
    exact (abs_le.1 h4).1
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hc hs
  have h2 := mul_le_mul_of_nonneg_right ha hs
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  have := t 0 0; have := t 0 1; have := t 0 2; have := t 1 0; have := t 1 1; have := t 1 2
  have := t 2 0; have := t 2 1; have := t 2 2
  nlinarith

/-- **The normal form with any number of solutions.** Let `y_l` solve the equation of `γ² · 1`, with
a dual frame `a`. If `y_l + v_l` solve that of `γ² · 1 + P`, with `v` and `P` small and zero off the
cube, then a small change of coordinates that fixes everything off the open cube turns `γ² · 1 + P`
into `γ² · 1 + H` with `H` small, and `y_l + v_l` into `y_l + w_l` with `(H, w)` a `WeakPair`. -/
theorem exists_weakPair {ℓ R₁ R₀ c₀ : ℝ} (hℓ : 0 < ℓ) (hR₁ : ℓ < R₁) (hR₀ : ℓ < R₀) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (hγc : ∀ x, c₀ ≤ γ x ^ 2)
    {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ ∞ (y l)) (hsol : ∀ l, IsRealSol (isoMat γ) R₀ (y l))
    {a : Fin 3 → ι → R3 → ℝ} (ha : IsFrame y R₁ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (v : ι → R3 → ℝ) (P : R3 → M3), 0 ≤ δ → δ ≤ δ₀ →
      (∀ l, Small 6 δ (v l)) → (∀ l (x : R3), (∃ j, ℓ / 2 ≤ |x j|) → v l x = 0) →
      MSmall 5 δ P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      (∀ l, ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : R3) R₀ →
          ∑ i, ∫ x, (∑ j, (isoMat γ x + P x) i j * (gradVec (y l) x j + gradVec (v l) x j)) *
            gradVec φ x i = 0) →
      ∃ (D : CubeDiffeo (ℓ + 1)) (H : R3 → M3) (w : ι → R3 → ℝ),
        (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
        D.push (fun x => isoMat γ x + P x) = (fun x => isoMat γ x + H x) ∧
        MSmall 5 (C * δ) H ∧ (∀ x, x ∉ boxSetND b3 ℓ → H x = 0) ∧
        WeakPair ℓ (c₀ / 2) (C * δ) y a γ H w := by
  classical
  have hball := boxSetND_subset_closedBall hℓ
  obtain ⟨Ψ, hΨ, hΨ0, d, hd, hΨa⟩ := exists_gauge_map hy hℓ hR₁ ha
  -- the displacement is small
  have hΨk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p => Ψ p k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp hΨ
  choose A hA hΨs using fun k => small_comp_param 6 (hΨk k) ℓ
  obtain ⟨A', hA'1, hA'⟩ := exists_one_le_bound A
  -- the normal form, in the coordinates of space
  obtain ⟨N, hN, δ₁, hδ₁, hnf⟩ := exists_normal_form_inverse hℓ hγ hpos (y := id) (X := id)
    contDiff_id contDiff_id (fun _ => rfl) fun _ => rfl
  -- the displacement of the solutions
  have hpr : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : R3 × (Fin 3 → ℝ) => p.2 k := fun k =>
    contDiff_pi.1 contDiff_snd k
  have hf : ∀ l, ContDiff ℝ ∞ fun p : R3 × (Fin 3 → ℝ) =>
      y l (p.1 + ∑ k, p.2 k • 𝐞 k) := fun l => (hy l).comp (contDiff_fst.add
    (ContDiff.sum fun k _ => ContDiff.smul (f := fun p : R3 × (Fin 3 → ℝ) => p.2 k)
      (g := fun _ => 𝐞 k) (hpr k) contDiff_const))
  choose E hE hEs using fun l => small_comp_param 5 (hf l) ℓ
  obtain ⟨E', hE'1, hE'⟩ := exists_one_le_bound E
  set q : ℝ := (Nat.factorial 5 : ℕ) * 2 ^ 5
  have hq : 1 ≤ q := by simp only [q]; norm_num [Nat.factorial]
  set C : ℝ := N * A' + (q + E' * (q * A')) with hC
  have hCN : N * A' ≤ C := by simp only [C]; have : 0 < E' * (q * A') := by positivity
                              linarith
  have hCw : q + E' * (q * A') ≤ C := by simp only [C]; have : 0 < N * A' := by positivity
                                         linarith
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hCN
  refine ⟨C, hC0, min (min 1 d) (min (δ₁ / A') (min (1 / (q * A')) (c₀ / 2 / (3 * C)))),
    by positivity, fun δ v P hδ0 hδ hv hv0 hP hP0 heq => ?_⟩
  have h1 : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : δ ≤ d := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : A' * δ ≤ δ₁ := (le_div_iff₀' (by positivity)).1
    (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : q * A' * δ ≤ 1 := (le_div_iff₀' (by positivity)).1
    (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h5 : 3 * C * δ ≤ c₀ / 2 := (le_div_iff₀' (by positivity)).1
    (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hvb : ∀ l x, x ∉ Metric.closedBall (0 : R3) ℓ → v l x = 0 := fun l x hx =>
    hv0 l x (exists_le_abs_of_notMem fun h => hx (hball h))
  set v' : Fin 3 → R3 → ℝ := fun k x => Ψ (x, fun l => v l x) k
  have hv' : ∀ k, Small 6 (A' * δ) (v' k) := fun k => by
    have h := hΨs k δ v hδ0 h1 hv hvb
    simp only [hΨ0, PiLp.zero_apply, sub_zero] at h
    exact h.mono (by gcongr; exact hA' k)
  have hv'0 : ∀ k (x : R3), (∃ j, ℓ / 2 ≤ |x j|) → v' k x = 0 := fun k x hx => by
    have : (fun l => v l x) = 0 := funext fun l => hv0 l x hx
    simp only [v', this, hΨ0, PiLp.zero_apply]
  obtain ⟨D, hDfix, hDF, hHs, hH0, hG, hGb⟩ := hnf (A' * δ) v' P h3 hv' hv'0
    (hP.mono (le_mul_of_one_le_left hδ0 hA'1)) hP0
  have hF : ∀ x, D.F x = x + Ψ (x, fun l => v l x) := fun x => by
    ext k; exact hDF x k
  have hGfix : ∀ x, x ∉ boxSetND b3 ℓ → D.G x = x := fun x hx => by
    conv_lhs => rw [← hDfix x (exists_le_abs_of_notMem hx)]
    exact D.left_inv x
  set H : R3 → M3 := fun x => D.push (fun x => isoMat γ x + P x) x - isoMat γ x
  have hpush : D.push (fun x => isoMat γ x + P x) = fun x => isoMat γ x + H x := by
    funext x; simp [H]
  have hHs' : MSmall 5 (C * δ) H := hHs.mono (by
    rw [← mul_assoc]; gcongr)
  set W : ι → R3 → ℝ := fun l z => y l (D.G z) + v l (D.G z)
  have hW : ∀ l, ContDiff ℝ 2 (W l) := fun l =>
    ((contDiff_infty.mp (hy l) 2).comp (D.smooth_G.of_le (by norm_num))).add
      (((hv l).1.of_le (by norm_num)).comp (D.smooth_G.of_le (by norm_num)))
  have hw : ∀ l, ContDiff ℝ 2 fun z => W l z - y l z := fun l =>
    (hW l).sub (contDiff_infty.mp (hy l) 2)
  have hwz : ∀ l x, x ∉ Metric.closedBall (0 : R3) ℓ → W l x - y l x = 0 := fun l x hx => by
    simp only [W, hGfix x fun h => hx (hball h), hvb l x hx, add_zero, sub_self]
  -- the error is small
  have hvG : ∀ l, Small 5 (q * δ) fun z => v l (D.G z) := fun l =>
    ((IsotropicSmallComposition3D.Small.of_le (hv l) (by norm_num)).comp hG hGb).mono
      (le_of_eq (by simp only [q]; ring))
  have hv'G : ∀ k, Small 5 (q * A' * δ) fun z => -v' k (D.G z) := fun k =>
    (((IsotropicSmallComposition3D.Small.of_le (hv' k) (by norm_num)).comp hG hGb).mono
      (le_of_eq (by simp only [q]; ring))).neg
  have hv'Gz : ∀ k x, x ∉ Metric.closedBall (0 : R3) ℓ → -v' k (D.G x) = 0 := fun k x hx => by
    have h : x ∉ boxSetND b3 ℓ := fun h => hx (hball h)
    rw [hGfix x h, hv'0 k x (exists_le_abs_of_notMem h), neg_zero]
  have hGe : ∀ z, D.G z = z + ∑ k, (-v' k (D.G z)) • 𝐞 k := fun z => by
    have h := hF (D.G z)
    rw [D.right_inv] at h
    ext i
    have hi := congrArg (fun u : R3 => u i) h
    simp only [PiLp.add_apply] at hi
    have e : (∑ k, (-v' k (D.G z)) • (𝐞 k : R3)) i = -v' i (D.G z) := by
      fin_cases i <;> simp [Fin.sum_univ_three]
    rw [PiLp.add_apply, e]
    simp only [v']
    linarith
  have hws : ∀ l, Small 5 (C * δ) fun z => W l z - y l z := fun l => by
    have h := hEs l (q * A' * δ) (fun k z => -v' k (D.G z)) (by positivity) h4 hv'G hv'Gz
    have h' := (hvG l).add h
    have e : (fun z => v l (D.G z) + (y l (z + ∑ k, (-v' k (D.G z)) • 𝐞 k) -
        y l (z + ∑ k, (0 : Fin 3 → ℝ) k • 𝐞 k))) = fun z => W l z - y l z := by
      funext z
      rw [← hGe z]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, W]
      ring
    rw [e] at h'
    refine h'.mono ?_
    calc _ ≤ q * δ + E' * (q * A' * δ) := by gcongr; exact hE' l
      _ = (q + E' * (q * A')) * δ := by ring
      _ ≤ _ := by gcongr
  refine ⟨D, H, fun l z => W l z - y l z, hDfix, hpush, hHs', hH0, ?_⟩
  refine ⟨continuous_matrix fun i j => (hHs' i j).1.continuous,
    fun x hx => hH0 x fun h => hx (hball h), fun x i j => (hHs' i j).abs_le x, hw, hwz,
    fun l i x => abs_pd_le (hws l) (by norm_num) i x, fun k z => ?_,
    fun x v => flux_lower (hγc x) (fun i j => (hHs' i j).abs_le x) (by linarith) v, fun l => ?_⟩
  · -- the frame condition
    by_cases hz : D.G z ∈ Metric.closedBall (0 : R3) ℓ
    · have hn : ‖fun l => v l (D.G z)‖ ≤ d :=
        (pi_norm_le_iff_of_nonneg hd.le).2 fun l => ((hv l).abs_le _).trans h2
      have h := hΨa _ hz _ hn k
      rw [← hF, D.right_inv] at h
      exact h
    · have h : z ∉ Metric.closedBall (0 : R3) ℓ := fun h => hz (by
        by_cases hb : z ∈ boxSetND b3 ℓ
        · by_contra hz'
          have h6 : D.F (D.G z) = D.G z :=
            hDfix _ (exists_le_abs_of_notMem fun h => hz' (hball h))
          rw [D.right_inv] at h6
          exact hz' (h6 ▸ h)
        · rwa [hGfix z hb])
      simp only [hwz _ z h, mul_zero, Finset.sum_const_zero]
  · -- the equation
    have hA1 : ∀ i j, ContDiff ℝ 1 fun x => (isoMat γ x + P x) i j := fun i j => by
      refine ContDiff.add ?_ ((hP i j).1.of_le (by norm_num))
      simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
      exact ((hγ.pow 2).of_le (by simp)).mul contDiff_const
    have hWg : ∀ x j, gradVec (W l) x j = pd (y l) j x + pd (fun z => W l z - y l z) j x :=
      fun x j => by
      rw [pd, pd, fderiv_fun_sub ((hW l).differentiable (by norm_num) x)
        ((hy l).differentiable (by simp) x)]
      simp [gradVec]
    have h := weak_eq_push hℓ hR₀ D hDfix hγ hA1 (hy l) ((hv l).1.of_le (by norm_num))
      ((hW l).of_le (by norm_num)) (fun x => by simp only [W, D.left_inv]) (hsol l) (heq l) hH0
      fun x hx j => by
        rw [hWg, pd_zero_off (hwz l) j x hx, add_zero]; rfl
    have e : (fun i x => ((∑ j, H x i j * pd (y l) j x + flux γ H (fun z => W l z - y l z) i x :
        ℝ) : ℂ)) = fun i x => ((∑ j, D.push (fun x => isoMat γ x + P x) x i j * gradVec (W l) x j -
          ∑ j, isoMat γ x i j * gradVec (y l) x j : ℝ) : ℂ) := by
      funext i x
      congr 1
      rw [hpush]
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_isoMat,
        WeakGaugeEstimate3D.flux]
      simp only [hWg, mul_add, Finset.sum_add_distrib]
      simp only [gradVec, pd]
      ring
    rw [e]
    exact h

/-- The closed box lies in the ball of the same size. -/
theorem closedBox_subset_closedBall {L : ℝ} (hL : 0 < L) :
    closedBox3 L ⊆ Metric.closedBall (0 : R3) L := fun x hx => by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨hL.le, ?_⟩
  have h : ∀ j, ‖x j‖ ^ 2 ≤ L ^ 2 / 4 := fun j => by
    have := hx j
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [this.1, this.2]
  rw [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg L]

/-- **Small perturbations with the boundary data of `γ² · 1` are changes of coordinates.** -/
theorem exists_push_eq_any_cube {ℓ c₀ C₀ : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hE₀ : IsAnisoElliptic c₀ C₀ (isoMat γ)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => isoMat γ x i j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
      (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
      (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
      (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x) (hE0 : IsAnisoElliptic c C (isoMat γ)),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 →
      ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
        D.push (fun x => isoMat γ x + P x) = isoMat γ := by
  have hball := boxSetND_subset_closedBall hℓ
  have hA1 : ∀ i j, ContDiff ℝ 1 fun x => isoMat γ x i j := fun i j => by
    simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
    exact ((hγ.pow 2).of_le (by simp)).mul contDiff_const
  have h0c' : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j := fun i j => (hA1 i j).continuous
  have hc₁ : 0 < c₀ / 2 := by linarith
  have hE₁ : IsAnisoElliptic (c₀ / 2) (C₀ + 1) (isoMat γ) :=
    elliptic_mono hE₀ (by linarith) (by linarith)
  have hγc : ∀ x, c₀ ≤ γ x ^ 2 := fun x => by
    have h := ((hE₀ x).2 (Pi.single 0 1)).1
    simp only [dotProduct, Matrix.mulVec, sum_isoMat] at h
    simpa [Fin.sum_univ_three] using h
  -- the cubes, the solutions and the frame
  have hL' : 0 < 2 * ℓ + 1 := by linarith
  have hL : 0 < 2 * ℓ + 2 := by linarith
  have hLL : 2 * ℓ + 1 < 2 * ℓ + 2 := by linarith
  obtain ⟨y, hy, hsol, hspan⟩ := exists_spanning_solutions hγ hpos hL
  have hbox : closedBox3 (2 * ℓ + 1) ⊆ Metric.ball (0 : R3) (2 * ℓ + 2) :=
    (closedBox_subset_closedBall hL').trans (Metric.closedBall_subset_ball hLL)
  have hsp : Spanning (2 * ℓ + 1) y := fun x hx => hspan x (hbox hx)
  obtain ⟨a, ha⟩ := exists_frame hy hL'.le hLL fun x hx v hv => by
    have := hspan x hx (WithLp.toLp 2 v) hv
    funext k
    exact congrArg (fun u : R3 => u k) this
  have haℓ : IsFrame y ℓ a := ⟨ha.1, fun x hx => ha.2 x
    (Metric.closedBall_subset_closedBall (by linarith) hx)⟩
  have hYs : ∀ l, IsRealSol (isoMat γ) (2 * ℓ + 2) (y l) := fun l =>
    isRealSol_of_pointwise hγ (hy l) (hsol l)
  -- the constants
  choose ε₀ hε₀ B hB hcoord using fun l =>
    exists_small_coord hℓ (by linarith : ℓ < 2 * ℓ + 2) hc₁ hγ hpos (hy l) (hYs l) h0c' hE₁
  obtain ⟨e₀, he₀, he₀l⟩ := exists_pos_le hε₀
  obtain ⟨M, hM, hBl⟩ := exists_one_le_bound B
  obtain ⟨N, hN, δ₀, hδ₀, hnf⟩ := exists_weakPair hℓ (by linarith : ℓ < 2 * ℓ + 1)
    (by linarith : ℓ < 2 * ℓ + 2) hc₀ hγ hpos hγc hy hYs ha
  obtain ⟨Dd, hDd⟩ := dataBound_of_equal_dtn hℓ (by linarith : ℓ ≤ 2 * ℓ + 1) hL hLL
    hc₁ hc₀ hA1 hAL hE₁ hE₀ h0c'
  have hRR : ℓ < 2 * ℓ + 2 := by linarith
  obtain ⟨E₂, hE2, sE2, Λ, hΛ, hdiv⟩ := exists_divDefect hℓ.le hRR hc₁ hy haℓ hγ hpos
  obtain ⟨ε₁, hε₁, hvan⟩ := eq_zero_of_unseen_weak hL hL' hLL hc₀ hγ hpos hA1 hE₀
    hAL hy (fun l x hx => hsol l x (Metric.closedBall_subset_ball hLL
      (boxSetND_subset_closedBall hL' hx))) hsp hℓ.le
    hRR (by linarith : 2 * ℓ < 2 * ℓ + 1) haℓ hE2 sE2 hΛ Dd
  obtain ⟨Bn, hBn, hnorm⟩ := exists_smallNorm hℓ hγ hpos
  -- the size of `H`
  set t : ℝ := min (min 1 (ε₁ / 2)) (min (min (c₀ / 2) 1 / 3) (ε₁ / Bn))
  have ht : 0 < t := by positivity
  have t1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : 2 * t ≤ ε₁ := by
    have : t ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have t3 : 3 * t ≤ min (c₀ / 2) 1 := by
    have : t ≤ min (c₀ / 2) 1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have t4 : Bn * t ≤ ε₁ := (le_div_iff₀' hBn).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε, hε, eε, eM, eN⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ e₀ ∧ M * ε ≤ δ₀ ∧ N * (M * ε) ≤ t := by
    have hM0 : 0 < M := by linarith
    refine ⟨min e₀ (min (δ₀ / M) (t / (N * M))), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (le_div_iff₀' hM0).1 ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← mul_assoc]
      exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hc3 : 0 < min (c₀ / 2) 1 := by positivity
  set ε' := min ε (min (c₀ / 2) 1 / 3)
  have hε' : 0 < ε' := by positivity
  have e3 : 3 * ε' ≤ min (c₀ / 2) 1 := by
    have : ε' ≤ min (c₀ / 2) 1 / 3 := min_le_right _ _
    linarith
  have hεε : ε' ≤ ε := min_le_left _ _
  have hM0 : 0 ≤ M := by linarith
  refine ⟨ε', hε', fun c C hc P hPc h0c hE hE0 hP hs hdtn => ?_⟩
  -- ellipticity with the fixed constants
  have hell : ∀ (a : ℝ) (Q : R3 → M3), 3 * a ≤ min (c₀ / 2) 1 → (∀ x, (Q x).IsSymm) →
      (∀ x i j, |Q x i j| ≤ a) → IsAnisoElliptic (c₀ / 2) (C₀ + 1) fun x => isoMat γ x + Q x :=
    fun a Q ha h1 h2 => elliptic_mono (elliptic_add hE₀ h1 h2)
      (by linarith [ha.trans (min_le_left _ _)]) (by linarith [ha.trans (min_le_right _ _)])
  have hsub : ∀ {A₁ A₂ : M3}, A₁.IsSymm → A₂.IsSymm → (A₁ - A₂).IsSymm := fun h1 h2 => h1.sub h2
  have hPE := hell ε' P e3 (fun x => by
    have := hsub (hE x).1 (hE0 x).1
    rwa [add_sub_cancel_left] at this) fun x i j => (hP i j).abs_le x
  have hdtn1 := hasEqual_change hℓ hc hc₁ hPE hE₁ hdtn
  -- the new coordinates
  choose v hv hv0 hveq using fun l => hcoord l ε' P ((hεε.trans eε).trans (he₀l l)) hP hs hPc hPE
    hdtn1
  have hv' : ∀ l, Small 6 (M * ε) (v l) := fun l => (hv l).mono (by gcongr; exact hBl l)
  have hP5 : MSmall 5 (M * ε) P := fun i j =>
    (IsotropicSmallComposition3D.Small.of_le (hP i j) (by norm_num)).mono
      (hεε.trans (le_mul_of_one_le_left hε.le hM))
  obtain ⟨D, H, w, hDfix, hpush, hHs, hH0, hpair⟩ := hnf (M * ε) v P (by positivity) eM hv' hv0 hP5
    hs hveq
  set τ := N * (M * ε)
  have hτ : 0 ≤ τ := hHs.nonneg
  have hP1 : ∀ i j, ContDiff ℝ 1 fun x => (isoMat γ x + P x) i j := fun i j =>
    (hA1 i j).add ((hP i j).1.of_le (by norm_num))
  have hHc : ∀ i j, Continuous fun x => (isoMat γ x + H x) i j := fun i j => by
    have h := (D.contDiff_push hP1 i j).continuous
    rwa [show (fun y => D.push (fun x => isoMat γ x + P x) y i j) =
      fun x => (isoMat γ x + H x) i j from funext fun y => congrFun₂ (congrFun hpush y) i j] at h
  obtain ⟨c', C', hc', hE'⟩ := D.exists_elliptic_push hc hE
  rw [hpush] at hE'
  have hHsy : ∀ x, (H x).IsSymm := fun x => by
    have := hsub (hE' x).1 (hE0 x).1
    rwa [add_sub_cancel_left] at this
  have hHE := hell τ H (by linarith) hHsy hpair.bound
  -- the boundary data
  have hd1 : ∀ (Y : AnisoMatR 3), Y = D.push (fun x => isoMat γ x + P x) →
      ∀ (hYc : ∀ i j, Continuous fun x => Y x i j) (hYE : IsAnisoElliptic (c₀ / 2) (C₀ + 1) Y),
      HasEqualWeakH1AnisoDtN hℓ hc₁ hYc hPc hYE hPE := by
    rintro Y rfl hYc hYE; exact hasEqual_push hℓ hc₁ D hDfix hPc hPE hYc hYE
  have hd2 := hasEqualWeakH1AnisoDtN_trans hℓ hc₁ (hd1 _ hpush.symm hHc hHE) hdtn1
  -- the vanishing theorem
  obtain ⟨Nr, hNr⟩ := hdiv τ H w hτ (eN.trans t1) hpair
  have hτ2 : τ ^ 2 ≤ t := by nlinarith
  have hwg : WeakGauge (2 * ℓ + 1) ℓ y a γ H (ε₁ * √(∫ x, frobSq (H x))) := fun b hb =>
    nearSet_mono (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      (hpair.weakGauge hy hγ.continuous hℓ.le (by linarith) hτ b hb)
  have hfinal : H = 0 := hvan H
    ⟨hpair.cont, hpair.zero_off, hHsy,
      hasCorrectors_of_equal_dtn hℓ hRR hc₁ hγ.continuous hHc h0c hHE hE₁ hH0 hd2⟩
    ((hnorm _ H hHs hH0).mono (by nlinarith)) (hDd H hHc hHE hpair.cont hHsy hH0 hd2)
    Nr (τ ^ 2) (by linarith) hNr hwg
  refine ⟨D, hDfix, ?_⟩
  rw [hpush, hfinal]
  funext x; simp

/-- **Local uniqueness near every smooth isotropic background, on every cube.** Let `γ > 0` be
smooth, with `γ² · 1` elliptic and Lipschitz, and let `ℓ > 0`. There is `ε > 0` such that for `P` of
class `C¹⁸`, zero off the cube `Q_ℓ` and `ε`-small in `C¹⁸`, the conductivity `γ² · 1 + P` has the
same Dirichlet-to-Neumann map as `γ² · 1` if and only if it is the push-forward of `γ² · 1` by a
`C³` diffeomorphism that fixes everything off the open cube. -/
theorem local_uniqueness_any_cube {ℓ c₀ C₀ : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hE₀ : IsAnisoElliptic c₀ C₀ (isoMat γ)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => isoMat γ x i j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ) (hc : 0 < c) (P : R3 → M3)
      (hPc : ∀ i j, Continuous fun x => (isoMat γ x + P x) i j)
      (h0c : ∀ i j : Fin 3, Continuous fun x => isoMat γ x i j)
      (hE : IsAnisoElliptic c C fun x => isoMat γ x + P x) (hE0 : IsAnisoElliptic c C (isoMat γ)),
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      (HasEqualWeakH1AnisoDtN hℓ hc hPc h0c hE hE0 ↔
        ∃ D : CubeDiffeo (ℓ + 1), (∀ x : R3, (∃ j, ℓ / 2 ≤ |x j|) → D.F x = x) ∧
          (fun x => isoMat γ x + P x) = D.push (isoMat γ)) := by
  obtain ⟨ε, hε, h⟩ := exists_push_eq_any_cube hℓ hc₀ hγ hpos hE₀ hAL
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

end MathlibExt.Analysis.Scattering.IsotropicAnyCube3D
