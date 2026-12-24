/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Local Nonlinear Anisotropic 3D Calderón Uniqueness up to Diffeomorphism & Linearized Gauge Kernel
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LocalAnisotropicCalderonDiffeo3DChallenge
open MeasureTheory Metric Set Matrix
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ x : Rd d, (A x).IsSymm ∧
    ∀ ξ : Fin d → ℝ,
      c_min * (∑ i, ξ i ^ 2) ≤ dotProduct ξ ((A x).mulVec ξ) ∧
      dotProduct ξ ((A x).mulVec ξ) ≤ C_max * (∑ i, ξ i ^ 2)

noncomputable def sqIsoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => (γ x) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def MSmall (n : ℕ) (δ : ℝ) (M : R3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i j : Fin 3, ContDiff ℝ n (fun x => M x i j) ∧
    ∀ k ≤ n, ∀ x : R3, ‖iteratedFDeriv ℝ k (fun y => M y i j) x‖ ≤ δ

noncomputable def clmToMat (L : R3 →L[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i

noncomputable def pushforwardMatAt (J A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)

noncomputable def diffeoPush (F G : R3 → R3) (A : AnisoMatR 3) (y : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  pushforwardMatAt (clmToMat (fderiv ℝ F (G y))) (A (G y))

abbrev E9 := EuclideanSpace ℝ (Fin 3 × Fin 3)
noncomputable abbrev L2M (L : ℝ) := Lp E9 2 (μBox3 L)

noncomputable def gaugeDir (V : R3 → R3) (A₀ : AnisoMatR 3) : AnisoMatR 3 :=
  fun y =>
    let J := clmToMat (fderiv ℝ V y)
    J * A₀ y + A₀ y * Jᵀ - J.trace • A₀ y -
      Matrix.of fun i j => fderiv ℝ (fun z => A₀ z i j) y (V y)

def gaugeClosureSet (L : ℝ) (A₀ : AnisoMatR 3) : Set (L2M L) :=
  (Submodule.span ℝ { g : L2M L |
    ∃ (V : R3 → R3) (K : Set R3), ContDiff ℝ 2 V ∧ IsCompact K ∧
      (∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2) ∧ (∀ x, x ∉ K → V x = 0) ∧
      (g : R3 → E9) =ᵐ[μBox3 L] fun x => WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => gaugeDir V A₀ x p.1 p.2) }).topologicalClosure

def HasZeroSubCubeLinData (L' L : ℝ) (A₀ : AnisoMatR 3) (Z : L2M L') : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H Ug Uh : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₀ Ug → Ug - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₀ Uh → Uh - H ∈ H10Box3 L →
      ∫ x, (∑ i : Fin 3, ∑ j : Fin 3,
        (Z x : E9) (i, j) * ((Uh x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (Ug x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L') = 0

/-- **Local Nonlinear Anisotropic 3D Calderón Uniqueness Near Every Smooth Isotropic Conductivity:**
for any cube `Q_ℓ` (`ℓ > 0`) and any smooth positive isotropic background `γ² I` (`γ ∈ C^∞`,
`γ > 0`, `γ² I` uniformly elliptic and globally Lipschitz), there exists `ε > 0` such that any
anisotropic perturbation `γ² I + P` with `P` vanishing outside `Q_ℓ`, `P ∈ C^{18}` with all
derivatives up to order `18` bounded by `ε`, and both `γ² I + P` and `γ² I` uniformly elliptic
(and continuous) has the same weak `H¹(Q_ℓ)` Dirichlet-to-Neumann pairings as `γ² I` if and only if
`γ² I + P = F_*(γ² I)` for a `C³` diffeomorphism `F : ℝ³ → ℝ³` (with `C³` inverse `G`) fixing
every point outside the open cube `(-ℓ/2, ℓ/2)³`. -/
theorem local_anisotropic_calderon_uniqueness_near_isotropic_3D_H1
    {ℓ c₀ C₀ : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ) (hpos : ∀ x, 0 < γ x)
    (hE₀ : IsAnisoElliptic c₀ C₀ (sqIsoMat3 γ)) {KA : NNReal}
    (hAL : ∀ i j, LipschitzWith KA fun x => sqIsoMat3 γ x i j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ), 0 < c → ∀ (P : R3 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, Continuous fun x => (sqIsoMat3 γ x + P x) i j) →
      (∀ i j : Fin 3, Continuous fun x => sqIsoMat3 γ x i j) →
      IsAnisoElliptic c C (fun x => sqIsoMat3 γ x + P x) →
      IsAnisoElliptic c C (sqIsoMat3 γ) →
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 ℓ → P x = 0) →
      (HasEqualWeakH1AnisoDtN ℓ (fun x => sqIsoMat3 γ x + P x) (sqIsoMat3 γ) ↔
        ∃ (F G : R3 → R3), ContDiff ℝ 3 F ∧ ContDiff ℝ 3 G ∧
          (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) ∧
          (∀ x : R3, (∃ j : Fin 3, ℓ / 2 ≤ |x j|) → F x = x) ∧
          (fun x => sqIsoMat3 γ x + P x) = diffeoPush F G (sqIsoMat3 γ)) := by
  sorry

/-- **Local Nonlinear Anisotropic 3D Calderón Uniqueness Near the Identity `I`:**
specialization to `A₀ = I` on any cube `Q_L` (`L > 0`): for `P ∈ C^{18}` supported in `Q_L` and
`ε`-small in `C^{18}`, `I + P` and `I` have equal weak `H¹(Q_L)` Dirichlet-to-Neumann pairings if
and only if `I + P = F_*(I)` for a `C³` diffeomorphism `F` fixing every point outside `(-L/2, L/2)³`. -/
theorem local_anisotropic_calderon_uniqueness_near_one_3D_H1 {L : ℝ} (hL : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c C : ℝ), 0 < c → ∀ (P : R3 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, Continuous fun x => ((1 : Matrix (Fin 3) (Fin 3) ℝ) + P x) i j) →
      IsAnisoElliptic c C (fun x => (1 : Matrix (Fin 3) (Fin 3) ℝ) + P x) →
      IsAnisoElliptic c C (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
      MSmall 18 ε P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
      (HasEqualWeakH1AnisoDtN L (fun x => (1 : Matrix (Fin 3) (Fin 3) ℝ) + P x) (fun _ => 1) ↔
        ∃ (F G : R3 → R3), ContDiff ℝ 3 F ∧ ContDiff ℝ 3 G ∧
          (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) ∧
          (∀ x : R3, (∃ j : Fin 3, L / 2 ≤ |x j|) → F x = x) ∧
          (fun x => (1 : Matrix (Fin 3) (Fin 3) ℝ) + P x) = diffeoPush F G (fun _ => 1)) := by
  sorry

/-- **Linearized Anisotropic Calderón Kernel at a Genuinely Non-Scalar Push-Forward Background:**
for any `0 < L' < L`, there exists a `C¹` uniformly elliptic anisotropic matrix field `A₀` on `ℝ³`
which is NOT a scalar multiple of the identity at the origin (`∀ s, A₀ 0 ≠ s • 1`) such that for
every a.e. symmetric `Z ∈ L²(Q_{L'})^{3×3}`, `Z` has vanishing linearized weak Dirichlet-to-Neumann
data on `Q_{L'} ⊂ Q_L` if and only if `Z` belongs to the `L²(Q_{L'})`-closure of compactly supported
`C²` infinitesimal diffeomorphism gauge directions `gaugeClosureSet L' A₀`. -/
theorem linearized_aniso_calderon_nonscalar_pushforward_kernel_3D
    {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) :
    ∃ (A₀ : AnisoMatR 3) (c C : ℝ), 0 < c ∧ (∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) ∧
      IsAnisoElliptic c C A₀ ∧ (∀ s : ℝ, A₀ 0 ≠ s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), ∀ i j : Fin 3, (Z x : E9) (j, i) = (Z x : E9) (i, j)) →
        (HasZeroSubCubeLinData L' L A₀ Z ↔ Z ∈ gaugeClosureSet L' A₀) := by
  sorry

/-- **Counterexample Showing Symmetry Is Essential in the Linearized Anisotropic Kernel:**
for EVERY `0 < L' < L` and EVERY `C¹`, globally Lipschitz, uniformly elliptic background `A₀`,
there exists a non-symmetric `Z ∈ L²(Q_{L'})^{3×3}` with vanishing linearized weak DtN data on
`Q_{L'} ⊂ Q_L` that does NOT belong to `gaugeClosureSet L' A₀`. -/
theorem linearized_aniso_calderon_nonsymmetric_counterexample_3D
    {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : NNReal} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) :
    ∃ Z : L2M L', HasZeroSubCubeLinData L' L A₀ Z ∧ Z ∉ gaugeClosureSet L' A₀ := by
  sorry

end LocalAnisotropicCalderonDiffeo3DChallenge
end
