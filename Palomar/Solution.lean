/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import LocalAnisotropicCalderonDiffeo3D

/-!
# Solution: Local Nonlinear Anisotropic 3D Calderón Uniqueness up to Diffeomorphism & Linearized Gauge Kernel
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

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq := congrArg closure hset
  have hmem : U ∈ H10Box3 L ↔
      U' ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    Iff.of_eq (congrArg (U' ∈ ·) hcl_eq)
  exact hmem.trans (mem_closure_ext_h10Pre_iff hL U')

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

end H1Bridge

private lemma hasEqualWeakH1AnisoDtN_iff {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous fun x => A₁ x i j)
    (hA₂ : ∀ i j : Fin 3, Continuous fun x => A₂ x i j)
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂) :
    HasEqualWeakH1AnisoDtN L A₁ A₂ ↔
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂ := by
  constructor
  · intro hdtn g h hg hh
    let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
    let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
    let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₁ hE₁ G
    let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₂ hE₂ G
    exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
      (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
      (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
      ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hA₁ hE₁ G⟩)
      ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hA₁ hE₁ G⟩)
      ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hA₂ hE₂ G⟩)
      ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hA₂ hE₂ G⟩)
  · intro hdtn g h hg hh G H U₁ U₂ hG hH hU₁h hU₁b hU₂h hU₂b
    have hGeq := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
    have hHeq := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
    let G' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
    let H' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
    obtain ⟨hU₁m, hU₁0⟩ := (isWeakH1AnisoHarmonic_iff hL _ U₁).mp hU₁h
    obtain ⟨_, hU₁sub⟩ := (mem_H10Box3_iff hL (U₁ - G)).mp hU₁b
    obtain ⟨hU₂m, hU₂0⟩ := (isWeakH1AnisoHarmonic_iff hL _ U₂).mp hU₂h
    obtain ⟨_, hU₂sub⟩ := (mem_H10Box3_iff hL (U₂ - G)).mp hU₂b
    have hU₁eq : (⟨U₁, hU₁m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₁ hE₁ G' :=
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique hL hc hA₁ hE₁
        (by convert hU₁sub using 1; apply Subtype.ext; exact congrArg (U₁ - ·) hGeq.symm) hU₁0
    have hU₂eq : (⟨U₂, hU₂m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₂ hE₂ G' :=
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique hL hc hA₂ hE₂
        (by convert hU₂sub using 1; apply Subtype.ext; exact congrArg (U₂ - ·) hGeq.symm) hU₂0
    have hU₁v : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₁ hE₁ G').1 :=
      congrArg Subtype.val hU₁eq
    have hU₂v : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA₂ hE₂ G').1 :=
      congrArg Subtype.val hU₂eq
    rw [hHeq, hU₁v, hU₂v]
    exact hdtn g h hg hh

private lemma diffeo_exists_iff {ℓ : ℝ} (_hℓ : 0 < ℓ) (A B : AnisoMatR 3) :
    (∃ D : MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo (ℓ + 1),
      (∀ x : R3, (∃ j : Fin 3, ℓ / 2 ≤ |x j|) → D.F x = x) ∧ B = D.push A) ↔
    (∃ (F G : R3 → R3), ContDiff ℝ 3 F ∧ ContDiff ℝ 3 G ∧
      (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) ∧
      (∀ x : R3, (∃ j : Fin 3, ℓ / 2 ≤ |x j|) → F x = x) ∧ B = diffeoPush F G A) := by
  constructor
  · rintro ⟨D, hfix, hpush⟩
    exact ⟨D.F, D.G, D.smooth_F, D.smooth_G, D.left_inv, D.right_inv, hfix, hpush⟩
  · rintro ⟨F, G, hF, hG, hGF, hFG, hfix, hpush⟩
    let D : MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo (ℓ + 1) := {
      F := F, G := G,
      K := MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.closedBox3 ℓ,
      smooth_F := hF, smooth_G := hG, left_inv := hGF, right_inv := hFG,
      compact := MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isCompact_closedBox3 ℓ,
      inside := fun x hx i => by
        have hi := hx i
        rw [Set.mem_Icc] at hi
        have habs : |x i| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
        linarith
      fix := fun x hx => by
        apply hfix x
        by_contra hall
        push Not at hall
        exact hx (fun i => Set.mem_Icc.mpr ⟨by linarith [(abs_lt.mp (hall i)).1], by linarith [(abs_lt.mp (hall i)).2]⟩)
    }
    exact ⟨D, hfix, hpush⟩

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
  obtain ⟨ε, hε, H⟩ := MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.local_uniqueness_any_cube
    hℓ hc₀ hγ hpos hE₀ hAL
  refine ⟨ε, hε, fun c C hc P hPc h0c hE hE0 hP hs => ?_⟩
  rw [hasEqualWeakH1AnisoDtN_iff hℓ hc hPc h0c hE hE0, ← diffeo_exists_iff hℓ]
  exact H c C hc P hPc h0c hE hE0 hP hs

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
  obtain ⟨ε, hε, H⟩ := MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D.local_uniqueness hL
  refine ⟨ε, hε, fun c C hc P hPc hE hE1 hP hs => ?_⟩
  have h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun _ _ => continuous_const
  rw [hasEqualWeakH1AnisoDtN_iff hL hc hPc h1c hE hE1, ← diffeo_exists_iff hL]
  exact H c C hc P hPc h1c hE hE1 hP hs

private lemma mem_gaugeClosureSet_iff (L : ℝ) (A₀ : AnisoMatR 3) (Z : L2M L) :
    Z ∈ gaugeClosureSet L A₀ ↔
      Z ∈ MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeClosure L A₀ := by
  have hset : ({ g : MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.L2M L |
      ∃ (V : R3 → R3) (K : Set R3), ContDiff ℝ 2 V ∧ IsCompact K ∧
        (∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2) ∧ (∀ x, x ∉ K → V x = 0) ∧
        (g : R3 → E9) =ᵐ[μBox3 L] fun x => WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => gaugeDir V A₀ x p.1 p.2) }) =
      MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeL2Set L A₀ := by
    ext g
    constructor
    · rintro ⟨V, K, hV, hK, hin, hvan, hae⟩
      exact ⟨V, K, ⟨hV, hK, hin, hvan⟩, hae⟩
    · rintro ⟨V, K, hF, hae⟩
      exact ⟨V, K, hF.smooth, hF.compact, hF.inside, hF.vanish, hae⟩
  have hcl : closure (Submodule.span ℝ ({ g : MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.L2M L |
      ∃ (V : R3 → R3) (K : Set R3), ContDiff ℝ 2 V ∧ IsCompact K ∧
        (∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2) ∧ (∀ x, x ∉ K → V x = 0) ∧
        (g : R3 → E9) =ᵐ[μBox3 L] fun x => WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => gaugeDir V A₀ x p.1 p.2) }) :
        Set (MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.L2M L)) =
      (MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeClosure L A₀ :
        Set (MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.L2M L)) := by
    rw [hset]
    rfl
  exact Iff.of_eq (congrArg (Z ∈ ·) hcl)

private lemma hasZeroSubCubeLinData_iff {L' L c C : ℝ} (hL : 0 < L) (hL'L : L' < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : NNReal} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) (Z : L2M L') :
    HasZeroSubCubeLinData L' L A₀ Z ↔
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        ⟪Z, MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.liftData L' hL hc hA hE hg hh⟫ = 0 := by
  have hAc : ∀ i j : Fin 3, Continuous fun x => A₀ x i j := fun i j => (hA i j).continuous
  let hE' : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic c C A₀ := hE
  constructor
  · intro hz g h hg hh
    let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
    let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
    let Ug := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' G
    let Uh := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' H
    change ⟪Z, MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCubeData L' Uh Ug⟫ = 0
    rw [MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_subCubeData_eq
        (MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_liftData hL hL'L hc hA hAL hE' H G)]
    exact hz g h hg hh G.1 H.1 Ug.1 Uh.1
      (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
      (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
      ((isWeakH1AnisoHarmonic_iff hL _ Ug.1).mpr ⟨Ug.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hAc hE' G⟩)
      ((mem_H10Box3_iff hL (Ug.1 - G.1)).mpr ⟨(Ug - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hAc hE' G⟩)
      ((isWeakH1AnisoHarmonic_iff hL _ Uh.1).mpr ⟨Uh.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hAc hE' H⟩)
      ((mem_H10Box3_iff hL (Uh.1 - H.1)).mpr ⟨(Uh - H).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hAc hE' H⟩)
  · intro hz g h hg hh G H Ug Uh hG hH hUgh hUgb hUhh hUhb
    have hGeq := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
    have hHeq := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
    let G' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
    let H' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
    obtain ⟨hUgm, hUg0⟩ := (isWeakH1AnisoHarmonic_iff hL _ Ug).mp hUgh
    obtain ⟨_, hUgsub⟩ := (mem_H10Box3_iff hL (Ug - G)).mp hUgb
    obtain ⟨hUhm, hUh0⟩ := (isWeakH1AnisoHarmonic_iff hL _ Uh).mp hUhh
    obtain ⟨_, hUhsub⟩ := (mem_H10Box3_iff hL (Uh - H)).mp hUhb
    have hUgeq : (⟨Ug, hUgm⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' G' :=
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique hL hc hAc hE'
        (by convert hUgsub using 1; apply Subtype.ext; exact congrArg (Ug - ·) hGeq.symm) hUg0
    have hUheq : (⟨Uh, hUhm⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' H' :=
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique hL hc hAc hE'
        (by convert hUhsub using 1; apply Subtype.ext; exact congrArg (Uh - ·) hHeq.symm) hUh0
    have hUgv : Ug = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' G').1 :=
      congrArg Subtype.val hUgeq
    have hUhv : Uh = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' H').1 :=
      congrArg Subtype.val hUheq
    rw [hUgv, hUhv]
    have hinner : ⟪Z, MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCubeData L'
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' H')
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hAc hE' G')⟫ = 0 :=
      hz g h hg hh
    rw [MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_subCubeData_eq
        (MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_liftData hL hL'L hc hA hAL hE' H' G')] at hinner
    exact hinner

theorem linearized_aniso_calderon_nonscalar_pushforward_kernel_3D
    {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) :
    ∃ (A₀ : AnisoMatR 3) (c C : ℝ), 0 < c ∧ (∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) ∧
      IsAnisoElliptic c C A₀ ∧ (∀ s : ℝ, A₀ 0 ≠ s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), ∀ i j : Fin 3, (Z x : E9) (j, i) = (Z x : E9) (i, j)) →
        (HasZeroSubCubeLinData L' L A₀ Z ↔ Z ∈ gaugeClosureSet L' A₀) := by
  obtain ⟨D, c', C', hc', hA', hE', hns, _, hker⟩ :=
    MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_nonscalar_push
      (γ := fun _ => 1) (c := 1) (C := 1) (KA := 0) hL hL' hL'L one_pos contDiff_const
      (fun _ => one_pos) (by simpa using MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isAnisoElliptic_one')
      (fun _ _ => LipschitzWith.const _)
  obtain ⟨KA', hAL'⟩ := D.exists_lipschitz_push
    (A := fun _ : R3 => ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (fun _ _ => contDiff_const) (fun _ _ => LipschitzWith.const _)
  refine ⟨D.push (fun _ : R3 => ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
    c', C', hc', hA', hE', hns, fun Z hsym => ?_⟩
  rw [hasZeroSubCubeLinData_iff hL hL'L hc' hA' hAL' hE', mem_gaugeClosureSet_iff]
  refine hker Z ?_
  filter_upwards [hsym] with x hx
  ext i j
  exact hx i j

theorem linearized_aniso_calderon_nonsymmetric_counterexample_3D
    {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) (hc : 0 < c)
    {A₀ : AnisoMatR 3} (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j)
    {KA : NNReal} (hAL : ∀ i j, LipschitzWith KA fun x => A₀ x i j)
    (hE : IsAnisoElliptic c C A₀) :
    ∃ Z : L2M L', HasZeroSubCubeLinData L' L A₀ Z ∧ Z ∉ gaugeClosureSet L' A₀ := by
  obtain ⟨Z, hdata, hnot⟩ :=
    MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_kernel_not_mem_gaugeClosure
      hL hL' hL'L hc hA hAL hE
  exact ⟨Z, (hasZeroSubCubeLinData_iff hL hL'L hc hA hAL hE Z).mpr hdata,
    fun hmem => hnot ((mem_gaugeClosureSet_iff L' A₀ Z).mp hmem)⟩

end LocalAnisotropicCalderonDiffeo3DChallenge
end
