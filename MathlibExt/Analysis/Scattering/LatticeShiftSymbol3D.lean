/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# A lattice shift that keeps the complex-exponential symbol away from zero (`AH79B` rung 5)

For `ζ = σ + iτ` with `|σ| = |τ| ≥ r`, `σ ⊥ τ` (so `ζ·ζ = 0`), conjugating the Laplacian by
`e^{ζ·x}` gives the symbol `p(κ) = -(θ²|κ|² + 2θ τ·κ) + 2iθ σ·κ` at frequency `θκ`. It vanishes on a
circle, which a lattice may hit. `exists_shift` (**capstone**): there is `c = c(θ, r) > 0` such
that for every such `ζ` some shift `t ∈ [0,1)³` has `|p(k + t)| ≥ c` for every `k ∈ ℤ³`.

Proof: `{|p| < c}` lies in a slab of width `O(c/|ζ|)` and in a spherical shell; its volume is at
most `C c^{3/2}`, uniformly for `|ζ| ≥ r` (`volume_bad_le`). If the volume is below `1`, the lattice
translates of the set do not cover the unit cube (`exists_shift_of_volume_lt_one`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice point `k + t`. -/
def lat (k : Fin 3 → ℤ) (t : Fin 3 → ℝ) : R3 := WithLp.toLp 2 fun i => (k i : ℝ) + t i

@[simp] theorem lat_apply (k : Fin 3 → ℤ) (t : Fin 3 → ℝ) (i : Fin 3) :
    lat k t i = (k i : ℝ) + t i := rfl

/-! ## Translates of a set of volume below one do not cover the unit cube -/

/-- **Pigeonhole.** -/
theorem exists_shift_of_volume_lt_one {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B)
    (hv : volume B < 1) : ∃ t : Fin 3 → ℝ, (∀ i, t i ∈ Ico (0 : ℝ) 1) ∧
      ∀ k : Fin 3 → ℤ, (fun i => (k i : ℝ) + t i) ∉ B := by
  by_contra hcon
  push Not at hcon
  set Q : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ico (0 : ℝ) 1 with hQ
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQv : volume Q = 1 := by rw [hQ, Real.volume_pi_Ico]; simp
  let sh : (Fin 3 → ℤ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun k t i => (k i : ℝ) + t i
  have hsh : ∀ k, MeasurePreserving (sh k) volume volume := fun k =>
    measurePreserving_add_left volume fun i => (k i : ℝ)
  let D : (Fin 3 → ℤ) → Set (Fin 3 → ℝ) := fun k => {y | ∀ i, ⌊y i⌋ = k i}
  have hDm : ∀ k, MeasurableSet (D k) := fun k => by
    have : D k = ⋂ i, (fun y : Fin 3 → ℝ => ⌊y i⌋) ⁻¹' {k i} := by ext y; simp [D]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (Int.measurable_floor.comp (measurable_pi_apply i)) (measurableSet_singleton _)
  have hDd : Pairwise (Function.onFun Disjoint fun k => B ∩ D k) := fun k l hkl => by
    refine Set.disjoint_left.2 fun y hy hy' => hkl (funext fun i => ?_)
    rw [← hy.2 i, ← hy'.2 i]
  have hcov : Q ⊆ ⋃ k, sh k ⁻¹' (B ∩ D k) := fun t ht => by
    have ht' : ∀ i, t i ∈ Ico (0 : ℝ) 1 := fun i => ht i (mem_univ i)
    obtain ⟨k, hk⟩ := hcon t ht'
    refine mem_iUnion.2 ⟨k, hk, fun i => ?_⟩
    simp only [sh, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 (ht' i), add_zero]
  have h1 : (1 : ℝ≥0∞) ≤ volume B := by
    calc (1 : ℝ≥0∞) = volume Q := hQv.symm
      _ ≤ volume (⋃ k, sh k ⁻¹' (B ∩ D k)) := measure_mono hcov
      _ ≤ ∑' k, volume (sh k ⁻¹' (B ∩ D k)) := measure_iUnion_le _
      _ = ∑' k, volume (B ∩ D k) := by
          congr 1; funext k
          exact (hsh k).measure_preimage (hB.inter (hDm k)).nullMeasurableSet
      _ = volume (⋃ k, B ∩ D k) := (measure_iUnion hDd fun k => hB.inter (hDm k)).symm
      _ ≤ volume B := measure_mono (iUnion_subset fun k => inter_subset_left)
  exact absurd hv (not_lt.2 h1)

/-! ## The volume of the bad set -/

/-- `|{y : |y² - m| < d}| ≤ 4 √d`, in the form `2 √(2d)`. -/
theorem volume_sq_sub_lt_le (m : ℝ) {d : ℝ} (hd : 0 < d) :
    volume {y : ℝ | |y ^ 2 - m| < d} ≤ ENNReal.ofReal (2 * √(2 * d)) := by
  have hle : √(m + d) - √(m - d) ≤ √(2 * d) := by
    have h : √(m + d) ≤ √(max (m - d) 0) + √(2 * d) := by
      refine (Real.sqrt_le_sqrt (?_ : m + d ≤ max (m - d) 0 + 2 * d)).trans
        ?_
      · have := le_max_left (m - d) 0; linarith
      · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e1 := Real.sq_sqrt (le_max_right (m - d) 0)
        have e2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * d)
        have e3 : 0 ≤ √(max (m - d) 0) * √(2 * d) := by positivity
        nlinarith
    have h2 : √(max (m - d) 0) = √(m - d) := by
      rcases le_total (m - d) 0 with h' | h'
      · rw [max_eq_right h', Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h']
      · rw [max_eq_left h']
    rw [h2] at h; linarith
  have hsub : {y : ℝ | |y ^ 2 - m| < d} ⊆
      Icc (-√(m + d)) (-√(m - d)) ∪ Icc (√(m - d)) (√(m + d)) := by
    intro y hy
    rw [mem_ofPred_eq, abs_lt] at hy
    have h1 : √(m - d) ≤ |y| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hy.1])
    have h2 : |y| ≤ √(m + d) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hy.2])
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1 h2; exact Or.inr ⟨h1, h2⟩
    · rw [abs_of_nonpos h] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc]
  have e : -√(m - d) - -√(m + d) = √(m + d) - √(m - d) := by ring
  rw [e, two_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hle) (ENNReal.ofReal_le_ofReal hle)

/-- The bad set in coordinates: `|y₀| < w`, `|y₀² + (y₁ + a)² + y₂² - a²| < d`. -/
theorem volume_shell_le (a : ℝ) {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    volume {y : Fin 3 → ℝ | |y 0| < w ∧ |y 0 ^ 2 + (y 1 + a) ^ 2 + y 2 ^ 2 - a ^ 2| < d} ≤
      ENNReal.ofReal (2 * √(2 * d) * (2 * w * (2 * √(a ^ 2 + d)))) := by
  set B := {y : Fin 3 → ℝ | |y 0| < w ∧ |y 0 ^ 2 + (y 1 + a) ^ 2 + y 2 ^ 2 - a ^ 2| < d}
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter (s₁ := {y : Fin 3 → ℝ | |y 0| < _})
      (s₂ := {y : Fin 3 → ℝ | |_| < _}) ?_ ?_
    · exact measurableSet_lt (measurable_pi_apply 0).abs measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hE : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  have h1 : volume B = volume (E.symm ⁻¹' B) :=
    (hE.symm.measure_preimage hBm.nullMeasurableSet).symm
  have hm' : MeasurableSet (E.symm ⁻¹' B) := E.symm.measurable hBm
  set D : Set (Fin 2 → ℝ) :=
    Icc ![-w, -a - √(a ^ 2 + d)] ![w, -a + √(a ^ 2 + d)] with hD
  have hy : ∀ (u : ℝ) (v : Fin 2 → ℝ), E.symm (u, v) 0 = v 0 ∧ E.symm (u, v) 1 = v 1 ∧
      E.symm (u, v) 2 = u := fun u v => ⟨rfl, rfl, rfl⟩
  have hslice : ∀ v : Fin 2 → ℝ, volume ((fun u => (u, v)) ⁻¹' (E.symm ⁻¹' B)) ≤
      D.indicator (fun _ => ENNReal.ofReal (2 * √(2 * d))) v := by
    intro v
    by_cases hv : v ∈ D
    · rw [indicator_of_mem hv]
      refine (measure_mono fun u hu => ?_).trans
        (volume_sq_sub_lt_le (a ^ 2 - v 0 ^ 2 - (v 1 + a) ^ 2) hd)
      obtain ⟨-, h⟩ := hu
      obtain ⟨e0, e1, e2⟩ := hy u v
      rw [e0, e1, e2] at h
      rw [mem_ofPred_eq]
      convert h using 2; ring
    · rw [indicator_of_notMem hv]
      refine le_of_eq (measure_mono_null (t := ∅) (fun u hu => hv ?_) measure_empty)
      obtain ⟨h0, h⟩ := hu
      obtain ⟨e0, e1, e2⟩ := hy u v
      rw [e0, e1, e2] at h
      rw [e0] at h0
      have h0' := abs_lt.1 h0
      have h' := abs_lt.1 h
      have h3 : |v 1 + a| ≤ √(a ^ 2 + d) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [h'.2, sq_nonneg (v 0), sq_nonneg u])
      have h3' := abs_le.1 h3
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  have hDv : volume D = ENNReal.ofReal (2 * w * (2 * √(a ^ 2 + d))) := by
    rw [hD, Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.ofReal_mul (by positivity)]
    congr 2
    · simp; ring
    · simp; ring
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hm']
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, hDv,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The conjugated symbol is small at `κ`. -/
def Bad (θ c : ℝ) (σ τ : R3) : Set R3 :=
  {κ | |θ ^ 2 * ‖κ‖ ^ 2 + 2 * θ * ⟪τ, κ⟫_ℝ| < c ∧ |2 * θ * ⟪σ, κ⟫_ℝ| < c}

theorem isOpen_Bad (θ c : ℝ) (σ τ : R3) : IsOpen (Bad θ c σ τ) := by
  refine IsOpen.inter (s := {κ : R3 | |_| < c}) (t := {κ : R3 | |_| < c}) ?_ ?_
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

theorem volume_Bad_le {θ c n : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hn : 0 < n) {σ τ : R3}
    (hσ : ‖σ‖ = n) (hτ : ‖τ‖ = n) (hστ : ⟪σ, τ⟫_ℝ = 0) :
    volume (Bad θ c σ τ) ≤ ENNReal.ofReal (2 * √(2 * (c / θ ^ 2)) *
      (2 * (c / (2 * θ * n)) * (2 * √((n / θ) ^ 2 + c / θ ^ 2)))) := by
  -- an orthonormal basis starting with `σ/n, τ/n`
  let v : Fin 3 → R3 := ![n⁻¹ • σ, n⁻¹ • τ, 0]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict v) := by
    have h0 : ‖v 0‖ = 1 := by simp [v, norm_smul, hσ, abs_of_pos hn, hn.ne']
    have h1 : ‖v 1‖ = 1 := by simp [v, norm_smul, hτ, abs_of_pos hn, hn.ne']
    have h01 : ⟪v 0, v 1⟫_ℝ = 0 := by simp [v, inner_smul_left, inner_smul_right, hστ]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact h0
      · exact h1
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · exact h01
      · change ⟪v 1, v 0⟫_ℝ = 0
        rw [real_inner_comm]; exact h01
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = n⁻¹ • σ := hb 0 (by simp)
  have hb1 : b 1 = n⁻¹ • τ := hb 1 (by simp)
  have hσ' : σ = n • b 0 := by rw [hb0, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hτ' : τ = n • b 1 := by rw [hb1, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set B := {y : Fin 3 → ℝ | |y 0| < c / (2 * θ * n) ∧
    |y 0 ^ 2 + (y 1 + n / θ) ^ 2 + y 2 ^ 2 - (n / θ) ^ 2| < c / θ ^ 2}
  let F : R3 → (Fin 3 → ℝ) := fun κ => (b.repr κ).ofLp
  have hF : MeasurePreserving F volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
  have hsub : Bad θ c σ τ ⊆ F ⁻¹' B := by
    intro κ hκ
    obtain ⟨h1, h2⟩ := hκ
    have e0 : F κ 0 = ⟪b 0, κ⟫_ℝ := b.repr_apply_apply κ 0
    have e1 : F κ 1 = ⟪b 1, κ⟫_ℝ := b.repr_apply_apply κ 1
    have hN : ‖κ‖ ^ 2 = F κ 0 ^ 2 + F κ 1 ^ 2 + F κ 2 ^ 2 := by
      rw [← b.repr.norm_map κ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [F]
    rw [hτ', inner_smul_left, ← e1, hN] at h1
    rw [hσ', inner_smul_left, ← e0] at h2
    simp only [conj_trivial] at h1 h2
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      have : |2 * θ * (n * F κ 0)| = |F κ 0| * (2 * θ * n) := by
        rw [show 2 * θ * (n * F κ 0) = F κ 0 * (2 * θ * n) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * θ * n)]
      rwa [this] at h2
    · rw [lt_div_iff₀ (by positivity)]
      have : θ ^ 2 * (F κ 0 ^ 2 + F κ 1 ^ 2 + F κ 2 ^ 2) + 2 * θ * (n * F κ 1) =
          (F κ 0 ^ 2 + (F κ 1 + n / θ) ^ 2 + F κ 2 ^ 2 - (n / θ) ^ 2) * θ ^ 2 := by
        field_simp; ring
      rwa [this, abs_mul, abs_of_pos (by positivity : 0 < θ ^ 2)] at h1
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter (s₁ := {y : Fin 3 → ℝ | |y 0| < _})
      (s₂ := {y : Fin 3 → ℝ | |_| < _}) ?_ ?_
    · exact measurableSet_lt (measurable_pi_apply 0).abs measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  calc volume (Bad θ c σ τ) ≤ volume (F ⁻¹' B) := measure_mono hsub
    _ = volume B := hF.measure_preimage hBm.nullMeasurableSet
    _ ≤ _ := volume_shell_le (n / θ) (by positivity) (by positivity)

/-- **The shift lemma.** -/
theorem exists_shift {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧
    ∀ σ τ : R3, ‖σ‖ = ‖τ‖ → r ≤ ‖σ‖ → ⟪σ, τ⟫_ℝ = 0 →
      ∃ t : Fin 3 → ℝ, (∀ i, t i ∈ Ico (0 : ℝ) 1) ∧ ∀ k : Fin 3 → ℤ,
        c ≤ |θ ^ 2 * ‖lat k t‖ ^ 2 + 2 * θ * ⟪τ, lat k t⟫_ℝ| ∨
          c ≤ |2 * θ * ⟪σ, lat k t⟫_ℝ| := by
  -- bound of the volume by a function of `c` alone
  set f : ℝ → ℝ := fun c => 2 * √(2 * (c / θ ^ 2)) *
    (2 * c / θ ^ 2 * √(1 + c / r ^ 2)) with hf
  have hf0 : Tendsto f (𝓝 0) (𝓝 0) := by
    have hcf : Continuous f := by fun_prop
    have h := hcf.tendsto 0
    simpa [hf] using h
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < 1 ∧ 0 < c :=
    ((hf0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)).and self_mem_nhdsWithin
  obtain ⟨c, hc1, hc⟩ := hev.exists
  refine ⟨c, hc, fun σ τ hστn hrσ hort => ?_⟩
  set n := ‖σ‖
  have hn : 0 < n := hr.trans_le hrσ
  have hvol : volume (Bad θ c σ τ) < 1 := by
    refine (volume_Bad_le hθ hc hn rfl hστn.symm hort).trans_lt ?_
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (lt_of_le_of_lt ?_ hc1)
    have hs : √((n / θ) ^ 2 + c / θ ^ 2) ≤ n / θ * √(1 + c / r ^ 2) := by
      have h1 : (n / θ) ^ 2 + c / θ ^ 2 = (n / θ) ^ 2 * (1 + c / n ^ 2) := by field_simp
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      gcongr
    rw [hf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 2 * (c / (2 * θ * n)) * (2 * √((n / θ) ^ 2 + c / θ ^ 2))
        ≤ 2 * (c / (2 * θ * n)) * (2 * (n / θ * √(1 + c / r ^ 2))) := by gcongr
      _ = _ := by field_simp
  let G : (Fin 3 → ℝ) → R3 := fun y => WithLp.toLp 2 y
  have hG : MeasurePreserving G volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hBm := (isOpen_Bad θ c σ τ).measurableSet
  obtain ⟨t, ht, hk⟩ := exists_shift_of_volume_lt_one (B := G ⁻¹' Bad θ c σ τ)
    (hG.measurable hBm) (by rwa [hG.measure_preimage hBm.nullMeasurableSet])
  refine ⟨t, ht, fun k => ?_⟩
  have h : lat k t ∉ Bad θ c σ τ := hk k
  by_contra hcon
  push Not at hcon
  exact h hcon

end MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D
