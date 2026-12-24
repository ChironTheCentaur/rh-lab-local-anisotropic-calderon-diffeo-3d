# Local Nonlinear Anisotropic 3D Calderón Uniqueness up to Diffeomorphism & Linearized Gauge Kernel (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of local nonlinear diffeomorphism uniqueness and linearized gauge kernel characterization for the 3D anisotropic Calderón problem on cubes `Q_L = (-L/2, L/2]³`:

1. **`local_anisotropic_calderon_uniqueness_near_isotropic_3D_H1`** — For every cube `Q_ℓ` (`ℓ > 0`) and every smooth positive isotropic background `γ² I` (`γ ∈ C^∞`, `γ > 0`, `γ² I` uniformly elliptic and globally Lipschitz), there exists `ε > 0` such that any uniformly elliptic continuous perturbation `γ² I + P` with `P` vanishing outside `Q_ℓ` and `C^{18}`-small (`‖D^k P_{ij}‖ ≤ ε` for `k ≤ 18`) has the same weak `H¹(Q_ℓ)` Dirichlet-to-Neumann pairings as `γ² I` if and only if `γ² I + P = F_*(γ² I)` for a `C³` diffeomorphism `F : ℝ³ → ℝ³` fixing every point outside `(-ℓ/2, ℓ/2)³`.
2. **`local_anisotropic_calderon_uniqueness_near_one_3D_H1`** — Specialization near the Euclidean identity conductivity `A₀ = I` on any cube `Q_L`.
3. **`linearized_aniso_calderon_nonscalar_pushforward_kernel_3D`** — For every `0 < L' < L`, constructs a genuinely non-scalar `C¹` uniformly elliptic anisotropic background `A₀` (`∀ s, A₀ 0 ≠ s • I`, push-forward of `I`) whose a.e. symmetric linearized weak-DtN kernel on `L²(Q_{L'})^{3×3}` equals `gaugeClosureSet L' A₀`.
4. **`linearized_aniso_calderon_nonsymmetric_counterexample_3D`** — Proves that for every `0 < L' < L` and every `C¹`, globally Lipschitz, uniformly elliptic `A₀`, dropping the symmetry assumption yields a nonzero `Z ∈ L²(Q_{L'})^{3×3}` with vanishing linearized weak DtN data outside `gaugeClosureSet L' A₀`.

## Scope
The nonlinear uniqueness theorems are local (`C^{18}`-small perturbations around smooth positive isotropic backgrounds on cubes, without assuming real-analyticity). Global anisotropic uniqueness for non-conformally-flat backgrounds with non-vanishing Cotton–York tensor remains open.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
