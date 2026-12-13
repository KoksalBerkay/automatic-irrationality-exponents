# Witt-vector energies and zonotope cut bounds

These independent libraries use the notation of the December 2026
[arithmetic tensor geometry manuscripts](https://github.com/openai/math).
Here “paper-1” denotes the application to abc. Neither library assumes the results
of those manuscripts or enters the automatic-sequence proofs.

## `WittEnergyExtremality` (7 theorems)
Question: can a different slot energy `φ(j) p^j` beat the `1/log s` concentration rate and
shorten the Witt length in paper-1?
- `witt_energy_superadditive_iff`: energy bounds survive pure-slot Witt multiplication
  `V^i[a] V^j[b] = V^{i+j}[a^{p^j} b^{p^i}]` iff `φ` is superadditive.
- `witt_concentration_lower_bound`, `witt_exact_variance_lower_bound`: for every superadditive
  `φ` with `φ(1) > 0`, `√(Σ φ(j)^{-2}) / Σ φ(j)^{-1} ≥ 1/H_m`. So no single-weight
  substitution-invariant energy beats the harmonic rate.
- `witt_linear_energy_upper_bound`: `φ(j) = j` achieves `≤ √2 / H_m`.
- `d_variable_simplex_fourth_moment_bound`: the fourth-moment bound for `d` Witt variables,
  `E[(Z_k − ν)^4] ≤ 24/(d H_m)^4`.

## `ZonotopeCutDuality` (6 theorems)
- `zonotope_cut_bound`: for `H` translation invariant, positively homogeneous and jointly
  convex, and cuts `C_1, …, C_k` with single-cut bounds `r_j`, every decomposition
  `x_i = x_0 + Σ_j 1[i ∈ C_j] v_j` gives `H(x) ≤ Σ_j ‖v_j‖ r_j` (a `k`-cut form of paper-1 Cor. 10.3).
- `fermat_weber_bound` (singleton cuts); on the unit square every one-Steiner-point bound is
  `≥ 2√2` while two cuts give `2`; on the regular hexagon `≥ 6` against `3` from three cuts.
- `cut_flux_weak_duality`: balanced force systems with `‖Σ_{i∈C_j} μ_i‖ ≤ r_j` certify lower
  bounds on the cut cost.
- `arithmetic_multicut_tradeoff`: combines the cut bound with placewise choice.
