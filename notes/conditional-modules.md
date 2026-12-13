# Conditional modules: curve-period subspace and effective Ridout

The manuscript uses no result conditional on either hypothesis below.
The Lean statements expose these assumptions as parameters.

## Hypotheses

- `CurvePeriodComplexity.IntegerSubspaceStmt F` states a subspace theorem for linear
  forms with coefficients in `F` at infinity and algebraic coefficients at finitely
  many finite places. The intended field is the curve-period field. See
  [Family 382](https://github.com/openai/math), `CurvePeriodSubspace.integer_subspace`.
- `RidoutWith ridoutExplicit` in `lean/EffectiveAlgebraicDigitRuns.lean` uses the explicit
  threshold of L. Alpöge’s `EffectiveRidout.ridoutWith_explicit` statement.

## What is derived

### `CurvePeriodComplexity` (1 unconditional, 2 conditional)
- `periodic_approx_of_repeated_factor` (unconditional): if the length-`n` factors of the base-`b`
  digits at positions `i < j` agree, then `|(b^j - b^i) {ξ} - p| ≤ b^{-n}` for an integer `p`.
- Under `IntegerSubspaceStmt F`: every irrational `ξ ∈ F ∩ ℝ` has subword complexity with
  `p(n)/n → ∞` in every base, hence is not automatic. This is the Adamczewski–Bugeaud (2007)
  argument with the curve-period Subspace Theorem in place of Schmidt's.

### `WindowedPeriodicDeviation` (2 unconditional, 4 conditional)
- Windowed periodic deviation `D_b(ξ; k₀, δ, L)`: the least number of positions in
  `[k₀, k₀ + ⌊δ k₀⌋)` where the digits differ from some `L`-periodic word.
- Unconditional: the periodic-tail identity and the bounded-gap lemma for `S`-unit relations.
- Under `IntegerSubspaceStmt F`: `D_b → ∞` for every irrational real curve period. Consequences:
  unboundedly many nonzero digits, digit changes, and (base 2) both bits in every window
  `[k₀, (1+δ)k₀)`. Proof: Subspace Theorem in dimension `r + 2` on
  `(b^K, P b^{K-k₀}, b^{K-1-pos_0}, …)`, then strong induction on `r`, splitting the window at a
  pair of exceptions whose gap the `S`-unit lemma bounds.

### `CurvePeriodContinuedFractions` (2 unconditional, 5 conditional)
- For a repeated block of length `t` at positions `r` and `r+s` in the regular continued fraction,
  `T = M_{r+s} M_r^{-1} ∈ GL₂(ℤ)` makes four linear forms small; every subset of them that contains
  `L₀ = Cξ² + (D−A)ξ − B` has product `≤ 16 q_{r+s} q_r / q_{r+t}²` (`subset_forms_product_le`).
- A purely archimedean dimension descent `4 → 3 → 2 → 1` (`subspace_dimension_descent`) uses
  that `1, ξ, ξ²` are independent. Applying the Subspace Theorem in one step fails when `r = 0`,
  because `|L₂|` and `|L₃|` then have the same order.
- Conclusions: no infinitely many supercritical stammering triples, square prefixes, or
  supercritical square factors (no bounded-partial-quotient assumption), and no linear-factor
  stammering under bounded partial quotients.

### `CurvePeriodExponentialSums` (2 unconditional, 3 conditional)
- Unconditional: for a primitive Pythagorean triple, `α = (a+bi)/c` has pairwise distinct powers
  (a `p`-adic argument for `p | c`), so a nontrivial relation `λ₁cos nθ + λ₂ sin nθ + λ₃ = 0`
  has at most two solutions `n`.
- Under `IntegerSubspaceStmt F` with `i ∈ F`: `|c₁ cos nθ + c₂ sin nθ + c₃| ≥ e^{-εn}` for
  curve-period coefficients, and the sign of such a recurrence is decided by its dominant part.

### `EffectiveAlgebraicDigitRuns` (4 unconditional, 4 conditional)
- Unconditional: explicit Liouville bound, the `S`-adic product bound, constant-run
  approximation, and `ridoutExplicit d t ≤ exp(exp(exp(34 log(2d+4) (t+1)²)))`.
- Under `RidoutWith ridoutExplicit`, for an algebraic irrational of degree `d`: every constant-digit
  run starting at `k` has length `< 12 √log(2d+4) · k / √(log log log k)`; the first `X` digits
  contain at least `c_d (log X) √(log log log X)` digit changes and nonzero digits.

### `HankelTransference` (conditional part)
- `effective_hankel_rank_defect_of_ridoutExplicit`: under `RidoutWith ridoutExplicit`,
  `N − rank_ℚ H_N(α, b) ≤ 12 √log(2d+4) · N / √(log log log N)` for algebraic `α` of degree `d`.
