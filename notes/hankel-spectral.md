# Hankel tensors, singular values and state-space realizations of digit sequences

The paper proves `rank_ℚ H_N(a) ≥ (2/μ − ε)N` for the Hankel matrices of the base-`b` digits of
a real number `ξ` with irrationality bound `μ` (Theorem 3.4), and uses it for function-field
transference. The same argument gives the results below. The tables give Lean declarations where available.

Notation: `ξ` satisfies `|ξ − p/q| ≥ c q^{-μ}` for all `p/q` (`HasIrrationalityBound ξ μ`),
`a` is its base-`b` digit sequence, `H_{N,J} = (a_{i+j})_{i<N, j<J}`, `J₀ = (d−1)(N−1)+1`,
`θ = min(1, d/μ)`. The matrix `H_{N,J₀}` is the first flattening of the `d`-way Hankel tensor
`(a_{i_1+⋯+i_d})_{i_k<N}` (`hankel_tensor_unfolding_rank_eq`).

## Ranks

| Statement | Lean |
|---|---|
| `rank H_{N,J₀} ≥ (θ − ε)N` for large `N`; sharp for `2 ≤ d ≤ μ` (lacunary `Σ b^{-n_k}`, `n_{k+1} = ⌊μ n_k⌋`) | `HankelSpectralTensor.hankel_rect_sharp_lower_bound`, `HankelDigitRank.hankel_rank_zero_block_sharpness` |
| `μ = 2` (Roth numbers): `rank H_N / N → 1` | `HankelDigitRank.hankel_rank_asymptotically_full_of_roth` |
| badly approximable: `N − rank H_N ≤ C √(N log N)` | `HankelDigitRank.hankel_rank_badly_approximable_defect` |
| `d > μ`: `N − rank H_{N,J₀} ≤ (μ/(d−μ) + ε) log_b N`; the CP rank of the tensor over any field of characteristic `0` is at least the rank of `H_{N,J₀}` | `HankelSpectralTensor.hankel_tensor_unfolding_corank_logarithmic`, `hankel_tensor_cp_rank_lower_bound`, `HankelDigitRank.higher_order_hankel_corank_logarithmic` |
| joint Hankel matrices of `(ξ_1, …, ξ_d)` with a simultaneous approximation bound of exponent `λ < 1`: corank `≤ ((1+λ)/(1−λ) + ε) log_b N` | `HankelDigitRank.joint_hankel_corank_logarithmic` |
| a rational linear recurrence of order `L` on the first `2N − 1` digits forces `L ≥ rank H_N` | `HankelSpectralTensor.linear_recurrence_order_ge_hankel_rank` |
| badly approximable: gaps between nonzero Hankel determinants are `O(√(D log D))` | `HankelTransference.hankel_det_gap_badly_approximable` |

With Schmidt's simultaneous approximation theorem (Ann. of Math. 96 (1972)) as input, the joint
bound gives corank `≤ ((d+1)/(d−1) + ε) log_b N` for real algebraic `α_1, …, α_d` with
`1, α_1, …, α_d` linearly independent over `ℚ`. That step is on paper only.

The flattening bound cannot exceed `N`. The border rank of the `d`-way tensor is at most
`⌊d(N−1)/2⌋ + 1` (Sylvester; Comas–Seiguer, Found. Comput. Math. 11 (2011)), so for `d > μ` it lies
between `N − O(log N)` and `dN/2 + 1`.

## Singular values

**Determinant–AM–GM inequality** (`HankelTransference.int_matrix_singular_value_lower_bound`).
Let `H ∈ ℤ^{m×n}` have entries bounded by `B ≥ 1` and rank `r_H ≥ 1` over `ℚ`. For every real
`M` of rank `r < r_H` there is a unit vector `u` with
`‖(H − M)u‖ ≥ (B r_H / √max(1, r))^{−r/(r_H − r)}`. In particular
`σ_{r+1}(H) ≥ (B r_H / √max(1, r))^{−r/(r_H − r)}`.

*Proof idea.* A nonsingular `r_H × r_H` integer minor `A` has `det(AᵀA) ≥ 1`. Its eigenvalues
beyond the `r`-th are small if `H` is close to rank `r`, and the AM–GM inequality bounds the
first `r` by the Frobenius norm.

Combined with the rank bounds (Lean: `HankelTransference.hankel_sharp_spectral_incompressibility`,
`higher_order_hankel_sharp_exp_spectral_incompressibility`,
`joint_hankel_exp_spectral_incompressibility`, `badly_approximable_subexp_spectral_incompressibility`):
- for `0 < α < θ`: `σ_{⌊αN⌋+1}(H_{N,J₀}) ≥ N^{−α/(2(θ−α)) − ε}`;
- for `d > μ` and `γ > μ/(d−μ)`: `σ_{⌊N − γ log_b N⌋+1}(H_{N,J₀}) ≥ b^{−(1/(2(γ − μ/(d−μ))) + ε)N}`;
- badly approximable, `C' > C`: `σ_{⌊N − C'√(N log N)⌋+1}(H_N) ≥ exp(−(1/(2(C'−C)) + ε)√(N log N))`;
- the joint analogue with `(1+λ)/(1−λ)` in place of `μ/(d−μ)`.

The earlier, weaker forms with a factor depending on the matrix size are
`HankelSpectralTensor.hankel_spectral_incompressibility` and
`higher_order_hankel_exp_spectral_incompressibility`.

*Positive-semidefinite Hankel matrices (paper-level).* With the bound of Beckermann and Townsend
(SIAM Rev. 61 (2019) 319–344) on the singular values of real positive-semidefinite Hankel
matrices, the inequality gives `rank_ℚ H ≤ C_0 log N · log(BN + 1)` for every
positive-semidefinite integer Hankel matrix `H` of size `N` with entries bounded by `B`.

## Linear state-space systems

A real system `(A, x_0, c)` of state dimension `r` produces the sequence `c^T A^n x_0`, whose
Hankel matrices have rank at most `r` (`HankelTransference.lds_hankel_rank_le`). So
(`lds_digit_approx_incompressibility`, `lds_digit_exp_incompressibility`):
- for `0 < α < θ`, no system with `r ≤ αN` matches the first `dN − d + 1` digits of `ξ` within
  `N^{−α/(2(θ−α)) − 1 − ε}` in the sup norm;
- for `d > μ` and `γ > μ/(d−μ)`, no system with `r ≤ N − γ log_b N` matches them within
  `b^{−(1/(2(γ − μ/(d−μ))) + ε)N}`.

## Low-rank approximation with bounded factors

`HankelDigitRank.hankel_approx_rank_snap`: if a real product `UV` of rank `r`, with
`|U_{it}| ≤ B_U` and `|V_{tj}| ≤ 1`, approximates `H_{m,N}(a)` with column-`ℓ¹` error below
`1/(2L)`, and `(4rmB_U L + 2)^r < (L+1)^m`, then the pigeonhole principle gives a nonzero integer
vector with entries at most `L` in the exact left kernel of `H_{m,N}(a)`.

`hankel_approx_rank_incompressibility`: with the master lemma (paper, Lemma 3.1) this gives, for
`0 < α < 1/(μ−1)` and every `P`, an exponent `D` such that for large `N` no such product of rank
`r ≤ αN` with `|U_{it}| ≤ N^P` approximates the first `⌊((α + 1/(μ−1))/2)N⌋` rows of `H_N` to
column-`ℓ¹` error `1/(2N^D)`. (The threshold `1/(μ−1)` is weaker than `2/μ`; the singular-value
bounds above supersede this result.)

## Limitations

- *Superlinear tensor-rank lower bounds.* The flattening bound is at most `N`, the border rank
  is at most `⌊d(N−1)/2⌋ + 1`, and the 3-slice Strassen equations give only `N + 1`.
- *Better defect for badly approximable numbers.* Bombieri–Vaaler in place of the pigeonhole
  Siegel lemma gives the same height `(r/s) log N`; the trade-off `√(N log N)` is intrinsic to
  this argument.
- *Characteristic `p`.* No analogue of the rank bound holds over `F_p`: for digits in `{0, 2}`
  and `b = 4`, `rank_{F_2} H_N = 0`.
- *Normality from Diophantine input.* Single-number statements that follow from `μ(ξ) = 2`
  cannot separate normal numbers from numbers in the middle-thirds Cantor set: the Cantor measure
  is friendly (Kleinbock–Lindenstrauss–Weiss, Selecta Math. 10 (2004)), so almost every point of
  the Cantor set has `μ = 2`.

## Computations

`experiments/hankel_gaps_modp.py N` computes, modulo `2^61 − 1`, the indices `D_k ≤ N` of
nonzero Hankel determinants. A gap modulo `p` bounds the gap over `ℚ` from above. At the tested cutoff, these are finite observations only. For `N = 3000`

- the gaps for `Σ z^{n³}` and `Σ z^{n²}` are at most 10 and 2 respectively;
- Thue–Morse, Rudin–Shapiro, Baum–Sweet, paperfolding, period-doubling and the binary digits of
  `√2`: all gaps at most `2`;
- `Σ z^{2^n}`: every jump of the linear complexity profile equals `1`;
- the characteristic sequence of `{3^n}` reaches `D_{k+1}/D_k = 1458/730`, close to
  `μ − 1 = 2`;
- `s_6(n) mod 2` and `s_10(n) mod 2` reach `D_{k+1}/D_k = 1080/217` and `900/101`, consistent
  with `μ_ff ≥ k` from the antiperiodicity `a_{n+k^j} = 1 − a_n` (paper, Remark 3.7).
