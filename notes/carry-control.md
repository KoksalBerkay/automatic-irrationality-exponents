# Carries, repetitions and the rationality of irrationality exponents of automatic numbers

[Theorem A](../paper/Denktas%20-%20Base%20Dependence%20of%20Irrationality%20Exponents%20for%20Automatic%20Sequences.pdf) bounds the formal exponent by the real exponent. This note records how
carries and cancellations affect attempts to prove equality.

**Problem B** (Adamczewski–Rivoal, 2009; Bugeaud–Krieger–Shallit, Acta Arith. 149 (2011), Problem 1; Badziahin,
J. Théor. Nombres Bordeaux 31 (2019), Problem B). Is the irrationality exponent of an
automatic number always rational?

Lean declarations for §§1–3 are in `lean/CarryControl.lean`. The asymptotic deductions from the finite statements below are on paper.

## Setting

`a : ℕ → {0, …, B}`, `b ≥ B + 2`, `ξ = ξ_b(a) = Σ a_n b^{-(n+1)}`, `f_a = Σ a_n z^n ∈ ℚ[[z]]`,
`A_n = Σ_{m<n} a_m b^{n-1-m}` (the integer with digits `a_0 ⋯ a_{n-1}`), tails
`T_n = b^n ξ − A_n ∈ [0, (b−2)/(b−1)]`, factor complexity `p_a(ℓ)`. For automatic `a`,
`p_a(ℓ) = O(ℓ)` (Cobham); write `C_a = limsup p_a(ℓ)/ℓ`.

Write `μ_ff` for the formal exponent of the digit series.

## 1. The carry dictionary (Lean)

For `g = Σ_{i≤D} g_i X^i ∈ ℤ[X]`, `q = g(b)` and `P ∈ ℤ`, the carry sequence is
`h_n = Σ_i g_i A_{n+i} − b^n P`. Then (`carry_succ`, `carry_eq`)

```
g(S) a = (S − b) h,        h_n = b^n (qξ − P) − Σ_i g_i T_{n+i}.
```

The two directions of the carry estimates are `carry_bound` and `approx_of_carry`.
When `h_0 = 0`, the carries vanish on `[0,J]` exactly when `g` annihilates the digits
on `[0,J)` (`carry_zero_iff`). With this choice of `P`, a recurrence gives `|qξ − P| ≤ (Σ|g_i|) B / ((b−1) b^J)` for every bounded signed integer sequence
and every base `b ≥ 2` (`approx_of_recurrence`).

## 2. Upper bounds from approximation chains (Lean)

`irrationalityBound_of_chain`: for `κ ≥ 0`, if `(p_j, q_j)` satisfy `q_j > 0`,
`p_j q_{j+1} ≠ p_{j+1} q_j`, `|q_j ξ − p_j| ≤ e^{-β_j}` and `q_j ≤ e^{α_j}`, where `β` is nondecreasing
and unbounded, and `α_{j+1}, α_{j+2} ≤ κ β_j` for large `j`, then `κ + 1` is an irrationality
bound. `irrationalityBound_of_recurrence_chain` feeds it with exact integer recurrences through
§1.

A difficulty with applying this criterion to Laurent series convergents is that their
denominator degrees alone do not control the heights after evaluation. Section 5 gives
finite measurements of these heights.

## 3. Repetitions from low complexity

A *repetition* `(m, v)` of `a` with window `N` means `a_n = a_{n+v}` for `m ≤ n < N − v`. Its
*repetition rational* is `r_{m,v} = A_m/b^m + W/(b^m(b^v − 1))`, where `W` is the integer with
digits `a_m ⋯ a_{m+v−1}`; its function-field analogue is the rational function `R_{m,v}(z)` whose
expansion is `a_0 ⋯ a_{m−1}` followed by the period `a_m ⋯ a_{m+v−1}`.

**Theorem 3.1 (real side; Lean `repetition_of_good_approx`).** Let `C > C_a` and `λ > 1 + C`. If
`|ξ − P/q| ≤ q^{-λ}` with `q` large, then for some `m < m' ≤ (λ−1) log_b q` the sequence `a` has
period `v = m' − m` on `[m, λ log_b q − 3]`, and `P/q = r_{m,v}`.

*Proof from the Lean lemmas.* Put `D = log_b q`, `ℓ = ⌊D⌋ + 2`, `M = ⌈(λ−1)D⌉ − 2` and
`N = ⌊λD⌋ − 3`. Then `2q < b^ℓ`, `2 b^M |qξ − P| < 1` and `b(b−1) b^N |qξ − P| < q`. Also
`p_a(ℓ) ≤ Cℓ < M + 1` for large `D`, because `λ − 1 > C`. Two of the windows at positions
`0, …, M` coincide. Equal windows give equal remainders `s_n = b^n P − q A_n`
(`remainders_eq_of_window`). Equal remainders force the period while `b^n |qξ − P|` is small
(`periodic_of_equal_remainders`; this step uses `a_n ≤ b − 2`). Equal remainders also identify
`P/q` with the repetition rational (`approx_eq_repetition`). ∎

**Theorem 3.2 (recurrence form, `periodic_of_recurrence_of_few_windows`).**
Suppose `Σ_{i=0}^D g_i a_{n+i} = 0` for `0 ≤ n < L`, with integral coefficients,
`D ≥ 1`, `g_0 g_D ≠ 0` and `L > p_a(D)`. Then the prefix of length `L+D` has a period
`v ≤ L`. Two length-`D` windows agree, and the recurrence propagates equality in both
directions.

**Denominators of repeated words.** Write `w(X)` for a period word of length `v` read as
a polynomial, most significant digit first. Its purely periodic value is
`w(b)/(b^v − 1)`. The monic polynomial gcd `G = gcd(w(X), X^v − 1)` has integral
coefficients. The ratio `gcd(w(b), b^v − 1)/|G(b)|` measures additional cancellation
after evaluation. A prefix can also cancel factors of `b`.

## 4. Conjectures

For an automatic sequence that is not eventually periodic, does the larger of 2
and the limsup of the approximation exponents of its eventually periodic continuations
equal the full exponent? One can ask this both for real values (using reduced integer
denominators) and for Laurent series (using reduced denominator degrees). In both
questions the denominator size must tend to infinity.

## 5. Evidence

Script: `experiments/carry_control.py`. Function-field exponents are computed modulo
`2^61 − 1` from degree 20 or 40, and real exponents from continued fractions of 1600-digit
truncations. All of this is empirical.

| Experiment | Result |
|---|---|
| `survey 1 1600 30`: 30 random 2- and 3-automatic sequences (2 eventually periodic), bases `B+2, …, B+5` | `μ_ff ∈ [2.02, 4.0]`; real exponent within `0.15` of `μ_ff` in 111 of 112 cases; the exception is discussed below |
| `repetition 1 1000 30`: sequences with `μ_ff > 2.2` | `μ_ff` and the affine-repetition exponent agree within `0.03` in all 8 cases |
| `complexity 1 6000 30` | `p(n)/n ≈ 1.2–1.75` for the cases with `μ_ff ∈ {3, 3.34, 4}`, so they lie above the threshold; `≈ 2–4` for `μ_ff ≈ 2.5` (below) |
| `excess 1 1600 30`: integer-vs-polynomial gcd excess along every maximal repetition with `v ≥ 12` and run `≥ v + 20`, 28 sequences, bases `B+2, B+3, B+4` | largest excess `5.1` base-`b` digits (the case below, `v = 27`); for `v ≥ 100`, excess `≤ 0.013 v`; no growth with `v` (e.g. `v = 243`: `3.2` digits) |
| `heights 400`: `log H(Q_j)/d_j` at `d_j = 32 … 192` | Thue–Morse `0.23 → 0.09` (decreasing), paperfolding `≈ 0.7`, Baum–Sweet `0.64 → 1.09`, Rudin–Shapiro `0.69 → 1.72` (`≈ 0.3 d log d`) |

**A carry that helps at one scale.** Survey sequence 27 is 3-automatic with values
`{0, 1, 2}` (states `0, 1, 2`, transitions `[[1,2,2],[2,1,0],[2,1,1]]`, outputs `[0,2,0]`). In
base `b = 4` it has a rational approximation `P/q` with `log_4 q = 47.4` and exponent `2.71`,
while the best Padé approximant at that scale has exponent `2.43`. Here
`P/q` is the repetition rational `r_{26,27}`, and `a` is periodic on `[26, 128)`. The polynomial
gcd `G = gcd(w(z), z^{27} − 1)` is `1`, but `gcd(w(4), 4^{27} − 1) = 1197 = 3² · 7 · 19`, built
from the small cyclotomic values `Φ_1(4) = 3`, `Φ_3(4) = 21` and `Φ_9(4) = 3 · 19 · 73`. The
excess shortens the denominator by `log_4 1197 ≈ 5.1` digits. At the self-similar scales
`162, 486, 1458` (factor `3`) both exponents are `≈ 2.38` in every base `4, …, 7`. These measurements alone do not determine the asymptotic exponent.

## 6. Base dependence (proved in the paper)

Theorem B gives a positive proportion of extra cancellation along an infinite
sequence of periods. The resultant test in Section 5 of the paper concerns a fixed
pair of polynomials. It does not determine all the exponents of an arbitrary
automatic sequence.

- **An explicit function-field bound** (`AurifeuilleanSeparation.ff_approx_bound`). For
  `a = a^{(2)}`, every `Q f_a − P ≡ 0 mod z^M` with `deg Q ≤ q`, `Q(0) ≠ 0`, `deg P < q`,
  `q ≥ 14` has `M ≤ 6q + 38`. The proof is the ultrametric analogue of the paper's covering
  lemma. The repetition approximant has denominator `(1 − z)(1 + z^{4s+2})` and exact order
  `9m + 32`; the truncation has degree `9m + 31` and exact order `32m`. A Bézout certificate
  `z(1 − z)(1 − 64z²) = U B' + V (1 − z)(1 + z^{4s+2})` bounds how far the repetition fraction
  can reduce, and the factor `1 − 64z²` in the certificate vanishes at `z = 1/8`.
- **Numerics** (`experiments/aurifeuillean_separation.py exponents 20000`). In base 8 the
  measured exponents are `7.94` at `log_8 q = 40` and `7.22` at `log_8 q = 1280`; in bases 9
  and 10 they are `6.29` and `6.01`. For `a^{(w)}`, `w = 2, …, 5`
  (`experiments/aurifeuillean_family.py`), `log_b(reduced period denominator)/v` is
  `0.25–0.30` at `b = 2w²` and `0.50–0.55` at the other bases tested.
