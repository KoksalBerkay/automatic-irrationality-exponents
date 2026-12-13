import Mathlib
import CurvePeriodComplexity

open scoped BigOperators Matrix
open Filter

/-!
# Continued-Fraction Non-Stammering of Non-Quadratic Real Curve Periods

Conditional on OpenAI's Lean Comparator-checked `CurvePeriodSubspace.integer_subspace`
(Family 382, Dec 12, 2026 — passed explicitly as `CurvePeriodComplexity.IntegerSubspaceStmt F`,
NOT declared as an axiom!).

## Architecture (Purely Archimedean `S = ∅` 4D Dimension Descent)

Given a regular continued fraction `(a₀; a 0, a 1, ...)` of a real number `ξ`, define the
convergent matrices `M n = !![a₀, 1; 1, 0] * ∏_{i < n} !![a i, 1; 1, 0] ∈ GL₂(ℤ)`.
If a factor of length `t` repeats from index `r` to index `r + s` (`s ≥ 1`), i.e.
`a (r + i) = a (r + s + i)` for all `i < t`, then the conjugation matrix
`T = M (r + s) * (M r)⁻¹ = !![A, B; C, D] ∈ GL₂(ℤ)` satisfies BOTH
`T * M r = M (r + s)` AND `T * M (r + t) = M (r + s + t)`, with `T ≠ ±I`.

On `x = (A, B, C, D) ∈ ℤ⁴`, the four linearly independent archimedean forms over `F`
- `L₀(x) = C ξ² + (D - A) ξ - B`,
- `L₁(x) = C ξ - A`,
- `L₂(x) = C`,
- `L₃(x) = C ξ + D`
satisfy `|L₀(x)| ≤ 4 q_r / (q_{r+s} q_{r+t}²)`, `|L₁(x)| ≤ 2 q_r / q_{r+s}`,
`|L₂(x)| ≤ q_{r+s} q_r`, and `|L₃(x)| ≤ 2 q_{r+s} / q_r`.

Crucially, for EVERY subset `I ⊆ {0, 1, 2, 3}` of size `m ∈ {2, 3, 4}` containing `0`:
`∏_{i ∈ I} |L_i(x)| ≤ 16 q_{r+s} q_r / q_{r+t}²`.
Because `1, ξ, ξ²` are `ℚ`-linearly independent (non-quadratic `ξ`), `L₀` cannot vanish
identically on any rational subspace `W ⊆ ℚ⁴` of dimension `m ≥ 2`. Applying
`IntegerSubspaceStmt F` with `S = ∅` on `W` drops `dim W` strictly (`4 → 3 → 2 → 1`),
until `x` is forced into a 1-dimensional rational line `ℚ · v₀`. Since `L₀(x) → 0` and
`x ∈ ℤ⁴ \ {0}`, we obtain `L₀(v₀) = 0`, forcing `T = ±I`, a contradiction.

## Main Results

1. `cf_no_supercritical_stammering`: For every non-quadratic real curve period `ξ`
   (`(ξ : ℂ) ∈ F`) and every `δ > 0`, there is no infinite sequence `(r_k, s_k, t_k)` with
   `s_k ≥ 1`, `r_k + s_k → ∞`, `a(r_k + i) = a(r_k + s_k + i)` for `i < t_k`, and
   `q(r_k + t_k)² ≥ (q(r_k + s_k) · q(r_k))^(1 + δ)`.
2. `cf_no_infinitely_many_square_prefixes`: No non-quadratic real curve period has infinitely
   many square prefixes `W_k W_k` in its regular continued fraction (with NO boundedness
   assumption on partial quotients).
3. `cf_no_supercritical_square_factors`: No non-quadratic real curve period has infinitely
   many square factors at `(r_k, s_k)` with `q(r_k + s_k) ≥ q(r_k)^(1 + η)`.
4. `cf_no_bounded_pq_stammering`: If the partial quotients of a non-quadratic real curve
   period are bounded (`a n ≤ M`), then for any explicit ratio above the growth threshold,
   no infinite sequence of stammering blocks `(r_k, s_k, t_k)` can occur.
-/

namespace CurvePeriodContinuedFractions

open CurvePeriodComplexity

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-! ### Section 1: Continued-Fraction Convergent Matrices & Algebraic Identities -/

/-- Elementary partial-quotient matrix `E(k) = !![k, 1; 1, 0]`. -/
def elemMat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(k : ℤ), 1; 1, 0]

/-- Word product of elementary matrices `∏_{i < len} E(a (start + i))`. -/
def wordMat (a : ℕ → ℕ) (start : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | len + 1 => wordMat a start len * elemMat (a (start + len))

/-- Convergent matrix `M_n = !![a₀, 1; 1, 0] * ∏_{i < n} E(a i)`. -/
def cfMat (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a₀, 1; 1, 0] * wordMat a 0 n

/-- `n`-th convergent numerator `p_n`. -/
def p (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℤ := cfMat a₀ a n 0 0

/-- Previous convergent numerator `p_{n-1}` (with `p_{-1} = 1`). -/
def pPrev (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℤ := cfMat a₀ a n 0 1

/-- `n`-th convergent denominator `q_n`. -/
def q (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℤ := cfMat a₀ a n 1 0

/-- Previous convergent denominator `q_{n-1}` (with `q_{-1} = 0`). -/
def qPrev (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℤ := cfMat a₀ a n 1 1

/-- Explicit integer inverse `(M_n)⁻¹ ∈ GL₂(ℤ)`. -/
def cfInv (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((-1 : ℤ) ^ (n + 1)) • !![qPrev a₀ a n, -pPrev a₀ a n; -q a₀ a n, p a₀ a n]

/-- Stammering conjugation matrix `T = M_{r+s} * (M_r)⁻¹`. -/
def stammerMat (a₀ : ℤ) (a : ℕ → ℕ) (r s : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  cfMat a₀ a (r + s) * cfInv a₀ a r

/-- Flattened 4-vector `(A, B, C, D) ∈ ℤ⁴` of `stammerMat a₀ a r s`. -/
def stammerVec (a₀ : ℤ) (a : ℕ → ℕ) (r s : ℕ) : Fin 4 → ℤ :=
  ![stammerMat a₀ a r s 0 0, stammerMat a₀ a r s 0 1,
    stammerMat a₀ a r s 1 0, stammerMat a₀ a r s 1 1]

lemma wordMat_add (a : ℕ → ℕ) (start m n : ℕ) :
    wordMat a start (m + n) = wordMat a start m * wordMat a (start + m) n := by
  induction n with
  | zero => simp [wordMat]
  | succ n ihn =>
    rw [← Nat.add_assoc, wordMat, ihn, wordMat, Matrix.mul_assoc, Nat.add_assoc]

lemma cfMat_add (a₀ : ℤ) (a : ℕ → ℕ) (m n : ℕ) :
    cfMat a₀ a (m + n) = cfMat a₀ a m * wordMat a m n := by
  simp only [cfMat, wordMat_add, zero_add, Matrix.mul_assoc]

lemma wordMat_congr {a : ℕ → ℕ} {start₁ start₂ len : ℕ}
    (h : ∀ i < len, a (start₁ + i) = a (start₂ + i)) :
    wordMat a start₁ len = wordMat a start₂ len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [wordMat]
    rw [ih (fun i hi => h i (by omega)), h len (by omega)]

lemma cfMat_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfMat a₀ a (n + 1) = cfMat a₀ a n * elemMat (a n) := by
  simp only [cfMat, wordMat, zero_add, Matrix.mul_assoc]

lemma p_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    p a₀ a (n + 1) = (a n : ℤ) * p a₀ a n + pPrev a₀ a n := by
  simp only [p, pPrev, cfMat_succ, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma pPrev_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    pPrev a₀ a (n + 1) = p a₀ a n := by
  simp only [p, pPrev, cfMat_succ, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma q_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    q a₀ a (n + 1) = (a n : ℤ) * q a₀ a n + qPrev a₀ a n := by
  simp only [q, qPrev, cfMat_succ, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma qPrev_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    qPrev a₀ a (n + 1) = q a₀ a n := by
  simp only [q, qPrev, cfMat_succ, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma p_zero (a₀ : ℤ) (a : ℕ → ℕ) : p a₀ a 0 = a₀ := by
  simp [p, cfMat, wordMat]

lemma pPrev_zero (a₀ : ℤ) (a : ℕ → ℕ) : pPrev a₀ a 0 = 1 := by
  simp [pPrev, cfMat, wordMat]

lemma q_zero (a₀ : ℤ) (a : ℕ → ℕ) : q a₀ a 0 = 1 := by
  simp [q, cfMat, wordMat]

lemma qPrev_zero (a₀ : ℤ) (a : ℕ → ℕ) : qPrev a₀ a 0 = 0 := by
  simp [qPrev, cfMat, wordMat]

lemma det_elemMat (k : ℕ) : (elemMat k).det = -1 := by
  simp [elemMat, Matrix.det_fin_two]

lemma det_wordMat (a : ℕ → ℕ) (start len : ℕ) :
    (wordMat a start len).det = (-1 : ℤ) ^ len := by
  induction len with
  | zero => simp [wordMat]
  | succ len ih =>
    rw [wordMat, Matrix.det_mul, ih, det_elemMat, pow_succ]

lemma det_cfMat (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (cfMat a₀ a n).det = (-1 : ℤ) ^ (n + 1) := by
  rw [cfMat, Matrix.det_mul, det_wordMat]
  have h0 : (!![a₀, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
    simp [Matrix.det_fin_two]
  rw [h0, pow_succ']

lemma cfMat_det_expand (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    p a₀ a n * qPrev a₀ a n - pPrev a₀ a n * q a₀ a n = (-1 : ℤ) ^ (n + 1) := by
  have h := det_cfMat a₀ a n
  rw [Matrix.det_fin_two] at h
  exact h

lemma cfInv_mul_cfMat (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfInv a₀ a n * cfMat a₀ a n = 1 := by
  have hdet := cfMat_det_expand a₀ a n
  simp only [p, pPrev, q, qPrev] at hdet
  have hsq : ((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cfInv, Matrix.mul_apply, Fin.sum_univ_two, p, pPrev, q, qPrev]
  · linear_combination ((-1 : ℤ) ^ (n + 1)) * hdet + hsq
  · ring
  · ring
  · linear_combination ((-1 : ℤ) ^ (n + 1)) * hdet + hsq

lemma cfMat_mul_cfInv (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfMat a₀ a n * cfInv a₀ a n = 1 := by
  have hdet := cfMat_det_expand a₀ a n
  simp only [p, pPrev, q, qPrev] at hdet
  have hsq : ((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cfInv, Matrix.mul_apply, Fin.sum_univ_two, p, pPrev, q, qPrev]
  · linear_combination ((-1 : ℤ) ^ (n + 1)) * hdet + hsq
  · ring
  · ring
  · linear_combination ((-1 : ℤ) ^ (n + 1)) * hdet + hsq

lemma stammerMat_eq_conj (a₀ : ℤ) (a : ℕ → ℕ) (r s : ℕ) :
    stammerMat a₀ a r s = cfMat a₀ a r * wordMat a r s * cfInv a₀ a r := by
  simp only [stammerMat, cfMat_add]

lemma stammerMat_mul_cfMat_rt {a₀ : ℤ} {a : ℕ → ℕ} {r s t : ℕ}
    (hrep : ∀ i < t, a (r + i) = a (r + s + i)) :
    stammerMat a₀ a r s * cfMat a₀ a (r + t) = cfMat a₀ a (r + s + t) := by
  calc stammerMat a₀ a r s * cfMat a₀ a (r + t)
      = cfMat a₀ a (r + s) * cfInv a₀ a r * (cfMat a₀ a r * wordMat a r t) := by
        rw [stammerMat, cfMat_add a₀ a r t]
    _ = cfMat a₀ a (r + s) * (cfInv a₀ a r * cfMat a₀ a r) * wordMat a r t := by
        simp only [Matrix.mul_assoc]
    _ = cfMat a₀ a (r + s) * wordMat a r t := by
        rw [cfInv_mul_cfMat, Matrix.mul_one]
    _ = cfMat a₀ a (r + s) * wordMat a (r + s) t := by
        rw [wordMat_congr hrep]
    _ = cfMat a₀ a (r + s + t) := by
        rw [← cfMat_add]

/-! ### Section 2: Positivity, Monotonicity, and Convergent Approximation Bounds -/

lemma wordMat_entries {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (start len : ℕ) :
    1 ≤ wordMat a start len 0 0 ∧
    0 ≤ wordMat a start len 0 1 ∧
    0 ≤ wordMat a start len 1 0 ∧
    0 ≤ wordMat a start len 1 1 ∧
    wordMat a start len 1 0 ≤ wordMat a start len 0 0 ∧
    (1 ≤ len → 1 ≤ wordMat a start len 0 1 ∧
      wordMat a start len 1 1 ≤ wordMat a start len 0 1) := by
  induction len with
  | zero =>
    simp [wordMat]
  | succ len ih =>
    rcases ih with ⟨h00, h01, h10, h11, hdom0, hge1⟩
    have hak : (1 : ℤ) ≤ (a (start + len) : ℤ) := by exact_mod_cast ha (start + len)
    have e00 : wordMat a start (len + 1) 0 0 =
        (a (start + len) : ℤ) * wordMat a start len 0 0 + wordMat a start len 0 1 := by
      simp only [wordMat, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have e01 : wordMat a start (len + 1) 0 1 = wordMat a start len 0 0 := by
      simp only [wordMat, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have e10 : wordMat a start (len + 1) 1 0 =
        (a (start + len) : ℤ) * wordMat a start len 1 0 + wordMat a start len 1 1 := by
      simp only [wordMat, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have e11 : wordMat a start (len + 1) 1 1 = wordMat a start len 1 0 := by
      simp only [wordMat, elemMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith only [e00, hak, h00, h01]
    · linarith only [e01, h00]
    · nlinarith only [e10, hak, h10, h11]
    · linarith only [e11, h10]
    · by_cases hlen : len = 0
      · subst hlen
        simp only [wordMat, Matrix.one_mul, elemMat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · have h11_le : wordMat a start len 1 1 ≤ wordMat a start len 0 1 :=
          (hge1 (by omega)).2
        nlinarith only [e00, e10, hak, hdom0, h11_le]
    · intro _
      exact ⟨by linarith only [e01, h00], by linarith only [e01, e11, hdom0]⟩

lemma stammerMat_ne_scalar {a₀ : ℤ} {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n)
    {r s : ℕ} (hs : 1 ≤ s) (c : ℤ) :
    stammerMat a₀ a r s ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro heq
  have hW : wordMat a r s = c • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 := congrArg (fun M => cfInv a₀ a r * M * cfMat a₀ a r) heq
    rw [stammerMat_eq_conj] at h1
    simp only [Matrix.mul_assoc, cfInv_mul_cfMat, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc (cfInv a₀ a r), cfInv_mul_cfMat, Matrix.one_mul] at h1
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, cfInv_mul_cfMat] at h1
    exact h1
  have hpos : 1 ≤ wordMat a r s 0 1 := ((wordMat_entries ha r s).2.2.2.2.2 hs).1
  have hzero : wordMat a r s 0 1 = 0 := by
    rw [hW]; simp
  omega

lemma q_properties (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (n : ℕ) :
    1 ≤ q a₀ a n ∧ 0 ≤ qPrev a₀ a n ∧ qPrev a₀ a n ≤ q a₀ a n := by
  induction n with
  | zero =>
    simp [q_zero, qPrev_zero]
  | succ n ih =>
    rcases ih with ⟨hq, hqp, hle⟩
    have hak : (1 : ℤ) ≤ (a n : ℤ) := by exact_mod_cast ha n
    rw [q_succ, qPrev_succ]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hak, hq, hqp]
    · linarith only [hq]
    · nlinarith only [hak, hq, hqp]

lemma q_mono (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) : Monotone (q a₀ a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have ⟨hq, hqp, _⟩ := q_properties a₀ ha n
  have hak : (1 : ℤ) ≤ (a n : ℤ) := by exact_mod_cast ha n
  rw [q_succ]
  nlinarith only [hak, hq, hqp]

lemma q_two_step_double (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (n : ℕ) :
    2 * q a₀ a n ≤ q a₀ a (n + 2) := by
  rw [q_succ, qPrev_succ]
  have hak : (1 : ℤ) ≤ (a (n + 1) : ℤ) := by exact_mod_cast ha (n + 1)
  have hq1 : q a₀ a n ≤ q a₀ a (n + 1) := q_mono a₀ ha (Nat.le_succ n)
  have hq0 : 1 ≤ q a₀ a n := (q_properties a₀ ha n).1
  nlinarith only [hak, hq1, hq0]

lemma q_pow_two_le (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (k : ℕ) :
    (2 : ℤ) ^ k ≤ q a₀ a (2 * k) := by
  induction k with
  | zero => simp [q_zero]
  | succ k ih =>
    have h := q_two_step_double a₀ ha (2 * k)
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hmul, pow_succ']
    linarith only [h, ih]

lemma q_stammer_ineq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) {r s t : ℕ}
    (hrep : ∀ i < t, a (r + i) = a (r + s + i)) :
    q a₀ a (r + s) * q a₀ a (r + t) ≤ 2 * q a₀ a r * q a₀ a (r + s + t) := by
  set W := wordMat a r t
  have hW_eq : wordMat a (r + s) t = W := (wordMat_congr hrep).symm
  have ⟨hW00, _, hW10, _, hWdom, _⟩ := wordMat_entries ha r t
  have ⟨hqr, hqpr, hqpr_le⟩ := q_properties a₀ ha r
  have ⟨hqrs, hqprs, _⟩ := q_properties a₀ ha (r + s)
  have hqrt : q a₀ a (r + t) = q a₀ a r * W 0 0 + qPrev a₀ a r * W 1 0 := by
    simp only [q, qPrev, cfMat_add, Matrix.mul_apply, Fin.sum_univ_two, W]
  have hqrst : q a₀ a (r + s + t) = q a₀ a (r + s) * W 0 0 + qPrev a₀ a (r + s) * W 1 0 := by
    simp only [q, qPrev, cfMat_add, hW_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : q a₀ a (r + t) ≤ 2 * q a₀ a r * W 0 0 := by
    nlinarith only [hqrt, hqr, hqpr, hqpr_le, hW00, hW10, hWdom]
  have h2 : q a₀ a (r + s) * W 0 0 ≤ q a₀ a (r + s + t) := by
    nlinarith only [hqrst, hqprs, hW10]
  have h3 : q a₀ a (r + s) * q a₀ a (r + t) ≤ q a₀ a (r + s) * (2 * q a₀ a r * W 0 0) :=
    mul_le_mul_of_nonneg_left h1 (by linarith only [hqrs])
  have h4 : 2 * q a₀ a r * (q a₀ a (r + s) * W 0 0) ≤ 2 * q a₀ a r * q a₀ a (r + s + t) :=
    mul_le_mul_of_nonneg_left h2 (by linarith only [hqr])
  linarith only [h3, h4]

/-- Regular continued fraction predicate: positive partial quotients `a n ≥ 1` and
convergents `p_n / q_n → ξ`. -/
def IsRegularCF (ξ : ℝ) (a₀ : ℤ) (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ a n) ∧
  Tendsto (fun n => (p a₀ a n : ℝ) / (q a₀ a n : ℝ)) atTop (nhds ξ)

/-- Standard alternating convergent approximation bound `|q_n ξ - p_n| ≤ 1 / q_{n+1}`,
proved directly from `IsRegularCF`. -/
lemma cf_convergent_approx {ξ : ℝ} {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a) (n : ℕ) :
    |(q a₀ a n : ℝ) * ξ - (p a₀ a n : ℝ)| ≤ 1 / (q a₀ a (n + 1) : ℝ) := by
  rcases hcf with ⟨ha, htend⟩
  set r : ℕ → ℝ := fun k => (p a₀ a k : ℝ) / (q a₀ a k : ℝ)
  have hq_pos : ∀ k, (0 : ℝ) < (q a₀ a k : ℝ) := fun k => by
    exact_mod_cast (by have := (q_properties a₀ ha k).1; omega : (0 : ℤ) < q a₀ a k)
  -- Step difference `r (k + 1) - r k = (-1)^k / (q k * q (k + 1))`
  have hstep : ∀ k, r (k + 1) - r k = ((-1 : ℝ) ^ k) / ((q a₀ a k : ℝ) * (q a₀ a (k + 1) : ℝ)) := by
    intro k
    have hdet := cfMat_det_expand a₀ a (k + 1)
    rw [pPrev_succ, qPrev_succ] at hdet
    have hdet_r : (p a₀ a (k + 1) : ℝ) * (q a₀ a k : ℝ) - (p a₀ a k : ℝ) * (q a₀ a (k + 1) : ℝ) =
        (-1 : ℝ) ^ k := by
      have h1 : ((-1 : ℤ) ^ (k + 1 + 1)) = (-1 : ℤ) ^ k := by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
      rw [h1] at hdet
      exact_mod_cast hdet
    simp only [r]
    rw [div_sub_div _ _ (hq_pos (k + 1)).ne' (hq_pos k).ne']
    have hnum : (p a₀ a (k + 1) : ℝ) * (q a₀ a k : ℝ) - (q a₀ a (k + 1) : ℝ) * (p a₀ a k : ℝ) =
        (-1 : ℝ) ^ k := by linarith only [hdet_r]
    rw [hnum]
    ring
  -- Two-step difference: even subsequence is monotone increasing, odd is monotone decreasing
  have heven_mono : Monotone (fun k => r (2 * k)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h1 := hstep (2 * k)
    have h2 := hstep (2 * k + 1)
    have he1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have he2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, he1]; norm_num
    rw [he1] at h1; rw [he2] at h2
    have h2k2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [h2k2] at h2
    have hneg2 : (-1 : ℝ) / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ)) =
        -(1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ))) := by ring
    rw [hneg2] at h2
    have hq_le : (q a₀ a (2 * k) : ℝ) ≤ (q a₀ a (2 * k + 2) : ℝ) := by
      exact_mod_cast q_mono a₀ ha (by omega)
    have hdiff : r (2 * (k + 1)) - r (2 * k) =
        1 / ((q a₀ a (2 * k) : ℝ) * (q a₀ a (2 * k + 1) : ℝ)) -
        1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ)) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]; linarith only [h1, h2]
    have hnonneg : 0 ≤ r (2 * (k + 1)) - r (2 * k) := by
      rw [hdiff, sub_nonneg]
      apply one_div_le_one_div_of_le (mul_pos (hq_pos _) (hq_pos _))
      nlinarith only [hq_le, hq_pos (2 * k + 1)]
    linarith only [hnonneg]
  have hodd_anti : Antitone (fun k => r (2 * k + 1)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have h1 := hstep (2 * k + 1)
    have h2 := hstep (2 * k + 2)
    have he1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have he2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [he1] at h1; rw [he2] at h2
    have h2k2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    have h2k3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
    rw [h2k2] at h1; rw [h2k3] at h2
    have hneg1 : (-1 : ℝ) / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ)) =
        -(1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ))) := by ring
    rw [hneg1] at h1
    have hq_le : (q a₀ a (2 * k + 1) : ℝ) ≤ (q a₀ a (2 * k + 3) : ℝ) := by
      exact_mod_cast q_mono a₀ ha (by omega)
    have hdiff : r (2 * k + 1) - r (2 * (k + 1) + 1) =
        1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 2) : ℝ)) -
        1 / ((q a₀ a (2 * k + 2) : ℝ) * (q a₀ a (2 * k + 3) : ℝ)) := by
      have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [this]; linarith only [h1, h2]
    have hnonneg : 0 ≤ r (2 * k + 1) - r (2 * (k + 1) + 1) := by
      rw [hdiff, sub_nonneg]
      apply one_div_le_one_div_of_le (mul_pos (hq_pos _) (hq_pos _))
      nlinarith only [hq_le, hq_pos (2 * k + 2)]
    linarith only [hnonneg]
  have htend_even : Tendsto (fun k => r (2 * k)) atTop (nhds ξ) :=
    htend.comp (StrictMono.tendsto_atTop fun a b hab => by omega)
  have htend_odd : Tendsto (fun k => r (2 * k + 1)) atTop (nhds ξ) :=
    htend.comp (StrictMono.tendsto_atTop fun a b hab => by omega)
  have heven_le : ∀ k, r (2 * k) ≤ ξ := fun k => ge_of_tendsto htend_even
    (eventually_atTop.mpr ⟨k, fun j hj => heven_mono hj⟩)
  have hodd_ge : ∀ k, ξ ≤ r (2 * k + 1) := fun k => le_of_tendsto htend_odd
    (eventually_atTop.mpr ⟨k, fun j hj => hodd_anti hj⟩)
  have habs : |ξ - r n| ≤ 1 / ((q a₀ a n : ℝ) * (q a₀ a (n + 1) : ℝ)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk2 : k + k = 2 * k := by omega
      rw [hk2]
      have hlo := heven_le k
      have hhi := hodd_ge k
      have hst := hstep (2 * k)
      have he1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      rw [he1] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hhi, hst]
    · have hlo := heven_le (k + 1)
      have hhi := hodd_ge k
      have hst := hstep (2 * k + 1)
      have he1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [he1] at hst
      have hk2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hk2] at hlo
      rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
      have hneg : -1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 1 + 1) : ℝ)) =
          -(1 / ((q a₀ a (2 * k + 1) : ℝ) * (q a₀ a (2 * k + 1 + 1) : ℝ))) := by ring
      rw [hneg] at hst
      linarith only [hlo, hst]
  have hmul : (q a₀ a n : ℝ) * |ξ - r n| = |(q a₀ a n : ℝ) * ξ - (p a₀ a n : ℝ)| := by
    conv_lhs => rw [← abs_of_pos (hq_pos n)]
    rw [← abs_mul]
    congr 1
    simp only [r, mul_sub]
    rw [mul_div_cancel₀ _ (hq_pos n).ne']
  rw [← hmul]
  calc (q a₀ a n : ℝ) * |ξ - r n|
      ≤ (q a₀ a n : ℝ) * (1 / ((q a₀ a n : ℝ) * (q a₀ a (n + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left habs (hq_pos n).le
    _ = 1 / (q a₀ a (n + 1) : ℝ) := by field_simp [(hq_pos n).ne']

lemma cf_convergent_approx_prev {ξ : ℝ} {a₀ : ℤ} {a : ℕ → ℕ}
    (hcf : IsRegularCF ξ a₀ a) (n : ℕ) :
    |(qPrev a₀ a n : ℝ) * ξ - (pPrev a₀ a n : ℝ)| ≤ 1 / (q a₀ a n : ℝ) := by
  cases n with
  | zero =>
    simp [qPrev_zero, pPrev_zero, q_zero]
  | succ n =>
    rw [qPrev_succ, pPrev_succ]
    exact cf_convergent_approx hcf n

/-! ### Section 3: The 4D Archimedean Linear Forms & Subset-Product Bounds -/

/-- The `4 × 4` matrix of linear forms `(L₀, L₁, L₂, L₃)` on `(A, B, C, D)`:
- Row 0: `L₀(A, B, C, D) = -z·A - B + z²·C + z·D`
- Row 1: `L₁(A, B, C, D) = -A + z·C`
- Row 2: `L₂(A, B, C, D) = C`
- Row 3: `L₃(A, B, C, D) = z·C + D` -/
def cfForms (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-z, -1, z ^ 2, z;
     -1,  0, z,     0;
      0,  0, 1,     0;
      0,  0, z,     1]

/-- Explicit inverse of `cfForms z`, proving invertibility for ALL `z : ℂ`. -/
def cfFormsInv (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![ 0, -1,  z,    0;
     -1,  z, -z ^ 2, z;
      0,  0,  1,    0;
      0,  0, -z,    1]

lemma cfFormsInv_mul_cfForms (z : ℂ) : cfFormsInv z * cfForms z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [cfFormsInv, cfForms, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

lemma cfForms_mul_cfFormsInv (z : ℂ) : cfForms z * cfFormsInv z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [cfFormsInv, cfForms, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

lemma cfForms_entries_mem {F : Subfield ℂ} {z : ℂ} (hz : z ∈ F) (i j : Fin 4) :
    cfForms z i j ∈ F := by
  fin_cases i <;> fin_cases j <;>
    simp [cfForms, F.zero_mem, F.one_mem, F.neg_mem, F.pow_mem, hz]

/-- Explicit formulas for the four entries of `T = M_{r+s} * (M_r)⁻¹`. -/
lemma stammerMat_entries (a₀ : ℤ) (a : ℕ → ℕ) (r s : ℕ) :
    let ε : ℤ := (-1) ^ (r + 1)
    stammerMat a₀ a r s 0 0 = ε * (p a₀ a (r + s) * qPrev a₀ a r - pPrev a₀ a (r + s) * q a₀ a r) ∧
    stammerMat a₀ a r s 0 1 = ε * (-p a₀ a (r + s) * pPrev a₀ a r + pPrev a₀ a (r + s) * p a₀ a r) ∧
    stammerMat a₀ a r s 1 0 = ε * (q a₀ a (r + s) * qPrev a₀ a r - qPrev a₀ a (r + s) * q a₀ a r) ∧
    stammerMat a₀ a r s 1 1 = ε * (-q a₀ a (r + s) * pPrev a₀ a r + qPrev a₀ a (r + s) * p a₀ a r) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [stammerMat, cfInv, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, p, pPrev, q, qPrev]; ring)

lemma stammer_form_bounds {ξ : ℝ} {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {r s t : ℕ} (hrep : ∀ i < t, a (r + i) = a (r + s + i)) :
    let x := stammerVec a₀ a r s
    let Qr : ℝ := (q a₀ a r : ℝ)
    let Qrs : ℝ := (q a₀ a (r + s) : ℝ)
    let Qrt : ℝ := (q a₀ a (r + t) : ℝ)
    ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 0‖ ≤ 4 * Qr / (Qrs * Qrt ^ 2) ∧
    ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 1‖ ≤ 2 * Qr / Qrs ∧
    ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 2‖ ≤ Qrs * Qr ∧
    ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 3‖ ≤ 2 * Qrs / Qr ∧
    ‖x‖ ≤ (4 + 4 * |ξ| + 3 * |ξ| ^ 2) * (Qrs * Qr) := by
  intro x Qr Qrs Qrt
  have ha := hcf.1
  have hq_pos : ∀ k, (0 : ℝ) < (q a₀ a k : ℝ) := fun k => by
    exact_mod_cast (by have := (q_properties a₀ ha k).1; omega : (0 : ℤ) < q a₀ a k)
  have hQr_pos : 0 < Qr := hq_pos r
  have hQrs_pos : 0 < Qrs := hq_pos (r + s)
  have hQrt_pos : 0 < Qrt := hq_pos (r + t)
  have hQr_ge1 : (1 : ℝ) ≤ Qr := by
    show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ ha r).1
  have hQrs_ge1 : (1 : ℝ) ≤ Qrs := by
    show (1 : ℝ) ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast (q_properties a₀ ha (r + s)).1
  have hQr_le_Qrs : Qr ≤ Qrs := by
    show (q a₀ a r : ℝ) ≤ (q a₀ a (r + s) : ℝ)
    exact_mod_cast q_mono a₀ ha (Nat.le_add_right r s)
  have hQrt_ge1 : (1 : ℝ) ≤ Qrt := by
    show (1 : ℝ) ≤ (q a₀ a (r + t) : ℝ); exact_mod_cast (q_properties a₀ ha (r + t)).1
  set A : ℤ := stammerMat a₀ a r s 0 0
  set B : ℤ := stammerMat a₀ a r s 0 1
  set C : ℤ := stammerMat a₀ a r s 1 0
  set D : ℤ := stammerMat a₀ a r s 1 1
  have hA_eq := (stammerMat_entries a₀ a r s).1
  have hC_eq := (stammerMat_entries a₀ a r s).2.2.1
  have hD_eq := (stammerMat_entries a₀ a r s).2.2.2
  -- Real evaluations of the four forms
  have hval0 : (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 0 =
      ((-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ) : ℝ) : ℂ) := by
    simp [cfForms, x, stammerVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A, B, C, D]
    try ring
  have hval1 : (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 1 =
      ((-(A : ℝ) + ξ * (C : ℝ) : ℝ) : ℂ) := by
    simp [cfForms, x, stammerVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A, C]
    try ring
  have hval2 : (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 2 = (((C : ℝ) : ℂ)) := by
    simp [cfForms, x, stammerVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, C]
  have hval3 : (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 3 =
      ((ξ * (C : ℝ) + (D : ℝ) : ℝ) : ℂ) := by
    simp [cfForms, x, stammerVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, D]
    try ring
  -- Bound on L₁ = ξ C - A
  have hL1 : |-(A : ℝ) + ξ * (C : ℝ)| ≤ 2 * Qr / Qrs := by
    have hε : |((-1 : ℝ) ^ (r + 1))| = 1 := by simp
    have hid : -(A : ℝ) + ξ * (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) *
        (((q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)) * (qPrev a₀ a r : ℝ) -
         ((qPrev a₀ a (r + s) : ℝ) * ξ - (pPrev a₀ a (r + s) : ℝ)) * (q a₀ a r : ℝ)) := by
      have hAr : (A : ℝ) = ((-1 : ℝ) ^ (r + 1)) * ((p a₀ a (r + s) : ℝ) * (qPrev a₀ a r : ℝ) -
          (pPrev a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) := by exact_mod_cast hA_eq
      have hCr : (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) * ((q a₀ a (r + s) : ℝ) * (qPrev a₀ a r : ℝ) -
          (qPrev a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) := by exact_mod_cast hC_eq
      rw [hAr, hCr]; ring
    rw [hid, abs_mul, hε, one_mul]
    have h1 := cf_convergent_approx hcf (r + s)
    have h2 := cf_convergent_approx_prev hcf (r + s)
    have hqpr_nn : (0 : ℝ) ≤ (qPrev a₀ a r : ℝ) := by exact_mod_cast (q_properties a₀ ha r).2.1
    have hqpr_le : (qPrev a₀ a r : ℝ) ≤ Qr := by
      show (qPrev a₀ a r : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ ha r).2.2
    have hqrs_le : Qrs ≤ (q a₀ a (r + s + 1) : ℝ) := by
      show (q a₀ a (r + s) : ℝ) ≤ (q a₀ a (r + s + 1) : ℝ)
      exact_mod_cast q_mono a₀ ha (Nat.le_succ _)
    have h1' : |(q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)| ≤ 1 / Qrs :=
      le_trans h1 (one_div_le_one_div_of_le hQrs_pos hqrs_le)
    calc |((q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)) * (qPrev a₀ a r : ℝ) -
            ((qPrev a₀ a (r + s) : ℝ) * ξ - (pPrev a₀ a (r + s) : ℝ)) * Qr|
        ≤ |((q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)) * (qPrev a₀ a r : ℝ)| +
          |((qPrev a₀ a (r + s) : ℝ) * ξ - (pPrev a₀ a (r + s) : ℝ)) * Qr| := abs_sub _ _
      _ = |(q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)| * (qPrev a₀ a r : ℝ) +
          |(qPrev a₀ a (r + s) : ℝ) * ξ - (pPrev a₀ a (r + s) : ℝ)| * Qr := by
        rw [abs_mul, abs_mul, abs_of_nonneg hqpr_nn, abs_of_pos hQr_pos]
      _ ≤ (1 / Qrs) * Qr + (1 / Qrs) * Qr := by
        have ht1 : |(q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)| * (qPrev a₀ a r : ℝ) ≤
            (1 / Qrs) * Qr := by
          calc |(q a₀ a (r + s) : ℝ) * ξ - (p a₀ a (r + s) : ℝ)| * (qPrev a₀ a r : ℝ)
              ≤ (1 / Qrs) * (qPrev a₀ a r : ℝ) := mul_le_mul_of_nonneg_right h1' hqpr_nn
            _ ≤ (1 / Qrs) * Qr := mul_le_mul_of_nonneg_left hqpr_le (by positivity)
        have ht2 : |(qPrev a₀ a (r + s) : ℝ) * ξ - (pPrev a₀ a (r + s) : ℝ)| * Qr ≤
            (1 / Qrs) * Qr := mul_le_mul_of_nonneg_right h2 hQr_pos.le
        linarith only [ht1, ht2]
      _ = 2 * Qr / Qrs := by ring
  -- Bound on L₀ = C ξ² + (D - A) ξ - B using T * M_{r+t} = M_{r+s+t}
  have hL0 : |-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)| ≤
      4 * Qr / (Qrs * Qrt ^ 2) := by
    have hT := stammerMat_mul_cfMat_rt (a₀ := a₀) hrep
    have hT00 : (A : ℝ) * (p a₀ a (r + t) : ℝ) + (B : ℝ) * Qrt = (p a₀ a (r + s + t) : ℝ) := by
      have h : A * p a₀ a (r + t) + B * q a₀ a (r + t) = p a₀ a (r + s + t) := by
        have h' := congrFun (congrFun hT 0) 0
        simpa only [Matrix.mul_apply, Fin.sum_univ_two, p, q, A, B] using h'
      show (A : ℝ) * (p a₀ a (r + t) : ℝ) + (B : ℝ) * (q a₀ a (r + t) : ℝ) = (p a₀ a (r + s + t) : ℝ)
      exact_mod_cast h
    have hT10 : (C : ℝ) * (p a₀ a (r + t) : ℝ) + (D : ℝ) * Qrt = (q a₀ a (r + s + t) : ℝ) := by
      have h : C * p a₀ a (r + t) + D * q a₀ a (r + t) = q a₀ a (r + s + t) := by
        have h' := congrFun (congrFun hT 1) 0
        simpa only [Matrix.mul_apply, Fin.sum_univ_two, p, q, C, D] using h'
      show (C : ℝ) * (p a₀ a (r + t) : ℝ) + (D : ℝ) * (q a₀ a (r + t) : ℝ) = (q a₀ a (r + s + t) : ℝ)
      exact_mod_cast h
    have hring : Qrt * (-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)) =
        ((q a₀ a (r + s + t) : ℝ) * ξ - (p a₀ a (r + s + t) : ℝ)) +
        (-(A : ℝ) + ξ * (C : ℝ)) * (Qrt * ξ - (p a₀ a (r + t) : ℝ)) := by
      rw [← hT00, ← hT10]; ring
    have hmul_abs : Qrt * |-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)| =
        |((q a₀ a (r + s + t) : ℝ) * ξ - (p a₀ a (r + s + t) : ℝ)) +
          (-(A : ℝ) + ξ * (C : ℝ)) * (Qrt * ξ - (p a₀ a (r + t) : ℝ))| := by
      conv_lhs => rw [← abs_of_pos hQrt_pos]
      rw [← abs_mul, hring]
    have hδ1 : |Qrt * ξ - (p a₀ a (r + t) : ℝ)| ≤ 1 / Qrt :=
      le_trans (cf_convergent_approx hcf (r + t))
        (one_div_le_one_div_of_le hQrt_pos (by
          show (q a₀ a (r + t) : ℝ) ≤ (q a₀ a (r + t + 1) : ℝ)
          exact_mod_cast q_mono a₀ ha (Nat.le_succ _)))
    have hQrst_pos : (0 : ℝ) < (q a₀ a (r + s + t) : ℝ) := hq_pos (r + s + t)
    have hδ2 : |(q a₀ a (r + s + t) : ℝ) * ξ - (p a₀ a (r + s + t) : ℝ)| ≤
        1 / (q a₀ a (r + s + t) : ℝ) :=
      le_trans (cf_convergent_approx hcf (r + s + t))
        (one_div_le_one_div_of_le hQrst_pos (by exact_mod_cast q_mono a₀ ha (Nat.le_succ _)))
    have hq_st : Qrs * Qrt ≤ 2 * Qr * (q a₀ a (r + s + t) : ℝ) := by
      show (q a₀ a (r + s) : ℝ) * (q a₀ a (r + t) : ℝ) ≤ 2 * (q a₀ a r : ℝ) * (q a₀ a (r + s + t) : ℝ)
      exact_mod_cast q_stammer_ineq a₀ ha hrep
    have hterm1 : 1 / (q a₀ a (r + s + t) : ℝ) ≤ 2 * Qr / (Qrs * Qrt) := by
      rw [div_le_div_iff₀ hQrst_pos (mul_pos hQrs_pos hQrt_pos)]
      linarith only [hq_st]
    have hterm2 : |(-(A : ℝ) + ξ * (C : ℝ)) * (Qrt * ξ - (p a₀ a (r + t) : ℝ))| ≤
        2 * Qr / (Qrs * Qrt) := by
      rw [abs_mul]
      calc |-(A : ℝ) + ξ * (C : ℝ)| * |Qrt * ξ - (p a₀ a (r + t) : ℝ)|
          ≤ (2 * Qr / Qrs) * (1 / Qrt) :=
            mul_le_mul hL1 hδ1 (abs_nonneg _) (by positivity)
        _ = 2 * Qr / (Qrs * Qrt) := by ring
    have hsum_le : Qrt * |-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)| ≤
        4 * Qr / (Qrs * Qrt) := by
      rw [hmul_abs]
      calc |((q a₀ a (r + s + t) : ℝ) * ξ - (p a₀ a (r + s + t) : ℝ)) +
              (-(A : ℝ) + ξ * (C : ℝ)) * (Qrt * ξ - (p a₀ a (r + t) : ℝ))|
          ≤ |(q a₀ a (r + s + t) : ℝ) * ξ - (p a₀ a (r + s + t) : ℝ)| +
            |(-(A : ℝ) + ξ * (C : ℝ)) * (Qrt * ξ - (p a₀ a (r + t) : ℝ))| := abs_add_le _ _
        _ ≤ 2 * Qr / (Qrs * Qrt) + 2 * Qr / (Qrs * Qrt) := by linarith only [hδ2, hterm1, hterm2]
        _ = 4 * Qr / (Qrs * Qrt) := by ring
    rw [le_div_iff₀ (mul_pos hQrs_pos (pow_pos hQrt_pos 2))]
    have h1 := (le_div_iff₀ (mul_pos hQrs_pos hQrt_pos)).mp hsum_le
    nlinarith only [h1]
  -- Bound on L₂ = C
  have hL2 : |(C : ℝ)| ≤ Qrs * Qr := by
    have hε : |((-1 : ℝ) ^ (r + 1))| = 1 := by simp
    have hCr : (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) * (Qrs * (qPrev a₀ a r : ℝ) -
        (qPrev a₀ a (r + s) : ℝ) * Qr) := by
      show (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) * ((q a₀ a (r + s) : ℝ) * (qPrev a₀ a r : ℝ) -
          (qPrev a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ))
      exact_mod_cast hC_eq
    rw [hCr, abs_mul, hε, one_mul]
    have hqpr_nn : (0 : ℝ) ≤ (qPrev a₀ a r : ℝ) := by exact_mod_cast (q_properties a₀ ha r).2.1
    have hqpr_le : (qPrev a₀ a r : ℝ) ≤ Qr := by
      show (qPrev a₀ a r : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ ha r).2.2
    have hqprs_nn : (0 : ℝ) ≤ (qPrev a₀ a (r + s) : ℝ) := by
      exact_mod_cast (q_properties a₀ ha (r + s)).2.1
    have hqprs_le : (qPrev a₀ a (r + s) : ℝ) ≤ Qrs := by
      show (qPrev a₀ a (r + s) : ℝ) ≤ (q a₀ a (r + s) : ℝ)
      exact_mod_cast (q_properties a₀ ha (r + s)).2.2
    have h1 : 0 ≤ Qrs * (qPrev a₀ a r : ℝ) := mul_nonneg hQrs_pos.le hqpr_nn
    have h2 : Qrs * (qPrev a₀ a r : ℝ) ≤ Qrs * Qr := mul_le_mul_of_nonneg_left hqpr_le hQrs_pos.le
    have h3 : 0 ≤ (qPrev a₀ a (r + s) : ℝ) * Qr := mul_nonneg hqprs_nn hQr_pos.le
    have h4 : (qPrev a₀ a (r + s) : ℝ) * Qr ≤ Qrs * Qr :=
      mul_le_mul_of_nonneg_right hqprs_le hQr_pos.le
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4]
  -- Bound on L₃ = ξ C + D
  have hL3 : |ξ * (C : ℝ) + (D : ℝ)| ≤ 2 * Qrs / Qr := by
    have hε : |((-1 : ℝ) ^ (r + 1))| = 1 := by simp
    have hid : ξ * (C : ℝ) + (D : ℝ) = ((-1 : ℝ) ^ (r + 1)) *
        (Qrs * ((qPrev a₀ a r : ℝ) * ξ - (pPrev a₀ a r : ℝ)) -
         (qPrev a₀ a (r + s) : ℝ) * (Qr * ξ - (p a₀ a r : ℝ))) := by
      have hCr : (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) * (Qrs * (qPrev a₀ a r : ℝ) -
          (qPrev a₀ a (r + s) : ℝ) * Qr) := by
        show (C : ℝ) = ((-1 : ℝ) ^ (r + 1)) * ((q a₀ a (r + s) : ℝ) * (qPrev a₀ a r : ℝ) -
            (qPrev a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ))
        exact_mod_cast hC_eq
      have hDr : (D : ℝ) = ((-1 : ℝ) ^ (r + 1)) * (-Qrs * (pPrev a₀ a r : ℝ) +
          (qPrev a₀ a (r + s) : ℝ) * (p a₀ a r : ℝ)) := by
        show (D : ℝ) = ((-1 : ℝ) ^ (r + 1)) * (-(q a₀ a (r + s) : ℝ) * (pPrev a₀ a r : ℝ) +
            (qPrev a₀ a (r + s) : ℝ) * (p a₀ a r : ℝ))
        exact_mod_cast hD_eq
      rw [hCr, hDr]; ring
    rw [hid, abs_mul, hε, one_mul]
    have h1 := cf_convergent_approx_prev hcf r
    have h2 : |Qr * ξ - (p a₀ a r : ℝ)| ≤ 1 / Qr :=
      le_trans (cf_convergent_approx hcf r)
        (one_div_le_one_div_of_le hQr_pos (by
          show (q a₀ a r : ℝ) ≤ (q a₀ a (r + 1) : ℝ)
          exact_mod_cast q_mono a₀ ha (Nat.le_succ _)))
    have hqprs_nn : (0 : ℝ) ≤ (qPrev a₀ a (r + s) : ℝ) := by
      exact_mod_cast (q_properties a₀ ha (r + s)).2.1
    have hqprs_le : (qPrev a₀ a (r + s) : ℝ) ≤ Qrs := by
      show (qPrev a₀ a (r + s) : ℝ) ≤ (q a₀ a (r + s) : ℝ)
      exact_mod_cast (q_properties a₀ ha (r + s)).2.2
    calc |Qrs * ((qPrev a₀ a r : ℝ) * ξ - (pPrev a₀ a r : ℝ)) -
            (qPrev a₀ a (r + s) : ℝ) * (Qr * ξ - (p a₀ a r : ℝ))|
        ≤ |Qrs * ((qPrev a₀ a r : ℝ) * ξ - (pPrev a₀ a r : ℝ))| +
          |(qPrev a₀ a (r + s) : ℝ) * (Qr * ξ - (p a₀ a r : ℝ))| := abs_sub _ _
      _ = Qrs * |(qPrev a₀ a r : ℝ) * ξ - (pPrev a₀ a r : ℝ)| +
          (qPrev a₀ a (r + s) : ℝ) * |Qr * ξ - (p a₀ a r : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_pos hQrs_pos, abs_of_nonneg hqprs_nn]
      _ ≤ Qrs * (1 / Qr) + Qrs * (1 / Qr) := by
        have ht1 := mul_le_mul_of_nonneg_left h1 hQrs_pos.le
        have ht2 : (qPrev a₀ a (r + s) : ℝ) * |Qr * ξ - (p a₀ a r : ℝ)| ≤ Qrs * (1 / Qr) :=
          mul_le_mul hqprs_le h2 (abs_nonneg _) hQrs_pos.le
        linarith only [ht1, ht2]
      _ = 2 * Qrs / Qr := by ring
  -- Bound on ‖x‖
  have hnorm : ‖x‖ ≤ (4 + 4 * |ξ| + 3 * |ξ| ^ 2) * (Qrs * Qr) := by
    have hQprod_ge1 : 1 ≤ Qrs * Qr := by nlinarith only [hQrs_ge1, hQr_ge1]
    have hL1_le2 : |-(A : ℝ) + ξ * (C : ℝ)| ≤ 2 := by
      have : 2 * Qr / Qrs ≤ 2 := by rw [div_le_iff₀ hQrs_pos]; linarith only [hQr_le_Qrs]
      linarith only [hL1, this]
    have hL0_le4 : |-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)| ≤ 4 := by
      have : 4 * Qr / (Qrs * Qrt ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (mul_pos hQrs_pos (pow_pos hQrt_pos 2))]
        have hsq : 1 ≤ Qrt ^ 2 := by nlinarith only [hQrt_ge1]
        nlinarith only [hQr_le_Qrs, hsq, hQrs_pos]
      linarith only [hL0, this]
    have hL3_le2 : |ξ * (C : ℝ) + (D : ℝ)| ≤ 2 * (Qrs * Qr) := by
      have : 2 * Qrs / Qr ≤ 2 * (Qrs * Qr) := by
        rw [div_le_iff₀ hQr_pos]
        have hsq : 1 ≤ Qr ^ 2 := by nlinarith only [hQr_ge1]
        nlinarith only [hQrs_pos, hsq]
      linarith only [hL3, this]
    have hA_le : |(A : ℝ)| ≤ (2 + |ξ|) * (Qrs * Qr) := by
      have h1 : (A : ℝ) = ξ * (C : ℝ) - (-(A : ℝ) + ξ * (C : ℝ)) := by ring
      rw [h1]
      have h2 := abs_sub (ξ * (C : ℝ)) (-(A : ℝ) + ξ * (C : ℝ))
      rw [abs_mul] at h2
      have h3 : |ξ| * |(C : ℝ)| ≤ |ξ| * (Qrs * Qr) := mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
      nlinarith only [h2, h3, hL1_le2, hQprod_ge1]
    have hD_le : |(D : ℝ)| ≤ (2 + |ξ|) * (Qrs * Qr) := by
      have h1 : (D : ℝ) = (ξ * (C : ℝ) + (D : ℝ)) - ξ * (C : ℝ) := by ring
      rw [h1]
      have h2 := abs_sub (ξ * (C : ℝ) + (D : ℝ)) (ξ * (C : ℝ))
      rw [abs_mul] at h2
      have h3 : |ξ| * |(C : ℝ)| ≤ |ξ| * (Qrs * Qr) := mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
      nlinarith only [h2, h3, hL3_le2]
    have hB_le : |(B : ℝ)| ≤ (4 + 4 * |ξ| + 3 * |ξ| ^ 2) * (Qrs * Qr) := by
      have h1 : (B : ℝ) = (-(ξ : ℝ) * (A : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)) -
          (-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)) := by ring
      rw [h1]
      have h2 := abs_sub (-(ξ : ℝ) * (A : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ))
        (-(ξ : ℝ) * (A : ℝ) - (B : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ))
      have h3 : |-(ξ : ℝ) * (A : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)| ≤
          |ξ| * |(A : ℝ)| + |ξ| ^ 2 * |(C : ℝ)| + |ξ| * |(D : ℝ)| := by
        calc |-(ξ : ℝ) * (A : ℝ) + ξ ^ 2 * (C : ℝ) + ξ * (D : ℝ)|
            ≤ |-(ξ : ℝ) * (A : ℝ) + ξ ^ 2 * (C : ℝ)| + |ξ * (D : ℝ)| := abs_add_le _ _
          _ ≤ |-(ξ : ℝ) * (A : ℝ)| + |ξ ^ 2 * (C : ℝ)| + |ξ * (D : ℝ)| := by
              linarith only [abs_add_le (-(ξ : ℝ) * (A : ℝ)) (ξ ^ 2 * (C : ℝ))]
          _ = |ξ| * |(A : ℝ)| + |ξ| ^ 2 * |(C : ℝ)| + |ξ| * |(D : ℝ)| := by
              simp [abs_mul, abs_pow]
      have h4 : |ξ| * |(A : ℝ)| ≤ |ξ| * ((2 + |ξ|) * (Qrs * Qr)) :=
        mul_le_mul_of_nonneg_left hA_le (abs_nonneg _)
      have h5 : |ξ| ^ 2 * |(C : ℝ)| ≤ |ξ| ^ 2 * (Qrs * Qr) :=
        mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
      have h6 : |ξ| * |(D : ℝ)| ≤ |ξ| * ((2 + |ξ|) * (Qrs * Qr)) :=
        mul_le_mul_of_nonneg_left hD_le (abs_nonneg _)
      nlinarith only [h2, h3, h4, h5, h6, hL0_le4, hQprod_ge1]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    fin_cases j <;> simp only [x, stammerVec, Int.norm_eq_abs]
    · change |(A : ℝ)| ≤ _; nlinarith only [hA_le, hQprod_ge1, abs_nonneg ξ, sq_nonneg |ξ|]
    · change |(B : ℝ)| ≤ _; exact hB_le
    · change |(C : ℝ)| ≤ _; nlinarith only [hL2, hQprod_ge1, abs_nonneg ξ, sq_nonneg |ξ|]
    · change |(D : ℝ)| ≤ _; nlinarith only [hD_le, hQprod_ge1, abs_nonneg ξ, sq_nonneg |ξ|]
  refine ⟨?_, ?_, ?_, ?_, hnorm⟩
  · rw [hval0, Complex.norm_real, Real.norm_eq_abs]; exact hL0
  · rw [hval1, Complex.norm_real, Real.norm_eq_abs]; exact hL1
  · rw [hval2, Complex.norm_real, Real.norm_eq_abs]; exact hL2
  · rw [hval3, Complex.norm_real, Real.norm_eq_abs]; exact hL3

/-- Uniform subset-product bound: for EVERY subset `I ⊆ Fin 4` of size `≥ 2` containing `0`,
the product of the corresponding linear forms satisfies `∏ i ∈ I, |L_i(x)| ≤ 16 Q_{r+s} Q_r / Q_{r+t}²`. -/
lemma subset_forms_product_le {ξ : ℝ} {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {r s t : ℕ} (hrep : ∀ i < t, a (r + i) = a (r + s + i))
    {I : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ I) (hcard : 2 ≤ I.card) :
    ∏ i ∈ I, ‖(cfForms (ξ : ℂ)).mulVec (fun j => (stammerVec a₀ a r s j : ℂ)) i‖ ≤
      16 * ((q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) / (q a₀ a (r + t) : ℝ) ^ 2 := by
  have ha := hcf.1
  set Qr : ℝ := (q a₀ a r : ℝ)
  set Qrs : ℝ := (q a₀ a (r + s) : ℝ)
  set Qrt : ℝ := (q a₀ a (r + t) : ℝ)
  have hQr_ge1 : (1 : ℝ) ≤ Qr := by
    show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ ha r).1
  have hQrs_ge1 : (1 : ℝ) ≤ Qrs := by
    show (1 : ℝ) ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast (q_properties a₀ ha (r + s)).1
  have hQr_le_Qrs : Qr ≤ Qrs := by
    show (q a₀ a r : ℝ) ≤ (q a₀ a (r + s) : ℝ)
    exact_mod_cast q_mono a₀ ha (Nat.le_add_right r s)
  have hQr_pos : 0 < Qr := by linarith only [hQr_ge1]
  have hQrs_pos : 0 < Qrs := by linarith only [hQrs_ge1]
  have hQrt_pos : 0 < Qrt := by
    show (0 : ℝ) < (q a₀ a (r + t) : ℝ)
    exact_mod_cast (by have := (q_properties a₀ ha (r + t)).1; omega : (0 : ℤ) < q a₀ a (r + t))
  have ⟨h0b, h1b, h2b, h3b, _⟩ := stammer_form_bounds hcf hrep
  set f : Fin 4 → ℝ := fun i => ‖(cfForms (ξ : ℂ)).mulVec (fun j => (stammerVec a₀ a r s j : ℂ)) i‖
  have hf_nn : ∀ i, 0 ≤ f i := fun _ => norm_nonneg _
  set B : Fin 4 → ℝ := ![4 * Qr / (Qrs * Qrt ^ 2), 2 * Qr / Qrs, Qrs * Qr, 2 * Qrs / Qr]
  have hle_B : ∀ i, f i ≤ B i := fun i => by
    fin_cases i
    · exact h0b
    · exact h1b
    · exact h2b
    · exact h3b
  have hprod_le : ∏ i ∈ I, f i ≤ ∏ i ∈ I, B i :=
    Finset.prod_le_prod (fun i _ => hf_nn i) (fun i _ => hle_B i)
  refine le_trans hprod_le ?_
  set J := I.erase 0
  have hI_eq : I = insert 0 J := (Finset.insert_erase h0).symm
  have h0J : (0 : Fin 4) ∉ J := Finset.notMem_erase 0 I
  have hJ_ne : J.Nonempty := by
    have hcardJ : J.card = I.card - 1 := Finset.card_erase_of_mem h0
    exact Finset.card_pos.mp (by omega)
  rw [hI_eq, Finset.prod_insert h0J]
  -- Split the product over `J ⊆ {1, 2, 3}` by membership of `1, 2, 3`
  have hJ_sub : J ⊆ ({1, 2, 3} : Finset (Fin 4)) := by
    intro i hi
    have hi0 : i ≠ 0 := fun h => h0J (h ▸ hi)
    fin_cases i
    · exact absurd rfl hi0
    · simp
    · simp
    · simp
  have hprod_J : ∏ i ∈ J, B i =
      (if (1 : Fin 4) ∈ J then B 1 else 1) *
      (if (2 : Fin 4) ∈ J then B 2 else 1) *
      (if (3 : Fin 4) ∈ J then B 3 else 1) := by
    have h123 : ({1, 2, 3} : Finset (Fin 4)).filter (· ∈ J) = J := by
      ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi => hJ_sub hi
    conv_lhs => rw [← h123]
    rw [Finset.prod_filter]
    have hprod3 : ∀ g : Fin 4 → ℝ,
        ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), g i = g 1 * (g 2 * g 3) := by
      intro g
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [hprod3]; ring
  rw [hprod_J]
  have hB0 : B 0 = 4 * Qr / (Qrs * Qrt ^ 2) := rfl
  have hB1 : B 1 = 2 * Qr / Qrs := rfl
  have hB2 : B 2 = Qrs * Qr := rfl
  have hB3 : B 3 = 2 * Qrs / Qr := rfl
  rw [hB0, hB1, hB2, hB3]
  have hQrt_sq_pos : 0 < Qrt ^ 2 := pow_pos hQrt_pos 2
  by_cases h1 : (1 : Fin 4) ∈ J <;> by_cases h2 : (2 : Fin 4) ∈ J <;> by_cases h3 : (3 : Fin 4) ∈ J
  · -- {1, 2, 3}: 4 Qr/(Qrs Qrt²) * 2 Qr/Qrs * Qrs Qr * 2 Qrs/Qr = 16 Qr² / Qrt²
    simp only [h1, h2, h3, ↓reduceIte]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (2 * Qr / Qrs * (Qrs * Qr) * (2 * Qrs / Qr)) =
        16 * Qr ^ 2 / Qrt ^ 2 := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQr_le_Qrs, hQr_pos]) (sq_nonneg _)
  · -- {1, 2}: 8 Qr³ / (Qrs Qrt²)
    simp only [h1, h2, h3, ↓reduceIte, mul_one]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (2 * Qr / Qrs * (Qrs * Qr)) =
        8 * Qr ^ 3 / (Qrs * Qrt ^ 2) := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq, div_le_div_iff₀ (mul_pos hQrs_pos hQrt_sq_pos) hQrt_sq_pos]
    have hsq : Qr ^ 2 ≤ Qrs ^ 2 := by nlinarith only [hQr_le_Qrs, hQr_pos, hQrs_pos]
    have hcb : Qr ^ 3 ≤ Qrs ^ 2 * Qr := by
      calc Qr ^ 3 = Qr ^ 2 * Qr := by ring
        _ ≤ Qrs ^ 2 * Qr := mul_le_mul_of_nonneg_right hsq hQr_pos.le
    have h8 : 8 * Qr ^ 3 ≤ 16 * (Qrs * Qr) * Qrs := by
      have : 16 * (Qrs * Qr) * Qrs = 16 * (Qrs ^ 2 * Qr) := by ring
      have : 0 ≤ Qr ^ 3 := by positivity
      linarith only [hcb, ‹16 * (Qrs * Qr) * Qrs = 16 * (Qrs ^ 2 * Qr)›, ‹0 ≤ Qr ^ 3›]
    have hmul := mul_le_mul_of_nonneg_right h8 hQrt_sq_pos.le
    linarith only [hmul]
  · -- {1, 3}: 16 Qr / (Qrs Qrt²)
    simp only [h1, h2, h3, ↓reduceIte, mul_one]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (2 * Qr / Qrs * (2 * Qrs / Qr)) =
        16 * Qr / (Qrs * Qrt ^ 2) := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq, div_le_div_iff₀ (mul_pos hQrs_pos hQrt_sq_pos) hQrt_sq_pos]
    have hsq : 1 ≤ Qrs ^ 2 := by nlinarith only [hQrs_ge1]
    have h16 : 16 * Qr ≤ 16 * (Qrs * Qr) * Qrs := by
      have : 16 * (Qrs * Qr) * Qrs = 16 * Qr * Qrs ^ 2 := by ring
      nlinarith only [hsq, hQr_pos, this]
    have hmul := mul_le_mul_of_nonneg_right h16 hQrt_sq_pos.le
    linarith only [hmul]
  · -- {1}: 8 Qr² / (Qrs² Qrt²)
    simp only [h1, h2, h3, ↓reduceIte, mul_one]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (2 * Qr / Qrs) =
        8 * Qr ^ 2 / (Qrs ^ 2 * Qrt ^ 2) := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq, div_le_div_iff₀ (mul_pos (pow_pos hQrs_pos 2) hQrt_sq_pos) hQrt_sq_pos]
    have hsq1 : 1 ≤ Qrs ^ 2 := by nlinarith only [hQrs_ge1]
    have hcb : Qr ≤ Qrs ^ 3 := by
      calc Qr ≤ Qrs := hQr_le_Qrs
        _ = Qrs * 1 := (mul_one Qrs).symm
        _ ≤ Qrs * Qrs ^ 2 := mul_le_mul_of_nonneg_left hsq1 hQrs_pos.le
        _ = Qrs ^ 3 := by ring
    have h8 : 8 * Qr ^ 2 ≤ 16 * (Qrs * Qr) * Qrs ^ 2 := by
      have h1 : Qr ^ 2 ≤ Qr * Qrs ^ 3 := by
        calc Qr ^ 2 = Qr * Qr := by ring
          _ ≤ Qr * Qrs ^ 3 := mul_le_mul_of_nonneg_left hcb hQr_pos.le
      have : 16 * (Qrs * Qr) * Qrs ^ 2 = 16 * (Qr * Qrs ^ 3) := by ring
      nlinarith only [h1, this, sq_nonneg Qr]
    have hmul := mul_le_mul_of_nonneg_right h8 hQrt_sq_pos.le
    linarith only [hmul]
  · -- {2, 3}: 8 Qrs Qr / Qrt²
    simp only [h1, h2, h3, ↓reduceIte, one_mul]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (Qrs * Qr * (2 * Qrs / Qr)) =
        8 * (Qrs * Qr) / Qrt ^ 2 := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQr_pos, hQrs_pos]) (sq_nonneg _)
  · -- {2}: 4 Qr² / Qrt²
    simp only [h1, h2, h3, ↓reduceIte, one_mul, mul_one]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (Qrs * Qr) =
        4 * Qr ^ 2 / Qrt ^ 2 := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQr_le_Qrs, hQr_pos]) (sq_nonneg _)
  · -- {3}: 8 / Qrt²
    simp only [h1, h2, h3, ↓reduceIte, one_mul]
    have heq : 4 * Qr / (Qrs * Qrt ^ 2) * (2 * Qrs / Qr) =
        8 / Qrt ^ 2 := by field_simp [hQr_pos.ne', hQrs_pos.ne', hQrt_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQr_ge1, hQrs_ge1]) (sq_nonneg _)
  · -- ∅: impossible since J is nonempty
    exfalso
    rcases hJ_ne with ⟨i, hi⟩
    have hi123 := hJ_sub hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi123
    rcases hi123 with rfl | rfl | rfl
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi

/-! ### Section 4: Dimension Descent `4 → 3 → 2 → 1` via Purely Archimedean Subspace Theorem -/

/-- Helper: extend `{0}` inside a spanning family `v : Fin 4 → (Fin m → ℂ)` (`v 0 ≠ 0`) to a
linearly independent subset `I ⊆ Fin 4` of cardinality `m`. -/
lemma exists_basis_subset_with_zero {m : ℕ} (v : Fin 4 → (Fin m → ℂ))
    (hv0 : v 0 ≠ 0) (hspan : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ I : Finset (Fin 4), (0 : Fin 4) ∈ I ∧ I.card = m ∧
      LinearIndependent ℂ (fun i : I => v i) := by
  classical
  let ℱ : Finset (Finset (Fin 4)) :=
    Finset.univ.filter fun I => (0 : Fin 4) ∈ I ∧ LinearIndependent ℂ (fun i : I => v i)
  have h0_mem : ({0} : Finset (Fin 4)) ∈ ℱ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_singleton_self 0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    subst hi
    have hsum : ∑ x : ({0} : Finset (Fin 4)), g x • v x = g ⟨0, Finset.mem_singleton_self 0⟩ • v 0 := by
      let g' : Fin 4 → ℂ := fun x => if hx : x ∈ ({0} : Finset (Fin 4)) then g ⟨x, hx⟩ else 0
      calc ∑ x : ({0} : Finset (Fin 4)), g x • v x
          = ∑ x : ({0} : Finset (Fin 4)), g' x.val • v x.val :=
            Finset.sum_congr rfl fun x _ => by dsimp only [g']; rw [dif_pos x.2]
        _ = ∑ x ∈ ({0} : Finset (Fin 4)), g' x • v x := Finset.sum_coe_sort _ (fun x => g' x • v x)
        _ = g ⟨0, Finset.mem_singleton_self 0⟩ • v 0 := by simp [g']
    rw [hsum, smul_eq_zero] at hg
    exact hg.resolve_right hv0
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨{0}, h0_mem⟩
  rw [Finset.mem_filter] at hI_mem
  rcases hI_mem with ⟨_, h0I, hI_li⟩
  have hI_span : Submodule.span ℂ (Set.range (fun i : I => v i)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra hnot
    have hj_not : j ∉ I := fun hj => hnot (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    -- `insert j I` is linearly independent, contradicting maximality of `I`
    have hins_li : LinearIndependent ℂ (fun i : (insert j I : Finset (Fin 4)) => v i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ i : (insert j I : Finset (Fin 4)), g i • v i =
          g ⟨j, Finset.mem_insert_self j I⟩ • v j +
          ∑ i : I, g ⟨i.val, Finset.mem_insert_of_mem i.2⟩ • v i.val := by
        let g' : Fin 4 → ℂ := fun x => if hx : x ∈ insert j I then g ⟨x, hx⟩ else 0
        calc ∑ i : (insert j I : Finset (Fin 4)), g i • v i
            = ∑ i : (insert j I : Finset (Fin 4)), g' i.val • v i.val :=
              Finset.sum_congr rfl fun i _ => by dsimp only [g']; rw [dif_pos i.2]
          _ = ∑ x ∈ insert j I, g' x • v x := Finset.sum_coe_sort _ (fun x => g' x • v x)
          _ = g' j • v j + ∑ x ∈ I, g' x • v x := Finset.sum_insert hj_not
          _ = g ⟨j, Finset.mem_insert_self j I⟩ • v j +
              ∑ i : I, g ⟨i.val, Finset.mem_insert_of_mem i.2⟩ • v i.val := by
              rw [← Finset.sum_coe_sort I (fun x => g' x • v x)]
              congr 1
              · dsimp only [g']; rw [dif_pos (Finset.mem_insert_self j I)]
              · refine Finset.sum_congr rfl fun i _ => by
                  dsimp only [g']; rw [dif_pos (Finset.mem_insert_of_mem i.2)]
      rw [hsplit] at hg
      have hgj : g ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
        by_contra hne
        have hvj : v j = -(g ⟨j, Finset.mem_insert_self j I⟩)⁻¹ •
            ∑ i : I, g ⟨i.val, Finset.mem_insert_of_mem i.2⟩ • v i.val := by
          have h1 : g ⟨j, Finset.mem_insert_self j I⟩ • v j =
              -(∑ i : I, g ⟨i.val, Finset.mem_insert_of_mem i.2⟩ • v i.val) := eq_neg_of_add_eq_zero_left hg
          calc v j = (g ⟨j, Finset.mem_insert_self j I⟩)⁻¹ • (g ⟨j, Finset.mem_insert_self j I⟩ • v j) := by
                rw [inv_smul_smul₀ hne]
            _ = _ := by rw [h1, smul_neg, neg_smul]
        apply hnot
        rw [hvj]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      rw [hgj, zero_smul, zero_add] at hg
      have hrest := (Fintype.linearIndependent_iff.mp hI_li)
        (fun i : I => g ⟨i.val, Finset.mem_insert_of_mem i.2⟩) hg
      intro i
      by_cases hij : i.val = j
      · have : i = ⟨j, Finset.mem_insert_self j I⟩ := Subtype.ext hij
        rw [this]; exact hgj
      · have hiI : i.val ∈ I := (Finset.mem_insert.mp i.2).resolve_left hij
        exact hrest ⟨i.val, hiI⟩
    have hins_mem : insert j I ∈ ℱ := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_insert_of_mem h0I, hins_li⟩
    have hle := hI_max (insert j I) hins_mem
    rw [Finset.card_insert_of_notMem hj_not] at hle
    omega
  -- Hence `I` is a basis of `Fin m → ℂ`, so `I.card = m`
  have hcard : I.card = m := by
    let b := Module.Basis.mk hI_li (by rw [hI_span])
    have hfr := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfr
    simpa [Fintype.card_coe] using hfr.symm
  exact ⟨I, h0I, hcard, hI_li⟩

/-- Single dimension-descent step: if `W ⊆ ℚ⁴` has `2 ≤ finrank ℚ W`, then under
`IntegerSubspaceStmt F` (with `S = ∅`), all sufficiently large stammering vectors `x ∈ W`
with `q_{r+t}² ≥ (q_{r+s} q_r)^{1 + δ}` fall into a finite union of strictly smaller
rational subspaces `W' ⊂neq W`. -/
lemma subspace_dimension_descent {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F)
    (hnonquad : ∀ a b c : ℚ, (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {δ : ℝ} (hδ : 0 < δ)
    (W : Submodule ℚ (Fin 4 → ℚ)) (hdim : 2 ≤ Module.finrank ℚ W) :
    ∃ (U' : Finset (Submodule ℚ (Fin 4 → ℚ))) (Q₀ : ℝ),
      (∀ W' ∈ U', Module.finrank ℚ W' < Module.finrank ℚ W) ∧
      ∀ r s t : ℕ, 1 ≤ s → (∀ i < t, a (r + i) = a (r + s + i)) →
        Q₀ ≤ (q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ) →
        ((q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) ^ (1 + δ) ≤ (q a₀ a (r + t) : ℝ) ^ 2 →
        (fun j => (stammerVec a₀ a r s j : ℚ)) ∈ W →
        ∃ W' ∈ U', (fun j => (stammerVec a₀ a r s j : ℚ)) ∈ W' := by
  classical
  set m : ℕ := Module.finrank ℚ W
  let bW : Module.Basis (Fin m) ℚ W := Module.finBasis ℚ W
  -- Inclusion `ι : (Fin m → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)` and left-inverse projection `proj`
  let ι : (Fin m → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    W.subtype.comp bW.equivFun.symm.toLinearMap
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp bW.equivFun.symm.injective
  obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl W
  let proj : (Fin 4 → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    bW.equivFun.toLinearMap.comp (Submodule.projectionOnto W Wc hcompl)
  have hproj_ι : ∀ w : Fin m → ℚ, proj (ι w) = w := by
    intro w
    simp only [proj, ι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype]
    have h1 : Submodule.projectionOnto W Wc hcompl ((bW.equivFun.symm w : W) : Fin 4 → ℚ) =
        bW.equivFun.symm w := Submodule.projectionOnto_apply_left hcompl (bW.equivFun.symm w)
    rw [h1, LinearEquiv.apply_symm_apply]
  have hι_proj : ∀ v : Fin 4 → ℚ, v ∈ W → ι (proj v) = v := by
    intro v hv
    simp only [proj, ι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype]
    have h1 : Submodule.projectionOnto W Wc hcompl v = ⟨v, hv⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩
    rw [h1, LinearEquiv.symm_apply_apply]
  -- Rational matrices `E : 4 × m` (columns are `bW k`) and `P : m × 4` (rows of `proj`)
  let E : Matrix (Fin 4) (Fin m) ℚ := fun j k => (bW k).val j
  let P : Matrix (Fin m) (Fin 4) ℚ := fun k j => proj (Pi.single j 1) k
  have hι_eq : ∀ w : Fin m → ℚ, ι w = E.mulVec w := by
    intro w
    ext j
    have h1 : bW.equivFun.symm w = ∑ k : Fin m, w k • bW k := by
      simp [Module.Basis.equivFun_symm_apply]
    simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
      Submodule.coe_subtype, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, E]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hproj_eq : ∀ v : Fin 4 → ℚ, proj v = P.mulVec v := by
    intro v
    ext k
    have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, P]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hPE : P * E = 1 := by
    ext k₁ k₂
    have h := congrFun (hproj_ι (Pi.single k₂ 1)) k₁
    rw [hι_eq, hproj_eq, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  -- Clear denominators of `P` to get integer matrix `P_int` with `P_int = D_W * P`
  let D_W : ℕ := ∏ k : Fin m, ∏ j : Fin 4, (P k j).den
  have hDW_pos : 0 < D_W := Finset.prod_pos fun k _ => Finset.prod_pos fun j _ => (P k j).pos
  have hP_int_ex : ∀ k j, ∃ z : ℤ, (z : ℚ) = (D_W : ℚ) * P k j := by
    intro k j
    have hdvd : (P k j).den ∣ D_W := by
      dsimp only [D_W]
      exact dvd_trans (Finset.dvd_prod_of_mem (fun j' => (P k j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun k' => ∏ j' : Fin 4, (P k' j').den) (Finset.mem_univ k))
    rcases hdvd with ⟨q₀, hq₀⟩
    refine ⟨(P k j).num * (q₀ : ℤ), ?_⟩
    have hden_ne : ((P k j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P k j).den_nz
    calc (((P k j).num * (q₀ : ℤ) : ℤ) : ℚ)
        = (P k j).num * (q₀ : ℚ) := by push_cast; rfl
      _ = ((P k j).den * q₀ : ℕ) * ((P k j).num / (P k j).den) := by
          push_cast; field_simp [hden_ne]
      _ = (D_W : ℚ) * P k j := by rw [← hq₀, Rat.num_div_den]
  let P_int : Matrix (Fin m) (Fin 4) ℤ := fun k j => (hP_int_ex k j).choose
  have hP_int_cast : ∀ k j, (P_int k j : ℚ) = (D_W : ℚ) * P k j :=
    fun k j => (hP_int_ex k j).choose_spec
  -- Restricted linear forms `v i : Fin m → ℂ` for `i : Fin 4`
  let v : Fin 4 → (Fin m → ℂ) := fun i k => ∑ j : Fin 4, cfForms (ξ : ℂ) i j * (E j k : ℂ)
  -- Step A: `v 0 ≠ 0` because `1, ξ, ξ²` are `ℚ`-linearly independent and `finrank ℚ W ≥ 2`
  have hv0 : v 0 ≠ 0 := by
    intro hv0_eq
    have hW_sub : W ≤ Submodule.span ℚ ({(![1, 0, 0, 1] : Fin 4 → ℚ)} : Set (Fin 4 → ℚ)) := by
      intro u hu
      have hu_eq : u = E.mulVec (proj u) := by rw [← hι_eq, hι_proj u hu]
      have hL0_zero : ∑ j : Fin 4, cfForms (ξ : ℂ) 0 j * (u j : ℂ) = 0 := by
        have h1 : ∀ j, (u j : ℂ) = ∑ k : Fin m, (E j k : ℂ) * (proj u k : ℂ) := by
          intro j
          have := congrFun hu_eq j
          simp only [Matrix.mulVec, dotProduct] at this
          rw [this]; push_cast; rfl
        calc ∑ j : Fin 4, cfForms (ξ : ℂ) 0 j * (u j : ℂ)
            = ∑ j : Fin 4, cfForms (ξ : ℂ) 0 j * ∑ k : Fin m, (E j k : ℂ) * (proj u k : ℂ) :=
              Finset.sum_congr rfl fun j _ => by rw [h1 j]
          _ = ∑ k : Fin m, (∑ j : Fin 4, cfForms (ξ : ℂ) 0 j * (E j k : ℂ)) * (proj u k : ℂ) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
          _ = ∑ k : Fin m, v 0 k * (proj u k : ℂ) := rfl
          _ = 0 := by simp [hv0_eq]
      have hreal_zero : ((u 2 : ℚ) : ℝ) * ξ ^ 2 + (((u 3 - u 0 : ℚ) : ℝ)) * ξ + ((-u 1 : ℚ) : ℝ) = 0 := by
        have hc : ((((u 2 : ℚ) : ℝ) * ξ ^ 2 + (((u 3 - u 0 : ℚ) : ℝ)) * ξ + ((-u 1 : ℚ) : ℝ) : ℝ) : ℂ) = 0 := by
          convert hL0_zero using 1
          simp [Fin.sum_univ_four, cfForms]
          ring
        exact_mod_cast hc
      have ⟨hu2, hu30, hu1⟩ := hnonquad (u 2) (u 3 - u 0) (-u 1) hreal_zero
      have hu_smul : u = u 0 • (![1, 0, 0, 1] : Fin 4 → ℚ) := by
        ext j
        fin_cases j
        · change u 0 = u 0 * 1; ring
        · change u 1 = u 0 * 0; linarith only [hu1]
        · change u 2 = u 0 * 0; linarith only [hu2]
        · change u 3 = u 0 * 1; linarith only [hu30]
      rw [hu_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hfr_le : Module.finrank ℚ W ≤ 1 := by
      have h1 := Submodule.finrank_mono hW_sub
      have hne_vec : (![1, 0, 0, 1] : Fin 4 → ℚ) ≠ 0 := by decide
      have h2 : Module.finrank ℚ (Submodule.span ℚ ({(![1, 0, 0, 1] : Fin 4 → ℚ)} : Set (Fin 4 → ℚ))) = 1 :=
        finrank_span_singleton hne_vec
      omega
    omega
  -- Step B: `Set.range v` spans `Fin m → ℂ` (using `P * E = 1` and `cfFormsInv * cfForms = 1`)
  have hspan_v : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let u_vec : Fin 4 → ℂ := fun j => ∑ k : Fin m, w k * (P k j : ℂ)
    let coeff : Fin 4 → ℂ := fun i => ∑ j : Fin 4, u_vec j * cfFormsInv (ξ : ℂ) j i
    have hw_eq : w = ∑ i : Fin 4, coeff i • v i := by
      ext k'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, v]
      calc w k'
          = ∑ k : Fin m, w k * (if k = k' then (1 : ℂ) else 0) := by simp
        _ = ∑ k : Fin m, w k * ∑ j : Fin 4, (P k j : ℂ) * (E j k' : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            have h1 := congrFun (congrFun hPE k) k'
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            have h1c := congrArg (Rat.cast (K := ℂ)) h1
            have hite : ((if k = k' then (1 : ℚ) else 0 : ℚ) : ℂ) = if k = k' then (1 : ℂ) else 0 := by
              split_ifs <;> simp
            rw [hite, Rat.cast_sum] at h1c
            simpa [Rat.cast_mul] using h1c.symm
        _ = ∑ j : Fin 4, u_vec j * (E j k' : ℂ) := by
            simp only [u_vec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ j : Fin 4, u_vec j *
              ∑ j' : Fin 4, (if j = j' then (1 : ℂ) else 0) * (E j' k' : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => by simp
        _ = ∑ j : Fin 4, u_vec j *
              ∑ j' : Fin 4, (∑ i : Fin 4, cfFormsInv (ξ : ℂ) j i * cfForms (ξ : ℂ) i j') * (E j' k' : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun j' _ => ?_
            congr 1
            have h1 := congrFun (congrFun (cfFormsInv_mul_cfForms (ξ : ℂ)) j) j'
            simpa [Matrix.mul_apply, Matrix.one_apply] using h1.symm
        _ = ∑ i : Fin 4, (∑ j : Fin 4, u_vec j * cfFormsInv (ξ : ℂ) j i) *
              (∑ j' : Fin 4, cfForms (ξ : ℂ) i j' * (E j' k' : ℂ)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Step C: Pick `I ⊆ Fin 4` with `0 ∈ I`, `I.card = m`, `LinearIndependent ℂ (fun i : I => v i)`
  obtain ⟨I, h0I, hIcard, hI_li⟩ := exists_basis_subset_with_zero v hv0 hspan_v
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hIcard)).symm
  let A_W : Matrix (Fin m) (Fin m) ℂ := fun r k => v (eI r).val k
  have hAW_li : LinearIndependent ℂ A_W.row := by
    have hcomp : A_W.row = (fun i : I => v i) ∘ eI := rfl
    rw [hcomp]
    exact hI_li.comp eI eI.injective
  have hAW_F : ∀ r k, A_W r k ∈ F := fun r k => by
    refine F.sum_mem fun j _ => F.mul_mem (cfForms_entries_mem hξF _ _) ?_
    rw [← Rat.num_div_den (E j k), Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact F.div_mem (intCast_mem F _) (natCast_mem F _)
  -- Step D: Invoke `IntegerSubspaceStmt F` with `S = ∅`, `d = Fin m`, `ε = δ / 2`
  have hcard_m : 2 ≤ Fintype.card (Fin m) := by simpa using hdim
  let B_empty : ∀ p : (∅ : Finset Nat.Primes), Matrix (Fin m) (Fin m) (PadicAlgCl p.val.val) :=
    fun p => (Finset.notMem_empty p.val p.2).elim
  obtain ⟨Um, hUm_ne, hUm_sub⟩ := hSub ∅ (Fin m) hcard_m A_W B_empty hAW_li
    (fun p => (Finset.notMem_empty p.val p.2).elim) hAW_F
    (fun p => (Finset.notMem_empty p.val p.2).elim) (δ / 2) (by positivity)
  -- Push forward subspaces `V ∈ Um` via `ι` into `Fin 4 → ℚ`
  let U' : Finset (Submodule ℚ (Fin 4 → ℚ)) := Um.image (Submodule.map ι)
  -- Compute threshold `Q₀`
  let C_P : ℝ := 4 * (Finset.univ.sup fun k : Fin m => Finset.univ.sup fun j : Fin 4 =>
    (Int.natAbs (P_int k j) : ℕ)) + 1
  have hCP_pos : 0 < C_P := by positivity
  let C_ξ : ℝ := 4 + 4 * |ξ| + 3 * |ξ| ^ 2
  have hCξ_pos : 0 < C_ξ := by positivity
  let K_const : ℝ := 16 * ((D_W : ℝ) ^ m) * (C_P * C_ξ) ^ (δ / 2)
  have hK_pos : 0 < K_const := by positivity
  let Q₀ : ℝ := max 1 (K_const ^ (2 / δ))
  refine ⟨U', Q₀, ?_, ?_⟩
  · intro W' hW'
    rcases Finset.mem_image.mp hW' with ⟨V, hVUm, rfl⟩
    have hfr_map : Module.finrank ℚ (Submodule.map ι V) = Module.finrank ℚ V :=
      (Submodule.equivMapOfInjective ι hι_inj V).symm.finrank_eq
    have hfr_lt : Module.finrank ℚ V < Module.finrank ℚ (Fin m → ℚ) :=
      Submodule.finrank_lt (hUm_ne V hVUm)
    rw [Module.finrank_fin_fun] at hfr_lt
    omega
  · intro r s t hs hrep hQ_ge hgrowth hxW
    set x := stammerVec a₀ a r s
    set Qr : ℝ := (q a₀ a r : ℝ)
    set Qrs : ℝ := (q a₀ a (r + s) : ℝ)
    set Qrt : ℝ := (q a₀ a (r + t) : ℝ)
    have hQprod_pos : 0 < Qrs * Qr := by
      have h1 : (1 : ℝ) ≤ Qrs := by
        show (1 : ℝ) ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast (q_properties a₀ hcf.1 (r + s)).1
      have h2 : (1 : ℝ) ≤ Qr := by
        show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ hcf.1 r).1
      positivity
    -- Construct `y = P_int *ᵥ x : Fin m → ℤ`
    set y : Fin m → ℤ := P_int.mulVec x
    have hy_cast : ∀ k, (y k : ℚ) = (D_W : ℚ) * proj (fun j => (x j : ℚ)) k := by
      intro k
      simp only [y, Matrix.mulVec, dotProduct, hproj_eq]
      push_cast
      simp_rw [hP_int_cast, mul_assoc]
      rw [← Finset.mul_sum]
    have hEy_eq : ∀ j, ∑ k : Fin m, (E j k : ℂ) * (y k : ℂ) = (D_W : ℂ) * (x j : ℂ) := by
      intro j
      have hq : ∑ k : Fin m, E j k * (y k : ℚ) = (D_W : ℚ) * (x j : ℚ) := by
        calc ∑ k : Fin m, E j k * (y k : ℚ)
            = ∑ k : Fin m, E j k * ((D_W : ℚ) * proj (fun j' => (x j' : ℚ)) k) :=
              Finset.sum_congr rfl fun k _ => by rw [hy_cast k]
          _ = (D_W : ℚ) * (E.mulVec (proj (fun j' => (x j' : ℚ))) j) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (D_W : ℚ) * (x j : ℚ) := by
              rw [← hι_eq, hι_proj (fun j' => (x j' : ℚ)) hxW]
      have hc := congrArg (Rat.cast (K := ℂ)) hq
      simpa [Rat.cast_sum, Rat.cast_mul] using hc
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hT0 : stammerMat a₀ a r s = (0 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j
        have h0 := congrFun hx0 0
        have h1 := congrFun hx0 1
        have h2 := congrFun hx0 2
        have h3 := congrFun hx0 3
        fin_cases i <;> fin_cases j <;> simpa [x, stammerVec] using ‹_›
      exact stammerMat_ne_scalar hcf.1 hs 0 hT0
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx_ne
      ext j
      have h1 := hEy_eq j
      simp only [hy0, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero] at h1
      have hDW_ne : (D_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDW_pos.ne'
      have hxj : (x j : ℂ) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hDW_ne
      exact_mod_cast hxj
    -- Bound `‖y‖ ≤ C_P * ‖x‖ ≤ C_P * C_ξ * (Qrs * Qr)`
    have hy_norm : ‖y‖ ≤ C_P * C_ξ * (Qrs * Qr) := by
      have hx_norm : ‖x‖ ≤ C_ξ * (Qrs * Qr) := (stammer_form_bounds hcf hrep).2.2.2.2
      have hy_x : ‖y‖ ≤ C_P * ‖x‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCP_pos.le (norm_nonneg x))]
        intro k
        simp only [y, Matrix.mulVec, dotProduct, Int.norm_eq_abs, Int.cast_sum, Int.cast_mul]
        calc |∑ j : Fin 4, (P_int k j : ℝ) * (x j : ℝ)|
            ≤ ∑ j : Fin 4, |(P_int k j : ℝ) * (x j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 4, ((Finset.univ.sup fun k' : Fin m => Finset.univ.sup fun j' : Fin 4 =>
                Int.natAbs (P_int k' j') : ℕ) : ℝ) * ‖x‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have hP_le : |(P_int k j : ℝ)| ≤
                  ((Finset.univ.sup fun k' : Fin m => Finset.univ.sup fun j' : Fin 4 =>
                    Int.natAbs (P_int k' j') : ℕ) : ℝ) := by
                have h1 : Int.natAbs (P_int k j) ≤
                    Finset.univ.sup fun k' : Fin m => Finset.univ.sup fun j' : Fin 4 =>
                      Int.natAbs (P_int k' j') :=
                  le_trans (Finset.le_sup (f := fun j' => Int.natAbs (P_int k j')) (Finset.mem_univ j))
                    (Finset.le_sup (f := fun k' => Finset.univ.sup fun j' => Int.natAbs (P_int k' j'))
                      (Finset.mem_univ k))
                have h2 : |(P_int k j : ℝ)| = (Int.natAbs (P_int k j) : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                rw [h2]; exact_mod_cast h1
              have hx_le : |(x j : ℝ)| ≤ ‖x‖ := by
                simpa [Int.norm_eq_abs] using norm_le_pi_norm x j
              exact mul_le_mul hP_le hx_le (abs_nonneg _) (Nat.cast_nonneg _)
          _ ≤ C_P * ‖x‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat, C_P]
              nlinarith only [norm_nonneg x]
      calc ‖y‖ ≤ C_P * ‖x‖ := hy_x
        _ ≤ C_P * (C_ξ * (Qrs * Qr)) := mul_le_mul_of_nonneg_left hx_norm hCP_pos.le
        _ = C_P * C_ξ * (Qrs * Qr) := by ring
    -- Compute `A_W *ᵥ y = D_W * (cfForms ξ *ᵥ x) ∘ eI`
    have hAW_mul : ∀ r' : Fin m,
        A_W.mulVec (fun k => (y k : ℂ)) r' =
          (D_W : ℂ) * (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) (eI r').val := by
      intro r'
      simp only [Matrix.mulVec, dotProduct, A_W, v]
      calc ∑ k : Fin m, (∑ j : Fin 4, cfForms (ξ : ℂ) (eI r').val j * (E j k : ℂ)) * (y k : ℂ)
          = ∑ j : Fin 4, cfForms (ξ : ℂ) (eI r').val j * ∑ k : Fin m, (E j k : ℂ) * (y k : ℂ) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ j : Fin 4, cfForms (ξ : ℂ) (eI r').val j * ((D_W : ℂ) * (x j : ℂ)) :=
            Finset.sum_congr rfl fun j _ => by rw [hEy_eq j]
        _ = (D_W : ℂ) * ∑ j : Fin 4, cfForms (ξ : ℂ) (eI r').val j * (x j : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    -- Bound the archimedean product `∏ r', ‖(A_W *ᵥ y) r'‖ ≤ ‖y‖ ^ (-(δ / 2))`
    have hprod_bound : (∏ r' : Fin m, ‖A_W.mulVec (fun k => (y k : ℂ)) r'‖) *
        (∏ p : (∅ : Finset Nat.Primes), ∏ r' : Fin m,
          ‖(B_empty p).mulVec (fun k => (y k : PadicAlgCl p.val.val)) r'‖) ≤
        ‖y‖ ^ (-(δ / 2)) := by
      have hemp : (∏ p : (∅ : Finset Nat.Primes), ∏ r' : Fin m,
          ‖(B_empty p).mulVec (fun k => (y k : PadicAlgCl p.val.val)) r'‖) = 1 :=
        Finset.prod_eq_one fun p _ => (Finset.notMem_empty p.val p.2).elim
      rw [hemp, mul_one]
      have hrew_prod : ∏ r' : Fin m, ‖A_W.mulVec (fun k => (y k : ℂ)) r'‖ =
          (D_W : ℝ) ^ m * ∏ i ∈ I, ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) i‖ := by
        simp_rw [hAW_mul, norm_mul, Complex.norm_natCast]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Fintype.prod_equiv eI _ (fun i : I => ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) i.val‖)
          (fun _ => rfl)]
        exact Finset.prod_coe_sort I (fun i => ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) i‖)
      rw [hrew_prod]
      have hsub_prod := subset_forms_product_le hcf hrep h0I (by omega)
      have hQ_ge1 : 1 ≤ Qrs * Qr := le_trans (le_max_left _ _) hQ_ge
      have hQ_geK : K_const ^ (2 / δ) ≤ Qrs * Qr := le_trans (le_max_right _ _) hQ_ge
      have hK_le : K_const ≤ (Qrs * Qr) ^ (δ / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hQ_geK (by positivity : (0 : ℝ) ≤ δ / 2)
        rw [← Real.rpow_mul hK_pos.le] at h1
        have hexp : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
        rw [hexp, Real.rpow_one] at h1
        exact h1
      have hQrt_inv : (Qrs * Qr) / Qrt ^ 2 ≤ (Qrs * Qr) ^ (-δ) := by
        have hQrt_sq_pos : 0 < Qrt ^ 2 := by
          have : (0 : ℝ) < Qrt := by
            show (0 : ℝ) < (q a₀ a (r + t) : ℝ)
            exact_mod_cast (by have := (q_properties a₀ hcf.1 (r + t)).1; omega : (0 : ℤ) < q a₀ a (r + t))
          positivity
        rw [div_le_iff₀ hQrt_sq_pos]
        have h1 : (Qrs * Qr) ^ (-δ) * (Qrs * Qr) ^ (1 + δ) = Qrs * Qr := by
          rw [← Real.rpow_add hQprod_pos]; norm_num
        calc Qrs * Qr = (Qrs * Qr) ^ (-δ) * (Qrs * Qr) ^ (1 + δ) := h1.symm
          _ ≤ (Qrs * Qr) ^ (-δ) * Qrt ^ 2 :=
            mul_le_mul_of_nonneg_left hgrowth (Real.rpow_nonneg hQprod_pos.le _)
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hrhs_ge : (C_P * C_ξ * (Qrs * Qr)) ^ (-(δ / 2)) ≤ ‖y‖ ^ (-(δ / 2)) :=
        Real.rpow_le_rpow_of_nonpos hy_pos hy_norm (by linarith only [hδ])
      calc (D_W : ℝ) ^ m * ∏ i ∈ I, ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) i‖
          ≤ (D_W : ℝ) ^ m * (16 * (Qrs * Qr) / Qrt ^ 2) :=
            mul_le_mul_of_nonneg_left hsub_prod (by positivity)
        _ = 16 * (D_W : ℝ) ^ m * ((Qrs * Qr) / Qrt ^ 2) := by ring
        _ ≤ 16 * (D_W : ℝ) ^ m * (Qrs * Qr) ^ (-δ) :=
            mul_le_mul_of_nonneg_left hQrt_inv (by positivity)
        _ ≤ (C_P * C_ξ * (Qrs * Qr)) ^ (-(δ / 2)) := by
            rw [Real.mul_rpow (by positivity) hQprod_pos.le]
            have hpow_split : (Qrs * Qr) ^ (-δ) = (Qrs * Qr) ^ (-(δ / 2)) * (Qrs * Qr) ^ (-(δ / 2)) := by
              rw [← Real.rpow_add hQprod_pos]; congr 1; ring
            rw [hpow_split]
            have hneg_inv : K_const * (Qrs * Qr) ^ (-(δ / 2)) ≤ 1 := by
              have h1 := mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hQprod_pos.le (-(δ / 2)))
              rw [← Real.rpow_add hQprod_pos] at h1
              simpa using h1
            have hCPξ_pos : 0 < (C_P * C_ξ) ^ (δ / 2) := Real.rpow_pos_of_pos (by positivity) _
            have hinv_eq : (C_P * C_ξ) ^ (-(δ / 2)) = ((C_P * C_ξ) ^ (δ / 2))⁻¹ :=
              Real.rpow_neg (by positivity) _
            rw [hinv_eq]
            have hmul_back : 16 * (D_W : ℝ) ^ m * (Qrs * Qr) ^ (-(δ / 2)) ≤ ((C_P * C_ξ) ^ (δ / 2))⁻¹ := by
              rw [← one_div, le_div_iff₀ hCPξ_pos]
              have : 16 * (D_W : ℝ) ^ m * (Qrs * Qr) ^ (-(δ / 2)) * (C_P * C_ξ) ^ (δ / 2) =
                  K_const * (Qrs * Qr) ^ (-(δ / 2)) := by simp only [K_const]; ring
              linarith only [hneg_inv, this]
            calc 16 * (D_W : ℝ) ^ m * ((Qrs * Qr) ^ (-(δ / 2)) * (Qrs * Qr) ^ (-(δ / 2)))
                = (16 * (D_W : ℝ) ^ m * (Qrs * Qr) ^ (-(δ / 2))) * (Qrs * Qr) ^ (-(δ / 2)) := by ring
              _ ≤ ((C_P * C_ξ) ^ (δ / 2))⁻¹ * (Qrs * Qr) ^ (-(δ / 2)) :=
                  mul_le_mul_of_nonneg_right hmul_back (Real.rpow_nonneg hQprod_pos.le _)
        _ ≤ ‖y‖ ^ (-(δ / 2)) := hrhs_ge
    obtain ⟨V, hVUm, hyV⟩ := hUm_sub y hy_ne hprod_bound
    refine ⟨Submodule.map ι V, Finset.mem_image_of_mem _ hVUm, ?_⟩
    -- Since `(D_W : ℚ) • x = ι y ∈ Submodule.map ι V` and `D_W ≠ 0`, `x ∈ Submodule.map ι V`
    have hDW_q_ne : (D_W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDW_pos.ne'
    have hDWx_eq : (D_W : ℚ) • (fun j => (x j : ℚ)) = ι (fun k => (y k : ℚ)) := by
      ext j
      rw [hι_eq]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hq : ∑ k : Fin m, E j k * (y k : ℚ) = (D_W : ℚ) * (x j : ℚ) := by
        calc ∑ k : Fin m, E j k * (y k : ℚ)
            = ∑ k : Fin m, E j k * ((D_W : ℚ) * proj (fun j' => (x j' : ℚ)) k) :=
              Finset.sum_congr rfl fun k _ => by rw [hy_cast k]
          _ = (D_W : ℚ) * (E.mulVec (proj (fun j' => (x j' : ℚ))) j) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (D_W : ℚ) * (x j : ℚ) := by
              rw [← hι_eq, hι_proj (fun j' => (x j' : ℚ)) hxW]
      exact hq.symm
    have hmem : (D_W : ℚ) • (fun j => (x j : ℚ)) ∈ Submodule.map ι V := by
      rw [hDWx_eq]
      exact ⟨fun k => (y k : ℚ), hyV, rfl⟩
    have := Submodule.smul_mem (Submodule.map ι V) (D_W : ℚ)⁻¹ hmem
    rwa [inv_smul_smul₀ hDW_q_ne] at this

/-! ### Section 5: Master Non-Stammering Theorem and Corollaries -/

/-- **Main Theorem (Continued-Fraction Non-Stammering of Non-Quadratic Curve Periods):**
Conditional on `IntegerSubspaceStmt F` (OpenAI Family 382), for EVERY real number `ξ` with
`(ξ : ℂ) ∈ F` that is neither rational nor quadratic irrational, EVERY regular continued
fraction `(a₀; a 0, a 1, ...)` of `ξ`, and EVERY `δ > 0`, there is NO infinite sequence of
stammering blocks `(r, s, t)` with `s ≥ 1`, `q(r + s) · q(r)` arbitrarily large,
`a (r + i) = a (r + s + i)` for all `i < t`, and `q(r + t)² ≥ (q(r + s) · q(r))^(1 + δ)`. -/
theorem cf_no_supercritical_stammering {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F)
    (hnonquad : ∀ a b c : ℚ, (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q_max : ℝ, ∀ r s t : ℕ, 1 ≤ s →
      (∀ i < t, a (r + i) = a (r + s + i)) →
      ((q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) ^ (1 + δ) ≤ (q a₀ a (r + t) : ℝ) ^ 2 →
      (q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ) < Q_max := by
  classical
  -- Prove by strong induction on `d = finrank ℚ W` that no rational subspace `W ⊆ ℚ⁴`
  -- contains stammering vectors with arbitrarily large `q(r + s) * q(r)`.
  have hdesc : ∀ d : ℕ, ∀ W : Submodule ℚ (Fin 4 → ℚ), Module.finrank ℚ W = d →
      ∃ Q_W : ℝ, ∀ r s t : ℕ, 1 ≤ s →
        (∀ i < t, a (r + i) = a (r + s + i)) →
        ((q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) ^ (1 + δ) ≤ (q a₀ a (r + t) : ℝ) ^ 2 →
        (fun j => (stammerVec a₀ a r s j : ℚ)) ∈ W →
        (q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ) < Q_W := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro W hdimW
      by_cases hd0 : d = 0
      · -- Dimension 0: `W = ⊥`, impossible since `stammerVec ≠ 0`
        refine ⟨1, fun r s t hs _ _ hxW => ?_⟩
        exfalso
        have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [hWbot, Submodule.mem_bot] at hxW
        have hT0 : stammerMat a₀ a r s = (0 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          have h0 : stammerMat a₀ a r s 0 0 = 0 := by
            have := congrFun hxW 0; simpa [stammerVec] using this
          have h1 : stammerMat a₀ a r s 0 1 = 0 := by
            have := congrFun hxW 1; simpa [stammerVec] using this
          have h2 : stammerMat a₀ a r s 1 0 = 0 := by
            have := congrFun hxW 2; simpa [stammerVec] using this
          have h3 : stammerMat a₀ a r s 1 1 = 0 := by
            have := congrFun hxW 3; simpa [stammerVec] using this
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]
        exact stammerMat_ne_scalar hcf.1 hs 0 hT0
      · by_cases hd1 : d = 1
        · -- Dimension 1: `W = ℚ · v₀` for a nonzero vector `v₀`
          have hW_ne : W ≠ ⊥ := fun h => by
            rw [h, finrank_bot] at hdimW; omega
          obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
          -- Check whether `L₀(v₀) = 0`
          set L0_v0 : ℝ := -(ξ : ℝ) * (v₀ 0 : ℝ) - (v₀ 1 : ℝ) + ξ ^ 2 * (v₀ 2 : ℝ) + ξ * (v₀ 3 : ℝ)
          by_cases hL0 : L0_v0 = 0
          · -- If `L₀(v₀) = 0`, non-quadraticity forces `v₀ ∈ ℚ · (1, 0, 0, 1)`, contradicting `T ≠ ±I`
            have hrew : ((v₀ 2 : ℚ) : ℝ) * ξ ^ 2 + (((v₀ 3 - v₀ 0 : ℚ) : ℝ)) * ξ +
                ((-v₀ 1 : ℚ) : ℝ) = 0 := by
              push_cast; linarith only [hL0]
            have ⟨hv2, hv30, hv1⟩ := hnonquad (v₀ 2) (v₀ 3 - v₀ 0) (-v₀ 1) hrew
            refine ⟨1, fun r s t hs _ _ hxW => ?_⟩
            exfalso
            have hspan : Submodule.span ℚ ({v₀} : Set (Fin 4 → ℚ)) = W := by
              apply Submodule.eq_of_le_of_finrank_eq
              · rw [Submodule.span_singleton_le_iff_mem]; exact hv₀W
              · rw [finrank_span_singleton hv₀_ne, hdimW, hd1]
            rw [← hspan, Submodule.mem_span_singleton] at hxW
            rcases hxW with ⟨lam, hlam⟩
            have hT_sc : stammerMat a₀ a r s =
                (stammerMat a₀ a r s 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
              have h0 := congrFun hlam 0
              have h1 := congrFun hlam 1
              have h2 := congrFun hlam 2
              have h3 := congrFun hlam 3
              simp [stammerVec] at h0 h1 h2 h3
              have hA_eq_D : stammerMat a₀ a r s 0 0 = stammerMat a₀ a r s 1 1 := by
                have : (stammerMat a₀ a r s 0 0 : ℚ) = (stammerMat a₀ a r s 1 1 : ℚ) := by
                  rw [← h0, ← h3]; have : v₀ 3 = v₀ 0 := by linarith only [hv30]
                  rw [this]
                exact_mod_cast this
              have hB0 : stammerMat a₀ a r s 0 1 = 0 := by
                have : (stammerMat a₀ a r s 0 1 : ℚ) = 0 := by
                  rw [← h1]; have : v₀ 1 = 0 := by linarith only [hv1]
                  rw [this, mul_zero]
                exact_mod_cast this
              have hC0 : stammerMat a₀ a r s 1 0 = 0 := by
                have : (stammerMat a₀ a r s 1 0 : ℚ) = 0 := by
                  rw [← h2, hv2, mul_zero]
                exact_mod_cast this
              ext i j
              fin_cases i <;> fin_cases j <;> simp [hA_eq_D, hB0, hC0]
            exact stammerMat_ne_scalar hcf.1 hs _ hT_sc
          · -- If `L₀(v₀) ≠ 0`, `|L₀(x)| = |lam| * |L₀(v₀)|` is bounded below, contradicting `L₀(x) → 0`
            have hL0_pos : 0 < |L0_v0| := abs_pos.mpr hL0
            let Mv : ℝ := ∑ j : Fin 4, |(v₀ j : ℝ)|
            have hMv_pos : 0 < Mv := by
              have hex : ∃ j : Fin 4, v₀ j ≠ 0 := by
                by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
              rcases hex with ⟨j₀, hj₀⟩
              have hj_pos : 0 < |(v₀ j₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hj₀)
              have hj_le : |(v₀ j₀ : ℝ)| ≤ Mv :=
                Finset.single_le_sum (fun j _ => abs_nonneg (v₀ j : ℝ)) (Finset.mem_univ j₀)
              linarith only [hj_pos, hj_le]
            refine ⟨max 2 (4 * Mv / |L0_v0| + 1), fun r s t hs hrep hgrowth hxW => ?_⟩
            by_contra hge
            push Not at hge
            have hspan : Submodule.span ℚ ({v₀} : Set (Fin 4 → ℚ)) = W := by
              apply Submodule.eq_of_le_of_finrank_eq
              · rw [Submodule.span_singleton_le_iff_mem]; exact hv₀W
              · rw [finrank_span_singleton hv₀_ne, hdimW, hd1]
            rw [← hspan, Submodule.mem_span_singleton] at hxW
            rcases hxW with ⟨lam, hlam⟩
            set x := stammerVec a₀ a r s
            have hx_ne : x ≠ 0 := by
              intro hx0
              have hT0 : stammerMat a₀ a r s = (0 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
                ext i j
                have h0 := congrFun hx0 0; have h1 := congrFun hx0 1
                have h2 := congrFun hx0 2; have h3 := congrFun hx0 3
                fin_cases i <;> fin_cases j <;> simpa [x, stammerVec] using ‹_›
              exact stammerMat_ne_scalar hcf.1 hs 0 hT0
            have hex_x : ∃ j : Fin 4, x j ≠ 0 := by
              by_contra hall; push Not at hall; exact hx_ne (funext hall)
            rcases hex_x with ⟨j₁, hj₁⟩
            have hxj1_ge1 : (1 : ℝ) ≤ |(x j₁ : ℝ)| := by
              have : (1 : ℤ) ≤ |x j₁| := Int.one_le_abs hj₁
              exact_mod_cast this
            have hxj1_eq : (x j₁ : ℝ) = (lam : ℝ) * (v₀ j₁ : ℝ) := by
              have h := congrFun hlam j₁
              simp only [Pi.smul_apply, smul_eq_mul] at h
              exact_mod_cast h.symm
            have hlam_ge : 1 ≤ |(lam : ℝ)| * Mv := by
              have h1 : |(v₀ j₁ : ℝ)| ≤ Mv :=
                Finset.single_le_sum (fun j _ => abs_nonneg (v₀ j : ℝ)) (Finset.mem_univ j₁)
              rw [hxj1_eq, abs_mul] at hxj1_ge1
              calc (1 : ℝ) ≤ |(lam : ℝ)| * |(v₀ j₁ : ℝ)| := hxj1_ge1
                _ ≤ |(lam : ℝ)| * Mv := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            -- Upper bound on `|L₀(x)| = |lam| * |L₀(v₀)|`
            have hL0x_eq : ‖(cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 0‖ =
                |(lam : ℝ)| * |L0_v0| := by
              have hval : (cfForms (ξ : ℂ)).mulVec (fun j => (x j : ℂ)) 0 =
                  (((lam : ℝ) * L0_v0 : ℝ) : ℂ) := by
                have hcoord : ∀ j : Fin 4, (x j : ℂ) = (lam : ℂ) * (v₀ j : ℂ) := fun j => by
                  have h := congrFun hlam j
                  simp only [Pi.smul_apply, smul_eq_mul] at h
                  have hc := congrArg (Rat.cast (K := ℂ)) h.symm
                  simpa using hc
                simp [cfForms, Matrix.mulVec, dotProduct, Fin.sum_univ_four, L0_v0, hcoord]
                ring
              rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hL0_ub := (stammer_form_bounds hcf hrep).1
            rw [hL0x_eq] at hL0_ub
            set Qr : ℝ := (q a₀ a r : ℝ)
            set Qrs : ℝ := (q a₀ a (r + s) : ℝ)
            set Qrt : ℝ := (q a₀ a (r + t) : ℝ)
            have hQr_ge1 : 1 ≤ Qr := by
              show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ hcf.1 r).1
            have hQrs_ge1 : 1 ≤ Qrs := by
              show (1 : ℝ) ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast (q_properties a₀ hcf.1 (r + s)).1
            have hQr_le_Qrs : Qr ≤ Qrs := by
              show (q a₀ a r : ℝ) ≤ (q a₀ a (r + s) : ℝ)
              exact_mod_cast q_mono a₀ hcf.1 (Nat.le_add_right r s)
            have hQrt_pos : 0 < Qrt := by
              show (0 : ℝ) < (q a₀ a (r + t) : ℝ)
              exact_mod_cast (by have := (q_properties a₀ hcf.1 (r + t)).1; omega : (0 : ℤ) < q a₀ a (r + t))
            have hQprod_ge2 : 2 ≤ Qrs * Qr := le_trans (le_max_left _ _) hge
            have hQrt_ge : Qrs * Qr ≤ Qrt ^ 2 := by
              calc Qrs * Qr = (Qrs * Qr) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (Qrs * Qr) ^ (1 + δ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hQprod_ge2]) (by linarith only [hδ])
                _ ≤ Qrt ^ 2 := hgrowth
            have h4_le : 4 * Qr / (Qrs * Qrt ^ 2) ≤ 4 / (Qrs * Qr) := by
              rw [div_le_div_iff₀ (mul_pos (by linarith only [hQrs_ge1]) (pow_pos hQrt_pos 2))
                (by linarith only [hQprod_ge2])]
              have h1 : Qr * (Qrs * Qr) ≤ Qrs * (Qrs * Qr) := by
                nlinarith only [hQr_le_Qrs, hQprod_ge2]
              have h2 : Qrs * (Qrs * Qr) ≤ Qrs * Qrt ^ 2 :=
                mul_le_mul_of_nonneg_left hQrt_ge (by linarith only [hQrs_ge1])
              linarith only [h1, h2]
            have hlam_ub : |(lam : ℝ)| * |L0_v0| ≤ 4 / (Qrs * Qr) := le_trans hL0_ub h4_le
            have hcontra : |L0_v0| ≤ 4 * Mv / (Qrs * Qr) := by
              have h1 := mul_le_mul_of_nonneg_right hlam_ub hMv_pos.le
              have h2 : |L0_v0| ≤ |(lam : ℝ)| * |L0_v0| * Mv := by
                have := mul_le_mul_of_nonneg_right hlam_ge hL0_pos.le
                linarith only [this]
              have h3 : 4 / (Qrs * Qr) * Mv = 4 * Mv / (Qrs * Qr) := by ring
              linarith only [h1, h2, h3]
            have hge_big : 4 * Mv / |L0_v0| + 1 ≤ Qrs * Qr := le_trans (le_max_right _ _) hge
            have h1 := (le_div_iff₀ (by linarith only [hQprod_ge2] : 0 < Qrs * Qr)).mp hcontra
            have h2 := (div_le_iff₀ hL0_pos).mp (by linarith only [hge_big] : 4 * Mv / |L0_v0| ≤ Qrs * Qr - 1)
            nlinarith only [h1, h2, hL0_pos]
        · -- Dimension `d ≥ 2`: apply `subspace_dimension_descent` and strong IH!
          have hd2 : 2 ≤ Module.finrank ℚ W := by omega
          obtain ⟨U', Q₀, hU'_dim, hU'_cov⟩ :=
            subspace_dimension_descent hSub hξF hnonquad hcf hδ W hd2
          have hIH : ∀ W' : U', ∃ Q_W' : ℝ, ∀ r s t : ℕ, 1 ≤ s →
              (∀ i < t, a (r + i) = a (r + s + i)) →
              ((q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ)) ^ (1 + δ) ≤ (q a₀ a (r + t) : ℝ) ^ 2 →
              (fun j => (stammerVec a₀ a r s j : ℚ)) ∈ W'.val →
              (q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ) < Q_W' := by
            intro ⟨W', hW'⟩
            exact ih (Module.finrank ℚ W') (by rw [← hdimW]; exact hU'_dim W' hW') W' rfl
          choose Q_of hQ_of using hIH
          let Q_max : ℝ := max Q₀ (1 + ∑ W' ∈ U'.attach, max 0 (Q_of W'))
          refine ⟨Q_max, fun r s t hs hrep hgrowth hxW => ?_⟩
          by_cases hlt0 : (q a₀ a (r + s) : ℝ) * (q a₀ a r : ℝ) < Q₀
          · exact lt_of_lt_of_le hlt0 (le_max_left _ _)
          · push Not at hlt0
            obtain ⟨W', hW'U, hxW'⟩ := hU'_cov r s t hs hrep hlt0 hgrowth hxW
            have hltW' := hQ_of ⟨W', hW'U⟩ r s t hs hrep hgrowth hxW'
            have hle_sum : Q_of ⟨W', hW'U⟩ ≤ ∑ W'' ∈ U'.attach, max 0 (Q_of W'') :=
              le_trans (le_max_right 0 _)
                (Finset.single_le_sum (fun W'' _ => le_max_left 0 (Q_of W''))
                  (Finset.mem_attach U' ⟨W', hW'U⟩))
            exact lt_of_lt_of_le (lt_of_lt_of_le hltW' (by linarith only [hle_sum])) (le_max_right _ _)
  -- Apply `hdesc` to `W = ⊤ : Submodule ℚ (Fin 4 → ℚ)` (`finrank = 4`)
  obtain ⟨Q_max, hQ_max⟩ := hdesc 4 ⊤ (by simp)
  exact ⟨Q_max, fun r s t hs hrep hgrowth => hQ_max r s t hs hrep hgrowth Submodule.mem_top⟩

/-- **Corollary 1 (No Infinitely Many Square Prefixes in the CF of Non-Quadratic Curve Periods):**
Conditional on `IntegerSubspaceStmt F`, no non-quadratic real curve period (including `π`,
`log 2`, `ζ(3)`, irrational MZVs, and real elliptic periods) has infinitely many square
prefixes `a i = a (s + i)` (`0 ≤ i < s`) in its regular continued fraction — with NO
boundedness assumption on partial quotients. -/
theorem cf_no_infinitely_many_square_prefixes {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F)
    (hnonquad : ∀ a b c : ℚ, (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a) :
    ∃ S_max : ℕ, ∀ s : ℕ, 1 ≤ s → (∀ i < s, a i = a (s + i)) → s < S_max := by
  obtain ⟨Q_max, hQ_max⟩ := cf_no_supercritical_stammering hSub hξF hnonquad hcf
    (δ := 1) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop Q_max).exists
  refine ⟨2 * k₀, fun s hs hrep => ?_⟩
  by_contra hge
  push Not at hge
  have hrep0 : ∀ i < s, a (0 + i) = a (0 + s + i) := by simpa using hrep
  have hgrowth : ((q a₀ a (0 + s) : ℝ) * (q a₀ a 0 : ℝ)) ^ (1 + (1 : ℝ)) ≤
      (q a₀ a (0 + s) : ℝ) ^ 2 := by
    simp only [zero_add, q_zero, Int.cast_one, mul_one]
    have hq_nn : (0 : ℝ) ≤ (q a₀ a s : ℝ) := by
      exact_mod_cast (by have := (q_properties a₀ hcf.1 s).1; omega : (0 : ℤ) ≤ q a₀ a s)
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlt := hQ_max 0 s s hs hrep0 hgrowth
  simp only [zero_add, q_zero, Int.cast_one, mul_one] at hlt
  have hq_big : Q_max < (q a₀ a s : ℝ) := by
    have h1 : (2 : ℤ) ^ k₀ ≤ q a₀ a (2 * k₀) := q_pow_two_le a₀ hcf.1 k₀
    have h2 : q a₀ a (2 * k₀) ≤ q a₀ a s := q_mono a₀ hcf.1 hge
    have h3 : (2 : ℝ) ^ k₀ ≤ (q a₀ a s : ℝ) := by exact_mod_cast le_trans h1 h2
    linarith only [hk₀, h3]
  linarith only [hlt, hq_big]

/-- **Corollary 2 (No Supercritical Square Factors in the CF of Non-Quadratic Curve Periods):**
Conditional on `IntegerSubspaceStmt F`, for every `η > 0`, no non-quadratic real curve period
has infinitely many square factors at `(r, s)` with `q(r + s) ≥ q(r)^(1 + η)`. -/
theorem cf_no_supercritical_square_factors {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F)
    (hnonquad : ∀ a b c : ℚ, (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {η : ℝ} (hη : 0 < η) :
    ∃ N_max : ℕ, ∀ r s : ℕ, 1 ≤ s →
      (∀ i < s, a (r + i) = a (r + s + i)) →
      (q a₀ a r : ℝ) ^ (1 + η) ≤ (q a₀ a (r + s) : ℝ) →
      r + s < N_max := by
  set δ : ℝ := η / (2 + η)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Q_max, hQ_max⟩ := cf_no_supercritical_stammering hSub hξF hnonquad hcf hδ_pos
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop Q_max).exists
  refine ⟨2 * k₀, fun r s hs hrep hq_grow => ?_⟩
  by_contra hge
  push Not at hge
  set Qr : ℝ := (q a₀ a r : ℝ)
  set Qrs : ℝ := (q a₀ a (r + s) : ℝ)
  have hQr_ge1 : (1 : ℝ) ≤ Qr := by
    show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ hcf.1 r).1
  have hQrs_ge1 : (1 : ℝ) ≤ Qrs := by
    show (1 : ℝ) ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast (q_properties a₀ hcf.1 (r + s)).1
  have hQr_pos : 0 < Qr := by linarith only [hQr_ge1]
  have hQrs_pos : 0 < Qrs := by linarith only [hQrs_ge1]
  have hgrowth : (Qrs * Qr) ^ (1 + δ) ≤ Qrs ^ 2 := by
    rw [Real.mul_rpow hQrs_pos.le hQr_pos.le]
    have hexp_eq : (1 + η) * (1 - δ) = 1 + δ := by
      simp only [δ]; field_simp [show (2 + η) ≠ 0 by linarith]; ring
    have h1 : Qr ^ (1 + δ) ≤ Qrs ^ (1 - δ) := by
      have h1δ : 0 < 1 - δ := by simp only [δ]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      calc Qr ^ (1 + δ) = (Qr ^ (1 + η)) ^ (1 - δ) := by
            rw [← Real.rpow_mul hQr_pos.le, hexp_eq]
        _ ≤ Qrs ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hq_grow h1δ.le
    calc Qrs ^ (1 + δ) * Qr ^ (1 + δ)
        ≤ Qrs ^ (1 + δ) * Qrs ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hQrs_pos.le _)
      _ = Qrs ^ ((1 + δ) + (1 - δ)) := (Real.rpow_add hQrs_pos _ _).symm
      _ = Qrs ^ (2 : ℝ) := by ring_nf
      _ = Qrs ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlt := hQ_max r s s hs hrep hgrowth
  have hq_big : Q_max < Qrs * Qr := by
    have h1 : (2 : ℤ) ^ k₀ ≤ q a₀ a (2 * k₀) := q_pow_two_le a₀ hcf.1 k₀
    have h2 : q a₀ a (2 * k₀) ≤ q a₀ a (r + s) := q_mono a₀ hcf.1 hge
    have h3 : (2 : ℝ) ^ k₀ ≤ Qrs := by
      show (2 : ℝ) ^ k₀ ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast le_trans h1 h2
    have h4 : Qrs ≤ Qrs * Qr := by nlinarith only [hQr_ge1, hQrs_pos]
    linarith only [hk₀, h3, h4]
  linarith only [hlt, hq_big]

/-- **Corollary 3 (No Linear-Factor Stammering under Bounded Partial Quotients):**
If a non-quadratic real curve period has bounded partial quotients `a n ≤ M`, then its
convergents satisfy `2^(n/2) ≤ q_n ≤ (M + 1)^n`, so there is NO infinite sequence of
stammering blocks `(r, s, t)` with `r + s → ∞` and `t ≥ C(M) · (r + s)` for any
`C(M) > 2 log₂(M + 1)` (in particular, ruling out bounded-partial-quotient high-power
stammering in purely combinatorial index terms). -/
theorem cf_no_bounded_pq_stammering {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F)
    (hnonquad : ∀ a b c : ℚ, (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    {a₀ : ℤ} {a : ℕ → ℕ} (hcf : IsRegularCF ξ a₀ a)
    {M : ℕ} (hM : ∀ n, a n ≤ M)
    {C : ℝ} (hC : 2 * Real.log ((M : ℝ) + 1) / Real.log 2 < C) :
    ∃ N_max : ℕ, ∀ r s t : ℕ, 1 ≤ s →
      (∀ i < t, a (r + i) = a (r + s + i)) →
      C * ((r + s : ℕ) : ℝ) ≤ (t : ℝ) →
      r + s < N_max := by
  have hM1 : 1 ≤ M := le_trans (hcf.1 0) (hM 0)
  have hM1_r : (2 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ M + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 < Real.log ((M : ℝ) + 1) := Real.log_pos (by linarith only [hM1_r])
  -- Upper bound `q n ≤ (M + 1) ^ n`
  have hq_ub : ∀ n, (q a₀ a n : ℝ) ≤ ((M : ℝ) + 1) ^ n := by
    intro n
    induction n with
    | zero => simp [q_zero]
    | succ n ih =>
      rw [q_succ]
      have hqp_le : (qPrev a₀ a n : ℝ) ≤ (q a₀ a n : ℝ) := by
        exact_mod_cast (q_properties a₀ hcf.1 n).2.2
      have ha_le : (a n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM n
      have hq_nn : (0 : ℝ) ≤ (q a₀ a n : ℝ) := by
        exact_mod_cast (by have := (q_properties a₀ hcf.1 n).1; omega : (0 : ℤ) ≤ q a₀ a n)
      calc ((a n : ℤ) * q a₀ a n + qPrev a₀ a n : ℤ)
          = (a n : ℝ) * (q a₀ a n : ℝ) + (qPrev a₀ a n : ℝ) := by push_cast; rfl
        _ ≤ (M : ℝ) * (q a₀ a n : ℝ) + (q a₀ a n : ℝ) := by nlinarith only [ha_le, hq_nn, hqp_le]
        _ = ((M : ℝ) + 1) * (q a₀ a n : ℝ) := by ring
        _ ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ n := by nlinarith only [ih, hM1_r]
        _ = ((M : ℝ) + 1) ^ (n + 1) := by rw [pow_succ']
  -- Lower bound `2 ^ ((n - 1) / 2) ≤ q n`, in fact `(2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ q n`
  have hq_lb : ∀ n : ℕ, (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (q a₀ a n : ℝ) := by
    intro n
    have h1 : (2 : ℤ) ^ (n / 2) ≤ q a₀ a (2 * (n / 2)) := q_pow_two_le a₀ hcf.1 (n / 2)
    have h2 : q a₀ a (2 * (n / 2)) ≤ q a₀ a n := q_mono a₀ hcf.1 (by omega)
    have h3 : (2 : ℝ) ^ (n / 2) ≤ (q a₀ a n : ℝ) := by exact_mod_cast le_trans h1 h2
    have hexp : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith only [hcast]
    calc (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
        ≤ (2 : ℝ) ^ (((n / 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (n / 2) := Real.rpow_natCast 2 (n / 2)
      _ ≤ (q a₀ a n : ℝ) := h3
  -- Choose `δ > 0` so `(1 + δ) * 2 * log(M + 1) < C * log 2`
  set α_ratio : ℝ := C * Real.log 2 / (2 * Real.log ((M : ℝ) + 1))
  have hα_gt1 : 1 < α_ratio := by
    rw [one_lt_div (by positivity)]
    have := (div_lt_iff₀ hlog2).mp hC
    linarith only [this]
  set δ : ℝ := (α_ratio - 1) / 2
  have hδ_pos : 0 < δ := by simp only [δ]; linarith only [hα_gt1]
  obtain ⟨Q_max, hQ_max⟩ := cf_no_supercritical_stammering hSub hξF hnonquad hcf hδ_pos
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop Q_max).exists
  -- Also ensure `r + s` large enough to absorb the `-1` in `q_{r+t} ≥ 2^((r+t-1)/2)`
  have hmargin_pos : 0 < C * Real.log 2 - (1 + δ) * (2 * Real.log ((M : ℝ) + 1)) := by
    have hrew : (1 + δ) * (2 * Real.log ((M : ℝ) + 1)) =
        ((1 + α_ratio) / 2) * (2 * Real.log ((M : ℝ) + 1)) := by simp only [δ]; ring
    have hα_mul : α_ratio * (2 * Real.log ((M : ℝ) + 1)) = C * Real.log 2 := by
      simp only [α_ratio]; field_simp [hlogM.ne']
    nlinarith only [hrew, hα_mul, hα_gt1, hlogM]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 2 / (C * Real.log 2 - (1 + δ) * (2 * Real.log ((M : ℝ) + 1))))
  refine ⟨max (2 * k₀) N₁, fun r s t hs hrep ht_ge => ?_⟩
  by_contra hge
  push Not at hge
  have hge_2k0 : 2 * k₀ ≤ r + s := le_trans (le_max_left _ _) hge
  have hge_N1 : N₁ ≤ r + s := le_trans (le_max_right _ _) hge
  set Qr : ℝ := (q a₀ a r : ℝ)
  set Qrs : ℝ := (q a₀ a (r + s) : ℝ)
  set Qrt : ℝ := (q a₀ a (r + t) : ℝ)
  have hQr_pos : 0 < Qr := by
    show (0 : ℝ) < (q a₀ a r : ℝ)
    exact_mod_cast (by have := (q_properties a₀ hcf.1 r).1; omega : (0 : ℤ) < q a₀ a r)
  have hQrs_pos : 0 < Qrs := by
    show (0 : ℝ) < (q a₀ a (r + s) : ℝ)
    exact_mod_cast (by have := (q_properties a₀ hcf.1 (r + s)).1; omega : (0 : ℤ) < q a₀ a (r + s))
  have hQrt_pos : 0 < Qrt := by
    show (0 : ℝ) < (q a₀ a (r + t) : ℝ)
    exact_mod_cast (by have := (q_properties a₀ hcf.1 (r + t)).1; omega : (0 : ℤ) < q a₀ a (r + t))
  have hgrowth : (Qrs * Qr) ^ (1 + δ) ≤ Qrt ^ 2 := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (mul_pos hQrs_pos hQr_pos) _) (pow_pos hQrt_pos 2)]
    rw [Real.log_rpow (mul_pos hQrs_pos hQr_pos), Real.log_pow]
    have hQr_le_ub : Real.log Qr ≤ (r : ℝ) * Real.log ((M : ℝ) + 1) := by
      have h1 := Real.log_le_log hQr_pos (hq_ub r)
      rwa [Real.log_pow] at h1
    have hQrs_le_ub : Real.log Qrs ≤ ((r + s : ℕ) : ℝ) * Real.log ((M : ℝ) + 1) := by
      have h1 := Real.log_le_log hQrs_pos (hq_ub (r + s))
      rwa [Real.log_pow] at h1
    have hQrt_ge_lb : (((r + t : ℕ) : ℝ) - 1) / 2 * Real.log 2 ≤ Real.log Qrt := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) (hq_lb (r + t))
      rwa [Real.log_rpow (by norm_num)] at h1
    have hr_le : (r : ℝ) ≤ ((r + s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r s
    have hlog_prod : Real.log (Qrs * Qr) ≤ 2 * ((r + s : ℕ) : ℝ) * Real.log ((M : ℝ) + 1) := by
      rw [Real.log_mul hQrs_pos.ne' hQr_pos.ne']
      nlinarith only [hQr_le_ub, hQrs_le_ub, hr_le, hlogM]
    have hN1_lt : Real.log 2 / (C * Real.log 2 - (1 + δ) * (2 * Real.log ((M : ℝ) + 1))) <
        ((r + s : ℕ) : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hge_N1)
    have hN1_mul : Real.log 2 < ((r + s : ℕ) : ℝ) *
        (C * Real.log 2 - (1 + δ) * (2 * Real.log ((M : ℝ) + 1))) := by
      have := (div_lt_iff₀ hmargin_pos).mp hN1_lt
      linarith only [this]
    have hrt_ge : (t : ℝ) ≤ ((r + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left t r
    have hlhs : (1 + δ) * Real.log (Qrs * Qr) ≤
        (1 + δ) * (2 * ((r + s : ℕ) : ℝ) * Real.log ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hlog_prod (by positivity)
    have hrhs : ((t : ℝ) - 1) * Real.log 2 ≤ ((2 : ℕ) : ℝ) * Real.log Qrt := by
      push_cast
      nlinarith only [hQrt_ge_lb, hrt_ge, hlog2]
    nlinarith only [hlhs, hrhs, ht_ge, hN1_mul, hlog2]
  have hlt := hQ_max r s t hs hrep hgrowth
  have hq_big : Q_max < Qrs * Qr := by
    have h1 : (2 : ℤ) ^ k₀ ≤ q a₀ a (2 * k₀) := q_pow_two_le a₀ hcf.1 k₀
    have h2 : q a₀ a (2 * k₀) ≤ q a₀ a (r + s) := q_mono a₀ hcf.1 hge_2k0
    have h3 : (2 : ℝ) ^ k₀ ≤ Qrs := by
      show (2 : ℝ) ^ k₀ ≤ (q a₀ a (r + s) : ℝ); exact_mod_cast le_trans h1 h2
    have hQr_ge1 : (1 : ℝ) ≤ Qr := by
      show (1 : ℝ) ≤ (q a₀ a r : ℝ); exact_mod_cast (q_properties a₀ hcf.1 r).1
    have h4 : Qrs ≤ Qrs * Qr := by nlinarith only [hQr_ge1, hQrs_pos]
    linarith only [hk₀, h3, h4]
  linarith only [hlt, hq_big]

end CurvePeriodContinuedFractions
