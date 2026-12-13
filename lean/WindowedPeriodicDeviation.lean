import Mathlib
import CurvePeriodComplexity

open scoped BigOperators Matrix
open Filter Topology CurvePeriodComplexity

/-!
# Unbounded Windowed Periodic-Deviation Complexity for Irrational Real Curve Periods

Conditional on OpenAI's Lean Comparator-checked `CurvePeriodSubspace.integer_subspace`
(Family 382, Dec 12, 2026 — passed explicitly as a hypothesis `IntegerSubspaceStmt F`,
NOT declared as an axiom!).

## Main Results

1. `windowed_periodic_deviation_unbounded`:
   Let `F : Subfield ℂ` satisfy `IntegerSubspaceStmt F` (in particular, `F = curvePeriodField`,
   which contains `π`, `log 2`, `ζ(3), ζ(5), ...`, all multiple zeta values, and real elliptic
   periods). Then for EVERY integer base `b ≥ 2`, EVERY irrational real `ξ` with `(ξ : ℂ) ∈ F`,
   EVERY base-`b` digit expansion `a` of `ξ`, EVERY period `L ≥ 1`, EVERY window ratio `δ > 0`,
   and EVERY integer `m : ℕ`, for all sufficiently large `k₀`, the digit block
   `a[k₀ .. k₀ + ⌊δ * k₀⌋)` differs from **every** `L`-periodic digit sequence in **strictly
   more than `m` positions**.

   Proved by strong induction on `m` using `(r + 2)`-dimensional `IntegerSubspaceStmt F`
   followed by pure `S`-unit bounded-gap extraction and geometric subinterval splitting.

2. `windowed_nonzero_digits_unbounded`:
   For every `δ > 0` and `M`, eventually the geometric window `[k₀, k₀ + ⌊δ * k₀⌋)` contains
   strictly more than `M` nonzero base-`b` digits.

3. `windowed_digit_changes_unbounded`:
   For every `δ > 0` and `M`, eventually the geometric window `[k₀, k₀ + ⌊δ * k₀⌋)` contains
   strictly more than `M` adjacent digit changes `a n ≠ a (n + 1)`.

4. `binary_windowed_both_bits_unbounded`:
   In base `b = 2`, for every `δ > 0` and `M`, eventually every geometric window
   `[k₀, k₀ + ⌊δ * k₀⌋)` contains BOTH strictly more than `M` zeros AND strictly more than
   `M` ones.

5. `nonzero_digits_superlogarithmic`:
   For every `C : ℝ`, eventually `C * log N ≤ #{n < N | a n ≠ 0}` (i.e., `N_b(ξ, N) / log N → ∞`).
-/

namespace WindowedPeriodicDeviation

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-! ### 1. Periodic Tail Identity & Deviation Approximation -/

/-- Exact value of an `L`-periodic digit tail:
`∑' n, u (k₀ + n) / b^(n + 1) = B_per / (b^L - 1)` where `B_per = ∑_{t < L} u (k₀ + t) * b^(L - 1 - t)`. -/
lemma periodic_tail_hasSum {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (u : ℕ → ℕ) (hu_per : ∀ n, u (n + L) = u n) (k₀ : ℕ) :
    let B_per : ℕ := ∑ t ∈ Finset.range L, u (k₀ + t) * b ^ (L - 1 - t)
    HasSum (fun n : ℕ => (u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1))
      ((B_per : ℝ) / ((b : ℝ) ^ L - 1)) := by
  intro B_per
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbL1 : (1 : ℝ) < (b : ℝ) ^ L := one_lt_pow₀ hb1 (by omega)
  have hbL_inv : ((b : ℝ) ^ L)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbL1
  -- Periodicity by multiples of `L`
  have hu_mul : ∀ q t : ℕ, u (k₀ + (q * L + t)) = u (k₀ + t) := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : k₀ + ((q + 1) * L + t) = (k₀ + (q * L + t)) + L := by ring
      rw [h1, hu_per, ih]
  -- Summability via comparison with geometric series
  have hs : Summable (fun n : ℕ => (u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1)) := by
    -- Bounded by `max_{t < L} u (k₀ + t) / b^(n+1)`
    set M : ℕ := (Finset.range L).sup (fun t => u (k₀ + t))
    have hle : ∀ n : ℕ, ‖(u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1)‖ ≤
        ((M : ℝ) / (b : ℝ)) * ((b : ℝ)⁻¹) ^ n := by
      intro n
      rw [Real.norm_of_nonneg (by positivity)]
      have hrem : n % L < L := Nat.mod_lt n (by omega)
      have hdiv : n = (n / L) * L + n % L := by
        have := Nat.div_add_mod n L; rw [mul_comm] at this; omega
      have hu_eq : u (k₀ + n) = u (k₀ + n % L) := by
        conv_lhs => rw [hdiv]
        exact hu_mul (n / L) (n % L)
      have hu_le : u (k₀ + n) ≤ M := by
        rw [hu_eq]
        exact Finset.le_sup (f := fun t => u (k₀ + t)) (Finset.mem_range.mpr hrem)
      have hu_le_r : (u (k₀ + n) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hu_le
      rw [pow_succ', inv_pow]
      have hrew : ((M : ℝ) / (b : ℝ)) * ((b : ℝ) ^ n)⁻¹ = (M : ℝ) / ((b : ℝ) * (b : ℝ) ^ n) := by
        field_simp [hbpos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hu_le_r (by positivity)
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)).mul_left _) hle
  -- Group into blocks of length `L`: `n = q * L + t`
  -- Compute `(1 - b^(-L)) * ∑' n, u(k₀ + n)/b^(n+1) = ∑_{t < L} u(k₀ + t)/b^(t+1) = B_per / b^L`
  have hshift := (hasSum_nat_add_iff' L).mpr hs.hasSum
  have htail_eq : (fun n : ℕ => (u (k₀ + (n + L)) : ℝ) / (b : ℝ) ^ (n + L + 1)) =
      fun n : ℕ => ((b : ℝ) ^ L)⁻¹ * ((u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1)) := by
    ext n
    have h1 : k₀ + (n + L) = (k₀ + n) + L := by omega
    rw [h1, hu_per]
    have hpow : (b : ℝ) ^ (n + L + 1) = (b : ℝ) ^ L * (b : ℝ) ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hbpos.ne']
  rw [htail_eq] at hshift
  have htail_sum := hs.hasSum.mul_left ((b : ℝ) ^ L)⁻¹
  have heq := hshift.unique htail_sum
  have hpref : ∑ t ∈ Finset.range L, (u (k₀ + t) : ℝ) / (b : ℝ) ^ (t + 1) =
      (B_per : ℝ) / (b : ℝ) ^ L := by
    simp only [B_per, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htL : t + 1 ≤ L := Finset.mem_range.mp ht
    have hpow : (b : ℝ) ^ L = (b : ℝ) ^ (L - 1 - t) * (b : ℝ) ^ (t + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hbpos.ne']
  rw [hpref] at heq
  have htsum_eq : (∑' n : ℕ, (u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1)) =
      (B_per : ℝ) / ((b : ℝ) ^ L - 1) := by
    have hbL_ne : (b : ℝ) ^ L ≠ 0 := (pow_pos hbpos L).ne'
    have hsub_ne : (b : ℝ) ^ L - 1 ≠ 0 := by linarith
    have h1 : (1 - ((b : ℝ) ^ L)⁻¹) * (∑' n : ℕ, (u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + 1)) =
        (B_per : ℝ) / (b : ℝ) ^ L := by linarith
    have h2 : 1 - ((b : ℝ) ^ L)⁻¹ = ((b : ℝ) ^ L - 1) / (b : ℝ) ^ L := by
      field_simp [hbL_ne]
    rw [h2] at h1
    have h3 := congrArg (fun x => x * ((b : ℝ) ^ L / ((b : ℝ) ^ L - 1))) h1
    field_simp [hbL_ne, hsub_ne] at h3 ⊢
    linarith
  rw [← htsum_eq]
  exact hs.hasSum

/-- **Core Deviation Approximation Identity**:
If `a` is a base-`b` expansion of `ξ`, `u` is `L`-periodic (`u n < b`), and `a` agrees with `u`
on `[k₀, K)` except at a strictly increasing tuple `pos : Fin r → ℕ` (`k₀ ≤ pos j < K`),
then with `Q = b^L - 1` and `P = Q * A_pref + B_per`:
1. `P ≤ Q * b^k₀`,
2. `|(Q * ξ₀) * b^K - P * b^(K - k₀) - ∑ j, (Q * (a (pos j) - u (pos j))) * b^(K - 1 - pos j)| ≤ Q`,
3. `|P / b^k₀ - Q * ξ₀| ≤ Q * (r + 1) / b^k₀`. -/
lemma periodic_deviation_approx_identity {b L r k₀ K : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (hk₀K : k₀ ≤ K) {ξ : ℝ} {a u : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hu_lt : ∀ n, u n < b) (hu_per : ∀ n, u (n + L) = u n)
    (pos : Fin r → ℕ) (hpos_strict : StrictMono pos)
    (hpos_ge : ∀ j, k₀ ≤ pos j) (hpos_lt : ∀ j, pos j < K)
    (hagree : ∀ n, k₀ ≤ n → n < K → (∀ j : Fin r, n ≠ pos j) → a n = u n) :
    let Q : ℕ := b ^ L - 1
    let ξ₀ : ℝ := ξ - ⌊ξ⌋
    ∃ P : ℕ,
      (P : ℝ) ≤ (Q : ℝ) * (b : ℝ) ^ k₀ ∧
      |((Q : ℝ) * ξ₀) * (b : ℝ) ^ K - (P : ℝ) * (b : ℝ) ^ (K - k₀) -
          ∑ j : Fin r, ((Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) : ℝ) *
            (b : ℝ) ^ (K - 1 - pos j)| ≤ (Q : ℝ) ∧
      |(P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀| ≤ (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by
  intro Q ξ₀
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hQ_pos : 1 ≤ Q := by
    have : 2 ≤ b ^ L := by
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [Q]; omega
  have hQ_cast : (Q : ℝ) = (b : ℝ) ^ L - 1 := by
    have : 1 ≤ b ^ L := by
      have : 2 ≤ b ^ L := by
        calc 2 ≤ b := hb
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ L := Nat.pow_le_pow_right (by omega) hL
      omega
    simp only [Q, Nat.cast_sub this, Nat.cast_pow, Nat.cast_one]
  set A_pref : ℕ := ∑ n ∈ Finset.range k₀, a n * b ^ (k₀ - 1 - n)
  set B_per : ℕ := ∑ t ∈ Finset.range L, u (k₀ + t) * b ^ (L - 1 - t)
  set P : ℕ := Q * A_pref + B_per
  -- Bound `A_pref + 1 ≤ b^k₀` and `B_per ≤ Q`, hence `P ≤ Q * b^k₀`
  have hApref_le : A_pref + 1 ≤ b ^ k₀ := by
    have hsum_le : A_pref ≤ ∑ n ∈ Finset.range k₀, (b - 1) * b ^ (k₀ - 1 - n) := by
      refine Finset.sum_le_sum fun n _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hexp.1 n))
    have hgeom := geom_digits_sum (by omega : 1 ≤ b) k₀
    omega
  have hBper_le : B_per ≤ Q := by
    have hsum_le : B_per ≤ ∑ t ∈ Finset.range L, (b - 1) * b ^ (L - 1 - t) := by
      refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hu_lt (k₀ + t)))
    have hgeom := geom_digits_sum (by omega : 1 ≤ b) L
    simp only [Q]; omega
  have hP_le : (P : ℝ) ≤ (Q : ℝ) * (b : ℝ) ^ k₀ := by
    have hnat : P ≤ Q * b ^ k₀ := by
      have : Q * A_pref + Q ≤ Q * b ^ k₀ := by
        have := Nat.mul_le_mul_left Q hApref_le
        linarith
      simp only [P]; omega
    exact_mod_cast hnat
  -- Express `ξ₀ - P / (Q * b^k₀)` as `∑' n, (a (k₀ + n) - u (k₀ + n)) / b^(k₀ + n + 1)`
  have hsum_a_tail := (hasSum_nat_add_iff' k₀).mpr hexp.2
  have hpref_a : ∑ n ∈ Finset.range k₀, (a n : ℝ) / (b : ℝ) ^ (n + 1) =
      (A_pref : ℝ) / (b : ℝ) ^ k₀ := by
    simp only [A_pref, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnk : n + 1 ≤ k₀ := Finset.mem_range.mp hn
    have hpow : (b : ℝ) ^ k₀ = (b : ℝ) ^ (k₀ - 1 - n) * (b : ℝ) ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hbpos.ne']
  rw [hpref_a] at hsum_a_tail
  have hsum_u_tail : HasSum (fun n : ℕ => (u (k₀ + n) : ℝ) / (b : ℝ) ^ (n + k₀ + 1))
      ((B_per : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀)) := by
    have hu0 := (periodic_tail_hasSum hb hL u hu_per k₀).div_const ((b : ℝ) ^ k₀)
    have hval : (B_per : ℝ) / ((b : ℝ) ^ L - 1) / (b : ℝ) ^ k₀ =
        (B_per : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) := by
      rw [← hQ_cast, div_div]
    rw [hval] at hu0
    refine hu0.congr_fun fun n => ?_
    have hpow : (b : ℝ) ^ (n + k₀ + 1) = (b : ℝ) ^ (n + 1) * (b : ℝ) ^ k₀ := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, div_div]
  have hdiff_tail := hsum_a_tail.sub hsum_u_tail
  have hdiff_val : ξ₀ - (A_pref : ℝ) / (b : ℝ) ^ k₀ - (B_per : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) =
      ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) := by
    have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
    have hbkne : (b : ℝ) ^ k₀ ≠ 0 := (pow_pos hbpos k₀).ne'
    simp only [P, Nat.cast_add, Nat.cast_mul]
    field_simp [hQne, hbkne]
    ring
  rw [hdiff_val] at hdiff_tail
  -- Split `hdiff_tail` at `K - k₀` into finite deviation sum + tail `n ≥ K`
  have htail_K := (hasSum_nat_add_iff' (K - k₀)).mpr hdiff_tail
  -- The finite sum over `i ∈ range (K - k₀)` equals the sum over `j : Fin r`
  have hfin_eq : ∑ i ∈ Finset.range (K - k₀),
      ((a (i + k₀) : ℝ) / (b : ℝ) ^ (i + k₀ + 1) - (u (k₀ + i) : ℝ) / (b : ℝ) ^ (i + k₀ + 1)) =
      ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)) := by
    set S_pos : Finset ℕ := Finset.univ.image fun j : Fin r => pos j - k₀
    have hS_sub : S_pos ⊆ Finset.range (K - k₀) := by
      intro x hx
      simp only [S_pos, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      rw [Finset.mem_range]
      have := hpos_ge j; have := hpos_lt j; omega
    have hzero_off : ∀ i ∈ Finset.range (K - k₀), i ∉ S_pos →
        ((a (i + k₀) : ℝ) / (b : ℝ) ^ (i + k₀ + 1) - (u (k₀ + i) : ℝ) / (b : ℝ) ^ (i + k₀ + 1)) = 0 := by
      intro i hi hni
      have hi_lt : i < K - k₀ := Finset.mem_range.mp hi
      have hne_all : ∀ j : Fin r, i + k₀ ≠ pos j := by
        intro j heq
        apply hni
        simp only [S_pos, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, by omega⟩
      have hag := hagree (i + k₀) (by omega) (by omega) hne_all
      rw [Nat.add_comm k₀ i, hag, sub_self]
    rw [← Finset.sum_subset hS_sub hzero_off]
    rw [Finset.sum_image (by
      intro j₁ _ j₂ _ heq
      dsimp only at heq
      have h1 := hpos_ge j₁; have h2 := hpos_ge j₂
      exact hpos_strict.injective (by omega : pos j₁ = pos j₂))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge := hpos_ge j
    have h1 : pos j - k₀ + k₀ = pos j := by omega
    have h2 : k₀ + (pos j - k₀) = pos j := by omega
    rw [h1, h2, ← sub_div]
    push_cast; rfl
  rw [hfin_eq] at htail_K
  -- Tail `∑' t, (a (t + K) - u (t + K)) / b^(t + K + 1)` has `|·| ≤ 1 / b^K`
  have hgeom_K : HasSum (fun t : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (t + K + 1)) (1 / (b : ℝ) ^ K) := by
    have h1 := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hbpos.le) (inv_lt_one_of_one_lt₀ hb1)).mul_left
      (((b : ℝ) - 1) / (b : ℝ) ^ (K + 1))
    have hval : ((b : ℝ) - 1) / (b : ℝ) ^ (K + 1) * (1 - (b : ℝ)⁻¹)⁻¹ = 1 / (b : ℝ) ^ K := by
      have hbne : (b : ℝ) ≠ 0 := hbpos.ne'
      have hsub : 1 - (b : ℝ)⁻¹ = ((b : ℝ) - 1) / (b : ℝ) := by field_simp [hbne]
      have hb1ne : (b : ℝ) - 1 ≠ 0 := by linarith
      rw [hsub, pow_succ]
      field_simp [hbne, hb1ne]
    rw [hval] at h1
    refine h1.congr_fun fun t => ?_
    have hpow : (b : ℝ) ^ (t + K + 1) = (b : ℝ) ^ (K + 1) * (b : ℝ) ^ t := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, hpow]; field_simp [hbpos.ne']
  have htail_bound : |ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) -
      ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1))| ≤
      1 / (b : ℝ) ^ K := by
    rw [← htail_K.tsum_eq]
    have hle_t : ∀ t : ℕ,
        ‖(a (t + (K - k₀) + k₀) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1) -
          (u (k₀ + (t + (K - k₀))) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1)‖ ≤
          ((b : ℝ) - 1) / (b : ℝ) ^ (t + K + 1) := by
      intro t
      have hidx : t + (K - k₀) + k₀ = t + K := by omega
      rw [hidx, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hbpos _)]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hbpos.le _)
      have ha1 : (a (t + K) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hexp.1 (t + K)
      have hu1 : (u (k₀ + (t + (K - k₀))) : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast hu_lt (k₀ + (t + (K - k₀)))
      have ha0 : (0 : ℝ) ≤ (a (t + K) : ℝ) := Nat.cast_nonneg _
      have hu0 : (0 : ℝ) ≤ (u (k₀ + (t + (K - k₀))) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hs_norm : Summable (fun t : ℕ =>
        ‖(a (t + (K - k₀) + k₀) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1) -
          (u (k₀ + (t + (K - k₀))) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hgeom_K.summable
    calc |∑' t : ℕ, ((a (t + (K - k₀) + k₀) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1) -
            (u (k₀ + (t + (K - k₀))) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1))|
        = ‖∑' t : ℕ, ((a (t + (K - k₀) + k₀) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1) -
            (u (k₀ + (t + (K - k₀))) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' t : ℕ, ‖(a (t + (K - k₀) + k₀) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1) -
            (u (k₀ + (t + (K - k₀))) : ℝ) / (b : ℝ) ^ (t + (K - k₀) + k₀ + 1)‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' t : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (t + K + 1) :=
          hs_norm.tsum_le_tsum hle_t hgeom_K.summable
      _ = 1 / (b : ℝ) ^ K := hgeom_K.tsum_eq
  refine ⟨P, hP_le, ?_, ?_⟩
  -- Bound 2: multiply `htail_bound` by `Q * b^K`
  · have hQbK_pos : 0 < (Q : ℝ) * (b : ℝ) ^ K := by positivity
    have hmul : |(Q : ℝ) * (b : ℝ) ^ K *
        (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) -
          ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)))| ≤
        (Q : ℝ) * (b : ℝ) ^ K * (1 / (b : ℝ) ^ K) := by
      rw [abs_mul, abs_of_pos hQbK_pos]
      exact mul_le_mul_of_nonneg_left htail_bound hQbK_pos.le
    have hrew_lhs : (Q : ℝ) * (b : ℝ) ^ K *
        (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) -
          ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1))) =
        ((Q : ℝ) * ξ₀) * (b : ℝ) ^ K - (P : ℝ) * (b : ℝ) ^ (K - k₀) -
          ∑ j : Fin r, ((Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) : ℝ) *
            (b : ℝ) ^ (K - 1 - pos j) := by
      have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have hpowK : (b : ℝ) ^ K = (b : ℝ) ^ (K - k₀) * (b : ℝ) ^ k₀ := by
        rw [← pow_add]; congr 1; omega
      have hterm1 : (Q : ℝ) * (b : ℝ) ^ K * ((P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀)) =
          (P : ℝ) * (b : ℝ) ^ (K - k₀) := by
        rw [hpowK]; field_simp [hQne, (pow_pos hbpos k₀).ne']
      have hterm2 : (Q : ℝ) * (b : ℝ) ^ K *
          ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)) =
          ∑ j : Fin r, ((Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) : ℝ) *
            (b : ℝ) ^ (K - 1 - pos j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt := hpos_lt j
        have hpowj : (b : ℝ) ^ K = (b : ℝ) ^ (K - 1 - pos j) * (b : ℝ) ^ (pos j + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpowj]
        push_cast
        field_simp [(pow_pos hbpos (pos j + 1)).ne']
      rw [mul_sub, mul_sub, hterm1, hterm2]
      ring
    have hrew_rhs : (Q : ℝ) * (b : ℝ) ^ K * (1 / (b : ℝ) ^ K) = (Q : ℝ) := by
      field_simp [(pow_pos hbpos K).ne']
    rwa [hrew_lhs, hrew_rhs] at hmul
  -- Bound 3: `|P / b^k₀ - Q * ξ₀| ≤ Q * (r + 1) / b^k₀`
  · have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hsum_dev : |∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) /
        (b : ℝ) ^ (pos j + 1))| ≤ (r : ℝ) / (b : ℝ) ^ k₀ := by
      calc |∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1))|
          ≤ ∑ j : Fin r, |(((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin r, 1 / (b : ℝ) ^ k₀ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_div, abs_of_pos (pow_pos hbpos _)]
            have hnum : |((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ)| ≤ (b : ℝ) := by
              have ha1 : (a (pos j) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_of_lt (hexp.1 (pos j)))
              have hu1 : (u (pos j) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_of_lt (hu_lt (pos j)))
              have ha0 : (0 : ℝ) ≤ (a (pos j) : ℝ) := Nat.cast_nonneg _
              have hu0 : (0 : ℝ) ≤ (u (pos j) : ℝ) := Nat.cast_nonneg _
              push_cast; rw [abs_le]; constructor <;> linarith
            have hpow_ge : (b : ℝ) ^ (k₀ + 1) ≤ (b : ℝ) ^ (pos j + 1) :=
              pow_le_pow_right₀ hb1.le (by have := hpos_ge j; omega)
            calc |((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ)| / (b : ℝ) ^ (pos j + 1)
                ≤ (b : ℝ) / (b : ℝ) ^ (k₀ + 1) :=
                  div_le_div₀ hbpos.le hnum (pow_pos hbpos _) hpow_ge
              _ = 1 / (b : ℝ) ^ k₀ := by rw [pow_succ]; field_simp [hbpos.ne']
        _ = (r : ℝ) / (b : ℝ) ^ k₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hK_le_k0 : 1 / (b : ℝ) ^ K ≤ 1 / (b : ℝ) ^ k₀ :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hbpos k₀) (pow_le_pow_right₀ hb1.le hk₀K)
    have htri : |ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀)| ≤ ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by
      have hsplit : ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) =
          (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) -
            ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1))) +
          ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)) := by ring
      rw [hsplit]
      have h1 := abs_add_le
        (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀) -
          ∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)))
        (∑ j : Fin r, (((a (pos j) : ℤ) - (u (pos j) : ℤ) : ℝ) / (b : ℝ) ^ (pos j + 1)))
      have hadd : 1 / (b : ℝ) ^ k₀ + (r : ℝ) / (b : ℝ) ^ k₀ = ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by ring
      linarith
    have hmul : |(Q : ℝ) * (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀))| ≤
        (Q : ℝ) * (((r : ℝ) + 1) / (b : ℝ) ^ k₀) := by
      rw [abs_mul, abs_of_pos hQpos]
      exact mul_le_mul_of_nonneg_left htri hQpos.le
    have hrew1 : (Q : ℝ) * (ξ₀ - (P : ℝ) / ((Q : ℝ) * (b : ℝ) ^ k₀)) =
        -((P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀) := by
      field_simp [hQpos.ne', (pow_pos hbpos k₀).ne']
      ring
    rw [hrew1, abs_neg] at hmul
    have hrew2 : (Q : ℝ) * (((r : ℝ) + 1) / (b : ℝ) ^ k₀) =
        (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by ring
    rwa [hrew2] at hmul

/-! ### 2. Linear Independence of the `(r + 2) × (r + 2)` Deviation Matrix & Pure `S`-Unit Gap Lemma -/

/-- The `(r + 2) × (r + 2)` archimedean matrix `A` with row `0` equal to `(α, -1, -c_0, ..., -c_{r-1})`
and rows `i ≥ 1` equal to `e_i`. -/
def devMatrix {r : ℕ} (α : ℂ) (c : Fin r → ℤ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then
      Fin.cases α (Fin.cases (-1) (fun k => -(c k : ℂ))) j
    else if i = j then 1 else 0

/-- The `(r + 2)`-dimensional integer vector `(b^K, P * b^(K - k₀), b^(K - 1 - pos 0), ...)`. -/
def devVec {r : ℕ} (b K k₀ P : ℕ) (pos : Fin r → ℕ) : Fin (r + 2) → ℤ :=
  Fin.cases (b ^ K : ℤ)
    (Fin.cases ((P : ℤ) * (b ^ (K - k₀) : ℤ))
      (fun j => (b ^ (K - 1 - pos j) : ℤ)))

lemma deviationMatrix_linearIndependent {r : ℕ} (α : ℂ) (hα : α ≠ 0) (c : Fin r → ℤ) :
    LinearIndependent ℂ (devMatrix α c).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : g 0 = 0 := by
    have h0 := congrFun hg 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      devMatrix, Matrix.of_apply, Fin.cases_zero] at h0
    have hsum : ∑ i : Fin (r + 2), g i * (if i = 0 then α else if i = 0 then 1 else 0) = g 0 * α := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hine; simp [hine]
      · simp
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right hα
  intro i
  by_cases hi0 : i = 0
  · rwa [hi0]
  · have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      devMatrix, Matrix.of_apply] at hi
    have hsum : ∑ k : Fin (r + 2), g k *
        (if k = 0 then Fin.cases α (Fin.cases (-1) (fun m => -(c m : ℂ))) i
         else if k = i then 1 else 0) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro k _ hki
        by_cases hk0 : k = 0
        · rw [hk0, hg0, zero_mul]
        · simp [hk0, hki]
      · simp
    rw [hsum] at hi
    exact hi

/-- **Pure `S`-Unit Bounded-Gap Lemma**:
If `β : Fin r → ℚ` is nonzero, there exists a uniform constant `D : ℕ` (depending ONLY on `b`
and `β`) such that for ANY `K : ℕ` and ANY strictly increasing `pos : Fin r → ℕ` with `pos j < K`
satisfying `∑ j, β j * b^(K - 1 - pos j) = 0`, there exist indices `j₁ < j₂` with
`pos j₂ - pos j₁ ≤ D`. -/
lemma s_unit_relation_bounded_gap {b r : ℕ} (hb : 2 ≤ b) (β : Fin r → ℚ) (hβ : β ≠ 0) :
    ∃ D : ℕ, ∀ (K : ℕ) (pos : Fin r → ℕ), StrictMono pos → (∀ j, pos j < K) →
      (∑ j : Fin r, β j * (b : ℚ) ^ (K - 1 - pos j) = 0) →
      ∃ j₁ j₂ : Fin r, j₁ < j₂ ∧ pos j₂ - pos j₁ ≤ D := by
  classical
  -- Pick the minimal `j₁ : Fin r` with `β j₁ ≠ 0`
  let supp : Finset (Fin r) := Finset.univ.filter fun j => β j ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra h0
    apply hβ; ext j
    by_contra hne
    exact h0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  set j₁ := supp.min' hsupp_ne
  have hj₁_mem : j₁ ∈ supp := Finset.min'_mem supp hsupp_ne
  have hβ₁_ne : β j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
  have hβ₁_pos : (0 : ℝ) < |(β j₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hβ₁_ne)
  -- Choose `D : ℕ` with `(∑ j, |β j|) / |β j₁| < b^D`
  set S_tot : ℝ := ∑ j : Fin r, |(β j : ℝ)|
  obtain ⟨D, hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < (b : ℝ) by exact_mod_cast (by omega : 1 < b))).eventually_gt_atTop
      (S_tot / |(β j₁ : ℝ)|)).exists
  refine ⟨D, fun K pos hstrict hlt hsum => ?_⟩
  -- Remove `j₁` from `supp`: must be nonempty (else `β j₁ * b^(K - 1 - pos j₁) = 0`, contradiction!)
  let supp' : Finset (Fin r) := supp.erase j₁
  have hsupp'_ne : supp'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsingle : ∑ j : Fin r, β j * (b : ℚ) ^ (K - 1 - pos j) =
        β j₁ * (b : ℚ) ^ (K - 1 - pos j₁) := by
      refine Finset.sum_eq_single j₁ ?_ (by simp)
      intro j _ hjne
      by_cases h0 : β j = 0
      · simp [h0]
      · have hj_mem : j ∈ supp' :=
          Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        rw [hempty] at hj_mem
        exact (Finset.notMem_empty j hj_mem).elim
    rw [hsingle] at hsum
    have hbpow_ne : (b : ℚ) ^ (K - 1 - pos j₁) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : b ≠ 0))
    exact (mul_ne_zero hβ₁_ne hbpow_ne) hsum
  set j₂ := supp'.min' hsupp'_ne
  have hj₂_mem' : j₂ ∈ supp' := Finset.min'_mem supp' hsupp'_ne
  have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem').1
  have hj₂_mem : j₂ ∈ supp := (Finset.mem_erase.mp hj₂_mem').2
  have hj₁_lt_j₂ : j₁ < j₂ := lt_of_le_of_ne (Finset.min'_le supp j₂ hj₂_mem) hj₂_ne.symm
  refine ⟨j₁, j₂, hj₁_lt_j₂, ?_⟩
  -- Cast the relation to `ℝ` and divide by `b^(K - 1 - pos j₁)`
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hsum_r : ∑ j : Fin r, (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j) = 0 := by
    exact_mod_cast hsum
  have hterm1 : (β j₁ : ℝ) * (b : ℝ) ^ (K - 1 - pos j₁) =
      -(∑ j ∈ supp', (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j)) := by
    have hsplit : ∑ j : Fin r, (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j) =
        ∑ j ∈ supp, (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj => ?_
      have h0 : β j = 0 := by
        by_contra hne
        exact hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [hsplit, ← Finset.add_sum_erase _ _ hj₁_mem] at hsum_r
    linarith
  have hpow1_pos : (0 : ℝ) < (b : ℝ) ^ (K - 1 - pos j₁) := pow_pos hbpos _
  have habs_le : |(β j₁ : ℝ)| * (b : ℝ) ^ (K - 1 - pos j₁) ≤
      S_tot * (b : ℝ) ^ (K - 1 - pos j₂) := by
    have h1 : |(β j₁ : ℝ)| * (b : ℝ) ^ (K - 1 - pos j₁) =
        |∑ j ∈ supp', (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j)| := by
      rw [← abs_of_pos hpow1_pos, ← abs_mul, hterm1, abs_neg]
    rw [h1]
    calc |∑ j ∈ supp', (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j)|
        ≤ ∑ j ∈ supp', |(β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ supp', |(β j : ℝ)| * (b : ℝ) ^ (K - 1 - pos j₂) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_pos (pow_pos hbpos _)]
          have hj_ge : j₂ ≤ j := Finset.min'_le supp' j hj
          have hpos_le : pos j₂ ≤ pos j := hstrict.monotone hj_ge
          have hpow_le : (b : ℝ) ^ (K - 1 - pos j) ≤ (b : ℝ) ^ (K - 1 - pos j₂) :=
            pow_le_pow_right₀ hb1.le (by omega)
          exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = (∑ j ∈ supp', |(β j : ℝ)|) * (b : ℝ) ^ (K - 1 - pos j₂) := by rw [← Finset.sum_mul]
      _ ≤ S_tot * (b : ℝ) ^ (K - 1 - pos j₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbpos.le _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  -- Rewrite `b^(K - 1 - pos j₁) = b^(pos j₂ - pos j₁) * b^(K - 1 - pos j₂)`
  have hpos_lt12 : pos j₁ < pos j₂ := hstrict hj₁_lt_j₂
  have hlt2 := hlt j₂
  have hpow_split : (b : ℝ) ^ (K - 1 - pos j₁) =
      (b : ℝ) ^ (pos j₂ - pos j₁) * (b : ℝ) ^ (K - 1 - pos j₂) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow_split] at habs_le
  have hpow2_pos : (0 : ℝ) < (b : ℝ) ^ (K - 1 - pos j₂) := pow_pos hbpos _
  have hgap_pow : (b : ℝ) ^ (pos j₂ - pos j₁) ≤ S_tot / |(β j₁ : ℝ)| := by
    rw [le_div_iff₀ hβ₁_pos]
    have hmul : |(β j₁ : ℝ)| * (b : ℝ) ^ (pos j₂ - pos j₁) ≤ S_tot := by
      have : (|(β j₁ : ℝ)| * (b : ℝ) ^ (pos j₂ - pos j₁)) * (b : ℝ) ^ (K - 1 - pos j₂) ≤
          S_tot * (b : ℝ) ^ (K - 1 - pos j₂) := by linarith
      exact le_of_mul_le_mul_right this hpow2_pos
    linarith
  have hlt_D : (b : ℝ) ^ (pos j₂ - pos j₁) < (b : ℝ) ^ D := lt_of_le_of_lt hgap_pow hD
  by_contra hgtD
  have hDle : D ≤ pos j₂ - pos j₁ := by omega
  have hpow_ge : (b : ℝ) ^ D ≤ (b : ℝ) ^ (pos j₂ - pos j₁) := pow_le_pow_right₀ hb1.le hDle
  linarith

/-! ### 3. Main Theorem: Strong Induction + Subinterval Splitting -/

/-- One-step subspace collapse: assuming that for a fixed `r : ℕ`, there are arbitrarily large `k₀`
with an `L`-periodic sequence agreeing with `a` on `[k₀, k₀ + ⌊δ * k₀⌋)` except at EXACTLY `r`
positions, `IntegerSubspaceStmt F` forces `r ≥ 2` and a uniform constant `D` such that arbitrarily
large counterexamples have two exception positions within distance `≤ D`. -/
lemma subspace_forces_bounded_exception_gap {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {b L r : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F) (hirr : Irrational ξ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    {δ : ℝ} (hδ : 0 < δ)
    (hinf : ∀ N : ℕ, ∃ k₀ ≥ N, ∃ (u : ℕ → ℕ) (pos : Fin r → ℕ),
      (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
      StrictMono pos ∧
      (∀ j, k₀ ≤ pos j) ∧ (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) ∧
      (∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r, n ≠ pos j) → a n = u n)) :
    ∃ D : ℕ, ∀ N : ℕ, ∃ k₀ ≥ N, ∃ (u : ℕ → ℕ) (pos : Fin r → ℕ) (j₁ j₂ : Fin r),
      (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
      StrictMono pos ∧
      (∀ j, k₀ ≤ pos j) ∧ (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) ∧
      (∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r, n ≠ pos j) → a n = u n) ∧
      j₁ < j₂ ∧ pos j₂ - pos j₁ ≤ D := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set Q : ℕ := b ^ L - 1
  have hQ_pos : 1 ≤ Q := by
    have : 2 ≤ b ^ L := by
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [Q]; omega
  set ξ₀ : ℝ := ξ - ⌊ξ⌋
  have hξ₀_irr : Irrational ξ₀ := by
    rintro ⟨q, hq⟩
    exact hirr ⟨q + ⌊ξ⌋, by simp only [Rat.cast_add, Rat.cast_intCast, ξ₀] at hq ⊢; linarith⟩
  have hξ₀_ne : ξ₀ ≠ 0 := hξ₀_irr.ne_zero
  have hξ₀F : (ξ₀ : ℂ) ∈ F := by
    have hcast : (ξ₀ : ℂ) = (ξ : ℂ) - ((⌊ξ⌋ : ℤ) : ℂ) := by
      change ((ξ - (⌊ξ⌋ : ℝ) : ℝ) : ℂ) = (ξ : ℂ) - ((⌊ξ⌋ : ℤ) : ℂ)
      push_cast; rfl
    rw [hcast]
    exact F.sub_mem hξF (F.intCast_mem ⌊ξ⌋)
  have hQξ₀F : ((Q : ℂ) * (ξ₀ : ℂ)) ∈ F := F.mul_mem (natCast_mem F Q) hξ₀F
  have hQξ₀_ne : (Q : ℂ) * (ξ₀ : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : Q ≠ 0)) (Complex.ofReal_ne_zero.mpr hξ₀_ne)
  -- Step 1: Pigeonhole over the finite set of difference tuples `c : Fin r → Fin (2 * b)`
  -- representing `a (pos j) - u (pos j) + b ∈ {0, ..., 2b - 1}`
  let shiftTuple : (Fin r → ℕ) → (ℕ → ℕ) → (Fin r → Fin (2 * b)) := fun pos u j =>
    ⟨a (pos j) + b - u (pos j), by
      have := hexp.1 (pos j); omega⟩
  have hex_fixed_c : ∃ tup : Fin r → Fin (2 * b),
      ∀ N : ℕ, ∃ k₀ ≥ N, ∃ (u : ℕ → ℕ) (pos : Fin r → ℕ),
        (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
        StrictMono pos ∧
        (∀ j, k₀ ≤ pos j) ∧ (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) ∧
        (∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r, n ≠ pos j) → a n = u n) ∧
        (∀ j, (a (pos j) : ℤ) - (u (pos j) : ℤ) = ((tup j).val : ℤ) - (b : ℤ)) := by
    by_contra hall
    push Not at hall
    choose N_of hN_of using hall
    set N_max : ℕ := Finset.univ.sup N_of
    obtain ⟨k₀, hk₀, u, pos, hu_lt, hu_per, hstrict, hge, hlt, hagree⟩ := hinf N_max
    let tup : Fin r → Fin (2 * b) := shiftTuple pos u
    have hge_tup : N_of tup ≤ k₀ := le_trans (Finset.le_sup (Finset.mem_univ tup)) hk₀
    have hcontra := hN_of tup k₀ hge_tup u pos hu_lt hu_per hstrict hge hlt hagree
    rcases hcontra with ⟨j, hj⟩
    apply hj
    have hu_j := hu_lt (pos j)
    have hval : (tup j).val = a (pos j) + b - u (pos j) := rfl
    omega
  rcases hex_fixed_c with ⟨tup, htup⟩
  set c : Fin r → ℤ := fun j => (Q : ℤ) * (((tup j).val : ℤ) - (b : ℤ))
  -- Step 2: Set up `(r + 2)`-dimensional `IntegerSubspaceStmt F`
  let S : Finset Nat.Primes := b.primeFactors.attach.image fun p =>
    ⟨p.val, Nat.prime_of_mem_primeFactors p.2⟩
  let A : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ := devMatrix ((Q : ℂ) * (ξ₀ : ℂ)) c
  let B : ∀ p : S, Matrix (Fin (r + 2)) (Fin (r + 2)) (PadicAlgCl p.val.val) :=
    fun _ => 1
  have hA_li : LinearIndependent ℂ A.row := deviationMatrix_linearIndependent _ hQξ₀_ne c
  have hB_li : ∀ p : S, LinearIndependent (PadicAlgCl p.val.val) (B p).row := by
    intro p
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hi
    exact hi
  have hA_F : ∀ i j, A i j ∈ F := by
    intro i j
    simp only [A, devMatrix, Matrix.of_apply]
    split_ifs
    · refine Fin.cases hQξ₀F (Fin.cases (F.neg_mem F.one_mem) (fun k => F.neg_mem (F.intCast_mem _))) j
    · exact F.one_mem
    · exact F.zero_mem
  have hB_alg : ∀ p i j, IsAlgebraic ℚ (B p i j) := by
    intro p i j
    simp only [B, Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  set ε : ℝ := δ / (4 * (1 + δ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hU_ne, hU_sub⟩ := hSub S (Fin (r + 2)) (by simp) A B hA_li hB_li hA_F hB_alg ε hε_pos
  obtain ⟨N_pow, hN_pow⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_gt_atTop
    ((Q : ℝ) ^ (2 + ε))).exists
  obtain ⟨N_k0, hN_k0⟩ := exists_nat_gt (max ((2 : ℝ) / δ) (4 * (N_pow : ℝ) / δ))
  set N_thresh : ℕ := max N_k0 2
  -- Step 4: Pigeonhole over `W ∈ U` to get ONE proper subspace `W ∈ U` hit for arbitrarily large `k₀`!
  have hex_W : ∃ W ∈ U, ∀ N : ℕ, ∃ k₀ ≥ N, ∃ (u : ℕ → ℕ) (pos : Fin r → ℕ) (P : ℕ),
      (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
      StrictMono pos ∧
      (∀ j, k₀ ≤ pos j) ∧ (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) ∧
      (∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r, n ≠ pos j) → a n = u n) ∧
      |(P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀| ≤ (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ ∧
      (fun j : Fin (r + 2) => (devVec b (k₀ + Nat.floor (δ * (k₀ : ℝ))) k₀ P pos j : ℚ)) ∈ W := by
    by_contra hnoW
    push Not at hnoW
    choose N_of hN_of using hnoW
    set N_all : ℕ := max N_thresh (U.attach.sup fun W => N_of W.val W.prop)
    obtain ⟨k₀, hk₀, u, pos, hu_lt, hu_per, hstrict, hge, hlt, hagree, hdiff_eq⟩ := htup N_all
    set K := k₀ + Nat.floor (δ * (k₀ : ℝ))
    have hk₀_ge_th : N_thresh ≤ k₀ := le_trans (le_max_left _ _) hk₀
    have hk₀_ge_Nk0 : N_k0 ≤ k₀ := le_trans (le_max_left _ _) hk₀_ge_th
    obtain ⟨P, hP_le, happrox, hP_lim⟩ :=
      periodic_deviation_approx_identity hb hL (Nat.le_add_right _ _) hexp hu_lt hu_per
        pos hstrict hge hlt hagree
    let x : Fin (r + 2) → ℤ := devVec b K k₀ P pos
    have hx_ne : x ≠ 0 := by
      intro h0
      have hx0 := congrFun h0 0
      simp only [x, devVec, Fin.cases_zero, Pi.zero_apply] at hx0
      exact pow_ne_zero K (by exact_mod_cast (by omega : b ≠ 0)) hx0
    -- Bound `‖x‖ ≤ Q * b^K`
    have hx_norm_le : ‖x‖ ≤ (Q : ℝ) * (b : ℝ) ^ K := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      refine Fin.cases ?_ (Fin.cases ?_ ?_) j
      · simp only [x, devVec, Fin.cases_zero, Int.norm_eq_abs, Int.cast_pow, Int.cast_natCast,
          abs_of_pos (pow_pos hbpos K)]
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        nlinarith [pow_pos hbpos K]
      · simp only [x, devVec, Fin.cases_succ, Fin.cases_zero, Int.norm_eq_abs, Int.cast_mul,
          Int.cast_natCast, Int.cast_pow]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P : ℝ) * (b : ℝ) ^ (K - k₀))]
        have hpow : (b : ℝ) ^ K = (b : ℝ) ^ k₀ * (b : ℝ) ^ (K - k₀) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have h1 := mul_le_mul_of_nonneg_right hP_le (pow_nonneg hbpos.le (K - k₀))
        simp only [Q]
        linarith only [h1]
      · intro j'
        simp only [x, devVec, Fin.cases_succ, Int.norm_eq_abs, Int.cast_pow, Int.cast_natCast,
          abs_of_pos (pow_pos hbpos _)]
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have hpow_le : (b : ℝ) ^ (K - 1 - pos j') ≤ (b : ℝ) ^ K :=
          pow_le_pow_right₀ hb1.le (by omega)
        have hpow_pos : (0 : ℝ) < (b : ℝ) ^ K := pow_pos hbpos K
        nlinarith only [hQ1, hpow_le, hpow_pos]
    -- Compute archimedean row 0
    have hA_row0 : ‖A.mulVec (fun j => (x j : ℂ)) 0‖ ≤ (Q : ℝ) := by
      have heval : A.mulVec (fun j => (x j : ℂ)) 0 =
          (((Q : ℝ) * ξ₀) * (b : ℝ) ^ K - (P : ℝ) * (b : ℝ) ^ (K - k₀) -
            ∑ j : Fin r, ((Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) : ℝ) *
              (b : ℝ) ^ (K - 1 - pos j) : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, A, devMatrix, Matrix.of_apply, ↓reduceIte, x, devVec]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have htail_sum : (∑ j : Fin r, -(c j : ℂ) * ((b ^ (K - 1 - pos j) : ℤ) : ℂ)) =
            -((∑ j : Fin r, ((Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) : ℝ) *
              (b : ℝ) ^ (K - 1 - pos j) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcj : c j = (Q : ℤ) * ((a (pos j) : ℤ) - (u (pos j) : ℤ)) := by
            simp only [c, hdiff_eq j]
          rw [hcj]; push_cast; ring
        rw [htail_sum]; push_cast; ring
      rw [heval, Complex.norm_real, Real.norm_eq_abs]
      exact happrox
    have hA_other : ∀ i : Fin (r + 2), i ≠ 0 →
        ‖A.mulVec (fun j => (x j : ℂ)) i‖ = |(x i : ℝ)| := by
      intro i hi0
      have heval : A.mulVec (fun j => (x j : ℂ)) i = (x i : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, A, devMatrix, Matrix.of_apply, hi0, ↓reduceIte,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      rw [heval, show (x i : ℂ) = ((x i : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    -- Compute `p`-adic product
    have hB_prod : (∏ p : S, ∏ i : Fin (r + 2), ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖) ≤
        ((b : ℝ) ^ K)⁻¹ * ((b : ℝ) ^ (K - k₀))⁻¹ *
        ∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹ := by
      have hB_entry : ∀ (p : S) (i : Fin (r + 2)),
          ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖ =
          ‖(x i : PadicAlgCl p.val.val)‖ := fun p i => by simp only [B, Matrix.one_mulVec]
      simp_rw [hB_entry]
      rw [Finset.prod_comm, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hf0 : ∏ p : S, ‖(x 0 : PadicAlgCl p.val.val)‖ = ((b : ℝ) ^ K)⁻¹ := by
        simpa [x, devVec, S] using prod_primeFactors_padicAlgCl_pow hb K
      have hf1 : ∏ p : S, ‖(x (Fin.succ 0) : PadicAlgCl p.val.val)‖ ≤ ((b : ℝ) ^ (K - k₀))⁻¹ := by
        have hle_p : ∀ p : S, ‖(x (Fin.succ 0) : PadicAlgCl p.val.val)‖ ≤
            ‖((b ^ (K - k₀) : ℤ) : PadicAlgCl p.val.val)‖ := by
          intro p
          change ‖(((P : ℤ) * (b ^ (K - k₀) : ℤ) : ℤ) : PadicAlgCl p.val.val)‖ ≤ _
          rw [Int.cast_mul, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicAlgCl_le_one p.val (P : ℤ))
        calc ∏ p : S, ‖(x (Fin.succ 0) : PadicAlgCl p.val.val)‖
            ≤ ∏ p : S, ‖((b ^ (K - k₀) : ℤ) : PadicAlgCl p.val.val)‖ :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => hle_p p)
          _ = ((b : ℝ) ^ (K - k₀))⁻¹ := by simpa [S] using prod_primeFactors_padicAlgCl_pow hb (K - k₀)
      have hfr : (∏ j : Fin r, ∏ p : S, ‖(x j.succ.succ : PadicAlgCl p.val.val)‖) =
          ∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        change ∏ p : S, ‖((b ^ (K - 1 - pos j) : ℤ) : PadicAlgCl p.val.val)‖ = _
        simpa [S] using prod_primeFactors_padicAlgCl_pow hb (K - 1 - pos j)
      rw [hf0, hfr, mul_assoc]
      have hnn : 0 ≤ ((b : ℝ) ^ K)⁻¹ := by positivity
      have hnn2 : 0 ≤ ∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹ :=
        Finset.prod_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf1 hnn2) hnn
    -- Combine archimedean product
    have harch_prod : (∏ i : Fin (r + 2), ‖A.mulVec (fun j => (x j : ℂ)) i‖) ≤
        (Q : ℝ) * ((Q : ℝ) * (b : ℝ) ^ K) * ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hf1 : ‖A.mulVec (fun j => (x j : ℂ)) (Fin.succ 0)‖ ≤ (Q : ℝ) * (b : ℝ) ^ K := by
        rw [hA_other (Fin.succ 0) (Fin.succ_ne_zero 0)]
        change |(((P : ℤ) * (b ^ (K - k₀) : ℤ) : ℤ) : ℝ)| ≤ _
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
          abs_of_nonneg (by positivity)]
        have hpow : (b : ℝ) ^ K = (b : ℝ) ^ k₀ * (b : ℝ) ^ (K - k₀) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have h1 := mul_le_mul_of_nonneg_right hP_le (pow_nonneg hbpos.le (K - k₀))
        linarith only [h1]
      have hfr : (∏ j : Fin r, ‖A.mulVec (fun k => (x k : ℂ)) j.succ.succ‖) =
          ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hA_other j.succ.succ (Fin.succ_ne_zero _)]
        change |((b ^ (K - 1 - pos j) : ℤ) : ℝ)| = _
        rw [Int.cast_pow, Int.cast_natCast, abs_of_pos (pow_pos hbpos _)]
      rw [hfr]
      have hnn_r : 0 ≤ ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j) :=
        Finset.prod_nonneg fun _ _ => pow_nonneg hbpos.le _
      have hmul1 : ‖A.mulVec (fun j => (x j : ℂ)) 0‖ * ‖A.mulVec (fun j => (x j : ℂ)) (Fin.succ 0)‖ ≤
          (Q : ℝ) * ((Q : ℝ) * (b : ℝ) ^ K) :=
        mul_le_mul hA_row0 hf1 (norm_nonneg _) (by positivity)
      calc ‖A.mulVec (fun j => (x j : ℂ)) 0‖ *
            (‖A.mulVec (fun j => (x j : ℂ)) (Fin.succ 0)‖ * ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j))
          = (‖A.mulVec (fun j => (x j : ℂ)) 0‖ * ‖A.mulVec (fun j => (x j : ℂ)) (Fin.succ 0)‖) *
              ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j) := by ring
        _ ≤ ((Q : ℝ) * ((Q : ℝ) * (b : ℝ) ^ K)) * ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j) :=
            mul_le_mul_of_nonneg_right hmul1 hnn_r
    have hprod_le : (∏ i : Fin (r + 2), ‖A.mulVec (fun j => (x j : ℂ)) i‖) *
        (∏ p : S, ∏ i : Fin (r + 2), ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖) ≤
        ‖x‖ ^ (-ε) := by
      have hcancel : (∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j)) *
          (∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (pow_pos hbpos _).ne'
      have hcomb : (∏ i : Fin (r + 2), ‖A.mulVec (fun j => (x j : ℂ)) i‖) *
          (∏ p : S, ∏ i : Fin (r + 2), ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖) ≤
          (Q : ℝ) ^ 2 * ((b : ℝ) ^ (K - k₀))⁻¹ := by
        have h1 := mul_le_mul harch_prod hB_prod
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (by positivity)
        have hrew : ((Q : ℝ) * ((Q : ℝ) * (b : ℝ) ^ K) * ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j)) *
            (((b : ℝ) ^ K)⁻¹ * ((b : ℝ) ^ (K - k₀))⁻¹ *
              ∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹) =
            (Q : ℝ) ^ 2 * ((b : ℝ) ^ (K - k₀))⁻¹ := by
          have hbK : (b : ℝ) ^ K * ((b : ℝ) ^ K)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hbpos K).ne'
          calc ((Q : ℝ) * ((Q : ℝ) * (b : ℝ) ^ K) * ∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j)) *
                (((b : ℝ) ^ K)⁻¹ * ((b : ℝ) ^ (K - k₀))⁻¹ *
                  ∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹)
              = (Q : ℝ) ^ 2 * ((b : ℝ) ^ K * ((b : ℝ) ^ K)⁻¹) * ((b : ℝ) ^ (K - k₀))⁻¹ *
                ((∏ j : Fin r, (b : ℝ) ^ (K - 1 - pos j)) *
                  (∏ j : Fin r, ((b : ℝ) ^ (K - 1 - pos j))⁻¹)) := by ring
            _ = (Q : ℝ) ^ 2 * ((b : ℝ) ^ (K - k₀))⁻¹ := by rw [hbK, hcancel]; ring
        rwa [hrew] at h1
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hnorm_rpow : ((Q : ℝ) * (b : ℝ) ^ K) ^ (-ε) ≤ ‖x‖ ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hx_norm_le (by linarith)
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
      have hmain_cmp : (Q : ℝ) ^ 2 * ((b : ℝ) ^ (K - k₀))⁻¹ ≤ ((Q : ℝ) * (b : ℝ) ^ K) ^ (-ε) := by
        rw [Real.mul_rpow hQpos.le (pow_nonneg hbpos.le K), Real.rpow_neg hQpos.le,
          Real.rpow_neg (pow_nonneg hbpos.le K)]
        rw [← Real.rpow_natCast (b : ℝ) K, ← Real.rpow_mul hbpos.le,
          ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hbpos _)
            (Real.rpow_pos_of_pos hbpos _)]
        have hk0_gt1 : (2 : ℝ) / δ < (k₀ : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_k0 (by exact_mod_cast hk₀_ge_Nk0))
        have hk0_gt2 : 4 * (N_pow : ℝ) / δ < (k₀ : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_k0 (by exact_mod_cast hk₀_ge_Nk0))
        have hfl_ge : (δ / 2) * (k₀ : ℝ) ≤ ((K - k₀ : ℕ) : ℝ) := by
          have hsub : K - k₀ = Nat.floor (δ * (k₀ : ℝ)) := by simp only [K]; omega
          rw [hsub]
          have h1 := Nat.lt_floor_add_one (δ * (k₀ : ℝ))
          have h2 : 1 < (δ / 2) * (k₀ : ℝ) := by
            have := (div_lt_iff₀ hδ).mp hk0_gt1; linarith
          linarith
        have hK_le : (K : ℝ) ≤ (1 + δ) * (k₀ : ℝ) := by
          have hfl_le : (Nat.floor (δ * (k₀ : ℝ)) : ℝ) ≤ δ * (k₀ : ℝ) :=
            Nat.floor_le (by positivity)
          have hK_eq : (K : ℝ) = (k₀ : ℝ) + (Nat.floor (δ * (k₀ : ℝ)) : ℝ) := by
            simp only [K, Nat.cast_add]
          linarith
        have hεK_le : ε * (K : ℝ) ≤ (δ / 4) * (k₀ : ℝ) := by
          have h1 : ε * ((1 + δ) * (k₀ : ℝ)) = (δ / 4) * (k₀ : ℝ) := by
            simp only [ε]; field_simp [show (1 + δ) ≠ 0 by linarith]
          have h2 := mul_le_mul_of_nonneg_left hK_le hε_pos.le
          linarith
        have hexp_ge : (N_pow : ℝ) ≤ ((K - k₀ : ℕ) : ℝ) - ε * (K : ℝ) := by
          have h1 : (N_pow : ℝ) < (δ / 4) * (k₀ : ℝ) := by
            have := (div_lt_iff₀ hδ).mp hk0_gt2; linarith
          linarith
        have hQpow_le : (Q : ℝ) ^ (2 + ε) ≤ (b : ℝ) ^ (((K - k₀ : ℕ) : ℝ) - ε * (K : ℝ)) := by
          calc (Q : ℝ) ^ (2 + ε) ≤ (b : ℝ) ^ N_pow := le_of_lt hN_pow
            _ = (b : ℝ) ^ (N_pow : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (b : ℝ) ^ (((K - k₀ : ℕ) : ℝ) - ε * (K : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hb1.le hexp_ge
        have hQε_pos : 0 < (Q : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hQpos _
        have hbεK_pos : 0 < (b : ℝ) ^ (ε * (K : ℝ)) := Real.rpow_pos_of_pos hbpos _
        have hmul_back := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQpow_le hQε_pos.le) hbεK_pos.le
        have hlhs_eq : (Q : ℝ) ^ (-ε) * (Q : ℝ) ^ (2 + ε) * (b : ℝ) ^ (ε * (K : ℝ)) =
            (Q : ℝ) ^ 2 * (b : ℝ) ^ ((K : ℝ) * ε) := by
          rw [← Real.rpow_add hQpos]
          have : -ε + (2 + ε) = (2 : ℕ) := by push_cast; ring
          rw [this, Real.rpow_natCast, mul_comm ε (K : ℝ)]
        have hrhs_eq : (Q : ℝ) ^ (-ε) * (b : ℝ) ^ (((K - k₀ : ℕ) : ℝ) - ε * (K : ℝ)) *
            (b : ℝ) ^ (ε * (K : ℝ)) =
            (Q : ℝ) ^ (-ε) * (b : ℝ) ^ (K - k₀) := by
          rw [mul_assoc, ← Real.rpow_add hbpos]
          have : ((K - k₀ : ℕ) : ℝ) - ε * (K : ℝ) + ε * (K : ℝ) = ((K - k₀ : ℕ) : ℝ) := by ring
          rw [this, Real.rpow_natCast]
        rw [hlhs_eq, hrhs_eq] at hmul_back
        rw [← Real.rpow_neg hQpos.le]
        linarith only [hmul_back]
      exact le_trans hcomb (le_trans hmain_cmp hnorm_rpow)
    obtain ⟨W, hWU, hxW⟩ := hU_sub x hx_ne hprod_le
    have hk₀_ge_W : N_of W hWU ≤ k₀ := by
      have hsup : N_of W hWU ≤ U.attach.sup fun W' => N_of W'.val W'.prop :=
        Finset.le_sup (f := fun W' : {x // x ∈ U} => N_of W'.val W'.prop)
          (Finset.mem_attach U ⟨W, hWU⟩)
      exact le_trans (le_trans hsup (le_max_right _ _)) hk₀
    exact hN_of W hWU k₀ hk₀_ge_W u pos P hu_lt hu_per hstrict hge hlt hagree hP_lim hxW
  -- Step 5: Extract annihilator `(α₀, α₁, β_0, ..., β_{r-1})` of `W`, prove `α₀ = α₁ = 0`,
  -- and apply `s_unit_relation_bounded_gap`!
  rcases hex_W with ⟨W, hWU, hW_inf⟩
  obtain ⟨coeff, hcoeff_ne, hcoeff_ann⟩ := exists_annihilator_of_ne_top (hU_ne W hWU)
  set α₀ : ℚ := coeff 0
  set α₁ : ℚ := coeff (Fin.succ 0)
  set β : Fin r → ℚ := fun j => coeff j.succ.succ
  have hlim_zero : (α₀ : ℝ) + (α₁ : ℝ) * ((Q : ℝ) * ξ₀) = 0 := by
    by_contra hne
    set η : ℝ := |(α₀ : ℝ) + (α₁ : ℝ) * ((Q : ℝ) * ξ₀)|
    have hη_pos : 0 < η := abs_pos.mpr hne
    set C_err : ℝ := |(α₁ : ℝ)| * (Q : ℝ) * ((r : ℝ) + 1) + ∑ j : Fin r, |(β j : ℝ)|
    obtain ⟨N_big, hN_big⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_gt_atTop
      (C_err / η)).exists
    obtain ⟨k₀, hk₀, u, pos, P, hu_lt, hu_per, hstrict, hge, hlt, hagree, hP_lim, hxW⟩ :=
      hW_inf N_big
    set K := k₀ + Nat.floor (δ * (k₀ : ℝ))
    have hann := hcoeff_ann _ hxW
    have hann_r : (α₀ : ℝ) * (b : ℝ) ^ K + (α₁ : ℝ) * ((P : ℝ) * (b : ℝ) ^ (K - k₀)) +
        ∑ j : Fin r, (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j) = 0 := by
      have hq : α₀ * (b ^ K : ℚ) + α₁ * ((P : ℚ) * (b ^ (K - k₀) : ℚ)) +
          ∑ j : Fin r, β j * (b ^ (K - 1 - pos j) : ℚ) = 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hann
        simp only [devVec, Fin.cases_zero, Fin.cases_succ, Int.cast_pow, Int.cast_natCast,
          Int.cast_mul] at hann
        simpa [α₀, α₁, β, add_assoc] using hann
      exact_mod_cast hq
    have hdiv : (α₀ : ℝ) + (α₁ : ℝ) * ((P : ℝ) / (b : ℝ) ^ k₀) +
        ∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1) = 0 := by
      have hbK_ne : (b : ℝ) ^ K ≠ 0 := (pow_pos hbpos K).ne'
      have h1 := congrArg (fun z => z / (b : ℝ) ^ K) hann_r
      simp only [zero_div, add_div, Finset.sum_div] at h1
      have ht0 : (α₀ : ℝ) * (b : ℝ) ^ K / (b : ℝ) ^ K = (α₀ : ℝ) := by field_simp [hbK_ne]
      have ht1 : (α₁ : ℝ) * ((P : ℝ) * (b : ℝ) ^ (K - k₀)) / (b : ℝ) ^ K =
          (α₁ : ℝ) * ((P : ℝ) / (b : ℝ) ^ k₀) := by
        have hpow : (b : ℝ) ^ K = (b : ℝ) ^ (K - k₀) * (b : ℝ) ^ k₀ := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [(pow_pos hbpos _).ne']
      have ht2 : ∑ j : Fin r, (β j : ℝ) * (b : ℝ) ^ (K - 1 - pos j) / (b : ℝ) ^ K =
          ∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hltj := hlt j
        have hpow : (b : ℝ) ^ K = (b : ℝ) ^ (K - 1 - pos j) * (b : ℝ) ^ (pos j + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [(pow_pos hbpos _).ne']
      rwa [ht0, ht1, ht2] at h1
    have hη_le : η ≤ C_err / (b : ℝ) ^ k₀ := by
      have hrew : (α₀ : ℝ) + (α₁ : ℝ) * ((Q : ℝ) * ξ₀) =
          -(α₁ : ℝ) * ((P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀) -
          ∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1) := by linarith
      simp only [η]; rw [hrew]
      have htri := abs_sub (-(α₁ : ℝ) * ((P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀))
        (∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1))
      have hterm1 : |-(α₁ : ℝ) * ((P : ℝ) / (b : ℝ) ^ k₀ - (Q : ℝ) * ξ₀)| ≤
          |(α₁ : ℝ)| * (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by
        rw [abs_mul, abs_neg]
        have h1 := mul_le_mul_of_nonneg_left hP_lim (abs_nonneg (α₁ : ℝ))
        have h2 : |(α₁ : ℝ)| * ((Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀) =
            |(α₁ : ℝ)| * (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ := by ring
        linarith only [h1, h2]
      have hterm2 : |∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1)| ≤
          (∑ j : Fin r, |(β j : ℝ)|) / (b : ℝ) ^ k₀ := by
        calc |∑ j : Fin r, (β j : ℝ) / (b : ℝ) ^ (pos j + 1)|
            ≤ ∑ j : Fin r, |(β j : ℝ) / (b : ℝ) ^ (pos j + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin r, |(β j : ℝ)| / (b : ℝ) ^ k₀ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_div, abs_of_pos (pow_pos hbpos _)]
              have hpow : (b : ℝ) ^ k₀ ≤ (b : ℝ) ^ (pos j + 1) :=
                pow_le_pow_right₀ hb1.le (by have := hge j; omega)
              exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hbpos k₀) hpow
          _ = (∑ j : Fin r, |(β j : ℝ)|) / (b : ℝ) ^ k₀ := by rw [← Finset.sum_div]
      have hadd : |(α₁ : ℝ)| * (Q : ℝ) * ((r : ℝ) + 1) / (b : ℝ) ^ k₀ +
          (∑ j : Fin r, |(β j : ℝ)|) / (b : ℝ) ^ k₀ = C_err / (b : ℝ) ^ k₀ := by
        simp only [C_err]; ring
      linarith
    have hpow_ge : (b : ℝ) ^ N_big ≤ (b : ℝ) ^ k₀ := pow_le_pow_right₀ hb1.le hk₀
    have hlt_η : C_err / (b : ℝ) ^ k₀ < η := by
      rw [div_lt_iff₀ (pow_pos hbpos k₀)]
      have h1 : C_err < η * (b : ℝ) ^ N_big := by
        have := (div_lt_iff₀ hη_pos).mp hN_big; linarith
      have h2 : η * (b : ℝ) ^ N_big ≤ η * (b : ℝ) ^ k₀ :=
        mul_le_mul_of_nonneg_left hpow_ge hη_pos.le
      linarith
    linarith
  -- From `α₀ + α₁ * Q * ξ₀ = 0` and irrationality of `ξ₀`, deduce `α₀ = 0` and `α₁ = 0`!
  have hα₁0 : α₁ = 0 := by
    by_contra hne
    have hrat : ξ₀ = ((-(α₀ / (α₁ * (Q : ℚ))) : ℚ) : ℝ) := by
      have hα₁r : (α₁ : ℝ) ≠ 0 := by exact_mod_cast hne
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      push_cast
      field_simp [hα₁r, hQr]
      linarith
    exact hξ₀_irr ⟨-(α₀ / (α₁ * (Q : ℚ))), hrat.symm⟩
  have hα₀0 : α₀ = 0 := by
    rw [hα₁0] at hlim_zero
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hlim_zero
    exact hlim_zero
  -- Therefore `β ≠ 0`!
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    apply hcoeff_ne; ext j
    refine Fin.cases ?_ (Fin.cases ?_ ?_) j
    · exact hα₀0
    · exact hα₁0
    · intro j'; exact congrFun hβ0 j'
  -- Apply `s_unit_relation_bounded_gap` to `β`!
  obtain ⟨D, hD⟩ := s_unit_relation_bounded_gap hb β hβ_ne
  refine ⟨D, fun N => ?_⟩
  obtain ⟨k₀, hk₀, u, pos, P, hu_lt, hu_per, hstrict, hge, hlt, hagree, _, hxW⟩ := hW_inf N
  set K := k₀ + Nat.floor (δ * (k₀ : ℝ))
  have hann := hcoeff_ann _ hxW
  have hpure : ∑ j : Fin r, β j * (b : ℚ) ^ (K - 1 - pos j) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hann
    simp only [devVec, Fin.cases_zero, Fin.cases_succ, Int.cast_pow, Int.cast_natCast,
      Int.cast_mul] at hann
    have hc0 : coeff 0 = 0 := hα₀0
    have hc1 : coeff (Fin.succ 0) = 0 := hα₁0
    rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add] at hann
    exact hann
  obtain ⟨j₁, j₂, hj₁₂, hgap⟩ := hD K pos hstrict hlt hpure
  exact ⟨k₀, hk₀, u, pos, j₁, j₂, hu_lt, hu_per, hstrict, hge, hlt, hagree, hj₁₂, hgap⟩

/-- **Main Theorem (Unbounded Windowed Periodic-Deviation Complexity)**:
For every subfield `F : Subfield ℂ` satisfying `IntegerSubspaceStmt F`, every irrational real `ξ`
with `(ξ : ℂ) ∈ F`, every base `b ≥ 2`, every base-`b` expansion `a` of `ξ`, every period `L ≥ 1`,
every `m : ℕ`, and every window ratio `δ > 0`, eventually the block `a[k₀ .. k₀ + ⌊δ * k₀⌋)`
differs from **every** `L`-periodic digit sequence in **strictly more than `m` positions**. -/
theorem windowed_periodic_deviation_unbounded {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F) (hirr : Irrational ξ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) :
    ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k₀ : ℕ in atTop, ∀ u : ℕ → ℕ, (∀ n, u n < b) → (∀ n, u (n + L) = u n) →
        m < ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ u n).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro δ hδ
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    -- Unpack `∃ᶠ k₀` into `∀ N, ∃ k₀ ≥ N, ...` with `≤ m` exceptions
    have hinf_le : ∀ N : ℕ, ∃ k₀ ≥ N, ∃ u : ℕ → ℕ,
        (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
        ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ u n).card ≤ m := by
      intro N
      obtain ⟨k₀, hk₀, hu⟩ := (Filter.frequently_atTop.mp hnot) N
      push Not at hu
      rcases hu with ⟨u, hu_lt, hu_per, hcard⟩
      exact ⟨k₀, hk₀, u, hu_lt, hu_per, hcard⟩
    -- Pigeonhole over the exact exception count `r ∈ {0, ..., m}`
    have hex_r : ∃ r ≤ m, ∀ N : ℕ, ∃ k₀ ≥ N, ∃ (u : ℕ → ℕ) (pos : Fin r → ℕ),
        (∀ n, u n < b) ∧ (∀ n, u (n + L) = u n) ∧
        StrictMono pos ∧
        (∀ j, k₀ ≤ pos j) ∧ (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) ∧
        (∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r, n ≠ pos j) → a n = u n) := by
      by_contra hall
      push Not at hall
      have hbad : ∀ r : Fin (m + 1), ∃ N_r : ℕ, ∀ k₀ ≥ N_r, ∀ (u : ℕ → ℕ) (pos : Fin r.val → ℕ),
          (∀ n, u n < b) → (∀ n, u (n + L) = u n) → StrictMono pos →
          (∀ j, k₀ ≤ pos j) → (∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ))) →
          ¬(∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) → (∀ j : Fin r.val, n ≠ pos j) → a n = u n) := by
        intro r
        have := hall r.val (Nat.lt_succ_iff.mp r.isLt)
        simpa using this
      choose N_of hN_of using hbad
      set N_max : ℕ := Finset.univ.sup N_of
      obtain ⟨k₀, hk₀, u, hu_lt, hu_per, hcard⟩ := hinf_le N_max
      set E : Finset ℕ := (Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ u n
      set r_fin : Fin (m + 1) := ⟨E.card, Nat.lt_succ_of_le hcard⟩
      let pos : Fin E.card → ℕ := fun j => E.orderEmbOfFin rfl j
      have hstrict : StrictMono pos := (E.orderEmbOfFin rfl).strictMono
      have hmem : ∀ j : Fin E.card, pos j ∈ E := fun j => E.orderEmbOfFin_mem rfl j
      have hge : ∀ j, k₀ ≤ pos j := fun j => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).1
      have hlt : ∀ j, pos j < k₀ + Nat.floor (δ * (k₀ : ℝ)) :=
        fun j => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).2
      have hagree : ∀ n, k₀ ≤ n → n < k₀ + Nat.floor (δ * (k₀ : ℝ)) →
          (∀ j : Fin E.card, n ≠ pos j) → a n = u n := by
        intro n h1 h2 hne
        by_contra hane
        have hnE : n ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hane⟩
        have hrange := E.range_orderEmbOfFin rfl
        have hn_rng : n ∈ Set.range pos := by rw [hrange]; exact hnE
        rcases hn_rng with ⟨j, hj⟩
        exact hne j hj.symm
      have hk₀_ge : N_of r_fin ≤ k₀ := le_trans (Finset.le_sup (Finset.mem_univ r_fin)) hk₀
      exact hN_of r_fin k₀ hk₀_ge u pos hu_lt hu_per hstrict hge hlt hagree
    rcases hex_r with ⟨r, hr_le_m, hr_inf⟩
    -- Apply subspace collapse: get uniform `D` and two exceptions `j₁ < j₂` within distance `≤ D`!
    obtain ⟨D, hD_inf⟩ := subspace_forces_bounded_exception_gap hSub hb hL hξF hirr hexp hδ hr_inf
    -- Notice `j₁ < j₂ : Fin r` immediately forces `2 ≤ r`, hence `r - 2 < m` (actually `1 ≤ m`!)
    -- Use `ih` at `m' := r - 2 < m` and `δ' := δ / (8 * (1 + δ))`!
    obtain ⟨_, _, _, _, j₁₀, j₂₀, _, _, _, _, _, _, hj₁₂₀, _⟩ := hD_inf 0
    have hr_ge2 : 2 ≤ r := by
      have h1 : j₁₀.val < j₂₀.val := hj₁₂₀
      have h2 : j₂₀.val < r := j₂₀.isLt
      omega
    have hm_gt : r - 2 < m := by omega
    set δ' : ℝ := δ / (8 * (1 + δ))
    have hδ'_pos : 0 < δ' := by positivity
    have hev_ih := ih (r - 2) hm_gt δ' hδ'_pos
    rw [Filter.eventually_atTop] at hev_ih
    rcases hev_ih with ⟨N_ih, hN_ih⟩
    -- Pick `k₀` large enough that `⌊δ * k₀⌋ ≥ (δ / 2) * k₀` AND `(δ / 2) * k₀ - (D + 1) ≥ (δ / 4) * k₀`
    -- AND `k₀ ≥ N_ih`
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt (max (4 * ((D : ℝ) + 2) / δ) (2 / δ))
    obtain ⟨k₀, hk₀, u, pos, j₁, j₂, hu_lt, hu_per, hstrict, hge, hlt, hagree, hj₁₂, hgap⟩ :=
      hD_inf (max N_ih N_big)
    set K := k₀ + Nat.floor (δ * (k₀ : ℝ))
    have hk₀_ih : N_ih ≤ k₀ := le_trans (le_max_left _ _) hk₀
    have hk₀_big : N_big ≤ k₀ := le_trans (le_max_right _ _) hk₀
    have hk₀_gt1 : 4 * ((D : ℝ) + 2) / δ < (k₀ : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_big (by exact_mod_cast hk₀_big))
    have hk₀_gt2 : 2 / δ < (k₀ : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_big (by exact_mod_cast hk₀_big))
    have hfl_ge : (δ / 2) * (k₀ : ℝ) ≤ (Nat.floor (δ * (k₀ : ℝ)) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (δ * (k₀ : ℝ))
      have h2 : 1 < (δ / 2) * (k₀ : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hk₀_gt2; linarith
      linarith
    -- Sum of lengths of left piece `[k₀, pos j₁)` and right piece `[pos j₂ + 1, K)` is `≥ (δ / 4) * k₀`!
    have hpieces : ((pos j₁ - k₀ : ℕ) : ℝ) + ((K - (pos j₂ + 1) : ℕ) : ℝ) ≥ (δ / 4) * (k₀ : ℝ) := by
      have hge1 := hge j₁
      have hlt2 := hlt j₂
      have hpos12 : pos j₁ < pos j₂ := hstrict hj₁₂
      have hnat_sum : (pos j₁ - k₀) + (K - (pos j₂ + 1)) + (pos j₂ - pos j₁) + 1 =
          Nat.floor (δ * (k₀ : ℝ)) := by simp only [K]; omega
      have hsum_r : ((pos j₁ - k₀ : ℕ) : ℝ) + ((K - (pos j₂ + 1) : ℕ) : ℝ) +
          ((pos j₂ - pos j₁ : ℕ) : ℝ) + 1 = (Nat.floor (δ * (k₀ : ℝ)) : ℝ) := by
        exact_mod_cast hnat_sum
      have hgap_r : ((pos j₂ - pos j₁ : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hgap
      have hD_small : (D : ℝ) + 1 < (δ / 4) * (k₀ : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hk₀_gt1; linarith
      linarith
    -- Either the left piece OR the right piece has length `≥ (δ / 8) * k₀`!
    have hor : (δ / 8) * (k₀ : ℝ) ≤ ((pos j₁ - k₀ : ℕ) : ℝ) ∨
        (δ / 8) * (k₀ : ℝ) ≤ ((K - (pos j₂ + 1) : ℕ) : ℝ) := by
      by_contra hboth
      push Not at hboth
      linarith
    rcases hor with hleft | hright
    · -- Left piece `[k₀, k₀ + ⌊δ' * k₀⌋) ⊆ [k₀, pos j₁)` has `≤ r - 2` exceptions!
      have hsub_len : k₀ + Nat.floor (δ' * (k₀ : ℝ)) ≤ pos j₁ := by
        have hδ'_le : δ' ≤ δ / 8 := by
          simp only [δ']
          have h1 : 8 ≤ 8 * (1 + δ) := by linarith
          exact div_le_div_of_nonneg_left hδ.le (by positivity) h1
        have hfl_le : (Nat.floor (δ' * (k₀ : ℝ)) : ℝ) ≤ ((pos j₁ - k₀ : ℕ) : ℝ) := by
          have h1 : (Nat.floor (δ' * (k₀ : ℝ)) : ℝ) ≤ δ' * (k₀ : ℝ) := Nat.floor_le (by positivity)
          have h2 : δ' * (k₀ : ℝ) ≤ (δ / 8) * (k₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg k₀)
          linarith
        have hnat : Nat.floor (δ' * (k₀ : ℝ)) ≤ pos j₁ - k₀ := by exact_mod_cast hfl_le
        have := hge j₁; omega
      -- Every exception in `[k₀, k₀ + ⌊δ' * k₀⌋)` is `pos j` for some `j ∈ Fin r \ {j₁, j₂}`!
      have hcard_le : ((Finset.Ico k₀ (k₀ + Nat.floor (δ' * (k₀ : ℝ)))).filter
          fun n => a n ≠ u n).card ≤ r - 2 := by
        let rem : Finset (Fin r) := (Finset.univ.erase j₁).erase j₂
        have hsub_img : ((Finset.Ico k₀ (k₀ + Nat.floor (δ' * (k₀ : ℝ)))).filter
            fun n => a n ≠ u n) ⊆ rem.image pos := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Ico] at hn
          have hex_j : ∃ j : Fin r, n = pos j := by
            by_contra hno; push Not at hno
            exact hn.2 (hagree n hn.1.1 (by have := hlt j₁; omega) hno)
          rcases hex_j with ⟨j, rfl⟩
          have hlt1 : pos j < pos j₁ := by omega
          have hlt2 : pos j < pos j₂ := lt_trans hlt1 (hstrict hj₁₂)
          have hj_ne1 : j ≠ j₁ := fun h => by rw [h] at hlt1; exact lt_irrefl _ hlt1
          have hj_ne2 : j ≠ j₂ := fun h => by rw [h] at hlt2; exact lt_irrefl _ hlt2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne2,
            Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_univ _⟩⟩, rfl⟩
        have hrem_card : rem.card = r - 2 := by
          have hj₂_in : j₂ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨ne_of_gt hj₁₂, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hj₂_in, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin]
          omega
        calc ((Finset.Ico k₀ (k₀ + Nat.floor (δ' * (k₀ : ℝ)))).filter fun n => a n ≠ u n).card
            ≤ (rem.image pos).card := Finset.card_le_card hsub_img
          _ ≤ rem.card := Finset.card_image_le
          _ = r - 2 := hrem_card
      have hgt_ih := hN_ih k₀ hk₀_ih u hu_lt hu_per
      omega
    · -- Right piece `[k₁, k₁ + ⌊δ' * k₁⌋) ⊆ [pos j₂ + 1, K)` has `≤ r - 2` exceptions!
      set k₁ := pos j₂ + 1
      have hk₁_ih : N_ih ≤ k₁ := by have := hge j₂; omega
      have hsub_len : k₁ + Nat.floor (δ' * (k₁ : ℝ)) ≤ K := by
        have hk₁_le_K : (k₁ : ℝ) ≤ (1 + δ) * (k₀ : ℝ) := by
          have h1 : k₁ ≤ K := by have := hlt j₂; omega
          have h2 : (K : ℝ) ≤ (1 + δ) * (k₀ : ℝ) := by
            have hfl_le : (Nat.floor (δ * (k₀ : ℝ)) : ℝ) ≤ δ * (k₀ : ℝ) :=
              Nat.floor_le (by positivity)
            have hK_eq : (K : ℝ) = (k₀ : ℝ) + (Nat.floor (δ * (k₀ : ℝ)) : ℝ) := by
              simp only [K, Nat.cast_add]
            linarith
          have h1r : (k₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
          linarith
        have hfl_le : (Nat.floor (δ' * (k₁ : ℝ)) : ℝ) ≤ ((K - k₁ : ℕ) : ℝ) := by
          have h1 : (Nat.floor (δ' * (k₁ : ℝ)) : ℝ) ≤ δ' * (k₁ : ℝ) := Nat.floor_le (by positivity)
          have h2 : δ' * (k₁ : ℝ) ≤ (δ / 8) * (k₀ : ℝ) := by
            have hprod := mul_le_mul_of_nonneg_left hk₁_le_K hδ'_pos.le
            have hrew : δ' * ((1 + δ) * (k₀ : ℝ)) = (δ / 8) * (k₀ : ℝ) := by
              simp only [δ']; field_simp [show (1 + δ) ≠ 0 by linarith]
            linarith
          linarith
        have hnat : Nat.floor (δ' * (k₁ : ℝ)) ≤ K - k₁ := by exact_mod_cast hfl_le
        have := hlt j₂; omega
      have hcard_le : ((Finset.Ico k₁ (k₁ + Nat.floor (δ' * (k₁ : ℝ)))).filter
          fun n => a n ≠ u n).card ≤ r - 2 := by
        let rem : Finset (Fin r) := (Finset.univ.erase j₁).erase j₂
        have hsub_img : ((Finset.Ico k₁ (k₁ + Nat.floor (δ' * (k₁ : ℝ)))).filter
            fun n => a n ≠ u n) ⊆ rem.image pos := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Ico] at hn
          have hex_j : ∃ j : Fin r, n = pos j := by
            by_contra hno; push Not at hno
            exact hn.2 (hagree n (by have := hge j₂; omega) (by omega) hno)
          rcases hex_j with ⟨j, rfl⟩
          have hgt2 : pos j₂ < pos j := by omega
          have hgt1 : pos j₁ < pos j := lt_trans (hstrict hj₁₂) hgt2
          have hj_ne1 : j ≠ j₁ := fun h => by rw [h] at hgt1; exact lt_irrefl _ hgt1
          have hj_ne2 : j ≠ j₂ := fun h => by rw [h] at hgt2; exact lt_irrefl _ hgt2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne2,
            Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_univ _⟩⟩, rfl⟩
        have hrem_card : rem.card = r - 2 := by
          have hj₂_in : j₂ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨ne_of_gt hj₁₂, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hj₂_in, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin]
          omega
        calc ((Finset.Ico k₁ (k₁ + Nat.floor (δ' * (k₁ : ℝ)))).filter fun n => a n ≠ u n).card
            ≤ (rem.image pos).card := Finset.card_le_card hsub_img
          _ ≤ rem.card := Finset.card_image_le
          _ = r - 2 := hrem_card
      have hgt_ih := hN_ih k₁ hk₁_ih u hu_lt hu_per
      omega

/-! ### 4. High-Impact Corollaries on Nonzero Digits, Digit Changes, and Binary Distribution -/

/-- **Corollary 1**: Unbounded nonzero base-`b` digits in every geometric window `[k₀, k₀ + ⌊δ * k₀⌋)`. -/
theorem windowed_nonzero_digits_unbounded {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F) (hirr : Irrational ξ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k₀ : ℕ in atTop,
      M < ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ 0).card := by
  have hev := windowed_periodic_deviation_unbounded hSub hb (by norm_num : 1 ≤ 1) hξF hirr hexp M δ hδ
  filter_upwards [hev] with k₀ hk₀
  exact hk₀ (fun _ => 0) (fun _ => by omega) (fun _ => rfl)

/-- **Corollary 2**: In base `2`, EVERY geometric window `[k₀, k₀ + ⌊δ * k₀⌋)` eventually contains
BOTH strictly more than `M` zeros AND strictly more than `M` ones. -/
theorem binary_windowed_both_bits_unbounded {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F) (hirr : Irrational ξ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion 2 ξ a) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k₀ : ℕ in atTop,
      M < ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n = 0).card ∧
      M < ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n = 1).card := by
  have hev := windowed_periodic_deviation_unbounded hSub (by norm_num : 2 ≤ 2)
    (by norm_num : 1 ≤ 1) hξF hirr hexp M δ hδ
  filter_upwards [hev] with k₀ hk₀
  constructor
  · have h1 := hk₀ (fun _ => 1) (fun _ => by norm_num) (fun _ => rfl)
    have heq : ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ 1) =
        ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n = 0) := by
      ext n
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have ha2 := hexp.1 n
      omega
    rwa [heq] at h1
  · have h0 := hk₀ (fun _ => 0) (fun _ => by norm_num) (fun _ => rfl)
    have heq : ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ 0) =
        ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n = 1) := by
      ext n
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have ha2 := hexp.1 n
      omega
    rwa [heq] at h0

/-- **Corollary 3**: Unbounded digit changes (`a n ≠ a (n + 1)`) in every geometric window
`[k₀, k₀ + ⌊δ * k₀⌋)`. (If a window has `≤ M` digit changes, one of its `≤ M + 1` constant
subruns has length `≥ (δ / (2 * (M + 1))) * k₀`, contradicting the `m = 0, L = 1` theorem!) -/
theorem windowed_digit_changes_unbounded {F : Subfield ℂ} (hSub : IntegerSubspaceStmt F)
    {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} (hξF : (ξ : ℂ) ∈ F) (hirr : Irrational ξ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k₀ : ℕ in atTop,
      M < ((Finset.Ico k₀ (k₀ + Nat.floor (δ * (k₀ : ℝ)))).filter fun n => a n ≠ a (n + 1)).card := by
  set δ' : ℝ := δ / (4 * ((M : ℝ) + 1) * (1 + δ))
  have hδ'_pos : 0 < δ' := by positivity
  have hev0 := windowed_periodic_deviation_unbounded hSub hb (by norm_num : 1 ≤ 1) hξF hirr hexp
    0 δ' hδ'_pos
  rw [Filter.eventually_atTop] at hev0
  rcases hev0 with ⟨N₀, hN₀⟩
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt (max (2 / δ) (4 * ((M : ℝ) + 2) / δ))
  filter_upwards [eventually_ge_atTop (max N₀ N_big)] with k₀ hk₀
  by_contra hle
  push Not at hle
  set K := k₀ + Nat.floor (δ * (k₀ : ℝ))
  set C_set : Finset ℕ := (Finset.Ico k₀ K).filter fun n => a n ≠ a (n + 1)
  have hC_card : C_set.card ≤ M := hle
  -- Consider the sorted list of breakpoints `k₀ ≤ c₁ < ... < c_s < K` together with endpoints `k₀, K`
  -- Prove by pigeonhole that there exists a constant subinterval `[lo, hi) ⊆ [k₀, K]` of length
  -- `hi - lo ≥ (K - k₀ - M) / (M + 1)`
  have hconst_gap : ∃ lo hi : ℕ, k₀ ≤ lo ∧ hi ≤ K ∧
      (∀ n, lo ≤ n → n < hi → a n = a lo) ∧
      ((M + 1) * (hi - lo) + M ≥ K - k₀) := by
    -- Induction on `s = C_set.card` via general lemma on any finite set of change-points in `[k₀, K)`
    have hgen : ∀ (s : ℕ) (lo₀ hi₀ : ℕ), lo₀ ≤ hi₀ →
        ((Finset.Ico lo₀ hi₀).filter fun n => a n ≠ a (n + 1)).card ≤ s →
        ∃ lo hi : ℕ, lo₀ ≤ lo ∧ hi ≤ hi₀ ∧
          (∀ n, lo ≤ n → n < hi → a n = a lo) ∧
          (s + 1) * (hi - lo) + s ≥ hi₀ - lo₀ := by
      intro s
      induction s with
      | zero =>
        intro lo₀ hi₀ hle₀ hcard0
        refine ⟨lo₀, hi₀, le_rfl, le_rfl, ?_, by omega⟩
        intro n hn1 hn2
        -- No digit change in `[lo₀, hi₀)` means `a n = a lo₀` by induction on `n - lo₀`
        have hstep : ∀ d : ℕ, lo₀ + d < hi₀ → a (lo₀ + d) = a lo₀ := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have hno_ch : a (lo₀ + d) = a (lo₀ + d + 1) := by
              by_contra hne
              have hmem : lo₀ + d ∈ (Finset.Ico lo₀ hi₀).filter fun m => a m ≠ a (m + 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne⟩
              have hpos : 0 < ((Finset.Ico lo₀ hi₀).filter fun m => a m ≠ a (m + 1)).card :=
                Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            rw [← Nat.add_assoc, ← hno_ch, ihd (by omega)]
        have := hstep (n - lo₀) (by omega)
        rwa [Nat.add_sub_cancel' hn1] at this
      | succ s ihs =>
        intro lo₀ hi₀ hle₀ hcards
        set S₀ := (Finset.Ico lo₀ hi₀).filter fun n => a n ≠ a (n + 1)
        by_cases hempty : S₀.Nonempty
        · set p := S₀.min' hempty
          have hp_mem : p ∈ S₀ := Finset.min'_mem S₀ hempty
          have hp_ge : lo₀ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).1
          have hp_lt : p < hi₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).2
          -- Left piece `[lo₀, p + 1)` has `0` changes (Wait: `p` is the FIRST change, so `a` is constant on `[lo₀, p + 1)`!)
          have hleft_const : ∀ n, lo₀ ≤ n → n < p + 1 → a n = a lo₀ := by
            intro n hn1 hn2
            have hstep : ∀ d : ℕ, lo₀ + d ≤ p → a (lo₀ + d) = a lo₀ := by
              intro d
              induction d with
              | zero => intro _; simp
              | succ d ihd =>
                intro hd
                have hno_ch : a (lo₀ + d) = a (lo₀ + d + 1) := by
                  by_contra hne
                  have hmem : lo₀ + d ∈ S₀ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne⟩
                  have hle_p : p ≤ lo₀ + d := Finset.min'_le S₀ _ hmem
                  omega
                rw [← Nat.add_assoc, ← hno_ch, ihd (by omega)]
            have := hstep (n - lo₀) (by omega)
            rwa [Nat.add_sub_cancel' hn1] at this
          -- Right piece `[p + 1, hi₀)` has `≤ s` changes (since `p ∈ S₀` is strictly less than all elements!)
          have hright_card : ((Finset.Ico (p + 1) hi₀).filter fun n => a n ≠ a (n + 1)).card ≤ s := by
            have hsub : ((Finset.Ico (p + 1) hi₀).filter fun n => a n ≠ a (n + 1)) ⊆ S₀.erase p := by
              intro n hn
              rw [Finset.mem_filter, Finset.mem_Ico] at hn
              exact Finset.mem_erase.mpr ⟨by omega,
                Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hn.1.2⟩, hn.2⟩⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hp_mem] at h1
            omega
          obtain ⟨lo₁, hi₁, hlo₁, hhi₁, hconst₁, hlen₁⟩ := ihs (p + 1) hi₀ (by omega) hright_card
          have hadd_len : hi₀ - lo₀ = (p + 1 - lo₀) + (hi₀ - (p + 1)) := by omega
          by_cases hcmp : hi₁ - lo₁ ≤ p + 1 - lo₀
          · refine ⟨lo₀, p + 1, le_rfl, by omega, hleft_const, ?_⟩
            have h1 : (s + 1) * (hi₁ - lo₁) ≤ (s + 1) * (p + 1 - lo₀) :=
              Nat.mul_le_mul_left (s + 1) hcmp
            nlinarith only [hadd_len, hlen₁, h1]
          · refine ⟨lo₁, hi₁, by omega, hhi₁, hconst₁, ?_⟩
            have h1 : p + 1 - lo₀ ≤ hi₁ - lo₁ := by omega
            nlinarith only [hadd_len, hlen₁, h1]
        · rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hcard0 : ((Finset.Ico lo₀ hi₀).filter fun n => a n ≠ a (n + 1)).card ≤ s := by
            change S₀.card ≤ s
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le s
          obtain ⟨lo, hi, h1, h2, h3, h4⟩ := ihs lo₀ hi₀ hle₀ hcard0
          exact ⟨lo, hi, h1, h2, h3, by nlinarith only [h4]⟩
    exact hgen M k₀ K (Nat.le_add_right _ _) hC_card
  obtain ⟨lo, hi, hlo_ge, hhi_le, hconst, hlen⟩ := hconst_gap
  -- Show `lo + ⌊δ' * lo⌋ ≤ hi`!
  have hk₀_N₀ : N₀ ≤ k₀ := le_trans (le_max_left _ _) hk₀
  have hk₀_big : N_big ≤ k₀ := le_trans (le_max_right _ _) hk₀
  have hk₀_gt1 : 2 / δ < (k₀ : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_big (by exact_mod_cast hk₀_big))
  have hk₀_gt2 : 4 * ((M : ℝ) + 2) / δ < (k₀ : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_big (by exact_mod_cast hk₀_big))
  have hfl_ge : (δ / 2) * (k₀ : ℝ) ≤ ((K - k₀ : ℕ) : ℝ) := by
    have hsub : K - k₀ = Nat.floor (δ * (k₀ : ℝ)) := by simp only [K]; omega
    rw [hsub]
    have h1 := Nat.lt_floor_add_one (δ * (k₀ : ℝ))
    have h2 : 1 < (δ / 2) * (k₀ : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk₀_gt1; linarith
    linarith
  have hlen_r : ((M : ℝ) + 1) * ((hi - lo : ℕ) : ℝ) + (M : ℝ) ≥ ((K - k₀ : ℕ) : ℝ) := by
    exact_mod_cast hlen
  have hgap_ge : (δ / (4 * ((M : ℝ) + 1))) * (k₀ : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by
    have hM_small : (M : ℝ) < (δ / 4) * (k₀ : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk₀_gt2; linarith
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [← mul_le_mul_iff_right₀ hM1]
    have hrew : ((M : ℝ) + 1) * (δ / (4 * ((M : ℝ) + 1)) * (k₀ : ℝ)) = (δ / 4) * (k₀ : ℝ) := by
      field_simp [hM1.ne']
    rw [hrew]; linarith
  have hlo_le : (lo : ℝ) ≤ (1 + δ) * (k₀ : ℝ) := by
    have hloK : lo ≤ K := by
      by_cases h1 : lo ≤ hi
      · omega
      · -- Wait: `hi - lo` is positive since `hgap_ge` > 0!
        have hpos : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) := lt_of_lt_of_le (by
          have hk0pos : (0 : ℝ) < (k₀ : ℝ) := lt_trans (by positivity) hk₀_gt1
          positivity) hgap_ge
        have : 0 < hi - lo := Nat.cast_pos.mp hpos
        omega
    have hloK_r : (lo : ℝ) ≤ (K : ℝ) := by exact_mod_cast hloK
    have hK_le : (K : ℝ) ≤ (1 + δ) * (k₀ : ℝ) := by
      have hfl_le : (Nat.floor (δ * (k₀ : ℝ)) : ℝ) ≤ δ * (k₀ : ℝ) := Nat.floor_le (by positivity)
      have hK_eq : (K : ℝ) = (k₀ : ℝ) + (Nat.floor (δ * (k₀ : ℝ)) : ℝ) := by simp only [K, Nat.cast_add]
      linarith
    linarith
  have hsub_len : lo + Nat.floor (δ' * (lo : ℝ)) ≤ hi := by
    have h1 : (Nat.floor (δ' * (lo : ℝ)) : ℝ) ≤ δ' * (lo : ℝ) := Nat.floor_le (by positivity)
    have h2 : δ' * (lo : ℝ) ≤ (δ / (4 * ((M : ℝ) + 1))) * (k₀ : ℝ) := by
      have hprod := mul_le_mul_of_nonneg_left hlo_le hδ'_pos.le
      have hrew : δ' * ((1 + δ) * (k₀ : ℝ)) = (δ / (4 * ((M : ℝ) + 1))) * (k₀ : ℝ) := by
        simp only [δ']; field_simp [show (1 + δ) ≠ 0 by linarith, show ((M : ℝ) + 1) ≠ 0 by positivity]
      linarith
    have hnat : Nat.floor (δ' * (lo : ℝ)) ≤ hi - lo := by exact_mod_cast (le_trans (le_trans h1 h2) hgap_ge)
    have hpos : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) := lt_of_lt_of_le (by
      have hk0pos : (0 : ℝ) < (k₀ : ℝ) := lt_trans (by positivity) hk₀_gt1
      positivity) hgap_ge
    have : 0 < hi - lo := Nat.cast_pos.mp hpos
    omega
  -- Apply `hN₀` at `lo ≥ N₀` with constant `1`-periodic sequence `u = fun _ => a lo`!
  have hgt0 := hN₀ lo (le_trans hk₀_N₀ hlo_ge) (fun _ => a lo) (fun _ => hexp.1 lo) (fun _ => rfl)
  have hempty : ((Finset.Ico lo (lo + Nat.floor (δ' * (lo : ℝ)))).filter fun n => a n ≠ a lo) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact not_not.mpr (hconst n hn.1 (by omega))
  rw [hempty, Finset.card_empty] at hgt0
  omega

end WindowedPeriodicDeviation
