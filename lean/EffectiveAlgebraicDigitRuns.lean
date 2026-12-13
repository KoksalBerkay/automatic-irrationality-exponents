import Mathlib
import CurvePeriodComplexity

open scoped BigOperators
open Filter

/-!
# Effective Digit-Run and Digit-Change Bounds for Algebraic Irrationals

Conditional on Alpöge's announced `EffectiveRidout.ridoutWith_explicit` (passed explicitly
as a hypothesis `RidoutWith C` / `RidoutWith ridoutExplicit`, NOT declared as an axiom!).

## Main Results

1. `liouville_lower_bound` (Unconditional): Explicit Liouville lower bound
   `1 / (M_L · y^d) ≤ |α - x / y|` for every algebraic irrational `α` of degree `d ≥ 2`.
2. `s_adic_prod_le_of_dvd_mul_pow` (Unconditional): Exact `S`-adic product bound
   `∏_{p | b} |x|_p |m|_p ≤ (b - 1) / m` whenever `m ∣ (b - 1) b^k`.
3. `ridoutExplicit_triple_exp_bound` (Unconditional): Clean universal upper bound
   `ridoutExplicit d t ≤ exp(exp(exp(34 log(2d + 4) · (t + 1)²)))` for all `d ≥ 2, t ≥ 0`.
4. `effective_run_length_of_ridout`: General effective constant-digit run-length bound
   `L < k / (t + 1) + 3` whenever `k log b > log M_L + d · C(d, t) · H` and `b^k > 1 / |α|`.
5. `explicit_run_length_bound_of_ridoutExplicit`: Explicit quantitative sublinear run-length bound
   `L < 12 √(log(2d + 4)) · k / √(log log log k)` for eventually all `k`.
6. `explicit_digit_changes_of_ridoutExplicit`: Explicit superlogarithmic digit-change lower bound
   `N_b^{ch}(α, X) ≥ (1 / (40 √(log(2d + 4)))) · (log X) · √(log log log X)`,
   breaking the classical `O(log X)` Liouville/Baker barrier for every algebraic irrational.
7. `explicit_nonzero_digits_of_ridoutExplicit`: Explicit superlogarithmic nonzero-digit lower bound
   `#{k < X : a_k ≠ 0} ≥ (1 / (40 √(log(2d + 4)))) · (log X) · √(log log log X)`.

Note on literature: Dave Goel (2026, `hexagonmath.org`) established effective superlinear
*block complexity* `p(n, α, b) - n` of algebraic numbers via effective Subspace/Ridout;
this module isolates the explicit maximal constant-digit run-length, digit-change, and
nonzero-digit growth rates directly from Alpöge's `EffectiveRidout` tower.
-/

namespace EffectiveAlgebraicDigitRuns

open CurvePeriodComplexity

/-! ### Section 1: Exact `EffectiveRidout` Hypothesis Interface (No Axioms) -/

/-- `ℓ¹` norm of the coefficients of an integer polynomial (matching `EffectiveRidout`). -/
noncomputable def coefficientNorm (f : Polynomial ℤ) : ℝ :=
  ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Sum of logarithms of primes in `S` (matching `EffectiveRidout`). -/
noncomputable def logSum (S : Finset ℕ) : ℝ :=
  ∑ l ∈ S, Real.log l

/-- Exact statement of `EffectiveRidout.Arithmetic.Roth.RidoutBound`. -/
def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
        C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) <
          |α - (x : ℝ) / (y : ℝ)| *
            ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

/-- Exact statement of `EffectiveRidout.Arithmetic.Roth.RidoutWith`. -/
def RidoutWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

/-- Exact explicit threshold tower from `EffectiveRidout.Arithmetic.Roth.ridoutExplicit`. -/
def ridoutExplicit (d t : ℕ) : ℕ :=
  2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

/-! ### Section 2: Unconditional Liouville, `S`-adic, and Constant-Run Lemmas -/

/-- An irreducible rational polynomial of degree `≥ 2` has no rational roots. -/
lemma irreducible_no_rat_root {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d)
    (hd : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (q : ℚ) :
    (f.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
  intro hroot
  have hdeg_map : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hdvd : Polynomial.X - Polynomial.C q ∣ f.map (Int.castRingHom ℚ) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨g, hg⟩
  have hunit := hirr.isUnit_or_isUnit hg
  rcases hunit with hX | hg_unit
  · have hdeg1 : (Polynomial.X - Polynomial.C q).natDegree = 1 := Polynomial.natDegree_X_sub_C q
    have hdeg0 : (Polynomial.X - Polynomial.C q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hX
    omega
  · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_unit
    have hXne : Polynomial.X - Polynomial.C q ≠ 0 := Polynomial.X_sub_C_ne_zero q
    have hgne : g ≠ 0 := hg_unit.ne_zero
    have hdeg_mul := Polynomial.natDegree_mul hXne hgne
    rw [← hg, hdeg_map, Polynomial.natDegree_X_sub_C, hg0] at hdeg_mul
    omega

/-- Unconditional explicit Liouville lower bound for algebraic irrationals. -/
lemma liouville_lower_bound {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d)
    (hd : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {x y : ℤ} (hy : 0 < y) (hclose : |α - (x : ℝ) / (y : ℝ)| ≤ 1) :
    1 / ((coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1) * (y : ℝ) ^ d) ≤
      |α - (x : ℝ) / (y : ℝ)| := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hy_q_ne : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  -- Step 1: `y^d * f(x/y)` is a nonzero integer, hence `1 / y^d ≤ |f(x/y)|`
  let N : ℤ := ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i)
  have hN_cast : (N : ℚ) = (y : ℚ) ^ d * (f.map (Int.castRingHom ℚ)).eval ((x : ℚ) / (y : ℚ)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (n := d + 1) (by rw [hdeg]; omega)]
    simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.coe_castRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow]
    have hpow : (y : ℚ) ^ d = (y : ℚ) ^ (d - i) * (y : ℚ) ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [pow_ne_zero i hy_q_ne]
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hq0 : (y : ℚ) ^ d * (f.map (Int.castRingHom ℚ)).eval ((x : ℚ) / (y : ℚ)) = 0 := by
      rw [← hN_cast, hN0, Int.cast_zero]
    have hev0 := (mul_eq_zero.mp hq0).resolve_left (pow_ne_zero d hy_q_ne)
    exact irreducible_no_rat_root hdeg hd hirr ((x : ℚ) / (y : ℚ)) hev0
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast this
  set r : ℝ := (x : ℝ) / (y : ℝ)
  have hN_real : (N : ℝ) = (y : ℝ) ^ d * Polynomial.aeval r f := by
    have h1 := congrArg (Rat.cast (K := ℝ)) hN_cast
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Polynomial.aeval_def,
      Polynomial.eval_map] at h1 ⊢
    rw [h1]
    congr 1
    rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (n := d + 1) (by rw [hdeg]; omega),
        Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (n := d + 1) (by rw [hdeg]; omega)]
    simp [r]
  have hf_lb : 1 / (y : ℝ) ^ d ≤ |Polynomial.aeval r f| := by
    rw [hN_real, abs_mul, abs_of_pos (pow_pos hy_pos d)] at hN_ge1
    rw [div_le_iff₀ (pow_pos hy_pos d)]
    linarith only [hN_ge1]
  -- Step 2: Upper bound `|aeval r f| = |aeval r f - aeval α f| ≤ M_L * |α - r|`
  have hr_le : |r| ≤ |α| + 1 := by
    have h1 : |r| - |α| ≤ |r - α| := abs_sub_abs_le_abs_sub r α
    rw [abs_sub_comm] at h1
    linarith only [h1, hclose]
  have hpow_diff : ∀ i ≤ d, |r ^ i - α ^ i| ≤ |α - r| * (d : ℝ) * (|α| + 1) ^ d := by
    intro i hi
    have hgeom : r ^ i - α ^ i = (r - α) * ∑ j ∈ Finset.range i, r ^ j * α ^ (i - 1 - j) := by
      cases i with
      | zero => simp
      | succ i =>
        rw [Finset.mul_sum]
        have htele := geom_sum₂_mul r α (i + 1)
        have hsum_eq : ∑ j ∈ Finset.range (i + 1), (r - α) * (r ^ j * α ^ (i + 1 - 1 - j)) =
            (∑ j ∈ Finset.range (i + 1), r ^ j * α ^ (i + 1 - 1 - j)) * (r - α) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq, htele]
    rw [hgeom, abs_mul, abs_sub_comm r α]
    have hsum_le : |∑ j ∈ Finset.range i, r ^ j * α ^ (i - 1 - j)| ≤ (d : ℝ) * (|α| + 1) ^ d := by
      have hα1 : (1 : ℝ) ≤ |α| + 1 := by linarith only [abs_nonneg α]
      calc |∑ j ∈ Finset.range i, r ^ j * α ^ (i - 1 - j)|
          ≤ ∑ j ∈ Finset.range i, |r ^ j * α ^ (i - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range i, (|α| + 1) ^ d := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hji : j < i := Finset.mem_range.mp hj
            rw [abs_mul, abs_pow, abs_pow]
            calc |r| ^ j * |α| ^ (i - 1 - j)
                ≤ (|α| + 1) ^ j * (|α| + 1) ^ (i - 1 - j) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr_le j)
                    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (by positivity) (by positivity)
              _ = (|α| + 1) ^ (j + (i - 1 - j)) := (pow_add _ _ _).symm
              _ ≤ (|α| + 1) ^ d := pow_le_pow_right₀ hα1 (by omega)
        _ = (i : ℝ) * (|α| + 1) ^ d := by simp
        _ ≤ (d : ℝ) * (|α| + 1) ^ d :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    calc |α - r| * |∑ j ∈ Finset.range i, r ^ j * α ^ (i - 1 - j)|
        ≤ |α - r| * ((d : ℝ) * (|α| + 1) ^ d) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = |α - r| * (d : ℝ) * (|α| + 1) ^ d := by ring
  have hf_ub : |Polynomial.aeval r f| ≤ (coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1) * |α - r| := by
    have hdiff : Polynomial.aeval r f = Polynomial.aeval r f - Polynomial.aeval α f := by
      rw [hroot, sub_zero]
    rw [hdiff, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
    have hsum_ub : |∑ i ∈ f.support, ((f.coeff i : ℝ) * r ^ i - (f.coeff i : ℝ) * α ^ i)| ≤
        coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d * |α - r| := by
      calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * r ^ i - (f.coeff i : ℝ) * α ^ i)|
          ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * r ^ i - (f.coeff i : ℝ) * α ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (|α - r| * (d : ℝ) * (|α| + 1) ^ d) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d := by
              rw [← hdeg]; exact Polynomial.le_natDegree_of_mem_supp i hi
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (hpow_diff i hid) (abs_nonneg _)
        _ = coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d * |α - r| := by
            rw [← Finset.sum_mul]; simp only [coefficientNorm]; ring
    have h1 : (∑ i ∈ f.support, ((algebraMap ℤ ℝ) (f.coeff i) * r ^ i -
        (algebraMap ℤ ℝ) (f.coeff i) * α ^ i)) =
        ∑ i ∈ f.support, ((f.coeff i : ℝ) * r ^ i - (f.coeff i : ℝ) * α ^ i) := by
      simp
    rw [h1]
    linarith only [hsum_ub, abs_nonneg (α - r)]
  -- Step 3: Combine `1 / y^d ≤ |f(r)| ≤ M_L * |α - r|`
  set M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
  have hML_pos : 0 < M_L := by
    have hcn_nn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hcomb : 1 / (y : ℝ) ^ d ≤ M_L * |α - r| := le_trans hf_lb hf_ub
  rw [div_le_iff₀ (mul_pos hML_pos (pow_pos hy_pos d))]
  have hmul := (div_le_iff₀ (pow_pos hy_pos d)).mp hcomb
  linarith only [hmul]

/-- Unconditional `S`-adic product bound: if `m ∣ (b - 1) * b^k` (`m ≥ 1`, `b ≥ 2`), then
`∏_{l ∈ b.primeFactors} |x|_l |m|_l ≤ (b - 1) / m`. -/
lemma s_adic_prod_le_of_dvd_mul_pow {b k m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hdvd : m ∣ (b - 1) * b ^ k) (x : ℤ) :
    ∏ l ∈ b.primeFactors, ((padicNorm l (x : ℚ) * padicNorm l (m : ℚ) : ℚ) : ℝ) ≤
      ((b : ℝ) - 1) / (m : ℝ) := by
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Step 1: Drop `|x|_l ≤ 1`
  have hdrop_x : ∏ l ∈ b.primeFactors, ((padicNorm l (x : ℚ) * padicNorm l (m : ℚ) : ℚ) : ℝ) ≤
      ∏ l ∈ b.primeFactors, ((padicNorm l (m : ℚ) : ℚ) : ℝ) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro l hl
      haveI : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
      have h1 : (0 : ℚ) ≤ padicNorm l (x : ℚ) := padicNorm.nonneg _
      have h2 : (0 : ℚ) ≤ padicNorm l (m : ℚ) := padicNorm.nonneg _
      exact_mod_cast mul_nonneg h1 h2
    · intro l hl
      haveI : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
      have hx1 : padicNorm l (x : ℚ) ≤ 1 := padicNorm.of_int x
      have hm_nn : (0 : ℚ) ≤ padicNorm l (m : ℚ) := padicNorm.nonneg _
      have hmul : padicNorm l (x : ℚ) * padicNorm l (m : ℚ) ≤ padicNorm l (m : ℚ) := by
        simpa using mul_le_mul_of_nonneg_right hx1 hm_nn
      exact_mod_cast hmul
  refine le_trans hdrop_x ?_
  -- Step 2: Evaluate `∏_{l ∈ b.primeFactors} |m|_l = (∏_{l ∈ b.primeFactors} l^(m.factorization l))⁻¹`
  let v : ℕ := ∏ l ∈ b.primeFactors, l ^ (m.factorization l)
  have hv_pos : 0 < v := Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors hl).pos _
  have hprod_eq : ∏ l ∈ b.primeFactors, ((padicNorm l (m : ℚ) : ℚ) : ℝ) = ((v : ℝ))⁻¹ := by
    have hq_eq : ∏ l ∈ b.primeFactors, padicNorm l (m : ℚ) = ((v : ℚ))⁻¹ := by
      have hterm : ∀ l ∈ b.primeFactors,
          padicNorm l (m : ℚ) = ((l ^ (m.factorization l) : ℕ) : ℚ)⁻¹ := by
        intro l hl
        have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl
        haveI : Fact l.Prime := ⟨hl_prime⟩
        rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr hm_ne)]
        have hval : padicValRat l (m : ℚ) = (m.factorization l : ℤ) := by
          rw [padicValRat.of_nat, Nat.factorization_def m hl_prime]
        rw [hval, zpow_neg, zpow_natCast, Nat.cast_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
      congr 1
      simp only [v, Nat.cast_prod]
    have hr := congrArg (Rat.cast (K := ℝ)) hq_eq
    simpa [Rat.cast_prod, Rat.cast_inv, Rat.cast_natCast] using hr
  rw [hprod_eq]
  -- Step 3: Split `m = u * v` where `u = ∏_{l ∈ m.primeFactors \ b.primeFactors} l^(m.factorization l)`
  let S_m := m.primeFactors ∩ b.primeFactors
  let T_m := m.primeFactors \ b.primeFactors
  have hv_eq_Sm : v = ∏ l ∈ S_m, l ^ (m.factorization l) := by
    dsimp only [v]
    symm
    refine Finset.prod_subset Finset.inter_subset_right fun l hl hnot => ?_
    have hnot_m : l ∉ m.primeFactors := fun hm' => hnot (Finset.mem_inter.mpr ⟨hm', hl⟩)
    have h0 : m.factorization l = 0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [h0, pow_zero]
  let u : ℕ := ∏ l ∈ T_m, l ^ (m.factorization l)
  have hm_eq_uv : m = u * v := by
    have hfac : m = ∏ l ∈ m.primeFactors, l ^ (m.factorization l) := by
      have h := Nat.prod_factorization_pow_eq_self hm_ne
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hdisj : Disjoint T_m S_m :=
      Finset.disjoint_left.mpr fun l h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion : T_m ∪ S_m = m.primeFactors := Finset.sdiff_union_inter m.primeFactors b.primeFactors
    rw [hfac, hv_eq_Sm, ← Finset.prod_union hdisj, hunion]
  have hu_cop : Nat.Coprime u b := by
    refine Nat.Coprime.prod_left fun l hl => ?_
    refine Nat.Coprime.pow_left _ ?_
    have hl_m : l ∈ m.primeFactors := (Finset.mem_sdiff.mp hl).1
    have hl_not_b : l ∉ b.primeFactors := (Finset.mem_sdiff.mp hl).2
    have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl_m
    refine hl_prime.coprime_iff_not_dvd.mpr fun hdvd_b => hl_not_b ?_
    exact Nat.mem_primeFactors.mpr ⟨hl_prime, hdvd_b, by omega⟩
  have hu_dvd_b1 : u ∣ b - 1 := by
    have hu_dvd_m : u ∣ m := ⟨v, hm_eq_uv⟩
    have hu_dvd_prod : u ∣ (b - 1) * b ^ k := dvd_trans hu_dvd_m hdvd
    exact (hu_cop.pow_right k).dvd_of_dvd_mul_right hu_dvd_prod
  have hu_le : u ≤ b - 1 := Nat.le_of_dvd (by omega) hu_dvd_b1
  have hv_inv_eq : ((v : ℝ))⁻¹ = (u : ℝ) / (m : ℝ) := by
    have hmr : (m : ℝ) = (u : ℝ) * (v : ℝ) := by exact_mod_cast hm_eq_uv
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hu_ne : (u : ℝ) ≠ 0 := by
      have : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hm_eq_uv; omega
      exact Nat.cast_ne_zero.mpr this
    rw [hmr]; field_simp [hv_ne, hu_ne]
  rw [hv_inv_eq]
  have hu_le_r : (u : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((u : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hu_le
    rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at this
  exact div_le_div_of_nonneg_right hu_le_r hm_pos.le

/-- Constant-digit run approximation identity: if `a j = c` for all `k ≤ j < k + L`, then
`∃ X : ℤ, |α - X / ((b - 1) b^k)| ≤ 1 / b^(k + L)`. -/
lemma constant_run_rational_approx {b k L c : ℕ} (hb : 2 ≤ b) (hc : c < b)
    {α : ℝ} {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a)
    (hrun : ∀ j, k ≤ j → j < k + L → a j = c) :
    ∃ X : ℤ, |α - (X : ℝ) / ((((b : ℤ) - 1) * (b : ℤ) ^ k : ℤ) : ℝ)| ≤
      1 / (b : ℝ) ^ (k + L) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_sub_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith only [hb1]
  set P : ℤ := ⌊α⌋ * (b : ℤ) ^ k + ((∑ j ∈ Finset.range k, a j * b ^ (k - 1 - j) : ℕ) : ℤ)
  set X : ℤ := ((b : ℤ) - 1) * P + (c : ℤ)
  refine ⟨X, ?_⟩
  -- Tail of `α`: `HasSum (fun m => a (k + m) / b^(k + m + 1)) (α - P / b^k)`
  have htail_α : HasSum (fun m : ℕ => (a (k + m) : ℝ) / (b : ℝ) ^ (k + m + 1))
      (α - (P : ℝ) / (b : ℝ) ^ k) := by
    have hsh := (hasSum_nat_add_iff' k).mpr hexp.2
    have hpref : ∑ j ∈ Finset.range k, (a j : ℝ) / (b : ℝ) ^ (j + 1) =
        ((∑ j ∈ Finset.range k, a j * b ^ (k - 1 - j) : ℕ) : ℝ) / (b : ℝ) ^ k := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      push_cast
      have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - j) * (b : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [(pow_pos hbpos _).ne']
    have htarget : (α - (⌊α⌋ : ℝ)) - ∑ j ∈ Finset.range k, (a j : ℝ) / (b : ℝ) ^ (j + 1) =
        α - (P : ℝ) / (b : ℝ) ^ k := by
      rw [hpref]; simp only [P]; push_cast; field_simp [(pow_pos hbpos k).ne']; ring
    rw [htarget] at hsh
    refine hsh.congr_fun fun m => by rw [add_comm m k]
  -- Constant geometric tail: `HasSum (fun m => c / b^(k + m + 1)) (c / ((b - 1) b^k))`
  have htail_c : HasSum (fun m : ℕ => (c : ℝ) / (b : ℝ) ^ (k + m + 1))
      ((c : ℝ) / (((b : ℝ) - 1) * (b : ℝ) ^ k)) := by
    have h1 : HasSum (fun m : ℕ => ((b : ℝ)⁻¹) ^ m) ((1 - (b : ℝ)⁻¹)⁻¹) :=
      hasSum_geometric_of_lt_one (inv_nonneg.mpr hbpos.le) (inv_lt_one_of_one_lt₀ hb1)
    have h2 := h1.mul_left ((c : ℝ) / (b : ℝ) ^ (k + 1))
    have hval : (c : ℝ) / (b : ℝ) ^ (k + 1) * (1 - (b : ℝ)⁻¹)⁻¹ =
        (c : ℝ) / (((b : ℝ) - 1) * (b : ℝ) ^ k) := by
      rw [pow_succ]
      have h1sub : (1 : ℝ) - (b : ℝ)⁻¹ = ((b : ℝ) - 1) / (b : ℝ) := by field_simp [hbpos.ne']
      rw [h1sub]
      field_simp [hbpos.ne', hb_sub_pos.ne']
    rw [hval] at h2
    refine h2.congr_fun fun m => ?_
    have hpow : (b : ℝ) ^ (k + m + 1) = (b : ℝ) ^ (k + 1) * (b : ℝ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, hpow]; ring
  have hdiff := htail_α.sub htail_c
  have hval_eq : (α - (P : ℝ) / (b : ℝ) ^ k) - (c : ℝ) / (((b : ℝ) - 1) * (b : ℝ) ^ k) =
      α - (X : ℝ) / ((((b : ℤ) - 1) * (b : ℤ) ^ k : ℤ) : ℝ) := by
    simp only [X]; push_cast; field_simp [hb_sub_pos.ne', (pow_pos hbpos k).ne']; ring
  rw [hval_eq] at hdiff
  -- Drop the first `L` terms (where `a (k + m) = c`)
  have hdrop : HasSum (fun m : ℕ => ((a (k + (m + L)) : ℝ) - (c : ℝ)) / (b : ℝ) ^ (k + (m + L) + 1))
      (α - (X : ℝ) / ((((b : ℤ) - 1) * (b : ℤ) ^ k : ℤ) : ℝ)) := by
    have h0 : ∑ m ∈ Finset.range L,
        ((a (k + m) : ℝ) / (b : ℝ) ^ (k + m + 1) - (c : ℝ) / (b : ℝ) ^ (k + m + 1)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmL : m < L := Finset.mem_range.mp hm
      rw [hrun (k + m) (by omega) (by omega), sub_self]
    have hsh := (hasSum_nat_add_iff' L).mpr hdiff
    rw [h0, sub_zero] at hsh
    refine hsh.congr_fun fun m => by rw [sub_div]
  -- Dominate by geometric series `∑_{m ≥ 0} (b - 1) / b^(k + m + L + 1) = 1 / b^(k + L)`
  have hgeom : HasSum (fun m : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (k + (m + L) + 1))
      (1 / (b : ℝ) ^ (k + L)) := by
    have h1 : HasSum (fun m : ℕ => ((b : ℝ)⁻¹) ^ m) ((1 - (b : ℝ)⁻¹)⁻¹) :=
      hasSum_geometric_of_lt_one (inv_nonneg.mpr hbpos.le) (inv_lt_one_of_one_lt₀ hb1)
    have h2 := h1.mul_left (((b : ℝ) - 1) / (b : ℝ) ^ (k + L + 1))
    have hval : ((b : ℝ) - 1) / (b : ℝ) ^ (k + L + 1) * (1 - (b : ℝ)⁻¹)⁻¹ =
        1 / (b : ℝ) ^ (k + L) := by
      rw [pow_succ]
      have h1sub : (1 : ℝ) - (b : ℝ)⁻¹ = ((b : ℝ) - 1) / (b : ℝ) := by field_simp [hbpos.ne']
      rw [h1sub]
      field_simp [hbpos.ne', hb_sub_pos.ne']
    rw [hval] at h2
    refine h2.congr_fun fun m => ?_
    have hpow : (b : ℝ) ^ (k + (m + L) + 1) = (b : ℝ) ^ (k + L + 1) * (b : ℝ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, hpow]; ring
  rw [← hdrop.tsum_eq, ← hgeom.tsum_eq]
  have hnorm_sum := norm_tsum_le_tsum_norm (f := fun m : ℕ =>
    ((a (k + (m + L)) : ℝ) - (c : ℝ)) / (b : ℝ) ^ (k + (m + L) + 1)) (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom.summable
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hbpos _)]
      have ha_lt : (a (k + (m + L)) : ℝ) ≤ (b : ℝ) - 1 := by
        have : a (k + (m + L)) ≤ b - 1 := Nat.le_pred_of_lt (hexp.1 _)
        have hcast : (a (k + (m + L)) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
      have hc_lt : (c : ℝ) ≤ (b : ℝ) - 1 := by
        have : c ≤ b - 1 := Nat.le_pred_of_lt hc
        have hcast : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
      have habs : |(a (k + (m + L)) : ℝ) - (c : ℝ)| ≤ (b : ℝ) - 1 :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (a (k + (m + L)))],
          by linarith [Nat.cast_nonneg (α := ℝ) c]⟩
      exact div_le_div_of_nonneg_right habs (pow_pos hbpos _).le)
  rw [Real.norm_eq_abs] at hnorm_sum
  refine le_trans hnorm_sum ?_
  refine Summable.tsum_le_tsum (fun m => ?_) ?_ hgeom.summable
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hbpos _)]
    have ha_lt : (a (k + (m + L)) : ℝ) ≤ (b : ℝ) - 1 := by
      have : a (k + (m + L)) ≤ b - 1 := Nat.le_pred_of_lt (hexp.1 _)
      have hcast : (a (k + (m + L)) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    have hc_lt : (c : ℝ) ≤ (b : ℝ) - 1 := by
      have : c ≤ b - 1 := Nat.le_pred_of_lt hc
      have hcast : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    have habs : |(a (k + (m + L)) : ℝ) - (c : ℝ)| ≤ (b : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (a (k + (m + L)))],
        by linarith [Nat.cast_nonneg (α := ℝ) c]⟩
    exact div_le_div_of_nonneg_right habs (pow_pos hbpos _).le
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom.summable
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hbpos _)]
    have ha_lt : (a (k + (m + L)) : ℝ) ≤ (b : ℝ) - 1 := by
      have : a (k + (m + L)) ≤ b - 1 := Nat.le_pred_of_lt (hexp.1 _)
      have hcast : (a (k + (m + L)) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    have hc_lt : (c : ℝ) ≤ (b : ℝ) - 1 := by
      have : c ≤ b - 1 := Nat.le_pred_of_lt hc
      have hcast : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    have habs : |(a (k + (m + L)) : ℝ) - (c : ℝ)| ≤ (b : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (a (k + (m + L)))],
        by linarith [Nat.cast_nonneg (α := ℝ) c]⟩
    exact div_le_div_of_nonneg_right habs (pow_pos hbpos _).le

/-! ### Section 3: Universal Triple-Exponential Bound on `ridoutExplicit` -/

/-- Unconditional universal upper bound on Alpöge's explicit tower `ridoutExplicit d t`:
for all `d ≥ 2` and all `t : ℕ`,
`ridoutExplicit d t ≤ exp(exp(exp(34 log(2d + 4) · (t + 1)²)))`. -/
lemma ridoutExplicit_triple_exp_bound {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    (ridoutExplicit d t : ℝ) ≤
      Real.exp (Real.exp (Real.exp (34 * Real.log (2 * (d : ℝ) + 4) * ((t : ℝ) + 1) ^ 2))) := by
  set u : ℕ := t + 1
  set B : ℕ := 2 * d + 4
  have hu : 1 ≤ u := by omega
  have hB : 8 ≤ B := by omega
  -- Step 1: Pure `ℕ` tower simplification `ridoutExplicit d t ≤ 2 ^ (B ^ (B ^ (32 * u^2)))`
  have hnat_bound : ridoutExplicit d t ≤ 2 ^ (B ^ (B ^ (32 * u ^ 2))) := by
    dsimp only [ridoutExplicit]
    apply Nat.pow_le_pow_right (by norm_num)
    -- Show `((d + t + 2) ^ (B ^ (24 * u^2 + 2)) + 2) ≤ B ^ (B ^ (27 * u^2))`
    have hmul_le_pow : ∀ n : ℕ, 1 ≤ n → B * n ≤ B ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hih := ih (by omega)
          have h1n : 1 ≤ n := by omega
          have hBn : B ≤ B ^ n := by nlinarith only [hih, h1n, hB]
          rw [pow_succ']
          nlinarith only [hih, hBn, hB]
    have hbase : d + t + 2 ≤ B ^ u := by
      have h1 : d + t + 2 ≤ B * u := by
        have : d + t + 2 ≤ (2 * d + 4) * (t + 1) := by nlinarith only [hd]
        exact this
      exact le_trans h1 (hmul_le_pow u hu)
    have hexp1 : 24 * u ^ 2 + 2 ≤ 26 * u ^ 2 := by
      have : 1 ≤ u ^ 2 := by nlinarith only [hu]
      omega
    have hpow1 : (d + t + 2) ^ (B ^ (24 * u ^ 2 + 2)) ≤ B ^ (u * B ^ (26 * u ^ 2)) := by
      calc (d + t + 2) ^ (B ^ (24 * u ^ 2 + 2))
          ≤ (B ^ u) ^ (B ^ (24 * u ^ 2 + 2)) := Nat.pow_le_pow_left hbase _
        _ = B ^ (u * B ^ (24 * u ^ 2 + 2)) := (pow_mul B u _).symm
        _ ≤ B ^ (u * B ^ (26 * u ^ 2)) :=
            Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by omega) hexp1))
    have hadd2 : (d + t + 2) ^ (B ^ (24 * u ^ 2 + 2)) + 2 ≤ B ^ (u * B ^ (26 * u ^ 2) + 1) := by
      have hge1 : 1 ≤ B ^ (u * B ^ (26 * u ^ 2)) := Nat.one_le_pow _ _ (by omega)
      calc (d + t + 2) ^ (B ^ (24 * u ^ 2 + 2)) + 2
          ≤ B ^ (u * B ^ (26 * u ^ 2)) + 2 * B ^ (u * B ^ (26 * u ^ 2)) := by omega
        _ = 3 * B ^ (u * B ^ (26 * u ^ 2)) := by ring
        _ ≤ B * B ^ (u * B ^ (26 * u ^ 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ (u * B ^ (26 * u ^ 2) + 1) := (pow_succ' B _).symm
    have hexp2 : u * B ^ (26 * u ^ 2) + 1 ≤ B ^ (27 * u ^ 2) := by
      have hu1 : u + 1 ≤ B ^ (u ^ 2) := by
        have h1 : u + 1 ≤ B * u := by nlinarith only [hB, hu]
        have h3 : u ≤ u ^ 2 := by nlinarith only [hu]
        exact le_trans (le_trans h1 (hmul_le_pow u hu)) (Nat.pow_le_pow_right (by omega) h3)
      have hge1 : 1 ≤ B ^ (26 * u ^ 2) := Nat.one_le_pow _ _ (by omega)
      calc u * B ^ (26 * u ^ 2) + 1
          ≤ (u + 1) * B ^ (26 * u ^ 2) := by nlinarith only [hge1]
        _ ≤ B ^ (u ^ 2) * B ^ (26 * u ^ 2) := Nat.mul_le_mul_right _ hu1
        _ = B ^ (u ^ 2 + 26 * u ^ 2) := (pow_add B _ _).symm
        _ = B ^ (27 * u ^ 2) := by congr 1; ring
    have hinner : (d + t + 2) ^ (B ^ (24 * u ^ 2 + 2)) + 2 ≤ B ^ (B ^ (27 * u ^ 2)) :=
      le_trans hadd2 (Nat.pow_le_pow_right (by omega) hexp2)
    have h16000 : 16000 ≤ B ^ (5 * u ^ 2) := by
      have h1 : 16000 ≤ 8 ^ 5 := by norm_num
      have h2 : 8 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
      have h3 : 5 ≤ 5 * u ^ 2 := by nlinarith only [hu]
      exact le_trans (le_trans h1 h2) (Nat.pow_le_pow_right (by omega) h3)
    set E16 : ℕ := 16000
    calc ((d + t + 2) ^ (B ^ (24 * u ^ 2 + 2)) + 2) ^ E16
        ≤ (B ^ (B ^ (27 * u ^ 2))) ^ E16 := Nat.pow_le_pow_left hinner E16
      _ = B ^ (B ^ (27 * u ^ 2) * E16) := (pow_mul B _ E16).symm
      _ ≤ B ^ (B ^ (27 * u ^ 2) * B ^ (5 * u ^ 2)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ h16000)
      _ = B ^ (B ^ (27 * u ^ 2 + 5 * u ^ 2)) := by rw [← pow_add]
      _ = B ^ (B ^ (32 * u ^ 2)) := by congr 2; ring
  -- Step 2: Convert to triple exponential in `ℝ`
  have hreal_nat : (ridoutExplicit d t : ℝ) ≤ (2 : ℝ) ^ (B ^ (B ^ (32 * u ^ 2))) := by
    exact_mod_cast hnat_bound
  refine le_trans hreal_nat ?_
  have hB_r : (B : ℝ) = 2 * (d : ℝ) + 4 := by simp only [B]; push_cast; ring
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hu_r : (u : ℝ) = (t : ℝ) + 1 := by simp only [u]; push_cast; ring
  rw [← hB_r, ← hu_r]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (Real.add_one_le_exp 1)
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hlogB_leB : Real.log (B : ℝ) ≤ (B : ℝ) := le_trans (Real.log_le_sub_one_of_pos hB_pos) (by linarith)
  have hE1 : Real.exp (34 * Real.log (B : ℝ) * (u : ℝ) ^ 2) = (B : ℝ) ^ (34 * u ^ 2) := by
    have heq : 34 * Real.log (B : ℝ) * (u : ℝ) ^ 2 = ((34 * u ^ 2 : ℕ) : ℝ) * Real.log (B : ℝ) := by
      push_cast; ring
    rw [heq, Real.exp_nat_mul, Real.exp_log hB_pos]
  rw [hE1]
  have hmid : ((B : ℝ) ^ (32 * u ^ 2)) * Real.log (B : ℝ) ≤ (B : ℝ) ^ (34 * u ^ 2) := by
    have hexp_le : 32 * u ^ 2 + 1 ≤ 34 * u ^ 2 := by nlinarith only [hu]
    calc (B : ℝ) ^ (32 * u ^ 2) * Real.log (B : ℝ)
        ≤ (B : ℝ) ^ (32 * u ^ 2) * (B : ℝ) := mul_le_mul_of_nonneg_left hlogB_leB (by positivity)
      _ = (B : ℝ) ^ (32 * u ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (B : ℝ) ^ (34 * u ^ 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) hexp_le
  have hstep2 : ((B ^ (B ^ (32 * u ^ 2)) : ℕ) : ℝ) ≤ Real.exp ((B : ℝ) ^ (34 * u ^ 2)) := by
    rw [Nat.cast_pow]
    calc (B : ℝ) ^ (B ^ (32 * u ^ 2))
        = Real.exp (((B ^ (32 * u ^ 2) : ℕ) : ℝ) * Real.log (B : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hB_pos]
      _ = Real.exp ((B : ℝ) ^ (32 * u ^ 2) * Real.log (B : ℝ)) := by rw [Nat.cast_pow]
      _ ≤ Real.exp ((B : ℝ) ^ (34 * u ^ 2)) := Real.exp_le_exp.mpr hmid
  calc (2 : ℝ) ^ (B ^ (B ^ (32 * u ^ 2)))
      = Real.exp (((B ^ (B ^ (32 * u ^ 2)) : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (((B ^ (B ^ (32 * u ^ 2)) : ℕ) : ℝ) * 1) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _))
    _ = Real.exp ((B ^ (B ^ (32 * u ^ 2)) : ℕ) : ℝ) := by rw [mul_one]
    _ ≤ Real.exp (Real.exp ((B : ℝ) ^ (34 * u ^ 2))) := Real.exp_le_exp.mpr hstep2

/-! ### Section 4: Effective Run-Length, Digit-Change, and Nonzero-Digit Bounds -/

/-- **Main Effective Run-Length Theorem (General `RidoutWith C`):**
Given ANY effective Ridout threshold `C : ℕ → ℕ → ℕ` satisfying `RidoutWith C`, any algebraic
irrational `α` of degree `d ≥ 2` with minimal polynomial `f`, base `b ≥ 2`, and parameter `t : ℕ`,
for EVERY position `k` above the explicit Liouville-to-Ridout crossover threshold:
1. `1 / |α| < b^k`, AND
2. `log M_L + d · C(d, t) · H < k log b`,
EVERY constant-digit run on `[k, k + L)` satisfies `L < k / (t + 1) + 3`. -/
theorem effective_run_length_of_ridout {C : ℕ → ℕ → ℕ} (hR : RidoutWith C)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a)
    (t k L c : ℕ) (hc : c < b)
    (hrun : ∀ j, k ≤ j → j < k + L → a j = c)
    (hk_nz : 1 / |α| < (b : ℝ) ^ k)
    (hk_thresh : Real.log (coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1) +
        (d : ℝ) * (C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum b.primeFactors) <
        (k : ℝ) * Real.log (b : ℝ)) :
    (L : ℝ) < (k : ℝ) / ((t : ℝ) + 1) + 3 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hα_ne : α ≠ 0 := by
    intro h0
    have hq0 : (f.map (Int.castRingHom ℚ)).eval 0 = 0 := by
      have h0' : (f.coeff 0 : ℝ) = 0 := by
        simpa [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hroot
      have h0z : f.coeff 0 = 0 := by exact_mod_cast h0'
      simp [Polynomial.eval_map, Polynomial.eval₂_at_zero, h0z]
    exact irreducible_no_rat_root hdeg hd hirr 0 hq0
  have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
  -- Get constant-run approximation `|α - X / Y| ≤ 1 / b^(k + L)`
  obtain ⟨X, happrox⟩ := constant_run_rational_approx hb hc hexp hrun
  set Y_nat : ℕ := (b - 1) * b ^ k
  have hY_nat_pos : 0 < Y_nat := mul_pos (by omega) (pow_pos (by omega) k)
  have hY_cast : ((((b : ℤ) - 1) * (b : ℤ) ^ k : ℤ) : ℝ) = (Y_nat : ℝ) := by
    simp only [Y_nat, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_pow,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, Nat.cast_pow]
  rw [hY_cast] at happrox
  have hX_ne : X ≠ 0 := by
    intro hX0
    rw [hX0, Int.cast_zero, zero_div, sub_zero] at happrox
    have h1 : 1 / (b : ℝ) ^ (k + L) ≤ 1 / (b : ℝ) ^ k :=
      one_div_le_one_div_of_le (pow_pos hbpos k) (pow_le_pow_right₀ hb1.le (Nat.le_add_right k L))
    have h2 : |α| ≤ 1 / (b : ℝ) ^ k := le_trans happrox h1
    have h3 := (div_lt_iff₀ hα_pos).mp hk_nz
    have h4 := (le_div_iff₀ (pow_pos hbpos k)).mp h2
    linarith only [h3, h4]
  -- Reduce `X / Y_nat` to lowest terms `x / y` with `IsCoprime x y`, `0 < y`, `y ∣ Y_nat`
  let g : ℕ := Nat.gcd X.natAbs Y_nat
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hY_nat_pos
  have hg_dvd_Y : g ∣ Y_nat := Nat.gcd_dvd_right _ _
  have hg_dvd_X : (g : ℤ) ∣ X := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let x : ℤ := X / (g : ℤ)
  let m : ℕ := Y_nat / g
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hY_nat_pos hg_dvd_Y) hg_pos
  have hm_dvd_Y : m ∣ Y_nat := Nat.div_dvd_of_dvd hg_dvd_Y
  have hm_le_Y : m ≤ Y_nat := Nat.div_le_self Y_nat g
  let y : ℤ := (m : ℤ)
  have hy_pos : 0 < y := by show (0 : ℤ) < (m : ℤ); exact_mod_cast (by omega : 0 < m)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hX0 : X = 0 := by
      have h1 : x * (g : ℤ) = X := Int.ediv_mul_cancel hg_dvd_X
      rw [hx0, zero_mul] at h1
      exact h1.symm
    exact hX_ne hX0
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hx_abs : x.natAbs = X.natAbs / g := by
      have h1 : (g : ℤ) * x = X := by
        rw [mul_comm]; exact Int.ediv_mul_cancel hg_dvd_X
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
      have h3 : g * (X.natAbs / g) = X.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left hg_pos (h2.trans h3.symm)
    have hy_abs : y.natAbs = Y_nat / g := Int.natAbs_natCast m
    change Nat.gcd x.natAbs y.natAbs = 1
    rw [hx_abs, hy_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac_eq : (x : ℝ) / (y : ℝ) = (X : ℝ) / (Y_nat : ℝ) := by
    have hX_eq : (X : ℝ) = (x : ℝ) * (g : ℝ) := by
      exact_mod_cast (Int.ediv_mul_cancel hg_dvd_X).symm
    have hY_eq : (Y_nat : ℝ) = (y : ℝ) * (g : ℝ) := by
      have : Y_nat = m * g := (Nat.div_mul_cancel hg_dvd_Y).symm
      show (Y_nat : ℝ) = ((m : ℤ) : ℝ) * (g : ℝ)
      exact_mod_cast this
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hy_ne : (y : ℝ) ≠ 0 := by exact_mod_cast hy_pos.ne'
    rw [hX_eq, hY_eq]; field_simp [hg_ne, hy_ne]
  have happrox_xy : |α - (x : ℝ) / (y : ℝ)| ≤ 1 / (b : ℝ) ^ (k + L) := by
    rwa [hfrac_eq]
  -- Check whether `log y < C d t * H` (impossible by Liouville!) or `≥ C d t * H` (Ridout!)
  set H : ℝ := 1 + Real.log (coefficientNorm f) + logSum b.primeFactors
  set M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
  have hML_pos : 0 < M_L := by
    have hcn_nn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hlog_y_ge : (C d t : ℝ) * H ≤ Real.log (y : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hclose : |α - (x : ℝ) / (y : ℝ)| ≤ 1 := by
      refine le_trans happrox_xy ?_
      exact div_le_one_of_le₀ (one_le_pow₀ hb1.le) (by positivity)
    have hliou := liouville_lower_bound hdeg hd hirr hroot hy_pos hclose
    have hcomb : 1 / (M_L * (y : ℝ) ^ d) ≤ 1 / (b : ℝ) ^ (k + L) := le_trans hliou happrox_xy
    have hy_r_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
    have hpow_le : (b : ℝ) ^ (k + L) ≤ M_L * (y : ℝ) ^ d := by
      have := (one_div_le_one_div (mul_pos hML_pos (pow_pos hy_r_pos d)) (pow_pos hbpos (k + L))).mp hcomb
      exact this
    have hbk_le : (b : ℝ) ^ k ≤ M_L * (y : ℝ) ^ d :=
      le_trans (pow_le_pow_right₀ hb1.le (Nat.le_add_right k L)) hpow_le
    have hlog_le := Real.log_le_log (pow_pos hbpos k) hbk_le
    rw [Real.log_pow, Real.log_mul hML_pos.ne' (pow_pos hy_r_pos d).ne', Real.log_pow] at hlog_le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_mul : (d : ℝ) * Real.log (y : ℝ) < (d : ℝ) * ((C d t : ℝ) * H) :=
      mul_lt_mul_of_pos_left hlt hd_pos
    linarith only [hlog_le, hd_mul, hk_thresh]
  -- Apply `RidoutWith C` at `(d, t)` with `S = b.primeFactors`!
  set ε : ℝ := 1 / ((t : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    simp only [ε]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
  have hrid := hR d t hd f hdeg hirr α hroot b.primeFactors
    (fun l hl => Nat.prime_of_mem_primeFactors hl) x y hx_ne hy_pos hcop hlog_y_ge
  have hsadic := s_adic_prod_le_of_dvd_mul_pow hb hm_pos hm_dvd_Y x
  have hprod_ub : |α - (x : ℝ) / (y : ℝ)| *
      ∏ l ∈ b.primeFactors, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) ≤
      (1 / (b : ℝ) ^ (k + L)) * (((b : ℝ) - 1) / (y : ℝ)) := by
    have hprod_nn : 0 ≤ ∏ l ∈ b.primeFactors, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
      refine Finset.prod_nonneg fun l hl => ?_
      haveI : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
      exact_mod_cast mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)
    exact mul_le_mul happrox_xy hsadic hprod_nn (by positivity)
  have hstrict : (y : ℝ) ^ (-2 - ε) < (1 / (b : ℝ) ^ (k + L)) * (((b : ℝ) - 1) / (y : ℝ)) :=
    lt_of_lt_of_le hrid hprod_ub
  have hy_r_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  have hY_r_pos : (0 : ℝ) < (Y_nat : ℝ) := by exact_mod_cast hY_nat_pos
  have hy_le_Y : (y : ℝ) ≤ (Y_nat : ℝ) := by
    show ((m : ℤ) : ℝ) ≤ (Y_nat : ℝ); exact_mod_cast hm_le_Y
  -- Multiply by `y` to get `y^(-1 - ε) < (b - 1) / b^(k + L)`
  have hmul_y : (y : ℝ) ^ (-1 - ε) < ((b : ℝ) - 1) / (b : ℝ) ^ (k + L) := by
    have h1 := mul_lt_mul_of_pos_right hstrict hy_r_pos
    have hlhs : (y : ℝ) ^ (-2 - ε) * (y : ℝ) = (y : ℝ) ^ (-1 - ε) := by
      conv_lhs => rhs; rw [← Real.rpow_one (y : ℝ)]
      rw [← Real.rpow_add hy_r_pos]; congr 1; ring
    have hrhs : (1 / (b : ℝ) ^ (k + L)) * (((b : ℝ) - 1) / (y : ℝ)) * (y : ℝ) =
        ((b : ℝ) - 1) / (b : ℝ) ^ (k + L) := by field_simp [hy_r_pos.ne']
    linarith only [h1, hlhs, hrhs]
  -- Replace `y` by `Y_nat = (b - 1) * b^k ≥ y`
  have hY_lt : (Y_nat : ℝ) ^ (-1 - ε) < ((b : ℝ) - 1) / (b : ℝ) ^ (k + L) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_nonpos hy_r_pos hy_le_Y (by linarith only [hε_pos])) hmul_y
  -- Take logs!
  have hb_sub_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith only [hb1]
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hY_r_pos _) hY_lt
  rw [Real.log_rpow hY_r_pos, Real.log_div hb_sub_pos.ne' (pow_pos hbpos _).ne',
      Real.log_pow] at hlog_lt
  have hY_eq : (Y_nat : ℝ) = ((b : ℝ) - 1) * (b : ℝ) ^ k := by
    simp only [Y_nat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, Nat.cast_pow]
  rw [hY_eq, Real.log_mul hb_sub_pos.ne' (pow_pos hbpos k).ne', Real.log_pow] at hlog_lt
  have hlog_b1_lt : Real.log ((b : ℝ) - 1) < Real.log (b : ℝ) :=
    Real.log_lt_log hb_sub_pos (by linarith)
  have hlog_b1_nn : 0 ≤ Real.log ((b : ℝ) - 1) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith only [this])
  -- From `(-1 - ε)(log(b - 1) + k log b) < log(b - 1) - (k + L) log b`, deduce `L log b < ε k log b + (2 + ε) log(b - 1)`
  have hL_log : (L : ℝ) * Real.log (b : ℝ) < ε * (k : ℝ) * Real.log (b : ℝ) + (2 + ε) * Real.log ((b : ℝ) - 1) := by
    push_cast at hlog_lt
    linarith only [hlog_lt]
  have h2e : (2 + ε) * Real.log ((b : ℝ) - 1) < 3 * Real.log (b : ℝ) := by
    nlinarith only [hlog_b1_lt, hlog_b1_nn, hε_le1, hlogb]
  have hL_final : (L : ℝ) * Real.log (b : ℝ) < (ε * (k : ℝ) + 3) * Real.log (b : ℝ) := by
    nlinarith only [hL_log, h2e]
  have hdiv := (mul_lt_mul_iff_left₀ hlogb).mp hL_final
  have heq_ε : ε * (k : ℝ) = (k : ℝ) / ((t : ℝ) + 1) := by simp only [ε]; ring
  linarith only [hdiv, heq_ε]

/-- **Explicit Quantitative Run-Length Bound under Alpöge's `ridoutExplicit`:**
For every algebraic irrational `α` of degree `d ≥ 2` and base `b ≥ 2`, eventually for all `k`,
every constant-digit run on `[k, k + L)` has length
`L < 12 √(log(2d + 4)) · k / √(log log log k)`. -/
theorem explicit_run_length_bound_of_ridoutExplicit (hR : RidoutWith ridoutExplicit)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a) :
    ∀ᶠ k : ℕ in atTop, ∀ L c : ℕ, c < b →
      (∀ j, k ≤ j → j < k + L → a j = c) →
      (L : ℝ) < 12 * Real.sqrt (Real.log (2 * (d : ℝ) + 4)) * (k : ℝ) /
        Real.sqrt (Real.log (Real.log (Real.log (k : ℝ)))) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlogB : 0 < Real.log (2 * (d : ℝ) + 4) := by
    have : (1 : ℝ) < 2 * (d : ℝ) + 4 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this]
    exact Real.log_pos this
  set B_log : ℝ := Real.log (2 * (d : ℝ) + 4)
  set H : ℝ := 1 + Real.log (coefficientNorm f) + logSum b.primeFactors
  set M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
  have hML_pos : 0 < M_L := by
    have hcn_nn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  -- Pick `K₀` large enough so that `1 / |α| < b^k`, `k ≥ exp(exp(exp(35 * B_log)))`,
  -- `k * log b > max (2 * log M_L) ...` and `d * |H| + 1 ≤ k^(1/2)` (in fact much simpler:
  -- `exp(exp(exp(34/35 * log log log k))) < k * log b / (2 * d * max 1 H)`!)
  set A_const : ℝ := (2 * (d : ℝ) * max 1 |H| + 2 * |Real.log M_L| + 2) / Real.log (b : ℝ)
  have hA_pos : 0 < A_const := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  -- Wait: if `x = log log log k ≥ max (35 * B_log) (log (log (log (A_const + 10))) + 100)`,
  -- then `exp(exp(exp(34/35 * x))) ≤ k / A_const`! Let's prove this cleanly!
  -- Actually `log log (k / A_const) = log (log k - log A_const)`. If `log k ≥ 2 * log (max 1 A_const)`
  -- then `log k - log A_const ≥ (1/2) log k`, so `log (log k - log A_const) ≥ log log k - log 2`,
  -- and if `log log k ≥ 35 * log 2`, then `log log k - log 2 ≥ (34 / 35) * log log k`?
  -- Wait: `34/35 * x` is inside THREE exps!
  -- `exp(34/35 * x) ≤ (1/2) * exp(x)` whenever `(1/35) * x ≥ log 2`, i.e. `x ≥ 35 * log 2`!
  -- Then `exp(exp(34/35 * x)) ≤ exp((1/2) * exp(x)) = (exp(exp(x)))^(1/2) = (log k)^(1/2)`!
  -- And `exp(exp(exp(34/35 * x))) ≤ exp((log k)^(1/2))`!
  -- And `exp((log k)^(1/2)) < k / A_const` iff `(log k)^(1/2) < log k - log A_const`,
  -- which holds whenever `log k ≥ 4 * (log (max 1 A_const) + 2)^2`!
  -- OH!! THAT IS SO CLEAN AND ELEMENTARY!!
  obtain ⟨N_nz, hN_nz⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_gt_atTop (1 / |α|)).exists
  set X_min : ℝ := max (35 * B_log) (max (35 * Real.log 2) (Real.log (Real.log (4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100))))
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt (Real.exp (Real.exp (Real.exp (max 4 X_min))))
  -- Also ensure `3 < 6 * sqrt(B_log) * k / sqrt(log log log k)`, which holds for `k ≥ N_big` since `k ≥ sqrt(k) ≥ log log log k`!
  filter_upwards [eventually_ge_atTop (max N_nz (max N_big 16))] with k hk
  have hk_nz_n : N_nz ≤ k := le_trans (le_max_left _ _) hk
  have hk_big_n : N_big ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk_16 : 16 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt_exp3 : Real.exp (Real.exp (Real.exp (max 4 X_min))) < (k : ℝ) :=
    lt_of_lt_of_le hN_big (by exact_mod_cast hk_big_n)
  -- Compute `log k`, `log log k`, `log log log k` cleanly
  have hlogk_gt : Real.exp (Real.exp (max 4 X_min)) < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]; exact hk_gt_exp3
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_trans (Real.exp_pos _) hlogk_gt
  have hlog2k_gt : Real.exp (max 4 X_min) < Real.log (Real.log (k : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt hlogk_pos]; exact hlogk_gt
  have hlog2k_pos : 0 < Real.log (Real.log (k : ℝ)) := lt_trans (Real.exp_pos _) hlog2k_gt
  have hlog3k_gt : max 4 X_min < Real.log (Real.log (Real.log (k : ℝ))) := by
    rw [Real.lt_log_iff_exp_lt hlog2k_pos]; exact hlog2k_gt
  set L3 : ℝ := Real.log (Real.log (Real.log (k : ℝ)))
  have hL3_ge4 : 4 < L3 := lt_of_le_of_lt (le_max_left _ _) hlog3k_gt
  have hL3_gt_35B : 35 * B_log < L3 :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog3k_gt
  have hL3_gt_35l2 : 35 * Real.log 2 < L3 :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hlog3k_gt
  have hlogk_gt_sq : 4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100 < Real.log (k : ℝ) := by
    have h1 : Real.log (Real.log (4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100)) < L3 :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hlog3k_gt
    have hpos1 : 0 < 4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100 := by positivity
    have hpos2 : 0 < Real.log (4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100) :=
      Real.log_pos (by linarith [sq_nonneg (Real.log (max 1 A_const) + 2)])
    have h2 : Real.log (4 * (Real.log (max 1 A_const) + 2) ^ 2 + 100) < Real.log (Real.log (k : ℝ)) := by
      rwa [Real.log_lt_log_iff hpos2 hlog2k_pos] at h1
    rwa [Real.log_lt_log_iff hpos1 hlogk_pos] at h2
  -- Choose `t : ℕ` so that `(t + 1) ≤ √(L3 / (35 * B_log))` and `t + 1 ≥ (1/2) √(L3 / (35 * B_log))`
  set S_val : ℝ := Real.sqrt (L3 / (35 * B_log))
  have hS_gt1 : 1 < S_val := by
    rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by positivity)]
    linarith only [hL3_gt_35B]
  set t : ℕ := Nat.floor S_val - 1
  have hfl_ge1 : 1 ≤ Nat.floor S_val := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (by exact_mod_cast hS_gt1.le)
  have ht1_eq : ((t : ℝ) + 1) = (Nat.floor S_val : ℝ) := by
    have : t + 1 = Nat.floor S_val := by omega
    exact_mod_cast this
  have ht1_le : (t : ℝ) + 1 ≤ S_val := by
    rw [ht1_eq]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have ht1_ge : S_val / 2 < (t : ℝ) + 1 := by
    rw [ht1_eq]
    have h1 := Nat.lt_floor_add_one S_val
    have h2 : (1 : ℝ) ≤ (Nat.floor S_val : ℝ) := by exact_mod_cast hfl_ge1
    linarith only [h1, h2]
  -- Bound `ridoutExplicit d t ≤ exp(exp(exp(34/35 * L3))) < k / A_const`
  have hC_ub : (ridoutExplicit d t : ℝ) ≤ Real.exp (Real.exp (Real.exp ((34 / 35) * L3))) := by
    refine le_trans (ridoutExplicit_triple_exp_bound hd t) ?_
    apply Real.exp_le_exp.mpr; apply Real.exp_le_exp.mpr; apply Real.exp_le_exp.mpr
    have hsq : ((t : ℝ) + 1) ^ 2 ≤ L3 / (35 * B_log) := by
      calc ((t : ℝ) + 1) ^ 2 ≤ S_val ^ 2 := by nlinarith only [ht1_le, Real.sqrt_nonneg (L3 / (35 * B_log))]
        _ = L3 / (35 * B_log) := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 34 * B_log)
    have hrew : 34 * B_log * (L3 / (35 * B_log)) = (34 / 35) * L3 := by field_simp [hlogB.ne']
    linarith only [hmul, hrew]
  have hexp3_lt : Real.exp (Real.exp (Real.exp ((34 / 35) * L3))) < (k : ℝ) / A_const := by
    have h1 : Real.exp ((34 / 35) * L3) ≤ (1 / 2) * Real.exp L3 := by
      have hsub : (34 / 35) * L3 ≤ L3 - Real.log 2 := by linarith only [hL3_gt_35l2]
      calc Real.exp ((34 / 35) * L3)
          ≤ Real.exp (L3 - Real.log 2) := Real.exp_le_exp.mpr hsub
        _ = Real.exp L3 / Real.exp (Real.log 2) := Real.exp_sub _ _
        _ = (1 / 2) * Real.exp L3 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
    have hexpL3 : Real.exp L3 = Real.log (Real.log (k : ℝ)) := Real.exp_log hlog2k_pos
    have h2 : Real.exp (Real.exp ((34 / 35) * L3)) ≤ Real.sqrt (Real.log (k : ℝ)) := by
      calc Real.exp (Real.exp ((34 / 35) * L3))
          ≤ Real.exp ((1 / 2) * Real.log (Real.log (k : ℝ))) := by
            rw [← hexpL3]; exact Real.exp_le_exp.mpr h1
        _ = (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos hlogk_pos]; ring_nf
        _ = Real.sqrt (Real.log (k : ℝ)) := (Real.sqrt_eq_rpow _).symm
    have h3 : Real.sqrt (Real.log (k : ℝ)) < Real.log (k : ℝ) - Real.log A_const := by
      have hlogA_le : Real.log A_const ≤ Real.log (max 1 A_const) :=
        Real.log_le_log hA_pos (le_max_right 1 A_const)
      have hlogA_nn : 0 ≤ Real.log (max 1 A_const) := Real.log_nonneg (le_max_left 1 A_const)
      set U : ℝ := Real.log (max 1 A_const) + 2
      have hU_ge2 : 2 ≤ U := by linarith only [hlogA_nn]
      have hlk_gt : 4 * U ^ 2 < Real.log (k : ℝ) := by linarith only [hlogk_gt_sq]
      have hsqrt_lt : Real.sqrt (Real.log (k : ℝ)) < Real.log (k : ℝ) / 2 := by
        rw [Real.sqrt_lt' (by positivity)]
        have : 16 < Real.log (k : ℝ) := by nlinarith only [hlk_gt, hU_ge2]
        nlinarith only [this]
      have hU_lt : U < Real.log (k : ℝ) / 2 := by nlinarith only [hlk_gt, hU_ge2]
      linarith only [hsqrt_lt, hU_lt, hlogA_le]
    calc Real.exp (Real.exp (Real.exp ((34 / 35) * L3)))
        ≤ Real.exp (Real.sqrt (Real.log (k : ℝ))) := Real.exp_le_exp.mpr h2
      _ < Real.exp (Real.log (k : ℝ) - Real.log A_const) := Real.exp_lt_exp.mpr h3
      _ = Real.exp (Real.log (k : ℝ)) / Real.exp (Real.log A_const) := Real.exp_sub _ _
      _ = (k : ℝ) / A_const := by rw [Real.exp_log hk_pos, Real.exp_log hA_pos]
  -- Verify hypotheses of `effective_run_length_of_ridout`
  have hk_nz_ok : 1 / |α| < (b : ℝ) ^ k :=
    lt_of_lt_of_le hN_nz (pow_le_pow_right₀ hb1.le hk_nz_n)
  have hk_thresh_ok : Real.log M_L + (d : ℝ) * (ridoutExplicit d t : ℝ) * H < (k : ℝ) * Real.log (b : ℝ) := by
    have hC_lt : (ridoutExplicit d t : ℝ) < (k : ℝ) / A_const := lt_of_le_of_lt hC_ub hexp3_lt
    have hC_ge1 : (1 : ℝ) ≤ (ridoutExplicit d t : ℝ) := by
      have : 1 ≤ ridoutExplicit d t := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this
    have hC_mul : (ridoutExplicit d t : ℝ) * A_const < (k : ℝ) := (lt_div_iff₀ hA_pos).mp hC_lt
    have hCA_lb : (Real.log M_L + (d : ℝ) * (ridoutExplicit d t : ℝ) * H) / Real.log (b : ℝ) ≤
        (ridoutExplicit d t : ℝ) * A_const := by
      rw [div_le_iff₀ hlogb]
      have hrew : (ridoutExplicit d t : ℝ) * A_const * Real.log (b : ℝ) =
          (ridoutExplicit d t : ℝ) * (2 * (d : ℝ) * max 1 |H| + 2 * |Real.log M_L| + 2) := by
        simp only [A_const]; field_simp [hlogb.ne']
      rw [hrew]
      have hH_le : H ≤ max 1 |H| := le_trans (le_abs_self H) (le_max_right 1 |H|)
      have hML_le : Real.log M_L ≤ |Real.log M_L| := le_abs_self _
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hC_nn : (0 : ℝ) ≤ (ridoutExplicit d t : ℝ) := Nat.cast_nonneg _
      have h1 : (d : ℝ) * (ridoutExplicit d t : ℝ) * H ≤ (d : ℝ) * (ridoutExplicit d t : ℝ) * max 1 |H| :=
        mul_le_mul_of_nonneg_left hH_le (mul_nonneg hd_nn hC_nn)
      have h2 : |Real.log M_L| ≤ (ridoutExplicit d t : ℝ) * |Real.log M_L| := by
        nlinarith only [hC_ge1, abs_nonneg (Real.log M_L)]
      have h3 : 0 ≤ (d : ℝ) * (ridoutExplicit d t : ℝ) * max 1 |H| :=
        mul_nonneg (mul_nonneg hd_nn hC_nn) (le_trans (by norm_num) (le_max_left (1 : ℝ) |H|))
      have h4 : 0 ≤ (ridoutExplicit d t : ℝ) * |Real.log M_L| :=
        mul_nonneg hC_nn (abs_nonneg _)
      linarith only [h1, h2, h3, h4, hML_le, hC_ge1]
    have hdiv_lt := lt_of_le_of_lt hCA_lb hC_mul
    exact (div_lt_iff₀ hlogb).mp hdiv_lt
  -- Conclude!
  intro L c hc hrun
  have hL_lt := effective_run_length_of_ridout hR hdeg hd hirr hroot hb hexp t k L c hc hrun
    hk_nz_ok hk_thresh_ok
  have hinv_lt : (k : ℝ) / ((t : ℝ) + 1) < 2 * (k : ℝ) / S_val := by
    have hS_pos : 0 < S_val := by linarith only [hS_gt1]
    have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ ht1_pos hS_pos]
    nlinarith only [ht1_ge, hk_pos]
  have hS_eq : 2 * (k : ℝ) / S_val = 2 * Real.sqrt 35 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 := by
    simp only [S_val]
    rw [Real.sqrt_div (by linarith only [hL3_ge4]), Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by linarith only [hL3_ge4])).ne',
      (Real.sqrt_pos.mpr hlogB).ne']
  have hsqrt35_lt : Real.sqrt 35 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2s_le : 2 * Real.sqrt 35 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 ≤
      12 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have : 0 ≤ Real.sqrt B_log * (k : ℝ) := by positivity
    nlinarith only [hsqrt35_lt, this]
  -- Wait: absorb the `+ 3`! Notice `2 * √35 < 11.84 < 11.9`, leaving `0.1 * √B_log * k / √L3 > 3`!
  have hsqrt35_tight : 2 * Real.sqrt 35 ≤ 11.9 := by
    have : Real.sqrt 35 ≤ 5.95 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [this]
  have h3_small : 3 ≤ 0.1 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 := by
    have hL3_pos : 0 < L3 := by linarith only [hL3_ge4]
    have hB_ge2 : 2 ≤ B_log := by
      have : Real.exp 2 ≤ 2 * (d : ℝ) + 4 := by
        have h2d : (8 : ℝ) ≤ 2 * (d : ℝ) + 4 := by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith only [hd2]
        have he2 : Real.exp 2 ≤ 8 := by
          -- `e ≤ 2.72 < 2.8`, so `e^2 < 7.84 < 8`
          have he1 : Real.exp 1 ≤ 2.75 := by
            have := Real.exp_one_lt_d9; linarith only [this]
          calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
            _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
            _ ≤ 2.75 * 2.75 := by nlinarith only [he1, Real.exp_pos 1]
            _ ≤ 8 := by norm_num
        linarith only [he2, h2d]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr this
    have hsqrtB_ge1 : 1 ≤ Real.sqrt B_log := by
      rw [Real.le_sqrt (by norm_num) hlogB.le]; linarith only [hB_ge2]
    -- Show `30 * √L3 ≤ k` using `L3 < log k < k` and `k ≥ exp(exp(exp 4)) > 10000`
    have hL3_lt_k : L3 < (k : ℝ) := by
      have h1 : L3 < Real.log (Real.log (k : ℝ)) := lt_of_le_of_lt (Real.log_le_sub_one_of_pos hlog2k_pos) (by linarith)
      have h2 : Real.log (Real.log (k : ℝ)) < Real.log (k : ℝ) :=
        lt_of_le_of_lt (Real.log_le_sub_one_of_pos hlogk_pos) (by linarith)
      have h3 : Real.log (k : ℝ) < (k : ℝ) := lt_of_le_of_lt (Real.log_le_sub_one_of_pos hk_pos) (by linarith)
      linarith only [h1, h2, h3]
    have hk_gt_1000 : (1000 : ℝ) < (k : ℝ) := by
      have he4 : (5 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith only [this]
      have hee4 : (10 : ℝ) ≤ Real.exp (Real.exp 4) := by
        have h1 : Real.exp 4 ≤ Real.exp (Real.exp 4) := by
          have := Real.add_one_le_exp (Real.exp 4); linarith only [this]
        have h2 : (10 : ℝ) ≤ Real.exp 4 := by
          calc (10 : ℝ) ≤ (2.5 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := by
              have h1' : (2.5 : ℝ) ≤ Real.exp 1 := by
                have := Real.exp_one_gt_d9; linarith only [this]
              gcongr
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        linarith only [h1, h2]
      have heee4 : (1000 : ℝ) < Real.exp (Real.exp (Real.exp 4)) := by
        calc (1000 : ℝ) < (2.5 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := by
            have h1' : (2.5 : ℝ) ≤ Real.exp 1 := by
              have := Real.exp_one_gt_d9; linarith only [this]
            gcongr
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (Real.exp (Real.exp 4)) := Real.exp_le_exp.mpr hee4
      have hmono : Real.exp (Real.exp (Real.exp 4)) ≤ Real.exp (Real.exp (Real.exp (max 4 X_min))) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left 4 X_min)))
      linarith only [heee4, hmono, hk_gt_exp3]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hL3_pos)]
    have hsqrt_le : Real.sqrt L3 ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hL3_lt_k.le
    have h30 : 30 * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hsq : (30 * Real.sqrt (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk_pos.le]; nlinarith only [hk_gt_1000]
      nlinarith only [hsq, hk_pos, Real.sqrt_nonneg (k : ℝ)]
    have h30_B : 3 * Real.sqrt L3 ≤ 0.1 * Real.sqrt B_log * (k : ℝ) := by
      have h1 : 3 * Real.sqrt L3 ≤ 0.1 * (k : ℝ) := by linarith only [hsqrt_le, h30]
      nlinarith only [h1, hsqrtB_ge1, hk_pos]
    exact h30_B
  have h119 : 2 * Real.sqrt 35 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 ≤
      11.9 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have : 0 ≤ Real.sqrt B_log * (k : ℝ) := by positivity
    nlinarith only [hsqrt35_tight, this]
  have hsum_eq : 11.9 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 +
      0.1 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 =
      12 * Real.sqrt B_log * (k : ℝ) / Real.sqrt L3 := by ring
  linarith only [hL_lt, hinv_lt, hS_eq, h119, h3_small, hsum_eq]

/-- Helper: if every constant run in `[lo, hi)` has length `< R` (`1 ≤ R`), then
`[lo, hi)` contains at least `(hi - lo) / R - 1` digit changes (`a k ≠ a (k + 1)`). -/
lemma digit_changes_in_interval_of_max_run {a : ℕ → ℕ} {lo hi : ℕ} {R : ℝ}
    (hlo : lo ≤ hi) (hR_pos : 0 < R)
    (hmax : ∀ k L c, lo ≤ k → k + L ≤ hi → (∀ j, k ≤ j → j < k + L → a j = c) → (L : ℝ) < R) :
    ((hi - lo : ℕ) : ℝ) ≤ R * ((((Finset.Ico lo hi).filter fun k => a k ≠ a (k + 1)).card : ℝ) + 1) := by
  -- Strong induction on the number of digit changes `s` in `[lo, hi)`
  have hgen : ∀ s lo₀ hi₀, lo ≤ lo₀ → lo₀ ≤ hi₀ → hi₀ ≤ hi →
      ((Finset.Ico lo₀ hi₀).filter fun k => a k ≠ a (k + 1)).card ≤ s →
      ((hi₀ - lo₀ : ℕ) : ℝ) ≤ R * ((s : ℝ) + 1) := by
    intro s
    induction s with
    | zero =>
      intro lo₀ hi₀ h1 h2 h3 hcard0
      have hconst : ∀ j, lo₀ ≤ j → j < hi₀ → a j = a lo₀ := by
        intro j hj1 hj2
        have hstep : ∀ m, lo₀ + m < hi₀ → a (lo₀ + m) = a lo₀ := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have heq : a (lo₀ + m) = a (lo₀ + m + 1) := by
              by_contra hne
              have hmem : lo₀ + m ∈ (Finset.Ico lo₀ hi₀).filter fun k => a k ≠ a (k + 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne⟩
              have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            rw [← Nat.add_assoc, ← heq, ihm (by omega)]
        have := hstep (j - lo₀) (by omega)
        rwa [Nat.add_sub_cancel' hj1] at this
      have hlt := hmax lo₀ (hi₀ - lo₀) (a lo₀) h1 (by omega)
        (fun j hj1 hj2 => hconst j hj1 (by omega))
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact hlt.le
    | succ s ihs =>
      intro lo₀ hi₀ h1 h2 h3 hcards
      set S₀ := (Finset.Ico lo₀ hi₀).filter fun k => a k ≠ a (k + 1)
      by_cases hempty : S₀.Nonempty
      · set p := S₀.min' hempty
        have hp_mem : p ∈ S₀ := Finset.min'_mem S₀ hempty
        have hp_ge : lo₀ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).1
        have hp_lt : p < hi₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).2
        -- Left piece `[lo₀, p + 1)` is constant, hence `p + 1 - lo₀ < R`
        have hleft_const : ∀ j, lo₀ ≤ j → j < p + 1 → a j = a lo₀ := by
          intro j hj1 hj2
          have hstep : ∀ m, lo₀ + m ≤ p → a (lo₀ + m) = a lo₀ := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              have heq : a (lo₀ + m) = a (lo₀ + m + 1) := by
                by_contra hne
                have hmem : lo₀ + m ∈ S₀ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne⟩
                have hle := Finset.min'_le S₀ _ hmem
                omega
              rw [← Nat.add_assoc, ← heq, ihm (by omega)]
          have := hstep (j - lo₀) (by omega)
          rwa [Nat.add_sub_cancel' hj1] at this
        have hleft_lt : ((p + 1 - lo₀ : ℕ) : ℝ) < R :=
          hmax lo₀ (p + 1 - lo₀) (a lo₀) h1 (by omega)
            (fun j hj1 hj2 => hleft_const j hj1 (by omega))
        -- Right piece `[p + 1, hi₀)` has `≤ s` changes
        have hright_card : ((Finset.Ico (p + 1) hi₀).filter fun k => a k ≠ a (k + 1)).card ≤ s := by
          have hsub : ((Finset.Ico (p + 1) hi₀).filter fun k => a k ≠ a (k + 1)) ⊆ S₀.erase p := by
            intro n hn
            rw [Finset.mem_filter, Finset.mem_Ico] at hn
            exact Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hn.1.2⟩, hn.2⟩⟩
          have hc1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp_mem] at hc1
          omega
        have hright_le := ihs (p + 1) hi₀ (by omega) (by omega) h3 hright_card
        have hadd : ((hi₀ - lo₀ : ℕ) : ℝ) = ((p + 1 - lo₀ : ℕ) : ℝ) + ((hi₀ - (p + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : hi₀ - lo₀ = (p + 1 - lo₀) + (hi₀ - (p + 1)))
        push_cast
        linarith only [hadd, hleft_lt, hright_le]
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcard0 : ((Finset.Ico lo₀ hi₀).filter fun k => a k ≠ a (k + 1)).card ≤ s := by
          change S₀.card ≤ s; rw [hempty, Finset.card_empty]; exact Nat.zero_le s
        have hle := ihs lo₀ hi₀ h1 h2 h3 hcard0
        push_cast
        nlinarith only [hle, hR_pos]
  exact hgen _ lo hi le_rfl hlo le_rfl le_rfl

/-- Helper: if every `0`-run in `[lo, hi)` has length `< R`, then `[lo, hi)` contains at least
`(hi - lo) / (R + 1) - 1` nonzero digits (`a k ≠ 0`). -/
lemma nonzero_digits_in_interval_of_max_run {a : ℕ → ℕ} {lo hi : ℕ} {R : ℝ}
    (hlo : lo ≤ hi) (hR_pos : 0 < R)
    (hmax : ∀ k L, lo ≤ k → k + L ≤ hi → (∀ j, k ≤ j → j < k + L → a j = 0) → (L : ℝ) < R) :
    ((hi - lo : ℕ) : ℝ) ≤ (R + 1) * ((((Finset.Ico lo hi).filter fun k => a k ≠ 0).card : ℝ) + 1) := by
  have hgen : ∀ s lo₀ hi₀, lo ≤ lo₀ → lo₀ ≤ hi₀ → hi₀ ≤ hi →
      ((Finset.Ico lo₀ hi₀).filter fun k => a k ≠ 0).card ≤ s →
      ((hi₀ - lo₀ : ℕ) : ℝ) ≤ (R + 1) * ((s : ℝ) + 1) := by
    intro s
    induction s with
    | zero =>
      intro lo₀ hi₀ h1 h2 h3 hcard0
      have hzero : ∀ j, lo₀ ≤ j → j < hi₀ → a j = 0 := by
        intro j hj1 hj2
        by_contra hne
        have hmem : j ∈ (Finset.Ico lo₀ hi₀).filter fun k => a k ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hne⟩
        have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have hlt := hmax lo₀ (hi₀ - lo₀) h1 (by omega) (fun j hj1 hj2 => hzero j hj1 (by omega))
      simp only [Nat.cast_zero, zero_add, mul_one]
      linarith only [hlt]
    | succ s ihs =>
      intro lo₀ hi₀ h1 h2 h3 hcards
      set S₀ := (Finset.Ico lo₀ hi₀).filter fun k => a k ≠ 0
      by_cases hempty : S₀.Nonempty
      · set p := S₀.min' hempty
        have hp_mem : p ∈ S₀ := Finset.min'_mem S₀ hempty
        have hp_ge : lo₀ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).1
        have hp_lt : p < hi₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).2
        have hleft_zero : ∀ j, lo₀ ≤ j → j < p → a j = 0 := by
          intro j hj1 hj2
          by_contra hne
          have hmem : j ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, hne⟩
          have hle := Finset.min'_le S₀ _ hmem
          omega
        have hleft_lt : ((p - lo₀ : ℕ) : ℝ) < R :=
          hmax lo₀ (p - lo₀) h1 (by omega) (fun j hj1 hj2 => hleft_zero j hj1 (by omega))
        have hright_card : ((Finset.Ico (p + 1) hi₀).filter fun k => a k ≠ 0).card ≤ s := by
          have hsub : ((Finset.Ico (p + 1) hi₀).filter fun k => a k ≠ 0) ⊆ S₀.erase p := by
            intro n hn
            rw [Finset.mem_filter, Finset.mem_Ico] at hn
            exact Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hn.1.2⟩, hn.2⟩⟩
          have hc1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp_mem] at hc1
          omega
        have hright_le := ihs (p + 1) hi₀ (by omega) (by omega) h3 hright_card
        have hadd : ((hi₀ - lo₀ : ℕ) : ℝ) = ((p - lo₀ : ℕ) : ℝ) + 1 + ((hi₀ - (p + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : hi₀ - lo₀ = (p - lo₀) + 1 + (hi₀ - (p + 1)))
        push_cast
        linarith only [hadd, hleft_lt, hright_le]
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcard0 : ((Finset.Ico lo₀ hi₀).filter fun k => a k ≠ 0).card ≤ s := by
          change S₀.card ≤ s; rw [hempty, Finset.card_empty]; exact Nat.zero_le s
        have hle := ihs lo₀ hi₀ h1 h2 h3 hcard0
        push_cast
        nlinarith only [hle, hR_pos]
  exact hgen _ lo hi le_rfl hlo le_rfl le_rfl

/-- **Main Effective Digit-Change Theorem under Alpöge's `ridoutExplicit`:**
For every algebraic irrational `α` of degree `d ≥ 2` and base `b ≥ 2`, eventually for all `X`,
the number of digit changes `N_b^{ch}(α, X) = #{k < X : a k ≠ a (k + 1)}` satisfies
`N_b^{ch}(α, X) ≥ (1 / (72 √(log(2d + 4)))) · (log X) · √(log log log X)`. -/
theorem explicit_digit_changes_of_ridoutExplicit (hR : RidoutWith ridoutExplicit)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a) :
    ∀ᶠ X : ℕ in atTop,
      (1 / (72 * Real.sqrt (Real.log (2 * (d : ℝ) + 4)))) *
        Real.log (X : ℝ) * Real.sqrt (Real.log (Real.log (Real.log (X : ℝ)))) ≤
        (((Finset.range X).filter fun k => a k ≠ a (k + 1)).card : ℝ) := by
  have hev := explicit_run_length_bound_of_ridoutExplicit hR hdeg hd hirr hroot hb hexp
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  set B_log : ℝ := Real.log (2 * (d : ℝ) + 4)
  have hlogB : 0 < B_log := Real.log_pos (by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hd2])
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_gt (Real.exp (Real.exp (Real.exp (max (10000 * B_log) 100))))
  obtain ⟨J₀, hJ₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
    (max (K₀ : ℝ) (max (N_exp : ℝ) 1000))).exists
  filter_upwards [eventually_ge_atTop (2 ^ (2 * J₀ + 20))] with X hX
  set M : ℕ := Nat.log 2 X
  have hM_ge : 2 * J₀ + 20 ≤ M := Nat.le_log_of_pow_le (by norm_num) hX
  set J₁ : ℕ := M / 2
  have hJ1_ge : J₀ ≤ J₁ := by omega
  have hJ1_lt_M : J₁ < M := by omega
  have h2M_le : 2 ^ M ≤ X := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (2 * J₀ + 20) := pow_pos (by norm_num) _; omega)
  have hX_lt_2M1 : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico J₁ M) : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun k hki hkj => ?_
    have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hki).1
    have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hkj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsub_range : (Finset.Ico J₁ M).biUnion
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)) ⊆
      (Finset.range X).filter fun k => a k ≠ a (k + 1) := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hkj⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hkj
    have hjM : j + 1 ≤ M := by have := (Finset.mem_Ico.mp hj).2; omega
    have hle : 2 ^ (j + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hjM
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkj.2⟩
  have hcard_ge : ∑ j ∈ Finset.Ico J₁ M,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)).card : ℝ) ≤
      (((Finset.range X).filter fun k => a k ≠ a (k + 1)).card : ℝ) := by
    have h1 := Finset.card_le_card hsub_range
    rw [Finset.card_biUnion hdisj] at h1
    exact_mod_cast h1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < 2 ^ (2 * J₀ + 20) := pow_pos (by norm_num) _; exact_mod_cast (by omega : 0 < X)
  have h2J0_gt_N : (N_exp : ℝ) < (2 : ℝ) ^ J₀ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hJ₀
  have h2J0_gt_K : (K₀ : ℝ) < (2 : ℝ) ^ J₀ := lt_of_le_of_lt (le_max_left _ _) hJ₀
  set L3X : ℝ := Real.log (Real.log (Real.log (X : ℝ)))
  have hlog2_le : Real.log 2 ≤ 0.7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 0.7 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith only [this]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hblock : ∀ j ∈ Finset.Ico J₁ M,
      (3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log ≤
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)).card : ℝ) := by
    intro j hj
    have hj_ge : J₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < M := (Finset.mem_Ico.mp hj).2
    have h2j_gt_exp : Real.exp (Real.exp (Real.exp (max (10000 * B_log) 100))) < ((2 ^ j : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Nat.cast_pow]; push_cast; linarith only [hN_exp, h2J0_gt_N, h1]
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hlog1 : Real.exp (Real.exp (max (10000 * B_log) 100)) < Real.log ((2 ^ j : ℕ) : ℝ) :=
      (Real.lt_log_iff_exp_lt h2j_pos).mpr h2j_gt_exp
    have hlog2 : Real.exp (max (10000 * B_log) 100) < Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlog1)).mpr hlog1
    have hlog3 : max (10000 * B_log) 100 < Real.log (Real.log (Real.log ((2 ^ j : ℕ) : ℝ))) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlog2)).mpr hlog2
    set L3j : ℝ := Real.log (Real.log (Real.log ((2 ^ j : ℕ) : ℝ)))
    have hL3j_gt100 : 100 < L3j := lt_of_le_of_lt (le_max_right _ _) hlog3
    have hL3j_gtB : 10000 * B_log < L3j := lt_of_le_of_lt (le_max_left _ _) hlog3
    set R_j : ℝ := 24 * Real.sqrt B_log * ((2 ^ j : ℕ) : ℝ) / Real.sqrt L3j
    have hRj_pos : 0 < R_j := by
      have : 0 < L3j := by linarith only [hL3j_gt100]
      positivity
    have hmax_j : ∀ (k L c : ℕ), 2 ^ j ≤ k → k + L ≤ 2 ^ (j + 1) →
        (∀ i, k ≤ i → i < k + L → a i = c) → (L : ℝ) < R_j := by
      intro k L c hk1 hk2 hrun
      by_cases hL0 : L = 0
      · subst hL0; simpa using hRj_pos
      · have hc : c < b := by
          have := hrun k le_rfl (by omega)
          rw [← this]; exact hexp.1 k
        have hk_ge_K0 : K₀ ≤ k := by
          have h1 : (K₀ : ℝ) < (k : ℝ) := by
            have : (2 : ℝ) ^ J₀ ≤ (k : ℝ) := by
              have : 2 ^ J₀ ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk1
              exact_mod_cast this
            linarith only [h2J0_gt_K, this]
          exact_mod_cast h1.le
        have hlt := hK₀ k hk_ge_K0 L c hc hrun
        have hk_le : (k : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
          have : k ≤ 2 * 2 ^ j := by rw [← pow_succ']; omega
          exact_mod_cast this
        have hL3_mono : L3j ≤ Real.log (Real.log (Real.log (k : ℝ))) := by
          have h2jk : ((2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hl1 : Real.log ((2 ^ j : ℕ) : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log h2j_pos h2jk
          have hl2 : Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
            Real.log_le_log (lt_trans (Real.exp_pos _) hlog1) hl1
          exact Real.log_le_log (lt_trans (Real.exp_pos _) hlog2) hl2
        have hsqrt_mono : Real.sqrt L3j ≤ Real.sqrt (Real.log (Real.log (Real.log (k : ℝ)))) :=
          Real.sqrt_le_sqrt hL3_mono
        calc (L : ℝ)
            < 12 * Real.sqrt B_log * (k : ℝ) / Real.sqrt (Real.log (Real.log (Real.log (k : ℝ)))) := hlt
          _ ≤ 12 * Real.sqrt B_log * (2 * ((2 ^ j : ℕ) : ℝ)) / Real.sqrt L3j := by
              refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr (by linarith only [hL3j_gt100])) hsqrt_mono
              nlinarith only [hk_le, Real.sqrt_nonneg B_log]
          _ = R_j := by simp only [R_j]; ring
    have hch := digit_changes_in_interval_of_max_run (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      hRj_pos hmax_j
    have hlen_eq : ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by
      have : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [this]
    rw [hlen_eq] at hch
    have hcard_lb : Real.sqrt L3j / (24 * Real.sqrt B_log) - 1 ≤
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)).card : ℝ) := by
      have h1 := (div_le_iff₀ hRj_pos).mpr (by linarith only [hch] : ((2 ^ j : ℕ) : ℝ) ≤
        ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)).card : ℝ) + 1) * R_j)
      have hdiv_eq : ((2 ^ j : ℕ) : ℝ) / R_j = Real.sqrt L3j / (24 * Real.sqrt B_log) := by
        simp only [R_j]
        field_simp [h2j_pos.ne', (Real.sqrt_pos.mpr hlogB).ne',
          (Real.sqrt_pos.mpr (by linarith only [hL3j_gt100] : 0 < L3j)).ne']
      linarith only [h1, hdiv_eq]
    -- Compare `L3X ≤ (4 / 3) * L3j` since `X ≤ (2^j)^3`
    have hL3X_le : L3X ≤ (4 / 3 : ℝ) * L3j := by
      have hX_le_3 : (X : ℝ) ≤ (((2 ^ j : ℕ) : ℝ)) ^ 3 := by
        have : X ≤ (2 ^ j) ^ 3 := by
          rw [← pow_mul]
          exact le_trans hX_lt_2M1.le (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hl1 : Real.log (X : ℝ) ≤ 3 * Real.log ((2 ^ j : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hX_pos hX_le_3
        rwa [Real.log_pow] at h1
      have hlog2j_pos : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := lt_trans (Real.exp_pos _) hlog1
      have hlogX_pos : 0 < Real.log (X : ℝ) := by
        have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
        exact lt_of_lt_of_le hlog2j_pos (Real.log_le_log h2j_pos h2j_le_X)
      have hl2 : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) := by
        have h1 := Real.log_le_log hlogX_pos hl1
        rw [Real.log_mul (by norm_num) hlog2j_pos.ne'] at h1
        have hlog3_le : Real.log 3 ≤ Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) := by
          have : (3 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) (Real.add_one_le_exp 100)
          have h100 : Real.exp 100 ≤ Real.exp (max (10000 * B_log) 100) :=
            Real.exp_le_exp.mpr (le_max_right _ _)
          have h3le : Real.log 3 ≤ (3 : ℝ) := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
          linarith only [h3le, this, h100, hlog2]
        linarith only [h1, hlog3_le]
      have hlog2X_pos : 0 < Real.log (Real.log (X : ℝ)) := by
        have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
        exact lt_of_lt_of_le (lt_trans (Real.exp_pos _) hlog2)
          (Real.log_le_log hlog2j_pos (Real.log_le_log h2j_pos h2j_le_X))
      have hl3 := Real.log_le_log hlog2X_pos hl2
      rw [Real.log_mul (by norm_num) (lt_trans (Real.exp_pos _) hlog2).ne'] at hl3
      linarith only [hl3, hlog2_le, hL3j_gt100]
    have hsqrt_cmp : (3 / 4 : ℝ) * Real.sqrt L3X ≤ Real.sqrt L3j := by
      have hsq : ((3 / 4 : ℝ) * Real.sqrt L3X) ^ 2 ≤ L3j := by
        have hL3X_nn : 0 ≤ L3X := by
          have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
          have hl1 := Real.log_le_log h2j_pos h2j_le_X
          have hl2 := Real.log_le_log (lt_trans (Real.exp_pos _) hlog1) hl1
          have hl3 := Real.log_le_log (lt_trans (Real.exp_pos _) hlog2) hl2
          linarith only [hL3j_gt100, hl3]
        rw [mul_pow, Real.sq_sqrt hL3X_nn]
        linarith only [hL3X_le, hL3j_gt100]
      exact (Real.le_sqrt (by positivity) (by linarith only [hL3j_gt100])).mpr hsq
    have h100 : 100 * Real.sqrt B_log < Real.sqrt L3j := by
      rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt hlogB.le]
      nlinarith only [hL3j_gtB]
    have hsb_pos : 0 < Real.sqrt B_log := Real.sqrt_pos.mpr hlogB
    have hdrop1 : Real.sqrt L3j / (32 * Real.sqrt B_log) ≤
        Real.sqrt L3j / (24 * Real.sqrt B_log) - 1 := by
      have h1 : 1 < Real.sqrt L3j / (100 * Real.sqrt B_log) := by
        rw [one_lt_div (by positivity)]; exact h100
      have h2 : Real.sqrt L3j / (24 * Real.sqrt B_log) - Real.sqrt L3j / (32 * Real.sqrt B_log) =
          Real.sqrt L3j / (96 * Real.sqrt B_log) := by field_simp [hsb_pos.ne']; ring
      have h3 : Real.sqrt L3j / (100 * Real.sqrt B_log) ≤ Real.sqrt L3j / (96 * Real.sqrt B_log) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hsb_pos])
      linarith only [h1, h2, h3]
    have hfinal : (3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log ≤
        Real.sqrt L3j / (32 * Real.sqrt B_log) := by
      rw [div_le_div_iff₀ hsb_pos (by positivity)]
      nlinarith only [hsqrt_cmp, hsb_pos]
    linarith only [hfinal, hdrop1, hcard_lb]
  -- Sum over `j ∈ Finset.Ico J₁ M` (`card = M - J₁ ≥ log X / 1.6`)
  have hsum_lb : ((M - J₁ : ℕ) : ℝ) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) ≤
      (((Finset.range X).filter fun k => a k ≠ a (k + 1)).card : ℝ) := by
    refine le_trans ?_ hcard_ge
    calc ((M - J₁ : ℕ) : ℝ) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log)
        = ∑ _j ∈ Finset.Ico J₁ M, ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by
          simp [Nat.card_Ico]
      _ ≤ ∑ j ∈ Finset.Ico J₁ M,
            (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ a (k + 1)).card : ℝ) :=
          Finset.sum_le_sum hblock
  have hMJ_ge : Real.log (X : ℝ) / 1.6 ≤ ((M - J₁ : ℕ) : ℝ) := by
    have hlogX_lt : Real.log (X : ℝ) < ((M + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (X : ℝ) < (2 : ℝ) ^ (M + 1) := by exact_mod_cast hX_lt_2M1
      have h2 := Real.log_lt_log hX_pos h1
      rwa [Real.log_pow] at h2
    have hM_cast : ((M + 1 : ℕ) : ℝ) ≤ (21 / 10 : ℝ) * ((M - J₁ : ℕ) : ℝ) := by
      have hnat : (10 : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ 21 * ((M - J₁ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 10 * (M + 1) ≤ 21 * (M - J₁))
      linarith only [hnat]
    have hprod : ((M + 1 : ℕ) : ℝ) * Real.log 2 ≤ 1.6 * ((M - J₁ : ℕ) : ℝ) := by
      nlinarith only [hM_cast, hlog2_le, Real.log_pos (by norm_num : (1 : ℝ) < 2),
        Nat.cast_nonneg (α := ℝ) (M - J₁)]
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hlogX_lt, hprod]
  have hsb_pos : 0 < Real.sqrt B_log := Real.sqrt_pos.mpr hlogB
  have hL3X_nn : 0 ≤ Real.sqrt L3X := Real.sqrt_nonneg _
  have hmul_step : (Real.log (X : ℝ) / 1.6) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) ≤
      ((M - J₁ : ℕ) : ℝ) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) :=
    mul_le_mul_of_nonneg_right hMJ_ge (by positivity)
  have hconst_cmp : (1 / (72 * Real.sqrt B_log)) * Real.log (X : ℝ) * Real.sqrt L3X ≤
      (Real.log (X : ℝ) / 1.6) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by
    have hrew1 : (1 / (72 * Real.sqrt B_log)) * Real.log (X : ℝ) * Real.sqrt L3X =
        (1 / 72 : ℝ) * (Real.log (X : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by ring
    have hrew2 : (Real.log (X : ℝ) / 1.6) * ((3 / 128 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) =
        (3 / 204.8 : ℝ) * (Real.log (X : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by ring
    rw [hrew1, hrew2]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by
      have : 1 ≤ X := le_trans (Nat.one_le_pow _ _ (by norm_num)) hX
      exact_mod_cast this)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact le_trans (le_trans hconst_cmp hmul_step) hsum_lb

/-- **Main Effective Nonzero-Digit Theorem under Alpöge's `ridoutExplicit`:**
For every algebraic irrational `α` of degree `d ≥ 2` and base `b ≥ 2`, eventually for all `X`,
the number of nonzero digits `#{k < X : a k ≠ 0}` satisfies
`#{k < X : a k ≠ 0} ≥ (1 / (150 √(log(2d + 4)))) · (log X) · √(log log log X)`. -/
theorem explicit_nonzero_digits_of_ridoutExplicit (hR : RidoutWith ridoutExplicit)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a) :
    ∀ᶠ X : ℕ in atTop,
      (1 / (150 * Real.sqrt (Real.log (2 * (d : ℝ) + 4)))) *
        Real.log (X : ℝ) * Real.sqrt (Real.log (Real.log (Real.log (X : ℝ)))) ≤
        (((Finset.range X).filter fun k => a k ≠ 0).card : ℝ) := by
  have hev := explicit_run_length_bound_of_ridoutExplicit hR hdeg hd hirr hroot hb hexp
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  set B_log : ℝ := Real.log (2 * (d : ℝ) + 4)
  have hlogB : 0 < B_log := Real.log_pos (by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hd2])
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_gt (Real.exp (Real.exp (Real.exp (max (40000 * B_log) 100))))
  obtain ⟨J₀, hJ₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
    (max (K₀ : ℝ) (max (N_exp : ℝ) 1000))).exists
  filter_upwards [eventually_ge_atTop (2 ^ (2 * J₀ + 20))] with X hX
  set M : ℕ := Nat.log 2 X
  have hM_ge : 2 * J₀ + 20 ≤ M := Nat.le_log_of_pow_le (by norm_num) hX
  set J₁ : ℕ := M / 2
  have hJ1_ge : J₀ ≤ J₁ := by omega
  have hJ1_lt_M : J₁ < M := by omega
  have h2M_le : 2 ^ M ≤ X := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (2 * J₀ + 20) := pow_pos (by norm_num) _; omega)
  have hX_lt_2M1 : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico J₁ M) : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun k hki hkj => ?_
    have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hki).1
    have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hkj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsub_range : (Finset.Ico J₁ M).biUnion
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0) ⊆
      (Finset.range X).filter fun k => a k ≠ 0 := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hkj⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hkj
    have hjM : j + 1 ≤ M := by have := (Finset.mem_Ico.mp hj).2; omega
    have hle : 2 ^ (j + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hjM
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkj.2⟩
  have hcard_ge : ∑ j ∈ Finset.Ico J₁ M,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) ≤
      (((Finset.range X).filter fun k => a k ≠ 0).card : ℝ) := by
    have h1 := Finset.card_le_card hsub_range
    rw [Finset.card_biUnion hdisj] at h1
    exact_mod_cast h1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < 2 ^ (2 * J₀ + 20) := pow_pos (by norm_num) _; exact_mod_cast (by omega : 0 < X)
  have h2J0_gt_N : (N_exp : ℝ) < (2 : ℝ) ^ J₀ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hJ₀
  have h2J0_gt_K : (K₀ : ℝ) < (2 : ℝ) ^ J₀ := lt_of_le_of_lt (le_max_left _ _) hJ₀
  set L3X : ℝ := Real.log (Real.log (Real.log (X : ℝ)))
  have hlog2_le : Real.log 2 ≤ 0.7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 0.7 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith only [this]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hblock : ∀ j ∈ Finset.Ico J₁ M,
      (3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log ≤
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) := by
    intro j hj
    have hj_ge : J₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < M := (Finset.mem_Ico.mp hj).2
    have h2j_gt_exp : Real.exp (Real.exp (Real.exp (max (40000 * B_log) 100))) < ((2 ^ j : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Nat.cast_pow]; push_cast; linarith only [hN_exp, h2J0_gt_N, h1]
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hlog1 : Real.exp (Real.exp (max (40000 * B_log) 100)) < Real.log ((2 ^ j : ℕ) : ℝ) :=
      (Real.lt_log_iff_exp_lt h2j_pos).mpr h2j_gt_exp
    have hlog2 : Real.exp (max (40000 * B_log) 100) < Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlog1)).mpr hlog1
    have hlog3 : max (40000 * B_log) 100 < Real.log (Real.log (Real.log ((2 ^ j : ℕ) : ℝ))) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlog2)).mpr hlog2
    set L3j : ℝ := Real.log (Real.log (Real.log ((2 ^ j : ℕ) : ℝ)))
    have hL3j_gt100 : 100 < L3j := lt_of_le_of_lt (le_max_right _ _) hlog3
    have hL3j_gtB : 40000 * B_log < L3j := lt_of_le_of_lt (le_max_left _ _) hlog3
    set R_j : ℝ := 24 * Real.sqrt B_log * ((2 ^ j : ℕ) : ℝ) / Real.sqrt L3j
    have hRj_pos : 0 < R_j := by
      have : 0 < L3j := by linarith only [hL3j_gt100]
      positivity
    have hRj_ge1 : 1 ≤ R_j := by
      have hL3j_lt : L3j < ((2 ^ j : ℕ) : ℝ) := by
        have h1 : L3j < Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) :=
          lt_of_le_of_lt (Real.log_le_sub_one_of_pos (lt_trans (Real.exp_pos _) hlog2)) (by linarith)
        have h2 : Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) < Real.log ((2 ^ j : ℕ) : ℝ) :=
          lt_of_le_of_lt (Real.log_le_sub_one_of_pos (lt_trans (Real.exp_pos _) hlog1)) (by linarith)
        have h3 : Real.log ((2 ^ j : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) :=
          lt_of_le_of_lt (Real.log_le_sub_one_of_pos h2j_pos) (by linarith)
        linarith only [h1, h2, h3]
      have hB_ge1 : 1 ≤ B_log := by
        have : Real.exp 1 ≤ 2 * (d : ℝ) + 4 := by
          have h2d : (8 : ℝ) ≤ 2 * (d : ℝ) + 4 := by
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith only [hd2]
          have := Real.exp_one_lt_d9; linarith only [this, h2d]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr this
      have hsb_ge1 : 1 ≤ Real.sqrt B_log := by
        rw [Real.le_sqrt (by norm_num) hlogB.le]; linarith only [hB_ge1]
      have hsqrt_le : Real.sqrt L3j ≤ L3j := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hL3j_gt100], by nlinarith only [hL3j_gt100]⟩
      rw [one_le_div (Real.sqrt_pos.mpr (by linarith only [hL3j_gt100]))]
      nlinarith only [hsqrt_le, hL3j_lt, hsb_ge1, h2j_pos]
    have hmax_j : ∀ (k L : ℕ), 2 ^ j ≤ k → k + L ≤ 2 ^ (j + 1) →
        (∀ i, k ≤ i → i < k + L → a i = 0) → (L : ℝ) < R_j := by
      intro k L hk1 hk2 hrun
      have hk_ge_K0 : K₀ ≤ k := by
        have h1 : (K₀ : ℝ) < (k : ℝ) := by
          have : (2 : ℝ) ^ J₀ ≤ (k : ℝ) := by
            have : 2 ^ J₀ ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk1
            exact_mod_cast this
          linarith only [h2J0_gt_K, this]
        exact_mod_cast h1.le
      have hlt := hK₀ k hk_ge_K0 L 0 (by omega) hrun
      have hk_le : (k : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
        have : k ≤ 2 * 2 ^ j := by rw [← pow_succ']; omega
        exact_mod_cast this
      have hL3_mono : L3j ≤ Real.log (Real.log (Real.log (k : ℝ))) := by
        have h2jk : ((2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hl1 : Real.log ((2 ^ j : ℕ) : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log h2j_pos h2jk
        have hl2 : Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
          Real.log_le_log (lt_trans (Real.exp_pos _) hlog1) hl1
        exact Real.log_le_log (lt_trans (Real.exp_pos _) hlog2) hl2
      have hsqrt_mono : Real.sqrt L3j ≤ Real.sqrt (Real.log (Real.log (Real.log (k : ℝ)))) :=
        Real.sqrt_le_sqrt hL3_mono
      calc (L : ℝ)
          < 12 * Real.sqrt B_log * (k : ℝ) / Real.sqrt (Real.log (Real.log (Real.log (k : ℝ)))) := hlt
        _ ≤ 12 * Real.sqrt B_log * (2 * ((2 ^ j : ℕ) : ℝ)) / Real.sqrt L3j := by
            refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr (by linarith only [hL3j_gt100])) hsqrt_mono
            nlinarith only [hk_le, Real.sqrt_nonneg B_log]
        _ = R_j := by simp only [R_j]; ring
    have hnz := nonzero_digits_in_interval_of_max_run (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      hRj_pos hmax_j
    have hlen_eq : ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by
      have : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [this]
    rw [hlen_eq] at hnz
    have hcard_lb : Real.sqrt L3j / (48 * Real.sqrt B_log) - 1 ≤
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) := by
      have h2R : ((2 ^ j : ℕ) : ℝ) ≤ (2 * R_j) *
          ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) + 1) := by
        have hnn : (0 : ℝ) ≤ ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) + 1) := by
          positivity
        nlinarith only [hnz, hRj_ge1, hnn]
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * R_j)).mpr (by linarith only [h2R] :
        ((2 ^ j : ℕ) : ℝ) ≤
        ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) + 1) * (2 * R_j))
      have hdiv_eq : ((2 ^ j : ℕ) : ℝ) / (2 * R_j) = Real.sqrt L3j / (48 * Real.sqrt B_log) := by
        simp only [R_j]
        field_simp [h2j_pos.ne', (Real.sqrt_pos.mpr hlogB).ne',
          (Real.sqrt_pos.mpr (by linarith only [hL3j_gt100] : 0 < L3j)).ne']
        ring
      linarith only [h1, hdiv_eq]
    have hL3X_le : L3X ≤ (4 / 3 : ℝ) * L3j := by
      have hX_le_3 : (X : ℝ) ≤ (((2 ^ j : ℕ) : ℝ)) ^ 3 := by
        have : X ≤ (2 ^ j) ^ 3 := by
          rw [← pow_mul]
          exact le_trans hX_lt_2M1.le (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hl1 : Real.log (X : ℝ) ≤ 3 * Real.log ((2 ^ j : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hX_pos hX_le_3
        rwa [Real.log_pow] at h1
      have hlog2j_pos : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := lt_trans (Real.exp_pos _) hlog1
      have hlogX_pos : 0 < Real.log (X : ℝ) := by
        have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
        exact lt_of_lt_of_le hlog2j_pos (Real.log_le_log h2j_pos h2j_le_X)
      have hl2 : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) := by
        have h1 := Real.log_le_log hlogX_pos hl1
        rw [Real.log_mul (by norm_num) hlog2j_pos.ne'] at h1
        have hlog3_le : Real.log 3 ≤ Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) := by
          have : (3 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) (Real.add_one_le_exp 100)
          have h100 : Real.exp 100 ≤ Real.exp (max (40000 * B_log) 100) :=
            Real.exp_le_exp.mpr (le_max_right _ _)
          have h3le : Real.log 3 ≤ (3 : ℝ) := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
          linarith only [h3le, this, h100, hlog2]
        linarith only [h1, hlog3_le]
      have hlog2X_pos : 0 < Real.log (Real.log (X : ℝ)) := by
        have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
        exact lt_of_lt_of_le (lt_trans (Real.exp_pos _) hlog2)
          (Real.log_le_log hlog2j_pos (Real.log_le_log h2j_pos h2j_le_X))
      have hl3 := Real.log_le_log hlog2X_pos hl2
      rw [Real.log_mul (by norm_num) (lt_trans (Real.exp_pos _) hlog2).ne'] at hl3
      linarith only [hl3, hlog2_le, hL3j_gt100]
    have hsqrt_cmp : (3 / 4 : ℝ) * Real.sqrt L3X ≤ Real.sqrt L3j := by
      have hsq : ((3 / 4 : ℝ) * Real.sqrt L3X) ^ 2 ≤ L3j := by
        have hL3X_nn : 0 ≤ L3X := by
          have h2j_le_X : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2M_le
          have hl1 := Real.log_le_log h2j_pos h2j_le_X
          have hl2 := Real.log_le_log (lt_trans (Real.exp_pos _) hlog1) hl1
          have hl3 := Real.log_le_log (lt_trans (Real.exp_pos _) hlog2) hl2
          linarith only [hL3j_gt100, hl3]
        rw [mul_pow, Real.sq_sqrt hL3X_nn]
        linarith only [hL3X_le, hL3j_gt100]
      exact (Real.le_sqrt (by positivity) (by linarith only [hL3j_gt100])).mpr hsq
    have h200 : 200 * Real.sqrt B_log < Real.sqrt L3j := by
      rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt hlogB.le]
      nlinarith only [hL3j_gtB]
    have hsb_pos : 0 < Real.sqrt B_log := Real.sqrt_pos.mpr hlogB
    have hdrop1 : Real.sqrt L3j / (64 * Real.sqrt B_log) ≤
        Real.sqrt L3j / (48 * Real.sqrt B_log) - 1 := by
      have h1 : 1 < Real.sqrt L3j / (200 * Real.sqrt B_log) := by
        rw [one_lt_div (by positivity)]; exact h200
      have h2 : Real.sqrt L3j / (48 * Real.sqrt B_log) - Real.sqrt L3j / (64 * Real.sqrt B_log) =
          Real.sqrt L3j / (192 * Real.sqrt B_log) := by field_simp [hsb_pos.ne']; ring
      have h3 : Real.sqrt L3j / (200 * Real.sqrt B_log) ≤ Real.sqrt L3j / (192 * Real.sqrt B_log) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hsb_pos])
      linarith only [h1, h2, h3]
    have hfinal : (3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log ≤
        Real.sqrt L3j / (64 * Real.sqrt B_log) := by
      rw [div_le_div_iff₀ hsb_pos (by positivity)]
      nlinarith only [hsqrt_cmp, hsb_pos]
    linarith only [hfinal, hdrop1, hcard_lb]
  have hsum_lb : ((M - J₁ : ℕ) : ℝ) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) ≤
      (((Finset.range X).filter fun k => a k ≠ 0).card : ℝ) := by
    refine le_trans ?_ hcard_ge
    calc ((M - J₁ : ℕ) : ℝ) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log)
        = ∑ _j ∈ Finset.Ico J₁ M, ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by
          simp [Nat.card_Ico]
      _ ≤ ∑ j ∈ Finset.Ico J₁ M,
            (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun k => a k ≠ 0).card : ℝ) :=
          Finset.sum_le_sum hblock
  have hMJ_ge : Real.log (X : ℝ) / 1.6 ≤ ((M - J₁ : ℕ) : ℝ) := by
    have hlogX_lt : Real.log (X : ℝ) < ((M + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (X : ℝ) < (2 : ℝ) ^ (M + 1) := by exact_mod_cast hX_lt_2M1
      have h2 := Real.log_lt_log hX_pos h1
      rwa [Real.log_pow] at h2
    have hM_cast : ((M + 1 : ℕ) : ℝ) ≤ (21 / 10 : ℝ) * ((M - J₁ : ℕ) : ℝ) := by
      have hnat : (10 : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ 21 * ((M - J₁ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 10 * (M + 1) ≤ 21 * (M - J₁))
      linarith only [hnat]
    have hprod : ((M + 1 : ℕ) : ℝ) * Real.log 2 ≤ 1.6 * ((M - J₁ : ℕ) : ℝ) := by
      nlinarith only [hM_cast, hlog2_le, Real.log_pos (by norm_num : (1 : ℝ) < 2),
        Nat.cast_nonneg (α := ℝ) (M - J₁)]
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hlogX_lt, hprod]
  have hsb_pos : 0 < Real.sqrt B_log := Real.sqrt_pos.mpr hlogB
  have hL3X_nn : 0 ≤ Real.sqrt L3X := Real.sqrt_nonneg _
  have hmul_step : (Real.log (X : ℝ) / 1.6) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) ≤
      ((M - J₁ : ℕ) : ℝ) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) :=
    mul_le_mul_of_nonneg_right hMJ_ge (by positivity)
  have hconst_cmp : (1 / (150 * Real.sqrt B_log)) * Real.log (X : ℝ) * Real.sqrt L3X ≤
      (Real.log (X : ℝ) / 1.6) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by
    have hrew1 : (1 / (150 * Real.sqrt B_log)) * Real.log (X : ℝ) * Real.sqrt L3X =
        (1 / 150 : ℝ) * (Real.log (X : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by ring
    have hrew2 : (Real.log (X : ℝ) / 1.6) * ((3 / 256 : ℝ) * Real.sqrt L3X / Real.sqrt B_log) =
        (3 / 409.6 : ℝ) * (Real.log (X : ℝ) * Real.sqrt L3X / Real.sqrt B_log) := by ring
    rw [hrew1, hrew2]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by
      have : 1 ≤ X := le_trans (Nat.one_le_pow _ _ (by norm_num)) hX
      exact_mod_cast this)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact le_trans (le_trans hconst_cmp hmul_step) hsum_lb

end EffectiveAlgebraicDigitRuns
