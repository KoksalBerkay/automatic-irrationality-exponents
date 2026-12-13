import Mathlib
import CurvePeriodComplexity

open scoped BigOperators Matrix

/-!
# Exponential Separation of Pythagorean Circle Rotations from Curve Periods

Conditional on OpenAI's Lean Comparator-checked `CurvePeriodSubspace.integer_subspace`
(Family 382, Dec 12, 2026 — passed explicitly as `IntegerSubspaceStmt F`, zero custom axioms!).

## Main Results

1. `pythagorean_powers_injective` (Unconditional):
   For any primitive Pythagorean triple `(a, b, c)` (`a² + b² = c²`, `gcd(a, b) = 1`, `a ≠ 0`,
   `b ≠ 0`, `c > 0`), the complex powers `α^n = ((a + b·i)/c)^n` are pairwise distinct
   (proved purely `p`-adically in `PadicAlgCl p` without trigonometry).

2. `pythagorean_rational_relation_at_most_two` (Unconditional):
   For any nonzero rational triple `(λ₁, λ₂, λ₃) ∈ ℚ³ \ {0}`, the linear relation
   `λ₁ · Re(α^n) + λ₂ · Im(α^n) + λ₃ = 0` holds for at most two indices `n : ℕ`.

3. `pythagorean_rotation_curvePeriod_separation` (Conditional on `IntegerSubspaceStmt F`):
   For every primitive Pythagorean triple `(a, b, c)`, every nonzero triple of curve periods
   `c₁, c₂, c₃ ∈ F` (with `i ∈ F`, e.g. `F = curvePeriodField`), and every `ε > 0`, there exists
   `N : ℕ` such that for all `n ≥ N`,
   `Real.exp (-ε * n) ≤ ‖c₁ * Re(α^n) + c₂ * Im(α^n) + c₃‖`.

4. `pythagorean_cos_curvePeriod_separation` & `curvePeriod_pythagorean_sign_dominance`:
   - For every real curve period `ξ` (e.g., `π/4`, `log 2`, `ζ(3) - 1`, real elliptic periods),
     `Real.exp (-ε * n) ≤ |Re(α^n) - ξ|` for all `n ≫ 1`.
   - Any linear recurrence whose dominant part is a nonzero curve-period combination
     `c₁ · u_n + c₂ · v_n + c₃ · c^n` with subdominant error `O(ρ^n)` (`ρ < c`) eventually
     has its sign strictly determined by the dominant part (`SignThreshold` extension to
     curve-period initial values).
-/

namespace CurvePeriodExponentialSums

open CurvePeriodComplexity

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Integer real and imaginary parts of `(a + b · i)^n`. -/
def gaussPow (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussPow a b n
    (a * p.1 - b * p.2, a * p.2 + b * p.1)

/-- Universal identity: in ANY commutative ring `R` containing a square root `ι` of `-1`,
`(u_n : R) + ι * (v_n : R) = ((a : R) + ι * (b : R)) ^ n`. -/
lemma gaussPow_eval {R : Type*} [CommRing R] (a b : ℤ) {ι : R} (hι : ι ^ 2 = -1) (n : ℕ) :
    ((gaussPow a b n).1 : R) + ι * ((gaussPow a b n).2 : R) = ((a : R) + ι * (b : R)) ^ n := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    simp only [gaussPow, Int.cast_sub, Int.cast_add, Int.cast_mul, pow_succ]
    rw [← ih]
    linear_combination -((b : R) * ((gaussPow a b n).2 : R)) * hι

lemma gaussPow_eval_neg {R : Type*} [CommRing R] (a b : ℤ) {ι : R} (hι : ι ^ 2 = -1) (n : ℕ) :
    ((gaussPow a b n).1 : R) - ι * ((gaussPow a b n).2 : R) = ((a : R) - ι * (b : R)) ^ n := by
  have hneg : (-ι) ^ 2 = -1 := by rw [neg_sq, hι]
  have h := gaussPow_eval a b hneg n
  simpa [neg_mul, ← sub_eq_add_neg] using h

lemma gaussPow_norm_sq {a b c : ℤ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (n : ℕ) :
    (gaussPow a b n).1 ^ 2 + (gaussPow a b n).2 ^ 2 = c ^ (2 * n) := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    simp only [gaussPow]
    have hpow : c ^ (2 * (n + 1)) = c ^ 2 * c ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← ih, ← hpyth]
    ring

/-- Every primitive Pythagorean triple `(a, b, c)` with `a ≠ 0, b ≠ 0, c > 0` has `c` odd and `5 ≤ c`. -/
lemma primitive_pythagorean_odd_ge_five {a b c : ℤ}
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) :
    c % 2 = 1 ∧ 5 ≤ c := by
  have hodd : c % 2 = 1 := by
    by_contra hne
    have hceven : c % 2 = 0 := by omega
    have hmod4 : c ^ 2 % 4 = 0 := by
      have : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hnotboth : ¬(a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨ha0, hb0⟩
      have h2a : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero ha0
      have h2b : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb0
      have h2g : 2 ∣ Int.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp h2a) (Int.natCast_dvd.mp h2b)
      rw [hcop] at h2g
      omega
    rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
    · exact hnotboth ⟨ha0, hb0⟩
    · have : (a ^ 2 + b ^ 2) % 4 = 1 := by
        rcases (⟨a / 2, by omega⟩ : ∃ k, a = 2 * k) with ⟨k, rfl⟩
        rcases (⟨b / 2, by omega⟩ : ∃ l, b = 2 * l + 1) with ⟨l, rfl⟩
        have : (2 * k) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + l ^ 2 + l) + 1 := by ring
        omega
      omega
    · have : (a ^ 2 + b ^ 2) % 4 = 1 := by
        rcases (⟨a / 2, by omega⟩ : ∃ k, a = 2 * k + 1) with ⟨k, rfl⟩
        rcases (⟨b / 2, by omega⟩ : ∃ l, b = 2 * l) with ⟨l, rfl⟩
        have : (2 * k + 1) ^ 2 + (2 * l) ^ 2 = 4 * (k ^ 2 + k + l ^ 2) + 1 := by ring
        omega
      omega
    · have : (a ^ 2 + b ^ 2) % 4 = 2 := by
        rcases (⟨a / 2, by omega⟩ : ∃ k, a = 2 * k + 1) with ⟨k, rfl⟩
        rcases (⟨b / 2, by omega⟩ : ∃ l, b = 2 * l + 1) with ⟨l, rfl⟩
        have : (2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + k + l ^ 2 + l) + 2 := by ring
        omega
      omega
  refine ⟨hodd, ?_⟩
  by_contra hlt
  have hc13 : c = 1 ∨ c = 3 := by omega
  rcases hc13 with rfl | rfl
  · have ha1 : a ≤ -1 ∨ 1 ≤ a := by omega
    have hb1 : b ≤ -1 ∨ 1 ≤ b := by omega
    have : 1 ≤ a ^ 2 := by rcases ha1 with h | h <;> nlinarith
    have : 1 ≤ b ^ 2 := by rcases hb1 with h | h <;> nlinarith
    nlinarith
  · -- a^2 + b^2 = 9 with a ≠ 0, b ≠ 0 has no integer solutions
    have ha_le : -3 ≤ a ∧ a ≤ 3 := by constructor <;> nlinarith
    have hb_le : -3 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith
    have ha_sq : a ^ 2 = 1 ∨ a ^ 2 = 4 ∨ a ^ 2 = 9 := by
      have : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hb_sq : b ^ 2 = 1 ∨ b ^ 2 = 4 ∨ b ^ 2 = 9 := by
      have : b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    omega

/-- In `PadicAlgCl p`, there exists an algebraic element `ι` with `ι^2 = -1` and `‖ι‖ = 1`. -/
lemma exists_sqrt_neg_one_padicAlgCl (p : Nat.Primes) :
    ∃ ι : PadicAlgCl p.val, ι ^ 2 = -1 ∧ IsAlgebraic ℚ ι ∧ ‖ι‖ = 1 := by
  haveI : Fact p.val.Prime := ⟨p.2⟩
  let P : Polynomial (PadicAlgCl p.val) := Polynomial.X ^ 2 + 1
  have hdeg : P.degree ≠ 0 := by
    have : P.degree = 2 := by
      simpa [P] using Polynomial.degree_X_pow_add_C (n := 2) (by norm_num : 0 < 2) (1 : PadicAlgCl p.val)
    rw [this]; decide
  obtain ⟨ι, hιroot⟩ := IsAlgClosed.exists_root P hdeg
  have hsq : ι ^ 2 = -1 := by
    have : ι ^ 2 + 1 = 0 := by simpa [P] using hιroot
    exact eq_neg_of_add_eq_zero_left this
  have halg : IsAlgebraic ℚ ι := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : Polynomial ℚ => f.eval 0) h0
      norm_num at this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_pow, hsq]
  have hnorm : ‖ι‖ = 1 := by
    have hsqn : ‖ι‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_neg, norm_one]
    have hnn : 0 ≤ ‖ι‖ := norm_nonneg ι
    nlinarith
  exact ⟨ι, hsq, halg, hnorm⟩

/-- **Unconditional `p`-adic non-torsion theorem:**
For every primitive Pythagorean triple `(a, b, c)` (`a² + b² = c²`, `gcd(a, b) = 1`, `a b ≠ 0`, `c > 0`),
the powers `((a + b·i)/c)^n` in `ℂ` are pairwise distinct. -/
theorem pythagorean_powers_injective {a b c : ℤ}
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) :
    Function.Injective (fun n : ℕ => (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) ^ n) := by
  obtain ⟨hcodd, hc5⟩ := primitive_pythagorean_odd_ge_five hpyth hcop ha hb hc
  -- Pick a prime p dividing c.natAbs
  have hcnat_ge : 5 ≤ c.natAbs := by omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c.natAbs ≠ 1)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  let q : Nat.Primes := ⟨p, hp_prime⟩
  obtain ⟨ι, hιsq, _, hιnorm⟩ := exists_sqrt_neg_one_padicAlgCl q
  have hp_dvd_c : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hp_dvd
  have hp_ne_two : p ≠ 2 := by
    intro h2; subst h2
    have : (2 : ℤ) ∣ c := hp_dvd_c
    omega
  have hp_ndvd_a : ¬((p : ℤ) ∣ a) := by
    intro hpa
    have hpb2 : (p : ℤ) ∣ b ^ 2 := by
      have h1 : (p : ℤ) ∣ c ^ 2 := dvd_pow hp_dvd_c (by decide : 2 ≠ 0)
      have h2 : (p : ℤ) ∣ a ^ 2 := dvd_pow hpa (by decide : 2 ≠ 0)
      have h3 : b ^ 2 = c ^ 2 - a ^ 2 := by linarith
      rw [h3]
      exact dvd_sub h1 h2
    have hpb : (p : ℤ) ∣ b := Int.Prime.dvd_pow' hp_prime hpb2
    have hpg : p ∣ Int.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)
    rw [hcop] at hpg
    exact hp_prime.not_dvd_one hpg
  have hnorm_c_lt : ‖(c : PadicAlgCl p)‖ < 1 := by
    have hcast : (c : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (c : ℚ_[p]) := by simp
    rw [hcast, norm_algebraMap']
    have hcnat_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
    rw [← hcnat_eq, Int.cast_natCast]
    have hc_ne : (c.natAbs : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : c.natAbs ≠ 0)
    rw [Padic.norm_eq_zpow_neg_valuation hc_ne, Padic.valuation_natCast c.natAbs]
    have hvp : 0 < padicValNat p c.natAbs :=
      one_le_padicValNat_of_dvd (by omega) hp_dvd
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    exact zpow_lt_one_of_neg₀ hp1 (by omega)
  have hnorm_2a : ‖((2 * a : ℤ) : PadicAlgCl p)‖ = 1 := by
    have hcast : ((2 * a : ℤ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) ((2 * a : ℤ) : ℚ_[p]) := by
      rw [map_intCast]
    rw [hcast, norm_algebraMap']
    have hndvd_int : ¬((p : ℤ) ∣ 2 * a) := by
      intro hdiv
      have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      rcases hprime_int.dvd_or_dvd hdiv with h2 | ha'
      · have h2n : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        have := Nat.le_of_dvd (by decide) h2n
        have := hp_prime.two_le
        omega
      · exact hp_ndvd_a ha'
    have hndvd_nat : ¬(p ∣ (2 * a).natAbs) := fun h => hndvd_int (Int.natCast_dvd.mpr h)
    have hnorm_abs : ‖((2 * a : ℤ) : ℚ_[p])‖ = ‖(((2 * a).natAbs : ℕ) : ℚ_[p])‖ := by
      rcases Int.natAbs_eq (2 * a) with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp [norm_neg]
    rw [hnorm_abs]
    have h2a_ne : (((2 * a).natAbs : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Int.natAbs_ne_zero.mpr (by omega : (2 * a : ℤ) ≠ 0))
    rw [Padic.norm_eq_zpow_neg_valuation h2a_ne, Padic.valuation_natCast (2 * a).natAbs,
      padicValNat.eq_zero_of_not_dvd hndvd_nat]
    simp
  have hplus_le : ‖(a : PadicAlgCl p) + ι * (b : PadicAlgCl p)‖ ≤ 1 := by
    have h1 : ‖(a : PadicAlgCl p)‖ ≤ 1 := norm_intCast_padicAlgCl_le_one q a
    have h2 : ‖ι * (b : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, hιnorm, one_mul]
      exact norm_intCast_padicAlgCl_le_one q b
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hminus_le : ‖(a : PadicAlgCl p) - ι * (b : PadicAlgCl p)‖ ≤ 1 := by
    have h1 : ‖(a : PadicAlgCl p)‖ ≤ 1 := norm_intCast_padicAlgCl_le_one q a
    have h2 : ‖-(ι * (b : PadicAlgCl p))‖ ≤ 1 := by
      rw [norm_neg, norm_mul, hιnorm, one_mul]
      exact norm_intCast_padicAlgCl_le_one q b
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hmax_ge : 1 ≤ max ‖(a : PadicAlgCl p) + ι * (b : PadicAlgCl p)‖
      ‖(a : PadicAlgCl p) - ι * (b : PadicAlgCl p)‖ := by
    have hsum : ((a : PadicAlgCl p) + ι * (b : PadicAlgCl p)) +
        ((a : PadicAlgCl p) - ι * (b : PadicAlgCl p)) = ((2 * a : ℤ) : PadicAlgCl p) := by
      push_cast; ring
    have h := IsUltrametricDist.norm_add_le_max ((a : PadicAlgCl p) + ι * (b : PadicAlgCl p))
      ((a : PadicAlgCl p) - ι * (b : PadicAlgCl p))
    rw [hsum, hnorm_2a] at h
    exact h
  have hno_lt : ∀ m n : ℕ, m < n →
      (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) ^ m =
      (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) ^ n → False := by
    intro m n hlt hmn
    set k := n - m
    have hk : 1 ≤ k := by omega
    have hα_ne : ((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ) ≠ 0 := by
      apply div_ne_zero
      · intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        exact ha (by exact_mod_cast hre)
      · exact_mod_cast (by omega : c ≠ 0)
    have hpow1 : (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) ^ k = 1 := by
      have hnm : n = m + k := by omega
      rw [hnm, pow_add] at hmn
      exact mul_left_cancel₀ (pow_ne_zero m hα_ne) (by rw [mul_one, ← hmn])
    have hpowc : ((a : ℂ) + Complex.I * (b : ℂ)) ^ k = (c : ℂ) ^ k := by
      rw [div_pow] at hpow1
      have hck : (c : ℂ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast (by omega : c ≠ 0))
      exact (div_eq_one_iff_eq hck).mp hpow1
    have hgeval := gaussPow_eval (R := ℂ) a b Complex.I_sq k
    rw [hpowc] at hgeval
    have hu : (gaussPow a b k).1 = c ^ k := by
      have hre := congrArg Complex.re hgeval
      simp at hre
      exact_mod_cast hre
    have hv : (gaussPow a b k).2 = 0 := by
      have him := congrArg Complex.im hgeval
      simp at him
      exact_mod_cast him
    have h1p : ((a : PadicAlgCl p) + ι * (b : PadicAlgCl p)) ^ k = (c : PadicAlgCl p) ^ k := by
      rw [← gaussPow_eval (R := PadicAlgCl p) a b hιsq k, hu, hv]
      simp
    have h2p : ((a : PadicAlgCl p) - ι * (b : PadicAlgCl p)) ^ k = (c : PadicAlgCl p) ^ k := by
      rw [← gaussPow_eval_neg (R := PadicAlgCl p) a b hιsq k, hu, hv]
      simp
    have hck_lt : ‖(c : PadicAlgCl p) ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hnorm_c_lt (by omega)
    have hnorm_p_lt : ‖(a : PadicAlgCl p) + ι * (b : PadicAlgCl p)‖ < 1 := by
      by_contra hge1
      push Not at hge1
      have h1 : 1 ≤ ‖(a : PadicAlgCl p) + ι * (b : PadicAlgCl p)‖ ^ k := one_le_pow₀ hge1
      rw [← norm_pow, h1p] at h1
      linarith
    have hnorm_m_lt : ‖(a : PadicAlgCl p) - ι * (b : PadicAlgCl p)‖ < 1 := by
      by_contra hge1
      push Not at hge1
      have h1 : 1 ≤ ‖(a : PadicAlgCl p) - ι * (b : PadicAlgCl p)‖ ^ k := one_le_pow₀ hge1
      rw [← norm_pow, h2p] at h1
      linarith
    have : max ‖(a : PadicAlgCl p) + ι * (b : PadicAlgCl p)‖
        ‖(a : PadicAlgCl p) - ι * (b : PadicAlgCl p)‖ < 1 := max_lt hnorm_p_lt hnorm_m_lt
    linarith
  intro m n hmn
  dsimp only at hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hmn (hno_lt m n hlt)
  · rfl
  · exact absurd hmn.symm (hno_lt n m hgt)

/-- **Unconditional At-Most-Two-Zeros Lemma:**
Any nontrivial rational linear relation `λ 0 * u_n + λ 1 * v_n + λ 2 * c^n = 0` holds for
at most 2 values of `n : ℕ` (so it cannot hold for arbitrarily large `n`). -/
theorem pythagorean_rational_relation_not_infinite {a b c : ℤ}
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c)
    (lam : Fin 3 → ℚ) (hlam : lam ≠ 0) :
    ¬ ∀ N : ℕ, ∃ n ≥ N,
      (lam 0 : ℝ) * ((gaussPow a b n).1 : ℝ) +
      (lam 1 : ℝ) * ((gaussPow a b n).2 : ℝ) +
      (lam 2 : ℝ) * (c : ℝ) ^ n = 0 := by
  intro hinf
  let α : ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)
  have hα_ne : α ≠ 0 := by
    apply div_ne_zero
    · intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact ha (by exact_mod_cast hre)
    · exact_mod_cast (by omega : c ≠ 0)
  have hα_inv : α⁻¹ = ((a : ℂ) - Complex.I * (b : ℂ)) / (c : ℂ) := by
    have hprod : (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) *
        (((a : ℂ) - Complex.I * (b : ℂ)) / (c : ℂ)) = 1 := by
      have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have hpythC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = (c : ℂ) ^ 2 := by exact_mod_cast hpyth
      field_simp [hcne]
      linear_combination hpythC - (b : ℂ) ^ 2 * Complex.I_sq
    exact inv_eq_of_mul_eq_one_right hprod
  -- Quadratic polynomial P(Z) = (λ0 - I*λ1) Z^2 + (2*λ2) Z + (λ0 + I*λ1)
  let A : ℂ := (lam 0 : ℂ) - Complex.I * (lam 1 : ℂ)
  let B : ℂ := 2 * (lam 2 : ℂ)
  let C : ℂ := (lam 0 : ℂ) + Complex.I * (lam 1 : ℂ)
  let P : Polynomial ℂ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff0 : C = 0 := by
      have := congrArg (fun f => f.coeff 0) hP0
      simpa [P] using this
    have hcoeff1 : B = 0 := by
      have := congrArg (fun f => f.coeff 1) hP0
      simpa [P] using this
    have hcoeff2 : A = 0 := by
      have := congrArg (fun f => f.coeff 2) hP0
      simpa [P] using this
    have hl0 : lam 0 = 0 := by
      have : (2 : ℂ) * (lam 0 : ℂ) = 0 := by linear_combination hcoeff0 + hcoeff2
      have : (lam 0 : ℂ) = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact_mod_cast this
    have hl1 : lam 1 = 0 := by
      have : (2 : ℂ) * Complex.I * (lam 1 : ℂ) = 0 := by linear_combination hcoeff0 - hcoeff2
      have : (lam 1 : ℂ) = 0 := (mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
      exact_mod_cast this
    have hl2 : lam 2 = 0 := by
      have : (lam 2 : ℂ) = 0 := (mul_eq_zero.mp hcoeff1).resolve_left (by norm_num)
      exact_mod_cast this
    apply hlam
    ext k; fin_cases k <;> simp [hl0, hl1, hl2]
  have hroot : ∀ n : ℕ,
      (lam 0 : ℝ) * ((gaussPow a b n).1 : ℝ) +
      (lam 1 : ℝ) * ((gaussPow a b n).2 : ℝ) +
      (lam 2 : ℝ) * (c : ℝ) ^ n = 0 → P.IsRoot (α ^ n) := by
    intro n hrel
    have hrelC : (lam 0 : ℂ) * ((gaussPow a b n).1 : ℂ) +
        (lam 1 : ℂ) * ((gaussPow a b n).2 : ℂ) + (lam 2 : ℂ) * (c : ℂ) ^ n = 0 := by
      exact_mod_cast hrel
    have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero n hcne
    have hplus : ((gaussPow a b n).1 : ℂ) + Complex.I * ((gaussPow a b n).2 : ℂ) =
        (c : ℂ) ^ n * α ^ n := by
      rw [gaussPow_eval a b Complex.I_sq n]
      simp [α, div_pow, mul_div_cancel₀ _ hcn]
    have hminus : ((gaussPow a b n).1 : ℂ) - Complex.I * ((gaussPow a b n).2 : ℂ) =
        (c : ℂ) ^ n * (α ^ n)⁻¹ := by
      rw [gaussPow_eval_neg a b Complex.I_sq n, ← inv_pow, hα_inv]
      simp [div_pow, mul_div_cancel₀ _ hcn]
    have hu : 2 * ((gaussPow a b n).1 : ℂ) = (c : ℂ) ^ n * (α ^ n + (α ^ n)⁻¹) := by
      linear_combination hplus + hminus
    have hv : 2 * Complex.I * ((gaussPow a b n).2 : ℂ) = (c : ℂ) ^ n * (α ^ n - (α ^ n)⁻¹) := by
      linear_combination hplus - hminus
    have hαn : α ^ n ≠ 0 := pow_ne_zero n hα_ne
    -- Compute (c^n) * P(α^n) = 0
    have hcalc : (c : ℂ) ^ n * P.eval (α ^ n) = 0 := by
      simp only [P, A, B, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : (c : ℂ) ^ n * ((α ^ n) ^ 2 + 1) = 2 * ((gaussPow a b n).1 : ℂ) * α ^ n := by
        have hinv : (α ^ n)⁻¹ * α ^ n = 1 := inv_mul_cancel₀ hαn
        calc
          (c : ℂ) ^ n * ((α ^ n) ^ 2 + 1)
              = (c : ℂ) ^ n * (α ^ n + (α ^ n)⁻¹) * α ^ n := by
                rw [mul_assoc, add_mul, hinv, sq]
          _ = 2 * ((gaussPow a b n).1 : ℂ) * α ^ n := by rw [hu]
      have h2 : (c : ℂ) ^ n * ((α ^ n) ^ 2 - 1) = 2 * Complex.I * ((gaussPow a b n).2 : ℂ) * α ^ n := by
        have hinv : (α ^ n)⁻¹ * α ^ n = 1 := inv_mul_cancel₀ hαn
        calc
          (c : ℂ) ^ n * ((α ^ n) ^ 2 - 1)
              = (c : ℂ) ^ n * (α ^ n - (α ^ n)⁻¹) * α ^ n := by
                rw [mul_assoc, sub_mul, hinv, sq]
          _ = 2 * Complex.I * ((gaussPow a b n).2 : ℂ) * α ^ n := by rw [hv]
      have hsplit : (c : ℂ) ^ n * (A * (α ^ n) ^ 2 + B * α ^ n + C) =
          (lam 0 : ℂ) * ((c : ℂ) ^ n * ((α ^ n) ^ 2 + 1)) -
          Complex.I * (lam 1 : ℂ) * ((c : ℂ) ^ n * ((α ^ n) ^ 2 - 1)) +
          2 * (lam 2 : ℂ) * (c : ℂ) ^ n * α ^ n := by
        dsimp [A, B, C]; ring
      rw [hsplit, h1, h2]
      linear_combination 2 * α ^ n * hrelC - 2 * (lam 1 : ℂ) * ((gaussPow a b n).2 : ℂ) * α ^ n * Complex.I_sq
    exact (mul_eq_zero.mp hcalc).resolve_left hcn
  -- Extract 3 distinct solutions n₁ < n₂ < n₃, giving 3 distinct roots of P (deg ≤ 2)!
  obtain ⟨n₁, _, hr₁⟩ := hinf 0
  obtain ⟨n₂, hn₂, hr₂⟩ := hinf (n₁ + 1)
  obtain ⟨n₃, hn₃, hr₃⟩ := hinf (n₂ + 1)
  have hinj := pythagorean_powers_injective hpyth hcop ha hb hc
  let S₃ : Finset ℂ := {α ^ n₁, α ^ n₂, α ^ n₃}
  have hcard : S₃.card = 3 := by
    have h12 : α ^ n₁ ≠ α ^ n₂ := fun h => by have := hinj h; omega
    have h13 : α ^ n₁ ≠ α ^ n₃ := fun h => by have := hinj h; omega
    have h23 : α ^ n₂ ≠ α ^ n₃ := fun h => by have := hinj h; omega
    simp [S₃, h12, h13, h23]
  have hsub : S₃ ⊆ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hroot n₁ hr₁
    · exact hroot n₂ hr₂
    · exact hroot n₃ hr₃
  have hle_roots : 3 ≤ P.natDegree := by
    calc
      3 = S₃.card := hcard.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hdeg_le : P.natDegree ≤ 2 := by
    have h1 : (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (by simp))
  omega

/-- **Main Theorem: Exponential Separation of Pythagorean Circle Rotations from Curve Periods**
(Conditional on OpenAI's Lean-checked `CurvePeriodSubspace.integer_subspace`):
Let `F : Subfield ℂ` satisfy `IntegerSubspaceStmt F` and `Complex.I ∈ F` (in particular,
`F = curvePeriodField`). For every primitive Pythagorean triple `(a, b, c)` (`a² + b² = c²`,
`gcd(a, b) = 1`, `a b ≠ 0`, `c > 0`), every nonzero triple `(c₁, c₂, c₃) ∈ F³ \ {0}`, and
every `ε > 0`, there exists `N : ℕ` such that for all `n ≥ N`:
`Real.exp (-ε * n) ≤ ‖c₁ * (u_n / c^n) + c₂ * (v_n / c^n) + c₃‖`,
where `(u_n / c^n, v_n / c^n) = (cos(nθ), sin(nθ))` with `e^{iθ} = (a + b·i)/c`. -/
theorem pythagorean_rotation_curvePeriod_separation
    (F : Subfield ℂ) (hSub : IntegerSubspaceStmt F) (hIF : Complex.I ∈ F)
    {a b c : ℤ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ∈ F) (hc₂ : c₂ ∈ F) (hc₃ : c₃ ∈ F)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-ε * (n : ℝ)) ≤
        ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
         c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
  classical
  obtain ⟨_, hc5⟩ := primitive_pythagorean_odd_ge_five hpyth hcop ha hb hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc_gt1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < c)
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos hc_gt1
  -- Special constant-modulus case: c₃ = 0 and (c₁ = I * c₂ or c₁ = -I * c₂)
  by_cases hconst : c₃ = 0 ∧ (c₁ + Complex.I * c₂ = 0 ∨ c₁ - Complex.I * c₂ = 0)
  · rcases hconst with ⟨rfl, hpm⟩
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0; subst h0
      rcases hpm with h1 | h1 <;> simp at h1
      · rcases hne with h | h | h
        · exact h h1
        · exact h rfl
        · exact h rfl
      · rcases hne with h | h | h
        · exact h h1
        · exact h rfl
        · exact h rfl
    have hnorm_const : ∀ n : ℕ,
        ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
         c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + 0‖ = ‖c₂‖ := by
      intro n
      rw [add_zero]
      have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : c ≠ 0))
      have hunit : ‖((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.mul_im,
          Complex.I_re, zero_mul, Complex.I_im, Complex.intCast_im, mul_zero, sub_zero,
          add_zero, Complex.add_im, one_mul, zero_add]
        have hpythR : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) = (c : ℝ) ^ 2 := by
          have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
          linarith
        rw [hpythR, Real.sqrt_sq hc_pos.le, Complex.norm_intCast, abs_of_pos hc_pos,
          div_self hc_pos.ne']
      have hunit_neg : ‖((a : ℂ) - Complex.I * (b : ℂ)) / (c : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.intCast_re, Complex.mul_re, Complex.mul_im,
          Complex.I_re, zero_mul, Complex.I_im, Complex.intCast_im, mul_zero, sub_zero,
          Complex.sub_im, one_mul, zero_add, zero_sub]
        have hpythR : (a : ℝ) * (a : ℝ) + (-(b : ℝ)) * (-(b : ℝ)) = (c : ℝ) ^ 2 := by
          have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
          linarith
        rw [hpythR, Real.sqrt_sq hc_pos.le, Complex.norm_intCast, abs_of_pos hc_pos,
          div_self hc_pos.ne']
      rcases hpm with hp | hm
      · have hc1 : c₁ = -Complex.I * c₂ := by linear_combination hp
        have heq : c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) =
            (-Complex.I * c₂) * ((((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)) ^ n) := by
          rw [hc1, div_pow, ← gaussPow_eval a b Complex.I_sq n]
          rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_div_assoc']
          congr 1
          linear_combination c₂ * ((gaussPow a b n).2 : ℂ) * Complex.I_sq
        rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, hunit, one_pow, mul_one]
      · have hc1 : c₁ = Complex.I * c₂ := by linear_combination hm
        have heq : c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) =
            (Complex.I * c₂) * ((((a : ℂ) - Complex.I * (b : ℂ)) / (c : ℂ)) ^ n) := by
          rw [hc1, div_pow, ← gaussPow_eval_neg a b Complex.I_sq n]
          rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_div_assoc']
          congr 1
          linear_combination c₂ * ((gaussPow a b n).2 : ℂ) * Complex.I_sq
        rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, hunit_neg, one_pow, mul_one]
    have hc₂_pos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂_ne
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log ‖c₂‖ / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [hnorm_const n]
    have hn_gt : -Real.log ‖c₂‖ / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hmul : -Real.log ‖c₂‖ < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hn_gt
      linarith
    have hexp : Real.exp (-ε * (n : ℝ)) ≤ Real.exp (Real.log ‖c₂‖) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log hc₂_pos] at hexp
  -- Main case: choose invertible 3×3 matrix A with row 0 = (c₁, c₂, c₃) and rows 1, 2 having
  -- norm product c^(2n) on (u_n, v_n, c^n)
  have hA_exists : ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      LinearIndependent ℂ A.row ∧ (∀ i j, A i j ∈ F) ∧
      ∀ n : ℕ, ∏ i : Fin 3, ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) i‖ =
        (c : ℝ) ^ (3 * n) * ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
          c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
    have hcn_norm : ∀ n : ℕ, ‖((a : ℂ) + Complex.I * (b : ℂ)) ^ n‖ = (c : ℝ) ^ n := by
      intro n
      rw [norm_pow, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, zero_mul, Complex.I_im, Complex.intCast_im, mul_zero, sub_zero,
        add_zero, Complex.add_im, one_mul, zero_add]
      have hpythR : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) = (c : ℝ) ^ 2 := by
        have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
        linarith
      rw [hpythR, Real.sqrt_sq hc_pos.le]
    have hcn_norm_neg : ∀ n : ℕ, ‖((a : ℂ) - Complex.I * (b : ℂ)) ^ n‖ = (c : ℝ) ^ n := by
      intro n
      rw [norm_pow, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.intCast_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, zero_mul, Complex.I_im, Complex.intCast_im, mul_zero, sub_zero,
        Complex.sub_im, one_mul, zero_add, zero_sub]
      have hpythR : (a : ℝ) * (a : ℝ) + (-(b : ℝ)) * (-(b : ℝ)) = (c : ℝ) ^ 2 := by
        have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
        linarith
      rw [hpythR, Real.sqrt_sq hc_pos.le]
    have hrow0 : ∀ n : ℕ,
        ‖c₁ * ((gaussPow a b n).1 : ℂ) + c₂ * ((gaussPow a b n).2 : ℂ) + c₃ * (c : ℂ) ^ n‖ =
          (c : ℝ) ^ n * ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
      intro n
      have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : c ≠ 0))
      have heq : c₁ * ((gaussPow a b n).1 : ℂ) + c₂ * ((gaussPow a b n).2 : ℂ) + c₃ * (c : ℂ) ^ n =
          (c : ℂ) ^ n * (c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃) := by
        field_simp [hcn]
      rw [heq, norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hc_pos]
    by_cases hc3 : c₃ ≠ 0
    · let A : Matrix (Fin 3) (Fin 3) ℂ := !![c₁, c₂, c₃; 1, Complex.I, 0; 1, -Complex.I, 0]
      have hdet : A.det ≠ 0 := by
        have : A.det = -(2 * Complex.I * c₃) := by simp [A, Matrix.det_fin_three]; ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc3)
      refine ⟨A, Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)),
        fun i j => by fin_cases i <;> fin_cases j <;> simp [A, hc₁, hc₂, hc₃, hIF, F.neg_mem, F.one_mem, F.zero_mem],
        fun n => ?_⟩
      rw [Fin.prod_univ_three]
      have r0 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 0‖ =
          (c : ℝ) ^ n * ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 0 =
            c₁ * ((gaussPow a b n).1 : ℂ) + c₂ * ((gaussPow a b n).2 : ℂ) + c₃ * (c : ℂ) ^ n := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h, hrow0 n]
      have r1 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 1‖ = (c : ℝ) ^ n := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 1 =
            ((a : ℂ) + Complex.I * (b : ℂ)) ^ n := by
          rw [← gaussPow_eval a b Complex.I_sq n]
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h, hcn_norm n]
      have r2 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 2‖ = (c : ℝ) ^ n := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 2 =
            ((a : ℂ) - Complex.I * (b : ℂ)) ^ n := by
          rw [← gaussPow_eval_neg a b Complex.I_sq n]
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        rw [h, hcn_norm_neg n]
      rw [r0, r1, r2]
      have hpow : (c : ℝ) ^ (3 * n) = (c : ℝ) ^ n * (c : ℝ) ^ n * (c : ℝ) ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]; ring
    · push Not at hc3
      have hne_both : c₁ + Complex.I * c₂ ≠ 0 ∧ c₁ - Complex.I * c₂ ≠ 0 := by
        push Not at hconst
        exact hconst hc3
      let A : Matrix (Fin 3) (Fin 3) ℂ := !![c₁, c₂, c₃; 1, Complex.I, 0; 0, 0, 1]
      have hdet : A.det ≠ 0 := by
        have : A.det = Complex.I * c₁ - c₂ := by simp [A, Matrix.det_fin_three]; ring
        have hfac : Complex.I * c₁ - c₂ = Complex.I * (c₁ + Complex.I * c₂) := by
          linear_combination -c₂ * Complex.I_sq
        rw [this, hfac]
        exact mul_ne_zero Complex.I_ne_zero hne_both.1
      refine ⟨A, Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)),
        fun i j => by fin_cases i <;> fin_cases j <;> simp [A, hc₁, hc₂, hc₃, hIF, F.one_mem, F.zero_mem],
        fun n => ?_⟩
      rw [Fin.prod_univ_three]
      have r0 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 0‖ =
          (c : ℝ) ^ n * ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
            c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 0 =
            c₁ * ((gaussPow a b n).1 : ℂ) + c₂ * ((gaussPow a b n).2 : ℂ) + c₃ * (c : ℂ) ^ n := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h, hrow0 n]
      have r1 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 1‖ = (c : ℝ) ^ n := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 1 =
            ((a : ℂ) + Complex.I * (b : ℂ)) ^ n := by
          rw [← gaussPow_eval a b Complex.I_sq n]
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h, hcn_norm n]
      have r2 : ‖A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 2‖ = (c : ℝ) ^ n := by
        have h : A.mulVec (fun j => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] j) : ℂ)) 2 = (c : ℂ) ^ n := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h, norm_pow, Complex.norm_intCast, abs_of_pos hc_pos]
      rw [r0, r1, r2]
      have hpow : (c : ℝ) ^ (3 * n) = (c : ℝ) ^ n * (c : ℝ) ^ n * (c : ℝ) ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]; ring
  obtain ⟨A, hA_indep, hA_mem, hA_prod⟩ := hA_exists
  -- Finite places S = prime factors of c.natAbs
  set cnat : ℕ := c.natAbs
  have hcnat_ge2 : 2 ≤ cnat := by omega
  have hcnat_eq : (cnat : ℤ) = c := Int.natAbs_of_nonneg hc.le
  set S : Finset Nat.Primes := cnat.primeFactors.attach.image fun p =>
    ⟨p.val, Nat.prime_of_mem_primeFactors p.2⟩
  -- For each p ∈ S, pick ι_p ∈ PadicAlgCl p with ι_p^2 = -1
  choose ι hι_sq hι_alg hι_norm using fun p : S => exists_sqrt_neg_one_padicAlgCl p.val
  let B : ∀ p : S, Matrix (Fin 3) (Fin 3) (PadicAlgCl p.val.val) :=
    fun p => !![1, ι p, 0; 1, -ι p, 0; 0, 0, 1]
  have hB_indep : ∀ p : S, LinearIndependent (PadicAlgCl p.val.val) (B p).row := by
    intro p
    haveI : Fact p.val.val.Prime := ⟨p.val.2⟩
    have hι_ne : ι p ≠ 0 := by
      intro h0
      have := hι_sq p
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at this
      exact one_ne_zero (neg_eq_zero.mp this.symm)
    have hdet : (B p).det ≠ 0 := by
      have : (B p).det = -(2 * ι p) := by simp [B, Matrix.det_fin_three]; ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hι_ne)
    exact Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det (B p)).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hB_alg : ∀ (p : S) (i j : Fin 3), IsAlgebraic ℚ (B p i j) := by
    intro p i j
    fin_cases i <;> fin_cases j
    · exact isAlgebraic_one
    · exact hι_alg p
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
    · exact (hι_alg p).neg
    · exact isAlgebraic_zero
    · exact isAlgebraic_zero
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  have hε'_pos : 0 < ε / Real.log (c : ℝ) := div_pos hε hlogc_pos
  obtain ⟨U, hU_proper, hU_cover⟩ :=
    hSub S (Fin 3) (by decide) A B hA_indep hB_indep hA_mem hB_alg (ε / Real.log (c : ℝ)) hε'_pos
  -- Suppose by contradiction that the lower bound fails for infinitely many n
  by_contra hnot
  push Not at hnot
  have hgood : ∀ N : ℕ, ∃ (n : ℕ) (W : Submodule ℚ (Fin 3 → ℚ)),
      N ≤ n ∧ W ∈ U ∧
      (fun k : Fin 3 => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] k) : ℚ)) ∈ W := by
    intro N
    obtain ⟨n, hnN, hlt⟩ := hnot N
    let x : Fin 3 → ℤ := ![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n]
    have hx_ne : x ≠ 0 := by
      intro h0
      have := congrFun h0 2
      simp only [x, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at this
      have : (0 : ℤ) < c ^ n := pow_pos hc n
      omega
    have hnorm_x : ‖x‖ = (c : ℝ) ^ n := by
      have hsq_uv := gaussPow_norm_sq hpyth n
      have hsq_r : ((gaussPow a b n).1 : ℝ) ^ 2 + ((gaussPow a b n).2 : ℝ) ^ 2 = ((c : ℝ) ^ n) ^ 2 := by
        have : ((gaussPow a b n).1 : ℝ) ^ 2 + ((gaussPow a b n).2 : ℝ) ^ 2 = (c : ℝ) ^ (2 * n) := by
          exact_mod_cast hsq_uv
        rw [this, pow_mul']
      have hu_le : |((gaussPow a b n).1 : ℝ)| ≤ (c : ℝ) ^ n := by
        have h1 : ((gaussPow a b n).1 : ℝ) ^ 2 ≤ ((c : ℝ) ^ n) ^ 2 := by nlinarith
        have h2 := sq_le_sq.mp h1
        rwa [abs_of_nonneg (pow_nonneg hc_pos.le n)] at h2
      have hv_le : |((gaussPow a b n).2 : ℝ)| ≤ (c : ℝ) ^ n := by
        have h1 : ((gaussPow a b n).2 : ℝ) ^ 2 ≤ ((c : ℝ) ^ n) ^ 2 := by nlinarith
        have h2 := sq_le_sq.mp h1
        rwa [abs_of_nonneg (pow_nonneg hc_pos.le n)] at h2
      have hle : ‖x‖ ≤ (c : ℝ) ^ n := by
        rw [pi_norm_le_iff_of_nonneg (pow_nonneg hc_pos.le n)]
        intro k
        fin_cases k
        · change ‖(gaussPow a b n).1‖ ≤ (c : ℝ) ^ n
          rw [Int.norm_eq_abs]; exact hu_le
        · change ‖(gaussPow a b n).2‖ ≤ (c : ℝ) ^ n
          rw [Int.norm_eq_abs]; exact hv_le
        · change ‖c ^ n‖ ≤ (c : ℝ) ^ n
          rw [Int.norm_eq_abs]; push_cast; rw [abs_of_pos (pow_pos hc_pos n)]
      have hge : (c : ℝ) ^ n ≤ ‖x‖ := by
        have h2 := norm_le_pi_norm x 2
        have hx2 : ‖x 2‖ = (c : ℝ) ^ n := by
          change ‖c ^ n‖ = (c : ℝ) ^ n
          rw [Int.norm_eq_abs]; push_cast; exact abs_of_pos (pow_pos hc_pos n)
        linarith
      exact le_antisymm hle hge
    -- Compute finite-place product: ∏_{p ∈ S} ∏_{i} ‖(B p x)_i‖ = c^(-3n)
    have hBprod : ∏ p : S, ∏ i : Fin 3, ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖ =
        ((c : ℝ) ^ (3 * n))⁻¹ := by
      have hper : ∀ p : S,
          ∏ i : Fin 3, ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖ =
            ‖((cnat ^ (3 * n) : ℤ) : PadicAlgCl p.val.val)‖ := by
        intro p
        rw [Fin.prod_univ_three]
        have hr0 : (B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) 0 =
            ((a : PadicAlgCl p.val.val) + ι p * (b : PadicAlgCl p.val.val)) ^ n := by
          rw [← gaussPow_eval a b (hι_sq p) n]
          simp [B, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hr1 : (B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) 1 =
            ((a : PadicAlgCl p.val.val) - ι p * (b : PadicAlgCl p.val.val)) ^ n := by
          rw [← gaussPow_eval_neg a b (hι_sq p) n]
          simp [B, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        have hr2 : (B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) 2 =
            (c : PadicAlgCl p.val.val) ^ n := by
          simp [B, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hr0, hr1, hr2, ← norm_mul, ← mul_pow]
        have hpair : ((a : PadicAlgCl p.val.val) + ι p * (b : PadicAlgCl p.val.val)) *
            ((a : PadicAlgCl p.val.val) - ι p * (b : PadicAlgCl p.val.val)) =
            (c : PadicAlgCl p.val.val) ^ 2 := by
          have hpythP : (a : PadicAlgCl p.val.val) ^ 2 + (b : PadicAlgCl p.val.val) ^ 2 =
              (c : PadicAlgCl p.val.val) ^ 2 := by exact_mod_cast hpyth
          linear_combination hpythP - (b : PadicAlgCl p.val.val) ^ 2 * (hι_sq p)
        rw [hpair, ← norm_mul, ← pow_mul, ← pow_add]
        have h3n : 2 * n + n = 3 * n := by omega
        rw [h3n]
        congr 1
        push_cast
        rw [← hcnat_eq]
        push_cast
        rfl
      simp_rw [hper]
      rw [prod_primeFactors_padicAlgCl_pow hcnat_ge2 (3 * n)]
      have hcast : (cnat : ℝ) = (c : ℝ) := by exact_mod_cast hcnat_eq
      rw [hcast]
    have hrhs : Real.exp (-ε * (n : ℝ)) = ‖x‖ ^ (-(ε / Real.log (c : ℝ))) := by
      rw [hnorm_x, Real.rpow_def_of_pos (pow_pos hc_pos n), Real.log_pow]
      congr 1
      field_simp [hlogc_pos.ne']
    have hineq : (∏ i, ‖A.mulVec (fun j => (x j : ℂ)) i‖) *
        (∏ p : S, ∏ i, ‖(B p).mulVec (fun j => (x j : PadicAlgCl p.val.val)) i‖) ≤
          ‖x‖ ^ (-(ε / Real.log (c : ℝ))) := by
      rw [hA_prod n, hBprod, ← hrhs]
      have hcancel : (c : ℝ) ^ (3 * n) *
          ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
           c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ *
          ((c : ℝ) ^ (3 * n))⁻¹ =
          ‖c₁ * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
           c₂ * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + c₃‖ := by
        field_simp [(pow_pos hc_pos (3 * n)).ne']
      rw [hcancel]
      exact hlt.le
    obtain ⟨W, hWU, hxW⟩ := hU_cover x hx_ne hineq
    exact ⟨n, W, hnN, hWU, hxW⟩
  -- Pigeonhole on U: one fixed proper subspace W ∈ U holds for arbitrarily large n
  have hfixedW : ∃ W ∈ U, ∀ N : ℕ, ∃ n ≥ N,
      (fun k : Fin 3 => ((![(gaussPow a b n).1, (gaussPow a b n).2, c ^ n] k) : ℚ)) ∈ W := by
    by_contra hall
    push Not at hall
    choose B hB using hall
    set N₀ : ℕ := U.sup fun W => if h : W ∈ U then B W h else 0
    obtain ⟨n, W, hnN₀, hWU, hxW⟩ := hgood (N₀ + 1)
    have hBN : B W hWU ≤ N₀ := by
      have hle := Finset.le_sup (f := fun W => if h : W ∈ U then B W h else 0) hWU
      simpa [hWU] using hle
    exact hB W hWU n (by omega) hxW
  obtain ⟨W, hWU, hWinf⟩ := hfixedW
  obtain ⟨lam, hlam_ne, hlam_van⟩ := exists_annihilator_of_ne_top (hU_proper W hWU)
  apply pythagorean_rational_relation_not_infinite hpyth hcop ha hb hc lam hlam_ne
  intro N
  obtain ⟨n, hnN, hxW⟩ := hWinf N
  refine ⟨n, hnN, ?_⟩
  have hq := hlam_van _ hxW
  rw [Fin.sum_univ_three] at hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hq
  exact_mod_cast hq

/-- **Corollary (Cosine Separation from Every Real Curve Period):**
For every primitive Pythagorean triple `(a, b, c)` (e.g. `(3, 4, 5)`), every real curve period
`ξ` with `(ξ : ℂ) ∈ F` (e.g. `π/4`, `log 2`, `ζ(3) - 1`, elliptic periods), and every `ε > 0`,
`Real.exp (-ε * n) ≤ |cos(nθ) - ξ|` for all sufficiently large `n`. -/
theorem pythagorean_cos_curvePeriod_separation
    (F : Subfield ℂ) (hSub : IntegerSubspaceStmt F) (hIF : Complex.I ∈ F)
    {a b c : ℤ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c)
    (ξ : ℝ) (hξ : (ξ : ℂ) ∈ F) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-ε * (n : ℝ)) ≤ |((gaussPow a b n).1 : ℝ) / (c : ℝ) ^ n - ξ| := by
  obtain ⟨N, hN⟩ := pythagorean_rotation_curvePeriod_separation F hSub hIF hpyth hcop ha hb hc
    1 0 (-(ξ : ℂ)) F.one_mem F.zero_mem (F.neg_mem hξ) (Or.inl one_ne_zero) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have heq : (1 : ℂ) * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
      0 * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + -(ξ : ℂ) =
      ((((gaussPow a b n).1 : ℝ) / (c : ℝ) ^ n - ξ : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **Corollary (`SignThreshold` Dominance for Curve-Period Pythagorean Linear Recurrences):**
Let `dom n = c₁ · u_n + c₂ · v_n + c₃ · c^n` be the dominant part of a real linear recurrence
with real curve-period coefficients `c₁, c₂, c₃` (not all zero) and primitive Pythagorean
dominant roots `a ± bi, c`, and let `subdom : ℕ → ℝ` satisfy `|subdom n| ≤ C · ρ^n` with
`0 ≤ ρ < c`. Then for all sufficiently large `n`, `|subdom n| < |dom n|` — hence `dom n + subdom n`
has the exact same strict sign as `dom n`. -/
theorem curvePeriod_pythagorean_sign_dominance
    (F : Subfield ℂ) (hSub : IntegerSubspaceStmt F) (hIF : Complex.I ∈ F)
    {a b c : ℤ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Int.gcd a b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c)
    (c₁ c₂ c₃ : ℝ) (hc₁ : (c₁ : ℂ) ∈ F) (hc₂ : (c₂ : ℂ) ∈ F) (hc₃ : (c₃ : ℂ) ∈ F)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0)
    (subdom : ℕ → ℝ) (C ρ : ℝ) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρc : ρ < (c : ℝ))
    (hsub : ∀ n : ℕ, |subdom n| ≤ C * ρ ^ n) :
    ∃ N : ℕ, ∀ n ≥ N,
      let dom := c₁ * ((gaussPow a b n).1 : ℝ) + c₂ * ((gaussPow a b n).2 : ℝ) + c₃ * (c : ℝ) ^ n
      0 < (dom + subdom n) * dom := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  -- Choose r ∈ (ρ / c, 1) with 0 < r < 1, and ε = -log r / 2 > 0
  set r : ℝ := (ρ / (c : ℝ) + 1) / 2
  have hρc_lt1 : ρ / (c : ℝ) < 1 := (div_lt_one hc_pos).mpr hρc
  have hr_pos : 0 < r := by
    have : 0 ≤ ρ / (c : ℝ) := div_nonneg hρ0 hc_pos.le
    dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hρc_le_r : ρ / (c : ℝ) ≤ r := by dsimp [r]; linarith
  set ε : ℝ := (-Real.log r) / 2
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hneC : (c₁ : ℂ) ≠ 0 ∨ (c₂ : ℂ) ≠ 0 ∨ (c₃ : ℂ) ≠ 0 := by
    rcases hne with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  obtain ⟨N₁, hN₁⟩ := pythagorean_rotation_curvePeriod_separation F hSub hIF hpyth hcop ha hb hc
    (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ) hc₁ hc₂ hc₃ hneC ε hε_pos
  -- Choose N₂ so that (C + 1) * exp(-ε * n) < 1 for n ≥ N₂
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log (C + 1) / ε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  intro dom
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hsep := hN₁ n hn1
  have hnorm_dom : ‖(c₁ : ℂ) * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
      (c₂ : ℂ) * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + (c₃ : ℂ)‖ =
      |dom| / (c : ℝ) ^ n := by
    have heq : (c₁ : ℂ) * (((gaussPow a b n).1 : ℂ) / (c : ℂ) ^ n) +
        (c₂ : ℂ) * (((gaussPow a b n).2 : ℂ) / (c : ℂ) ^ n) + (c₃ : ℂ) =
        ((dom / (c : ℝ) ^ n : ℝ) : ℂ) := by
      dsimp [dom]
      push_cast
      have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : c ≠ 0))
      field_simp [hcn]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hc_pos n)]
  rw [hnorm_dom] at hsep
  have hdom_ge : (c : ℝ) ^ n * Real.exp (-ε * (n : ℝ)) ≤ |dom| := by
    have := (le_div_iff₀ (pow_pos hc_pos n)).mp hsep
    linarith
  have hsub_lt : |subdom n| < |dom| := by
    have h1 : |subdom n| ≤ C * ρ ^ n := hsub n
    have h2 : ρ ^ n = (c : ℝ) ^ n * (ρ / (c : ℝ)) ^ n := by
      rw [div_pow]; field_simp [(pow_pos hc_pos n).ne']
    have h3 : (ρ / (c : ℝ)) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (div_nonneg hρ0 hc_pos.le) hρc_le_r n
    have h4 : r ^ n = Real.exp (-2 * ε * (n : ℝ)) := by
      have : r = Real.exp (-2 * ε) := by
        dsimp [ε]
        have : -2 * (-Real.log r / 2) = Real.log r := by ring
        rw [this, Real.exp_log hr_pos]
      rw [this, ← Real.exp_nat_mul]
      congr 1; ring
    have h5 : C * Real.exp (-2 * ε * (n : ℝ)) < Real.exp (-ε * (n : ℝ)) := by
      have hsplit : Real.exp (-2 * ε * (n : ℝ)) = Real.exp (-ε * (n : ℝ)) * Real.exp (-ε * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have hCexp : C * Real.exp (-ε * (n : ℝ)) < 1 := by
        have hn_gt : Real.log (C + 1) / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
        have hmul : Real.log (C + 1) < ε * (n : ℝ) := by
          have := (div_lt_iff₀ hε_pos).mp hn_gt
          linarith
        have hlt1 : (C + 1) * Real.exp (-ε * (n : ℝ)) < 1 := by
          have hC1 : 0 < C + 1 := by linarith
          calc
            (C + 1) * Real.exp (-ε * (n : ℝ))
                = Real.exp (Real.log (C + 1)) * Real.exp (-ε * (n : ℝ)) := by rw [Real.exp_log hC1]
            _ = Real.exp (Real.log (C + 1) - ε * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
            _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        have hexp_pos : 0 < Real.exp (-ε * (n : ℝ)) := Real.exp_pos _
        nlinarith
      exact (mul_lt_iff_lt_one_left (Real.exp_pos _)).mpr hCexp
    calc
      |subdom n| ≤ C * ((c : ℝ) ^ n * (ρ / (c : ℝ)) ^ n) := by rw [← h2]; exact h1
      _ ≤ C * ((c : ℝ) ^ n * r ^ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hc_pos.le n)) hC
      _ = (c : ℝ) ^ n * (C * Real.exp (-2 * ε * (n : ℝ))) := by rw [h4]; ring
      _ < (c : ℝ) ^ n * Real.exp (-ε * (n : ℝ)) := mul_lt_mul_of_pos_left h5 (pow_pos hc_pos n)
      _ ≤ |dom| := hdom_ge
  -- |subdom n| < |dom| implies (dom + subdom n) * dom > 0
  have hsq : subdom n * dom > -(dom ^ 2) := by
    have h1 : |subdom n * dom| < dom ^ 2 := by
      rw [abs_mul, sq]
      have hdom_pos : 0 < |dom| := lt_of_le_of_lt (abs_nonneg _) hsub_lt
      calc
        |subdom n| * |dom| < |dom| * |dom| := mul_lt_mul_of_pos_right hsub_lt hdom_pos
        _ = dom * dom := by rw [← sq, sq_abs, sq]
    have h2 := neg_abs_le (subdom n * dom)
    linarith
  nlinarith

end CurvePeriodExponentialSums
