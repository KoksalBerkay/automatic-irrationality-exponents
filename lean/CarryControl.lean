import Mathlib
import HankelDigitRank

open Finset Filter Topology

/-!
# Carries: the dictionary between real and function-field approximations

Let `a : ℕ → ℤ` be bounded, `|a n| ≤ B`, let `b ≥ 2`, and let `ξ = ∑ a_n b^{-(n+1)}`.
For an integer polynomial `g = ∑_{i ≤ D} g_i X^i` put `q = g(b)`. For any integer `P` the
*carry sequence* of the pair `(g, P)` is
`h_n = ∑_i g_i A_{n+i} − b^n P`, where `A_n = ∑_{m<n} a_m b^{n-1-m}` is the integer formed by
the first `n` digits. Then

* `carry_succ`: `∑_i g_i a_{n+i} = h_{n+1} − b h_n` for every `n`, that is `g(S) a = (S − b) h`;
* `carry_eq`: `h_n = b^n (q ξ − P) − ∑_i g_i T_{n+i}` with tails `|T_m| ≤ B/(b−1)`;

so `|q ξ − P|` is small exactly when the carries stay bounded on a long window
(`carry_bound`, `approx_of_carry`), and the carries vanish on `[0, J]` exactly when `g` is an
exact recurrence for `a` on `[0, J)` (`carry_zero_iff`), that is, when the approximation comes
from a Padé approximant of `∑ a_n z^n`. The reverse transference problem is to show that, for
automatic `a`, nonzero bounded carries cannot produce better approximations than exact
recurrences.

`irrationalityBound_of_chain` is the upper-bound half: a chain of approximations with
consecutive cross-determinants nonzero bounds the irrationality exponent.
`irrationalityBound_of_recurrence_chain` combines it with the dictionary: a chain of exact
integer recurrences of `a` whose heights are small compared with their windows bounds
`μ(ξ)` from above. With the lower bound of `BaseFreeTransference`, this gives
`μ(ξ_b(a)) = μ_{ℚ((z⁻¹))}(f_a)` whenever the convergents of `f_a` have subexponential height.
-/

namespace CarryControl

/-- `prefixInt b a n = ∑_{m<n} a m * b^(n-1-m)`, the integer whose base-`b` digits are
`a 0, …, a (n-1)`. -/
def prefixInt (b : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => b * prefixInt b a n + a n

/-- The tail `T_n = b^n ξ − A_n`. -/
noncomputable def tailVal (b : ℕ) (a : ℕ → ℤ) (ξ : ℝ) (n : ℕ) : ℝ :=
  (b : ℝ) ^ n * ξ - (prefixInt b a n : ℝ)

/-- The value `g(b) = ∑_{i ≤ D} g_i b^i`. -/
def evalAt (b : ℤ) (g : ℕ → ℤ) (D : ℕ) : ℤ := ∑ i ∈ range (D + 1), g i * b ^ i

/-- The carry sequence `h_n = ∑_{i ≤ D} g_i A_{n+i} − b^n P` of the approximation `(g, P)`. -/
def carry (b : ℤ) (a : ℕ → ℤ) (g : ℕ → ℤ) (D : ℕ) (P : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (D + 1), g i * prefixInt b a (n + i) - b ^ n * P

/-- `g(S) a = (S − b) h`: the recurrence residual equals the carry difference. -/
theorem carry_succ (b : ℤ) (a g : ℕ → ℤ) (D : ℕ) (P : ℤ) (n : ℕ) :
    carry b a g D P (n + 1) =
      b * carry b a g D P n + ∑ i ∈ range (D + 1), g i * a (n + i) := by
  unfold carry
  have h : ∀ i, prefixInt b a (n + 1 + i) = b * prefixInt b a (n + i) + a (n + i) := by
    intro i
    rw [show n + 1 + i = (n + i) + 1 by omega]
    rfl
  simp_rw [h, mul_add, sum_add_distrib, mul_sub, mul_sum]
  rw [pow_succ]
  have : ∀ i ∈ range (D + 1), g i * (b * prefixInt b a (n + i)) =
      b * (g i * prefixInt b a (n + i)) := fun i _ => by ring
  rw [sum_congr rfl this]
  ring

/-- `h_n = b^n (g(b) ξ − P) − ∑_i g_i T_{n+i}`. -/
theorem carry_eq (b : ℕ) (a g : ℕ → ℤ) (D : ℕ) (P : ℤ) (ξ : ℝ) (n : ℕ) :
    (carry b a g D P n : ℝ) =
      (b : ℝ) ^ n * ((evalAt b g D : ℝ) * ξ - P) -
        ∑ i ∈ range (D + 1), (g i : ℝ) * tailVal b a ξ (n + i) := by
  unfold carry evalAt tailVal
  push_cast
  rw [mul_sub, sum_mul, mul_sum]
  have : ∀ i ∈ range (D + 1), (g i : ℝ) * ((b : ℝ) ^ (n + i) * ξ - (prefixInt b a (n + i) : ℝ)) =
      (b : ℝ) ^ n * ((g i : ℝ) * (b : ℝ) ^ i * ξ) - (g i : ℝ) * (prefixInt b a (n + i) : ℝ) := by
    intro i _; rw [pow_add]; ring
  rw [sum_congr rfl this, sum_sub_distrib]
  ring

/-- The tail `T_n` is the value of the shifted series `∑_m a_{n+m} b^{-(m+1)}`. -/
theorem hasSum_tail {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) (n : ℕ) :
    HasSum (fun m => (a (n + m) : ℝ) / (b : ℝ) ^ (m + 1)) (tailVal b a ξ n) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  induction n with
  | zero =>
    simp only [zero_add]
    simpa [tailVal, prefixInt] using hξ
  | succ n ih =>
    have h1 := (hasSum_nat_add_iff' 1).mpr ih
    simp only [range_one, sum_singleton, add_zero, zero_add, pow_one] at h1
    have h2 := h1.mul_left (b : ℝ)
    have hT : tailVal b a ξ (n + 1) = (b : ℝ) * (tailVal b a ξ n - (a n : ℝ) / (b : ℝ)) := by
      unfold tailVal
      simp only [prefixInt]
      push_cast
      field_simp
      ring
    rw [hT]
    have hf : (fun i => (b : ℝ) * ((a (n + (i + 1)) : ℝ) / (b : ℝ) ^ (i + 1 + 1))) =
        fun m => (a (n + 1 + m) : ℝ) / (b : ℝ) ^ (m + 1) := by
      funext m
      rw [show n + (m + 1) = n + 1 + m by omega, pow_succ]
      field_simp
    rw [hf] at h2
    exact h2

/-- Tails are bounded: `|T_n| ≤ B / (b − 1)`. -/
theorem abs_tail_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {B : ℝ} (ha : ∀ m, |(a m : ℝ)| ≤ B)
    {ξ : ℝ} (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) (n : ℕ) :
    |tailVal b a ξ n| ≤ B / ((b : ℝ) - 1) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := by linarith
  have hr : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hgeom : HasSum (fun m : ℕ => B / (b : ℝ) * ((b : ℝ)⁻¹) ^ m) (B / ((b : ℝ) - 1)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (B / (b : ℝ))
    have heq : B / (b : ℝ) * (1 - (b : ℝ)⁻¹)⁻¹ = B / ((b : ℝ) - 1) := by
      rw [show (1 : ℝ) - (b : ℝ)⁻¹ = ((b : ℝ) - 1) / b by field_simp, inv_div]
      field_simp
    rw [heq] at this
    exact this
  have hterm : ∀ m : ℕ, B / (b : ℝ) * ((b : ℝ)⁻¹) ^ m = B / (b : ℝ) ^ (m + 1) := by
    intro m; rw [inv_pow, pow_succ]; field_simp
  simp_rw [hterm] at hgeom
  have ht := hasSum_tail hb hξ n
  rw [abs_le]
  constructor
  · have := hasSum_le (fun m => ?_) hgeom.neg ht
    · linarith
    · have := ha (n + m)
      rw [abs_le] at this
      show -(B / (b : ℝ) ^ (m + 1)) ≤ (a (n + m) : ℝ) / (b : ℝ) ^ (m + 1)
      rw [← neg_div]
      exact div_le_div_of_nonneg_right this.1 (by positivity)
  · refine hasSum_le (fun m => ?_) ht hgeom
    have := ha (n + m)
    rw [abs_le] at this
    exact div_le_div_of_nonneg_right this.2 (by positivity)

/-- Bounded carries from a good approximation: `|h_n| ≤ b^n |g(b)ξ − P| + (∑|g_i|) B/(b−1)`. -/
theorem carry_bound {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {B : ℝ} (ha : ∀ m, |(a m : ℝ)| ≤ B)
    {ξ : ℝ} (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ)
    (g : ℕ → ℤ) (D : ℕ) (P : ℤ) (n : ℕ) :
    |(carry b a g D P n : ℝ)| ≤
      (b : ℝ) ^ n * |(evalAt b g D : ℝ) * ξ - P| +
        (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (B / ((b : ℝ) - 1)) := by
  rw [carry_eq]
  have hsum : |∑ i ∈ range (D + 1), (g i : ℝ) * tailVal b a ξ (n + i)| ≤
      (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (B / ((b : ℝ) - 1)) := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_tail_le hb ha hξ _) (abs_nonneg _)
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
  calc _ ≤ |(b : ℝ) ^ n * ((evalAt b g D : ℝ) * ξ - P)| +
        |∑ i ∈ range (D + 1), (g i : ℝ) * tailVal b a ξ (n + i)| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg hpow]; linarith

/-- A bounded carry gives a good approximation: `b^n |g(b)ξ − P| ≤ |h_n| + (∑|g_i|) B/(b−1)`. -/
theorem approx_of_carry {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {B : ℝ} (ha : ∀ m, |(a m : ℝ)| ≤ B)
    {ξ : ℝ} (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ)
    (g : ℕ → ℤ) (D : ℕ) (P : ℤ) (n : ℕ) :
    (b : ℝ) ^ n * |(evalAt b g D : ℝ) * ξ - P| ≤
      |(carry b a g D P n : ℝ)| + (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (B / ((b : ℝ) - 1)) := by
  have h := carry_eq b a g D P ξ n
  have hsum : |∑ i ∈ range (D + 1), (g i : ℝ) * tailVal b a ξ (n + i)| ≤
      (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (B / ((b : ℝ) - 1)) := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_tail_le hb ha hξ _) (abs_nonneg _)
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
  have : (b : ℝ) ^ n * ((evalAt b g D : ℝ) * ξ - P) =
      (carry b a g D P n : ℝ) + ∑ i ∈ range (D + 1), (g i : ℝ) * tailVal b a ξ (n + i) := by
    rw [h]; ring
  rw [← abs_of_nonneg hpow, ← abs_mul, this]
  exact (abs_add_le _ _).trans (by linarith)

/-- Carries vanish exactly on exact recurrences: if `h_0 = 0`, then `h_n = 0` for all `n ≤ J`
if and only if `g(S) a = 0` on `[0, J)`. -/
theorem carry_zero_iff (b : ℤ) (a g : ℕ → ℤ) (D : ℕ) (P : ℤ)
    (h0 : carry b a g D P 0 = 0) (J : ℕ) :
    (∀ n ≤ J, carry b a g D P n = 0) ↔
      (∀ n < J, ∑ i ∈ range (D + 1), g i * a (n + i) = 0) := by
  constructor
  · intro hz n hn
    have h1 := carry_succ b a g D P n
    rw [hz (n + 1) (by omega), hz n (by omega)] at h1
    linarith
  · intro hrec n hn
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [carry_succ, ih (by omega), hrec n (by omega)]
      ring

/-- The natural numerator `P = ∑ g_i A_i` makes the carry start at `0`. -/
theorem carry_zero_start (b : ℤ) (a g : ℕ → ℤ) (D : ℕ) :
    carry b a g D (∑ i ∈ range (D + 1), g i * prefixInt b a i) 0 = 0 := by
  simp [carry]

/-- An exact integer recurrence of a bounded sequence on `[0, J)` gives the rational
approximation `|g(b) ξ − P| ≤ (∑|g_i|) B / ((b − 1) b^J)`, for any base `b ≥ 2` and any signed
bounded integer sequence. -/
theorem approx_of_recurrence {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {B : ℝ}
    (ha : ∀ m, |(a m : ℝ)| ≤ B) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ)
    (g : ℕ → ℤ) (D J : ℕ) (hrec : ∀ n < J, ∑ i ∈ range (D + 1), g i * a (n + i) = 0) :
    (b : ℝ) ^ J * |(evalAt b g D : ℝ) * ξ - (∑ i ∈ range (D + 1), g i * prefixInt b a i : ℤ)| ≤
      (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (B / ((b : ℝ) - 1)) := by
  have hz := (carry_zero_iff (b : ℤ) a g D _ (carry_zero_start _ a g D) J).mpr hrec J le_rfl
  have := approx_of_carry hb ha hξ g D (∑ i ∈ range (D + 1), g i * prefixInt b a i) J
  rw [hz] at this
  simpa using this

/-! ## Upper bounds for the irrationality exponent from approximation chains -/

/-- One step: if `q₀ |q_j ξ − p_j| < 1/2` and `q₀ |q_{j+1} ξ − p_{j+1}| < 1/2` and the two
approximations are distinct as fractions, then `|q₀ ξ − P| ≥ min(1/q_j, 1/q_{j+1}) / 2`. -/
lemma chain_step {ξ : ℝ} {p q : ℕ → ℤ} (hq : ∀ j, 0 < q j)
    (hind : ∀ j, p j * q (j + 1) ≠ p (j + 1) * q j) {q₀ : ℕ} (hq₀ : 0 < q₀) (P : ℤ) (j : ℕ)
    (h1 : (q₀ : ℝ) * |(q j : ℝ) * ξ - p j| < 1 / 2)
    (h2 : (q₀ : ℝ) * |(q (j + 1) : ℝ) * ξ - p (j + 1)| < 1 / 2) :
    min (1 / (q j : ℝ)) (1 / (q (j + 1) : ℝ)) / 2 ≤ |(q₀ : ℝ) * ξ - P| := by
  have key : ∀ i, P * q i ≠ p i * q₀ → (q₀ : ℝ) * |(q i : ℝ) * ξ - p i| < 1 / 2 →
      1 / (q i : ℝ) / 2 ≤ |(q₀ : ℝ) * ξ - P| := by
    intro i hne hi
    have hqi : (0 : ℝ) < q i := by exact_mod_cast hq i
    have hint : (1 : ℝ) ≤ |((P * q i - p i * q₀ : ℤ) : ℝ)| := by
      have : P * q i - p i * q₀ ≠ 0 := sub_ne_zero.mpr hne
      exact_mod_cast Int.one_le_abs this
    have hexp : ((P * q i - p i * q₀ : ℤ) : ℝ) =
        (q₀ : ℝ) * ((q i : ℝ) * ξ - p i) - (q i : ℝ) * ((q₀ : ℝ) * ξ - P) := by
      push_cast; ring
    rw [hexp] at hint
    have := (abs_sub _ _).trans' hint
    rw [abs_mul, abs_mul, abs_of_pos hqi] at this
    have h3 : (1 : ℝ) / 2 ≤ (q i : ℝ) * |(q₀ : ℝ) * ξ - P| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ q₀)] at this; linarith
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have hqj : (0 : ℝ) < q j := by exact_mod_cast hq j
  have hqj1 : (0 : ℝ) < q (j + 1) := by exact_mod_cast hq (j + 1)
  by_cases hne : P * q j ≠ p j * q₀
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (key j hne h1)
  · have hne := not_not.mp hne
    have hne2 : P * q (j + 1) ≠ p (j + 1) * q₀ := by
      intro h
      apply hind j
      have hq0 : (q₀ : ℤ) ≠ 0 := by exact_mod_cast hq₀.ne'
      have hPj : P * q j * q (j + 1) = p j * q₀ * q (j + 1) := by rw [hne]
      have hPj1 : P * q (j + 1) * q j = p (j + 1) * q₀ * q j := by rw [h]
      apply mul_left_cancel₀ hq0
      linear_combination hPj1 - hPj
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (key _ hne2 h2)

/-- **Chain criterion.** Let `(p_j, q_j)` be integer pairs with `q_j > 0`, consecutive pairs
distinct as fractions, `|q_j ξ − p_j| ≤ e^{-β_j}` and `q_j ≤ e^{α_j}`, where `β` is monotone and
tends to `∞`. If `α_{j+1} ≤ κ β_j` and `α_{j+2} ≤ κ β_j` for all large `j`, then `κ + 1` is an
irrationality bound for `ξ`. -/
theorem irrationalityBound_of_chain {ξ κ : ℝ} (hκ : 0 ≤ κ) {p q : ℕ → ℤ} (hq : ∀ j, 0 < q j)
    (hind : ∀ j, p j * q (j + 1) ≠ p (j + 1) * q j) {α β : ℕ → ℝ}
    (happrox : ∀ j, |(q j : ℝ) * ξ - p j| ≤ Real.exp (-β j))
    (hqα : ∀ j, (q j : ℝ) ≤ Real.exp (α j))
    (hβmono : Monotone β) (hβ : Tendsto β atTop atTop) {j₀ : ℕ}
    (hαβ : ∀ j ≥ j₀, α (j + 1) ≤ κ * β j ∧ α (j + 2) ≤ κ * β j) :
    HankelDigitRank.HasIrrationalityBound ξ (κ + 1) := by
  -- constants
  set c₁ : ℝ := min (Real.exp (-α (j₀ + 1))) (Real.exp (-α (j₀ + 2))) / 2 with hc₁
  set c₂ : ℝ := (2 : ℝ) ^ (-κ) / 2 with hc₂
  have hc₁pos : 0 < c₁ := by positivity
  have hc₂pos : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁pos hc₂pos, fun q₀ hq₀ P => ?_⟩
  have hq₀r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hq₀1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  -- reduce to a bound on |q₀ ξ − P|
  suffices hmain : min c₁ c₂ * (q₀ : ℝ) ^ (-κ) ≤ |(q₀ : ℝ) * ξ - P| by
    have hrw : |ξ - (P : ℝ) / q₀| = |(q₀ : ℝ) * ξ - P| / q₀ := by
      rw [show ξ - (P : ℝ) / q₀ = ((q₀ : ℝ) * ξ - P) / q₀ by field_simp, abs_div,
        abs_of_pos hq₀r]
    rw [hrw, le_div_iff₀ hq₀r, mul_assoc, ← Real.rpow_add_one hq₀r.ne']
    rw [show -(κ + 1) + 1 = -κ by ring]
    exact hmain
  -- the set of good indices
  have hev : ∃ j, (q₀ : ℝ) * Real.exp (-β j) < 1 / 2 := by
    have := (hβ.eventually_gt_atTop (Real.log (2 * q₀))).exists
    obtain ⟨j, hj⟩ := this
    refine ⟨j, ?_⟩
    have h2q : 0 < 2 * (q₀ : ℝ) := by positivity
    have : Real.exp (-β j) < 1 / (2 * q₀) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), one_div, inv_inv]
      calc 2 * (q₀ : ℝ) = Real.exp (Real.log (2 * q₀)) := (Real.exp_log h2q).symm
        _ < Real.exp (β j) := Real.exp_lt_exp.mpr hj
    calc (q₀ : ℝ) * Real.exp (-β j) < q₀ * (1 / (2 * q₀)) :=
          mul_lt_mul_of_pos_left this hq₀r
      _ = 1 / 2 := by field_simp
  classical
  let jm := Nat.find hev
  have hjm : (q₀ : ℝ) * Real.exp (-β jm) < 1 / 2 := Nat.find_spec hev
  have good : ∀ j ≥ jm, (q₀ : ℝ) * |(q j : ℝ) * ξ - p j| < 1 / 2 := by
    intro j hj
    calc (q₀ : ℝ) * |(q j : ℝ) * ξ - p j| ≤ q₀ * Real.exp (-β j) :=
          mul_le_mul_of_nonneg_left (happrox j) hq₀r.le
      _ ≤ q₀ * Real.exp (-β jm) := by
          gcongr; exact hβmono hj
      _ < 1 / 2 := hjm
  have hpowle : (q₀ : ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq₀1 (by linarith)
  have hpowpos : 0 < (q₀ : ℝ) ^ (-κ) := Real.rpow_pos_of_pos hq₀r _
  have hexpα : ∀ j, Real.exp (-α j) ≤ 1 / (q j : ℝ) := by
    intro j
    have hqj : (0 : ℝ) < q j := by exact_mod_cast hq j
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hqj (hqα j)
  by_cases hcase : jm ≤ j₀
  · -- small q₀: use the fixed index j₀ + 1
    have hs := chain_step hq hind hq₀ P (j₀ + 1) (good _ (by omega)) (good _ (by omega))
    have : c₁ ≤ |(q₀ : ℝ) * ξ - P| := by
      refine le_trans ?_ hs
      rw [hc₁]
      gcongr
      · exact hexpα _
      · exact hexpα _
    calc min c₁ c₂ * (q₀ : ℝ) ^ (-κ) ≤ c₁ * 1 :=
          mul_le_mul (min_le_left _ _) hpowle hpowpos.le hc₁pos.le
      _ ≤ _ := by linarith
  · have hcase := not_le.mp hcase
    -- jm ≥ j₀ + 1, minimality at jm − 1
    obtain ⟨i, hi⟩ : ∃ i, jm = i + 1 := ⟨jm - 1, by omega⟩
    have hi0 : j₀ ≤ i := by omega
    have hnot : ¬ ((q₀ : ℝ) * Real.exp (-β i) < 1 / 2) := Nat.find_min hev (by omega)
    have hnot := not_lt.mp hnot
    have hβi : Real.exp (β i) ≤ 2 * q₀ := by
      have he : Real.exp (-β i) * Real.exp (β i) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (β i) := Real.exp_pos _
      nlinarith
    have hs := chain_step hq hind hq₀ P (i + 1) (good _ (by omega)) (good _ (by omega))
    obtain ⟨hα1, hα2⟩ := hαβ i hi0
    -- exp(−α) ≥ exp(−κ β_i) = exp(β_i)^(−κ) ≥ (2 q₀)^(−κ)
    have hlow : (2 * (q₀ : ℝ)) ^ (-κ) ≤ Real.exp (-(κ * β i)) := by
      rw [show -(κ * β i) = β i * (-κ) by ring, Real.exp_mul]
      exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hβi (by linarith)
    have hA : (2 * (q₀ : ℝ)) ^ (-κ) ≤ Real.exp (-α (i + 1)) :=
      hlow.trans (Real.exp_le_exp.mpr (by linarith))
    have hB : (2 * (q₀ : ℝ)) ^ (-κ) ≤ Real.exp (-α (i + 1 + 1)) :=
      hlow.trans (Real.exp_le_exp.mpr (by linarith))
    have h2 : (2 * (q₀ : ℝ)) ^ (-κ) / 2 ≤ |(q₀ : ℝ) * ξ - P| := by
      refine le_trans ?_ hs
      gcongr
      exact le_min (hA.trans (hexpα _)) (hB.trans (hexpα _))
    rw [Real.mul_rpow (by norm_num) hq₀r.le] at h2
    calc min c₁ c₂ * (q₀ : ℝ) ^ (-κ) ≤ c₂ * (q₀ : ℝ) ^ (-κ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpowpos.le
      _ = (2 : ℝ) ^ (-κ) * (q₀ : ℝ) ^ (-κ) / 2 := by rw [hc₂]; ring
      _ ≤ _ := h2

/-- The value of a coefficient sequence is at most its `ℓ¹`-norm times `b^D`. -/
lemma evalAt_le {b : ℕ} (hb : 2 ≤ b) (g : ℕ → ℤ) (D : ℕ) :
    ((evalAt b g D : ℤ) : ℝ) ≤ (∑ i ∈ range (D + 1), |(g i : ℝ)|) * (b : ℝ) ^ D := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  unfold evalAt
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hiD : i ≤ D := by have := mem_range.mp hi; omega
  have hpow : (b : ℝ) ^ i ≤ (b : ℝ) ^ D := pow_le_pow_right₀ hb1 hiD
  calc (g i : ℝ) * (b : ℝ) ^ i ≤ |(g i : ℝ)| * (b : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

/-- **Reverse criterion.** Let `a` be a bounded integer sequence, `|a n| ≤ B`, `ξ = ∑ a_n b^{-(n+1)}`,
and let `g_j` (`j ∈ ℕ`) be integer recurrences of `a`: `∑_{i ≤ D_j} g_{j,i} a_{n+i} = 0` for
`n < W_j`, with `∑_i |g_{j,i}| ≤ G_j`. Put `q_j = g_j(b) > 0` and `p_j = ∑_i g_{j,i} A_i`, assume
consecutive fractions `p_j/q_j` are distinct, and write `β_j = W_j log b − log(G_j B/(b−1))`,
assumed monotone and unbounded. If `log G_{j+1} + D_{j+1} log b ≤ κ β_j` and
`log G_{j+2} + D_{j+2} log b ≤ κ β_j` for large `j`, then `κ + 1` is an irrationality bound
for `ξ`. With `G_j = e^{o(D_j)}` and `W_j ≈ D_{j+1}` (convergents) this reads
`μ(ξ) ≤ 1 + limsup D_{j+1}/D_j`. -/
theorem irrationalityBound_of_recurrence_chain {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {B : ℝ}
    (hBpos : 0 < B) (ha : ∀ m, |(a m : ℝ)| ≤ B) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) {κ : ℝ} (hκ : 0 ≤ κ)
    (g : ℕ → ℕ → ℤ) (D W : ℕ → ℕ)
    (hrec : ∀ j, ∀ n < W j, ∑ i ∈ range (D j + 1), g j i * a (n + i) = 0)
    (G : ℕ → ℝ) (hG : ∀ j, ∑ i ∈ range (D j + 1), |(g j i : ℝ)| ≤ G j) (hG1 : ∀ j, 1 ≤ G j)
    (hq : ∀ j, 0 < evalAt b (g j) (D j))
    (hind : ∀ j, (∑ i ∈ range (D j + 1), g j i * prefixInt b a i) * evalAt b (g (j + 1)) (D (j + 1))
      ≠ (∑ i ∈ range (D (j + 1) + 1), g (j + 1) i * prefixInt b a i) * evalAt b (g j) (D j))
    (hβmono : Monotone fun j => (W j : ℝ) * Real.log b - Real.log (G j * (B / ((b : ℝ) - 1))))
    (hβ : Tendsto (fun j => (W j : ℝ) * Real.log b - Real.log (G j * (B / ((b : ℝ) - 1))))
      atTop atTop) {j₀ : ℕ}
    (hαβ : ∀ j ≥ j₀,
      Real.log (G (j + 1)) + (D (j + 1) : ℝ) * Real.log b ≤
          κ * ((W j : ℝ) * Real.log b - Real.log (G j * (B / ((b : ℝ) - 1)))) ∧
      Real.log (G (j + 2)) + (D (j + 2) : ℝ) * Real.log b ≤
          κ * ((W j : ℝ) * Real.log b - Real.log (G j * (B / ((b : ℝ) - 1))))) :
    HankelDigitRank.HasIrrationalityBound ξ (κ + 1) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set C : ℝ := B / ((b : ℝ) - 1) with hC
  have hCpos : 0 < C := div_pos hBpos hb1
  refine irrationalityBound_of_chain hκ (p := fun j => ∑ i ∈ range (D j + 1), g j i * prefixInt b a i)
    (q := fun j => evalAt b (g j) (D j)) hq hind
    (α := fun j => Real.log (G j) + (D j : ℝ) * Real.log b)
    (β := fun j => (W j : ℝ) * Real.log b - Real.log (G j * C)) (fun j => ?_) (fun j => ?_)
    hβmono hβ (j₀ := j₀) (fun j hj => ?_)
  · -- approximation from the exact recurrence
    have h := approx_of_recurrence hb ha hξ (g j) (D j) (W j) (hrec j)
    have hGj : 0 < G j := lt_of_lt_of_le one_pos (hG1 j)
    have hexp : Real.exp (-((W j : ℝ) * Real.log b - Real.log (G j * C))) =
        G j * C / (b : ℝ) ^ (W j) := by
      rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), mul_comm (W j : ℝ),
        Real.exp_mul, Real.exp_log hbpos, Real.rpow_natCast]
    rw [hexp, le_div_iff₀ (by positivity), mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (hG j) hCpos.le)
  · have hGj : 0 < G j := lt_of_lt_of_le one_pos (hG1 j)
    rw [Real.exp_add, Real.exp_log hGj, mul_comm (D j : ℝ), Real.exp_mul, Real.exp_log hbpos,
      Real.rpow_natCast]
    exact (evalAt_le hb (g j) (D j)).trans (mul_le_mul_of_nonneg_right (hG j) (by positivity))
  · exact hαβ j hj

/-! ## Recurrences and periodic windows

An exact integer recurrence `g(S) a = 0` on `[0, L)` with `g_0 ≠ 0 ≠ g_D` determines `a` from any
`D` consecutive values, forwards and backwards. Two equal length-`D` windows therefore force a
period on the whole window `[0, L + D)`. For a sequence with few factors (an automatic sequence
has `O(D)` factors of length `D`) this happens as soon as `L` exceeds the number of length-`D`
factors: Padé approximants that are much longer than the factor complexity come from periodic
windows. -/

lemma recurrence_top {a g : ℕ → ℤ} {D : ℕ} (x : ℕ)
    (h : ∑ i ∈ range (D + 1), g i * a (x + i) = 0) :
    g D * a (x + D) = -∑ i ∈ range D, g i * a (x + i) := by
  rw [sum_range_succ] at h; linarith

lemma recurrence_bot {a g : ℕ → ℤ} {D : ℕ} (x : ℕ)
    (h : ∑ i ∈ range (D + 1), g i * a (x + i) = 0) :
    g 0 * a x = -∑ i ∈ range D, g (i + 1) * a (x + (i + 1)) := by
  rw [sum_range_succ'] at h; simp only [add_zero] at h; linarith

/-- **Periodic windows.** If `∑_{i ≤ D} g_i a_{n+i} = 0` for `n < L`, with `g_0 ≠ 0`, `g_D ≠ 0`,
`D ≥ 1`, and the length-`D` windows of `a` at positions `n < n' ≤ L` coincide, then `a` has
period `n' − n` on `[0, L + D)`. -/
theorem periodic_of_recurrence {a g : ℕ → ℤ} {D L : ℕ} (hD : 1 ≤ D) (hg0 : g 0 ≠ 0)
    (hgD : g D ≠ 0) (hrec : ∀ n < L, ∑ i ∈ range (D + 1), g i * a (n + i) = 0)
    {n n' : ℕ} (hnn' : n < n') (hn'L : n' ≤ L) (hwin : ∀ j < D, a (n + j) = a (n' + j)) :
    ∀ m, m + (n' - n) < L + D → a m = a (m + (n' - n)) := by
  set v := n' - n with hv
  have hn'v : n' = n + v := by omega
  -- forwards
  have fwd : ∀ j, n' + j < L + D → a (n + j) = a (n' + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjD : j < D
      · exact hwin j hjD
      · have hx' : n' + (j - D) < L := by omega
        have hx : n + (j - D) < L := by omega
        have e1 := recurrence_top (g := g) (a := a) (D := D) _ (hrec _ hx)
        have e2 := recurrence_top (g := g) (a := a) (D := D) _ (hrec _ hx')
        have hsum : ∑ i ∈ range D, g i * a (n + (j - D) + i) =
            ∑ i ∈ range D, g i * a (n' + (j - D) + i) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          rw [show n + (j - D) + i = n + (j - D + i) by omega,
            show n' + (j - D) + i = n' + (j - D + i) by omega,
            ih (j - D + i) (by omega) (by omega)]
        rw [show n + (j - D) + D = n + j by omega] at e1
        rw [show n' + (j - D) + D = n' + j by omega] at e2
        have : g D * a (n + j) = g D * a (n' + j) := by rw [e1, e2, hsum]
        exact mul_left_cancel₀ hgD this
  -- backwards
  have bwd : ∀ d, d ≤ n → a (n - d) = a (n - d + v) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0
        have := hwin 0 (by omega)
        simpa [hn'v] using this
      · set m := n - d with hm
        have hmL : m < L := by omega
        have hmvL : m + v < L := by omega
        have e1 := recurrence_bot (g := g) (a := a) (D := D) _ (hrec _ hmL)
        have e2 := recurrence_bot (g := g) (a := a) (D := D) _ (hrec _ hmvL)
        have hsum : ∑ i ∈ range D, g (i + 1) * a (m + (i + 1)) =
            ∑ i ∈ range D, g (i + 1) * a (m + v + (i + 1)) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          congr 1
          by_cases hy : m + (i + 1) ≤ n
          · have := ih (n - (m + (i + 1))) (by omega) (by omega)
            rw [show n - (n - (m + (i + 1))) = m + (i + 1) by omega] at this
            rw [this]; congr 1; omega
          · have := hwin (m + (i + 1) - n) (by omega)
            rw [show n + (m + (i + 1) - n) = m + (i + 1) by omega] at this
            rw [this]; congr 1; omega
        have : g 0 * a m = g 0 * a (m + v) := by rw [e1, e2, hsum]
        exact mul_left_cancel₀ hg0 this
  intro m hm
  by_cases hmn : m ≤ n
  · have := bwd (n - m) (by omega)
    rwa [show n - (n - m) = m by omega] at this
  · have := fwd (m - n) (by omega)
    rw [show n + (m - n) = m by omega, show n' + (m - n) = m + v by omega] at this
    exact this

/-- **Complexity dichotomy.** Under the hypotheses of `periodic_of_recurrence`, if the
length-`D` windows of `a` at the `L + 1` positions `0, …, L` take fewer than `L + 1` values, then
`a` has some period `v ≤ L` on `[0, L + D)`. -/
theorem periodic_of_recurrence_of_few_windows {a g : ℕ → ℤ} {D L : ℕ} (hD : 1 ≤ D)
    (hg0 : g 0 ≠ 0) (hgD : g D ≠ 0)
    (hrec : ∀ n < L, ∑ i ∈ range (D + 1), g i * a (n + i) = 0)
    (hfew : ((range (L + 1)).image fun n => fun j : Fin D => a (n + j)).card < L + 1) :
    ∃ v, 0 < v ∧ v ≤ L ∧ ∀ m, m + v < L + D → a m = a (m + v) := by
  classical
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (L + 1)) (t := (range (L + 1)).image fun n => fun j : Fin D => a (n + j))
    (by simpa using hfew) (f := fun n => fun j : Fin D => a (n + j))
    (fun n hn => mem_image_of_mem _ hn)
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨y - x, by omega, by omega, periodic_of_recurrence hD hg0 hgD hrec h (by omega)
      (fun j hj => ?_)⟩
    have := congrFun heq ⟨j, hj⟩
    simpa using this
  · refine ⟨x - y, by omega, by omega, periodic_of_recurrence hD hg0 hgD hrec h (by omega)
      (fun j hj => ?_)⟩
    have := congrFun heq ⟨j, hj⟩
    simpa using this.symm

/-! ## Real approximations and periodic windows

For `0 ≤ a_n ≤ b − 2`, a rational approximation `P/q` of `ξ = ∑ a_n b^{-(n+1)}` has remainders
`s_n = b^n P − q A_n` with `q T_n = s_n + b^n (qξ − P)`. While `b^n |qξ − P|` is small the
remainder determines the next digit, so two equal remainders force a period. Two equal windows
of length `ℓ` with `b^ℓ > q` give two equal remainders. Hence a real approximation that is much
longer than the factor complexity of `a` also comes from a periodic window. -/

/-- Remainders `s_n = b^n P − q A_n` of the long division of `P` by `q`. -/
def remainder (b : ℤ) (a : ℕ → ℤ) (q P : ℤ) (n : ℕ) : ℤ := b ^ n * P - q * prefixInt b a n

lemma remainder_succ (b : ℤ) (a : ℕ → ℤ) (q P : ℤ) (n : ℕ) :
    remainder b a q P (n + 1) = b * remainder b a q P n - q * a n := by
  simp only [remainder, prefixInt]; ring

lemma remainder_eq (b : ℕ) (a : ℕ → ℤ) (q P : ℤ) (ξ : ℝ) (n : ℕ) :
    (remainder b a q P n : ℝ) = (q : ℝ) * tailVal b a ξ n - (b : ℝ) ^ n * ((q : ℝ) * ξ - P) := by
  simp only [remainder, tailVal]; push_cast; ring

lemma tailVal_succ (b : ℕ) (a : ℕ → ℤ) (ξ : ℝ) (n : ℕ) :
    tailVal b a ξ (n + 1) = (b : ℝ) * tailVal b a ξ n - a n := by
  simp only [tailVal, prefixInt]; push_cast; ring

/-- Tails of digit sequences with digits `≤ b − 2` lie in `[0, (b−2)/(b−1)]`. -/
lemma tail_mem {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ (b : ℤ) - 2) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) (n : ℕ) :
    0 ≤ tailVal b a ξ n ∧ tailVal b a ξ n ≤ ((b : ℝ) - 2) / ((b : ℝ) - 1) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbd : ∀ m, |(a m : ℝ)| ≤ (b : ℝ) - 2 := by
    intro m
    have h0 : (0 : ℝ) ≤ a m := by exact_mod_cast ha0 m
    have h1 : (a m : ℝ) ≤ (b : ℝ) - 2 := by exact_mod_cast ha1 m
    rw [abs_of_nonneg h0]; exact h1
  refine ⟨?_, (le_abs_self _).trans (abs_tail_le hb hbd hξ n)⟩
  refine (hasSum_tail hb hξ n).nonneg fun m => ?_
  have : (0 : ℝ) ≤ a (n + m) := by exact_mod_cast ha0 (n + m)
  positivity

/-- Different digits force tails at distance at least `1/(b(b−1))`. -/
lemma tail_sep {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ (b : ℤ) - 2) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) {n n' : ℕ} (hne : a n ≠ a n') :
    1 / ((b : ℝ) * ((b : ℝ) - 1)) ≤ |tailVal b a ξ n - tailVal b a ξ n'| := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have h1 := tail_mem hb ha0 ha1 hξ (n + 1)
  have h2 := tail_mem hb ha0 ha1 hξ (n' + 1)
  rw [tailVal_succ] at h1 h2
  have hint : (1 : ℝ) ≤ |((a n - a n' : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  push_cast at hint
  have hc : ((b : ℝ) - 2) / ((b : ℝ) - 1) = 1 - 1 / ((b : ℝ) - 1) := by field_simp; ring
  rw [hc] at h1 h2
  -- b T_n − b T_n' = (a n − a n') + (T_{n+1} − T_{n'+1})
  have key : (1 : ℝ) / ((b : ℝ) - 1) ≤ |(b : ℝ) * (tailVal b a ξ n - tailVal b a ξ n')| := by
    have e : (b : ℝ) * (tailVal b a ξ n - tailVal b a ξ n') =
        ((a n : ℝ) - a n') + (((b : ℝ) * tailVal b a ξ n - a n) -
          ((b : ℝ) * tailVal b a ξ n' - a n')) := by ring
    set U := (b : ℝ) * tailVal b a ξ n - a n
    set U' := (b : ℝ) * tailVal b a ξ n' - a n'
    have hU : |U - U'| ≤ 1 - 1 / ((b : ℝ) - 1) := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have htri := abs_add_le ((a n : ℝ) - a n' + (U - U')) (-(U - U'))
    rw [show (a n : ℝ) - a n' + (U - U') + -(U - U') = (a n : ℝ) - a n' by ring, abs_neg] at htri
    rw [e]
    linarith
  rw [abs_mul, abs_of_pos hbpos] at key
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hb1] at key
  linarith

/-- **Periodic windows from real approximations.** Let `0 ≤ a_n ≤ b − 2`,
`ξ = ∑ a_n b^{-(n+1)}`, `q ≥ 1`, `ε = qξ − P`. If the remainders at `m < m'` coincide and
`b (b−1) b^N |ε| < q`, then `a` has period `m' − m` on `[m, N]`. -/
theorem periodic_of_equal_remainders {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ (b : ℤ) - 2) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) {q P : ℤ} (hq : 0 < q)
    {m m' N : ℕ} (hmm' : m < m')
    (hs : remainder b a q P m = remainder b a q P m')
    (hN : (b : ℝ) * ((b : ℝ) - 1) * (b : ℝ) ^ N * |(q : ℝ) * ξ - P| < q) :
    ∀ n, m ≤ n → n + (m' - m) ≤ N → a n = a (n + (m' - m)) := by
  set v := m' - m with hv
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have hb1' : (1 : ℝ) ≤ b := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  -- equal remainders and small error force equal digits
  have digit_eq : ∀ n, n + v ≤ N → remainder b a q P n = remainder b a q P (n + v) →
      a n = a (n + v) := by
    intro n hn hsn
    by_contra hne
    have hsep := tail_sep hb ha0 ha1 hξ hne
    have e1 := remainder_eq b a q P ξ n
    have e2 := remainder_eq b a q P ξ (n + v)
    have hdiff : (q : ℝ) * (tailVal b a ξ n - tailVal b a ξ (n + v)) =
        ((b : ℝ) ^ n - (b : ℝ) ^ (n + v)) * ((q : ℝ) * ξ - P) := by
      have : (remainder b a q P n : ℝ) = remainder b a q P (n + v) := by exact_mod_cast hsn
      rw [e1, e2] at this; linarith
    have hpow1 : (b : ℝ) ^ n ≤ (b : ℝ) ^ N := pow_le_pow_right₀ hb1' (by omega)
    have hpow2 : (b : ℝ) ^ (n + v) ≤ (b : ℝ) ^ N := pow_le_pow_right₀ hb1' hn
    have hbound : |((b : ℝ) ^ n - (b : ℝ) ^ (n + v))| ≤ (b : ℝ) ^ N := by
      rw [abs_le]; constructor <;> nlinarith [pow_pos hbpos n, pow_pos hbpos (n + v)]
    have h3 : (q : ℝ) * |tailVal b a ξ n - tailVal b a ξ (n + v)| ≤
        (b : ℝ) ^ N * |(q : ℝ) * ξ - P| := by
      rw [← abs_of_pos hqr, ← abs_mul, hdiff, abs_mul, abs_of_pos hqr]
      exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    have h4 : (q : ℝ) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ (b : ℝ) ^ N * |(q : ℝ) * ξ - P| := by
      refine le_trans ?_ h3
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hsep hqr.le
    rw [div_le_iff₀ (by positivity)] at h4
    nlinarith
  -- propagate
  have prop : ∀ d, m + d + v ≤ N →
      remainder b a q P (m + d) = remainder b a q P (m + d + v) := by
    intro d
    induction d with
    | zero => intro _; simpa [hv, show m + (m' - m) = m' by omega] using hs
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have ha := digit_eq (m + d) (by omega) hprev
      rw [show m + (d + 1) = m + d + 1 by omega, show m + d + 1 + v = m + d + v + 1 by omega,
        remainder_succ, remainder_succ, hprev, ha]
  intro n hmn hn
  have := prop (n - m) (by omega)
  rw [show m + (n - m) = n by omega] at this
  exact digit_eq n hn this

/-- Equal windows of length `ℓ` give equal remainders when `q < b^ℓ` and the error is small:
`q b^{-ℓ} + b^{m'} |qξ − P| < 1`. -/
theorem remainders_eq_of_window {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ (b : ℤ) - 2) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) {q P : ℤ} (hq : 0 < q)
    {m m' ℓ : ℕ} (hmm' : m < m') (hwin : ∀ j < ℓ, a (m + j) = a (m' + j))
    (hsmall : (q : ℝ) / (b : ℝ) ^ ℓ + (b : ℝ) ^ m' * |(q : ℝ) * ξ - P| < 1) :
    remainder b a q P m = remainder b a q P m' := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb1' : (1 : ℝ) ≤ b := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  -- T_{m+j} − T_{m'+j} = b^j (T_m − T_{m'}) for j ≤ ℓ
  have hT : ∀ j ≤ ℓ, tailVal b a ξ (m + j) - tailVal b a ξ (m' + j) =
      (b : ℝ) ^ j * (tailVal b a ξ m - tailVal b a ξ m') := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show m + (j + 1) = m + j + 1 by omega, show m' + (j + 1) = m' + j + 1 by omega,
        tailVal_succ, tailVal_succ, hwin j (by omega), pow_succ]
      have := ih (by omega)
      linear_combination (b : ℝ) * this
  have hℓ := hT ℓ le_rfl
  have hm1 := tail_mem hb ha0 ha1 hξ (m + ℓ)
  have hm2 := tail_mem hb ha0 ha1 hξ (m' + ℓ)
  have hc : ((b : ℝ) - 2) / ((b : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hTdiff : |tailVal b a ξ m - tailVal b a ξ m'| ≤ 1 / (b : ℝ) ^ ℓ := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ ℓ := by positivity
    have : |(b : ℝ) ^ ℓ * (tailVal b a ξ m - tailVal b a ξ m')| ≤ 1 := by
      rw [← hℓ, abs_le]; constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]
    rw [abs_mul, abs_of_pos hpos] at this
    rw [le_div_iff₀ hpos]; linarith
  have e1 := remainder_eq b a q P ξ m
  have e2 := remainder_eq b a q P ξ m'
  have hpow : (b : ℝ) ^ m ≤ (b : ℝ) ^ m' := pow_le_pow_right₀ hb1' hmm'.le
  have habs : |((remainder b a q P m - remainder b a q P m' : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [e1, e2]
    have : (q : ℝ) * tailVal b a ξ m - (b : ℝ) ^ m * ((q : ℝ) * ξ - P) -
        ((q : ℝ) * tailVal b a ξ m' - (b : ℝ) ^ m' * ((q : ℝ) * ξ - P)) =
        (q : ℝ) * (tailVal b a ξ m - tailVal b a ξ m') +
          ((b : ℝ) ^ m' - (b : ℝ) ^ m) * ((q : ℝ) * ξ - P) := by ring
    rw [this]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos hqr,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ) ^ m' - (b : ℝ) ^ m)]
    have h1 : (q : ℝ) * |tailVal b a ξ m - tailVal b a ξ m'| ≤ (q : ℝ) / (b : ℝ) ^ ℓ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hTdiff hqr.le
    have h2 : ((b : ℝ) ^ m' - (b : ℝ) ^ m) * |(q : ℝ) * ξ - P| ≤
        (b : ℝ) ^ m' * |(q : ℝ) * ξ - P| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith [pow_pos hbpos m]
    linarith
  have := Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  linarith

/-- Equal remainders identify the approximation with a repetition: if `s_m = s_{m'}` then
`b^m (b^{m'−m} − 1) P = q (A_{m'} − A_m)`, so `P/q` is the rational number with preperiod
`a_0 ⋯ a_{m−1}` and period `a_m ⋯ a_{m'−1}`. -/
theorem approx_eq_repetition (b : ℤ) (a : ℕ → ℤ) (q P : ℤ) {m m' : ℕ} (hmm' : m ≤ m')
    (hs : remainder b a q P m = remainder b a q P m') :
    b ^ m * (b ^ (m' - m) - 1) * P = q * (prefixInt b a m' - prefixInt b a m) := by
  simp only [remainder] at hs
  have : b ^ m' = b ^ m * b ^ (m' - m) := by rw [← pow_add]; congr 1; omega
  rw [this] at hs
  linear_combination -hs

/-- **Real approximations above the complexity threshold come from repetitions.** Let
`0 ≤ a_n ≤ b − 2` and `ξ = ∑ a_n b^{-(n+1)}`, and let `P/q` satisfy `q < b^ℓ / 2`,
`b^M |qξ − P| < 1/2` and `b (b−1) b^N |qξ − P| < q`. If the length-`ℓ` windows of `a` at the
positions `0, …, M` take fewer than `M + 1` values, then there are `m < m' ≤ M` such that `a`
has period `m' − m` on `[m, N]` and `P/q = (A_{m'} − A_m) / (b^m (b^{m'−m} − 1))`. -/
theorem repetition_of_good_approx {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ (b : ℤ) - 2) {ξ : ℝ}
    (hξ : HasSum (fun m => (a m : ℝ) / (b : ℝ) ^ (m + 1)) ξ) {q P : ℤ} (hq : 0 < q)
    {ℓ M N : ℕ} (hℓ : 2 * (q : ℝ) < (b : ℝ) ^ ℓ) (hM : 2 * ((b : ℝ) ^ M * |(q : ℝ) * ξ - P|) < 1)
    (hN : (b : ℝ) * ((b : ℝ) - 1) * (b : ℝ) ^ N * |(q : ℝ) * ξ - P| < q)
    (hfew : ((range (M + 1)).image fun n => fun j : Fin ℓ => a (n + j)).card < M + 1) :
    ∃ m m', m < m' ∧ m' ≤ M ∧ (∀ n, m ≤ n → n + (m' - m) ≤ N → a n = a (n + (m' - m))) ∧
      (b : ℤ) ^ m * ((b : ℤ) ^ (m' - m) - 1) * P = q * (prefixInt b a m' - prefixInt b a m) := by
  classical
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb1' : (1 : ℝ) ≤ b := by linarith
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M + 1)) (t := (range (M + 1)).image fun n => fun j : Fin ℓ => a (n + j))
    (by simpa using hfew) (f := fun n => fun j : Fin ℓ => a (n + j))
    (fun n hn => mem_image_of_mem _ hn)
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  -- order the two positions
  obtain ⟨m, m', hmm', hm'M, hwin⟩ : ∃ m m', m < m' ∧ m' ≤ M ∧ ∀ j < ℓ, a (m + j) = a (m' + j) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, by omega, fun j hj => by simpa using congrFun heq ⟨j, hj⟩⟩
    · exact ⟨y, x, h, by omega, fun j hj => by simpa using (congrFun heq ⟨j, hj⟩).symm⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : (q : ℝ) / (b : ℝ) ^ ℓ + (b : ℝ) ^ m' * |(q : ℝ) * ξ - P| < 1 := by
    have h1 : (q : ℝ) / (b : ℝ) ^ ℓ < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : (b : ℝ) ^ m' * |(q : ℝ) * ξ - P| ≤ (b : ℝ) ^ M * |(q : ℝ) * ξ - P| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1' hm'M) (abs_nonneg _)
    linarith
  have hs := remainders_eq_of_window hb ha0 ha1 hξ hq hmm' hwin hsmall
  exact ⟨m, m', hmm', hm'M, periodic_of_equal_remainders hb ha0 ha1 hξ hq hmm' hs hN,
    approx_eq_repetition (b : ℤ) a q P hmm'.le hs⟩

end CarryControl
