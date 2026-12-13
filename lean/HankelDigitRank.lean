import Mathlib
import CurvePeriodComplexity

open scoped BigOperators Matrix
open Polynomial Filter Topology

/-! # Digit recurrences and rank bounds for Hankel matrices
-/

namespace HankelDigitRank

open CurvePeriodComplexity

/-! ### 1. Definitions -/

/-- Rectangular `m × N` rational Hankel matrix `(a_{i + j})_{0 ≤ i < m, 0 ≤ j < N}`. -/
def hankelMatrix (a : ℕ → ℕ) (m N : ℕ) : Matrix (Fin m) (Fin N) ℚ :=
  Matrix.of fun i j => (a (i.val + j.val) : ℚ)

/-- Square `N × N` rational Hankel matrix `H_N(a) = (a_{i + j})_{0 ≤ i, j < N}`. -/
def squareHankel (a : ℕ → ℕ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  hankelMatrix a N N

/-- Joint `m × (d · N)` rational block-Hankel matrix `[H_{m,N}(a_1) | ... | H_{m,N}(a_d)]`. -/
def jointHankelMatrix {d : ℕ} (a : Fin d → ℕ → ℕ) (m N : ℕ) :
    Matrix (Fin m) (Fin d × Fin N) ℚ :=
  Matrix.of fun i j => (a j.1 (i.val + j.2.val) : ℚ)

/-- Irrationality exponent upper bound `μ` for `ξ`: there exists `c > 0` such that
`|ξ - P / q| ≥ c * q^(-μ)` for all `q ≥ 1` and `P ∈ ℤ`. -/
def HasIrrationalityBound (ξ : ℝ) (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ (P : ℤ),
    c * (q : ℝ) ^ (-μ) ≤ |ξ - (P : ℝ) / (q : ℝ)|

/-- Simultaneous Diophantine approximation bound `λ` for a tuple `ξ : Fin d → ℝ`:
there exists `c > 0` such that `max_t |q * ξ_t - P_t| ≥ c * q^(-λ)` for all `q ≥ 1`. -/
def HasSimultaneousBound {d : ℕ} (ξ : Fin d → ℝ) (lam : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ (P : Fin d → ℤ),
    ∃ t : Fin d, c * (q : ℝ) ^ (-lam) ≤ |(q : ℝ) * ξ t - (P t : ℝ)|

/-- Convert `|ξ - P / q| ≥ c * q^(-μ)` to the fractional-part linear form bound
`|q * (ξ - ⌊ξ⌋) - P'| ≥ c * q^(1 - μ)`. -/
lemma linear_form_bound_of_irrationalityBound {ξ μ : ℝ}
    (h : HasIrrationalityBound ξ μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ (P : ℤ),
      c * (q : ℝ) ^ (1 - μ) ≤ |(q : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)| := by
  rcases h with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun q hq P => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 := hbound q hq (P + (q : ℤ) * ⌊ξ⌋)
  have hrew : ξ - ((P + (q : ℤ) * ⌊ξ⌋ : ℤ) : ℝ) / (q : ℝ) =
      ((q : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)) / (q : ℝ) := by
    push_cast
    field_simp [hqpos.ne']
    ring
  rw [hrew, abs_div, abs_of_pos hqpos, le_div_iff₀ hqpos] at h1
  have hpow : (q : ℝ) ^ (-μ) * (q : ℝ) = (q : ℝ) ^ (1 - μ) := by
    have : (q : ℝ) ^ (-μ) * (q : ℝ) ^ (1 : ℝ) = (q : ℝ) ^ (-μ + 1) :=
      (Real.rpow_add hqpos (-μ) 1).symm
    rw [Real.rpow_one] at this
    rw [this]
    ring_nf
  calc c * (q : ℝ) ^ (1 - μ) = c * ((q : ℝ) ^ (-μ) * (q : ℝ)) := by rw [hpow]
    _ = c * (q : ℝ) ^ (-μ) * (q : ℝ) := by ring
    _ ≤ |(q : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)| := h1

/-- Convert `HasSimultaneousBound ξ lam` to fractional parts `ξ t - ⌊ξ t⌋`. -/
lemma simultaneous_frac_bound {d : ℕ} {ξ : Fin d → ℝ} {lam : ℝ}
    (h : HasSimultaneousBound ξ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ (P : Fin d → ℤ),
      ∃ t : Fin d, c * (q : ℝ) ^ (-lam) ≤ |(q : ℝ) * (ξ t - ⌊ξ t⌋) - (P t : ℝ)| := by
  rcases h with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun q hq P => ?_⟩
  obtain ⟨t, ht⟩ := hbound q hq (fun i => P i + (q : ℤ) * ⌊ξ i⌋)
  refine ⟨t, ?_⟩
  have hrew : (q : ℝ) * ξ t - ((P t + (q : ℤ) * ⌊ξ t⌋ : ℤ) : ℝ) =
      (q : ℝ) * (ξ t - ⌊ξ t⌋) - (P t : ℝ) := by
    push_cast; ring
  rwa [hrew] at ht

/-! ### 2. Exact Forward-Division Coefficient Bound & Killing `(S - b)^s` -/

/-- Exact forward-division height preservation: if `b ≥ 2` and `h = (X - b) * q` in `ℤ[X]`
has all coefficients bounded by `M`, then `(b - 1) * |q_k| ≤ M` for all `k`. -/
lemma forward_div_coeff_bound {b M : ℤ} (hb : 2 ≤ b) (q : ℤ[X])
    (hbound : ∀ k, |((X - C b) * q).coeff k| ≤ M) :
    ∀ k, (b - 1) * |q.coeff k| ≤ M := by
  intro k
  induction k with
  | zero =>
    have h0 := hbound 0
    have hcoeff : ((X - C b) * q).coeff 0 = -b * q.coeff 0 := by
      simp [sub_mul]
    rw [hcoeff, abs_mul, abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ b)] at h0
    have hq0 : 0 ≤ |q.coeff 0| := abs_nonneg _
    nlinarith
  | succ k ih =>
    have h1 := hbound (k + 1)
    have hcoeff : ((X - C b) * q).coeff (k + 1) = q.coeff k - b * q.coeff (k + 1) := by
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    rw [hcoeff] at h1
    have htri : b * |q.coeff (k + 1)| ≤ |q.coeff k| + M := by
      have hsub : |b * q.coeff (k + 1)| ≤ |q.coeff k| + |q.coeff k - b * q.coeff (k + 1)| := by
        have := abs_sub_abs_le_abs_sub (b * q.coeff (k + 1)) (q.coeff k)
        rw [abs_sub_comm] at this
        linarith
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ b)] at hsub
      linarith
    have hmul : b * ((b - 1) * |q.coeff (k + 1)|) ≤ b * M := by
      nlinarith
    nlinarith

/-- Corollary: `|q.coeff k| ≤ M` when `b ≥ 2` and `|((X - b) * q).coeff k| ≤ M`. -/
lemma forward_div_coeff_le {b M : ℤ} (hb : 2 ≤ b) (q : ℤ[X])
    (hbound : ∀ k, |((X - C b) * q).coeff k| ≤ M) :
    ∀ k, |q.coeff k| ≤ M := by
  intro k
  have h := forward_div_coeff_bound hb q hbound k
  have : 0 ≤ |q.coeff k| := abs_nonneg _
  nlinarith

/-- Factor out all powers of `(X - b)` from a nonzero integer polynomial `f` with `deg f ≤ d`
and `‖f‖_∞ ≤ L`, preserving `‖(X - b)^u * g‖_∞ ≤ L` for every intermediate factor `0 ≤ u ≤ s`. -/
lemma factor_out_base_root {b : ℤ} (hb : 2 ≤ b) {L : ℤ} :
    ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree ≤ d → (∀ k, |f.coeff k| ≤ L) →
      ∃ (s : ℕ) (g : ℤ[X]),
        f = (X - C b) ^ s * g ∧
        g.eval b ≠ 0 ∧
        g.natDegree + s ≤ d ∧
        ∀ u ≤ s, ∀ k, |(((X - C b) ^ u * g).coeff k)| ≤ L := by
  intro d
  induction d with
  | zero =>
    intro f hf hdeg hbound
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : f.coeff 0 ≠ 0 := by
      intro hc
      apply hf
      rw [hfC, hc, map_zero]
    refine ⟨0, f, by simp, ?_, by omega, ?_⟩
    · rw [hfC, eval_C]; exact hc0
    · intro u hu k
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
      subst hu0; simpa using hbound k
  | succ d ih =>
    intro f hf hdeg hbound
    by_cases hroot : f.eval b = 0
    · have hdvd : (X - C b) ∣ f := dvd_iff_isRoot.mpr hroot
      rcases hdvd with ⟨q, hfq⟩
      have hqne : q ≠ 0 := by
        intro hq0; apply hf; rw [hfq, hq0, mul_zero]
      have hmonic : (X - C b).Monic := monic_X_sub_C b
      have hdeg_add : f.natDegree = (X - C b).natDegree + q.natDegree := by
        rw [hfq, Polynomial.natDegree_mul hmonic.ne_zero hqne]
      have hdeg_X : (X - C b).natDegree = 1 := natDegree_X_sub_C b
      have hqdeg : q.natDegree ≤ d := by omega
      have hqbound : ∀ k, |q.coeff k| ≤ L :=
        forward_div_coeff_le hb q (fun k => by rw [← hfq]; exact hbound k)
      obtain ⟨s, g, hqg, hgne, hgdeg, hgu⟩ := ih q hqne hqdeg hqbound
      refine ⟨s + 1, g, ?_, hgne, by omega, ?_⟩
      · rw [hfq, hqg, pow_succ', mul_assoc]
      · intro u hu k
        by_cases hus : u ≤ s
        · exact hgu u hus k
        · have hus1 : u = s + 1 := by omega
          subst hus1
          have : (X - C b) ^ (s + 1) * g = f := by rw [hfq, hqg, pow_succ', mul_assoc]
          rw [this]
          exact hbound k
    · refine ⟨0, f, by simp, hroot, by omega, ?_⟩
      intro u hu k
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
      subst hu0; simpa using hbound k

/-- Polynomial-shift operator identity: applying `(X - b) * h` to a sequence `a` at index `j`
equals `c (j + 1) - b * c j` where `c j` is the result of applying `h` at index `j`. -/
lemma poly_shift_mul_X_sub_C (b : ℤ) (a : ℕ → ℕ) (h : ℤ[X]) (m : ℕ)
    (hm : h.natDegree < m) (j : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((X - C b) * h).coeff k * (a (k + j) : ℤ) =
      (∑ k ∈ Finset.range m, h.coeff k * (a (k + (j + 1)) : ℤ)) -
        b * (∑ k ∈ Finset.range m, h.coeff k * (a (k + j) : ℤ)) := by
  have htop : h.coeff m = 0 := coeff_eq_zero_of_natDegree_lt hm
  have hsplit : ∀ k, ((X - C b) * h).coeff k =
      (if k = 0 then 0 else h.coeff (k - 1)) - b * h.coeff k := by
    intro k
    rw [sub_mul, coeff_sub, coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp [coeff_X_mul]
  simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hidx : k + 1 + j = k + (j + 1) := by omega
    rw [hidx]
  · rw [Finset.mul_sum, Finset.sum_range_succ, htop]
    simp only [mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- One step of killing a factor `(S - b)` on a bounded base-`b` digit sequence. -/
lemma kill_shift_minus_base {b m J : ℕ} (hb : 2 ≤ b) {L : ℤ} (hL : 0 ≤ L)
    (a : ℕ → ℕ) (ha : ∀ n, a n < b) (h : ℤ[X])
    (hdeg : h.natDegree < m) (hbound : ∀ k, |h.coeff k| ≤ L)
    (hJ : (m : ℤ) * L * ((b : ℤ) - 1) < (b : ℤ) ^ J)
    (hzero : ∀ j < J, ∑ k ∈ Finset.range (m + 1),
      ((X - C (b : ℤ)) * h).coeff k * (a (k + j) : ℤ) = 0) :
    ∀ j < J, ∑ k ∈ Finset.range m, h.coeff k * (a (k + j) : ℤ) = 0 := by
  set c : ℕ → ℤ := fun j => ∑ k ∈ Finset.range m, h.coeff k * (a (k + j) : ℤ)
  have hstep : ∀ j < J, c (j + 1) = (b : ℤ) * c j := by
    intro j hj
    have h1 := hzero j hj
    rw [poly_shift_mul_X_sub_C (b : ℤ) a h m hdeg j] at h1
    linarith
  have hpow : ∀ j ≤ J, c j = (b : ℤ) ^ j * c 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hstep j (by omega), ih (by omega), pow_succ']
      ring
  have hcJ : |c J| ≤ (m : ℤ) * L * ((b : ℤ) - 1) := by
    calc |c J| ≤ ∑ k ∈ Finset.range m, |h.coeff k * (a (k + J) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, L * ((b : ℤ) - 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have ha_nn : (0 : ℤ) ≤ (a (k + J) : ℤ) := Nat.cast_nonneg _
          rw [abs_mul, abs_of_nonneg ha_nn]
          have hak : (a (k + J) : ℤ) ≤ (b : ℤ) - 1 := by
            have := ha (k + J); omega
          exact mul_le_mul (hbound k) hak (Nat.cast_nonneg _) hL
      _ = (m : ℤ) * (L * ((b : ℤ) - 1)) := by simp [Finset.sum_const]
      _ = (m : ℤ) * L * ((b : ℤ) - 1) := by ring
  have hc0 : c 0 = 0 := by
    have hbJ_nonneg : (0 : ℤ) ≤ (b : ℤ) ^ J := pow_nonneg (by omega) J
    have h1 : (b : ℤ) ^ J * |c 0| = |c J| := by
      rw [hpow J le_rfl, abs_mul, abs_of_nonneg hbJ_nonneg]
    have hlt : (b : ℤ) ^ J * |c 0| < (b : ℤ) ^ J * 1 := by linarith
    have hbJpos : (0 : ℤ) < (b : ℤ) ^ J := pow_pos (by omega) J
    have hlt1 : |c 0| < 1 := lt_of_mul_lt_mul_left hlt (le_of_lt hbJpos)
    have hzero_abs : |c 0| = 0 := by
      have := abs_nonneg (c 0); omega
    exact abs_eq_zero.mp hzero_abs
  intro j hj
  change c j = 0
  rw [hpow j (le_of_lt hj), hc0, mul_zero]

/-- Iterated elimination of `(S - b)^s`: if `f = (X - b)^s * g` annihilates `a` on `0 ≤ j < J`
and `m * L * (b - 1) < b^J`, then `g` already annihilates `a` on `0 ≤ j < J`. -/
lemma kill_shift_minus_base_pow {b m J : ℕ} (hb : 2 ≤ b) {L : ℤ} (hL : 0 ≤ L)
    (a : ℕ → ℕ) (ha : ∀ n, a n < b) (g : ℤ[X]) :
    ∀ s : ℕ,
      g.natDegree + s < m →
      (∀ u ≤ s, ∀ k, |(((X - C (b : ℤ)) ^ u * g).coeff k)| ≤ L) →
      (m : ℤ) * L * ((b : ℤ) - 1) < (b : ℤ) ^ J →
      (∀ j < J, ∑ k ∈ Finset.range m,
        (((X - C (b : ℤ)) ^ s * g).coeff k) * (a (k + j) : ℤ) = 0) →
      ∀ j < J, ∑ k ∈ Finset.range m, g.coeff k * (a (k + j) : ℤ) = 0 := by
  intro s
  induction s with
  | zero =>
    intro _ _ _ hzero j hj
    simpa using hzero j hj
  | succ s ih =>
    intro hdeg hbound hJ hzero
    set h := (X - C (b : ℤ)) ^ s * g
    have hh_deg : h.natDegree < m := by
      by_cases hg0 : g = 0
      · simp [h, hg0]; omega
      · have hmon : ((X - C (b : ℤ)) ^ s).Monic := (monic_X_sub_C _).pow s
        have hd1 : h.natDegree = ((X - C (b : ℤ)) ^ s).natDegree + g.natDegree :=
          Polynomial.natDegree_mul hmon.ne_zero hg0
        have hd2 : ((X - C (b : ℤ)) ^ s).natDegree = s := by
          rw [natDegree_pow, natDegree_X_sub_C]; ring
        omega
    have hprod_eq : (X - C (b : ℤ)) * h = (X - C (b : ℤ)) ^ (s + 1) * g := by
      simp [h, pow_succ', mul_assoc]
    have hzero_m1 : ∀ j < J, ∑ k ∈ Finset.range (m + 1),
        ((X - C (b : ℤ)) * h).coeff k * (a (k + j) : ℤ) = 0 := by
      intro j hj
      rw [Finset.sum_range_succ, hprod_eq]
      have htop : (((X - C (b : ℤ)) ^ (s + 1) * g).coeff m) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        by_cases hg0 : g = 0
        · simp [hg0]; omega
        · have hmon : ((X - C (b : ℤ)) ^ (s + 1)).Monic := (monic_X_sub_C _).pow (s + 1)
          rw [Polynomial.natDegree_mul hmon.ne_zero hg0, natDegree_pow, natDegree_X_sub_C]
          omega
      rw [htop, zero_mul, add_zero]
      exact hzero j hj
    have hh_zero := kill_shift_minus_base hb hL a ha h hh_deg (hbound s (Nat.le_succ s)) hJ hzero_m1
    exact ih (by omega) (fun u hu => hbound u (Nat.le_succ_of_le hu)) hJ hh_zero

/-! ### 3. Prefix-Tail Rational Approximation Identity -/

/-- Geometric tail sum `∑' t, (b - 1) / b^(J + t + 1) = 1 / b^J`. -/
lemma tsum_geom_tail {b : ℕ} (hb : 2 ≤ b) (J : ℕ) :
    (∑' t : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) = 1 / (b : ℝ) ^ J := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hrew : (fun t : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) =
      fun t : ℕ => (((b : ℝ) - 1) / (b : ℝ) ^ (J + 1)) * ((b : ℝ)⁻¹) ^ t := by
    ext t
    rw [pow_add, pow_add, pow_one, inv_pow]
    field_simp [hbpos.ne']
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  have hsub : 1 - (b : ℝ)⁻¹ = ((b : ℝ) - 1) / (b : ℝ) := by
    field_simp [hbpos.ne']
  rw [hsub]
  have hbsub : (b : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hbpos.ne', hbsub]
  rw [pow_succ]; ring

/-- Prefix-tail identity with explicit denominator `q = |g(b)|`:
if `g ∈ ℤ[X]` has `deg g < m`, `‖g‖_∞ ≤ L`, `g(b) ≠ 0`, and annihilates the base-`b` digits
`a` of `ξ` on `0 ≤ j < J`, then `q = (g.eval b).natAbs` satisfies `1 ≤ q ≤ L * b^m` and
`|q * (ξ - ⌊ξ⌋) - P| ≤ m * L / b^J` for an integer `P`. -/
lemma digit_recurrence_approx_fixed_q {b m J : ℕ} (hb : 2 ≤ b) {L : ℤ} (hL : 0 ≤ L)
    {ξ : ℝ} {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (g : ℤ[X]) (hdeg : g.natDegree < m) (hbound : ∀ k, |g.coeff k| ≤ L)
    (hgb : g.eval (b : ℤ) ≠ 0)
    (hzero : ∀ j < J, ∑ k ∈ Finset.range m, g.coeff k * (a (k + j) : ℤ) = 0) :
    1 ≤ (g.eval (b : ℤ)).natAbs ∧
    ((g.eval (b : ℤ)).natAbs : ℝ) ≤ (L : ℝ) * (b : ℝ) ^ m ∧
    ∃ P : ℤ, |((g.eval (b : ℤ)).natAbs : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)| ≤
      (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hLreal : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rcases hexp with ⟨ha, hsum⟩
  set q_int : ℤ := g.eval (b : ℤ)
  set P_int : ℤ := ∑ k ∈ Finset.range m,
    g.coeff k * ∑ n ∈ Finset.range k, (a n : ℤ) * (b : ℤ) ^ (k - 1 - n)
  have hgeval : (q_int : ℝ) = ∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (b : ℝ) ^ k := by
    have h1 : g.eval (b : ℤ) = ∑ k ∈ Finset.range m, g.coeff k * (b : ℤ) ^ k := by
      rw [Polynomial.eval_eq_sum_range' hdeg]
    exact_mod_cast h1
  have hshift_k : ∀ k ∈ Finset.range m,
      HasSum (fun j : ℕ => (a (k + j) : ℝ) / (b : ℝ) ^ (j + 1))
        ((b : ℝ) ^ k * (ξ - ⌊ξ⌋) -
          (∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n))) := by
    intro k _
    have h1 := hsum.mul_left ((b : ℝ) ^ k)
    have hsplit := (hasSum_nat_add_iff' k).mpr h1
    have hrew_tail : (fun j : ℕ => (b : ℝ) ^ k * ((a (j + k) : ℝ) / (b : ℝ) ^ (j + k + 1))) =
        fun j : ℕ => (a (k + j) : ℝ) / (b : ℝ) ^ (j + 1) := by
      ext j
      rw [Nat.add_comm j k, pow_add, pow_add, pow_one, pow_succ]
      field_simp [hbpos.ne']
    have hrew_pref : (∑ i ∈ Finset.range k, (b : ℝ) ^ k * ((a i : ℝ) / (b : ℝ) ^ (i + 1))) =
        ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnk : n + 1 ≤ k := Finset.mem_range.mp hn
      have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - n) * (b : ℝ) ^ (n + 1) := by
        rw [← pow_add]
        congr 1; omega
      rw [hpow]
      field_simp [hbpos.ne']
    rw [hrew_tail, hrew_pref] at hsplit
    exact hsplit
  have hsum_all :
      HasSum (fun j : ℕ => (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + j) : ℝ)) /
          (b : ℝ) ^ (j + 1))
        ((q_int : ℝ) * (ξ - ⌊ξ⌋) - (P_int : ℝ)) := by
    have hterm : ∀ k ∈ Finset.range m,
        HasSum (fun j : ℕ => (g.coeff k : ℝ) * ((a (k + j) : ℝ) / (b : ℝ) ^ (j + 1)))
          ((g.coeff k : ℝ) * ((b : ℝ) ^ k * (ξ - ⌊ξ⌋) -
            ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n))) :=
      fun k hk => (hshift_k k hk).mul_left (g.coeff k : ℝ)
    have hcomb := hasSum_sum hterm
    have hfun : (fun j : ℕ => ∑ k ∈ Finset.range m,
        (g.coeff k : ℝ) * ((a (k + j) : ℝ) / (b : ℝ) ^ (j + 1))) =
        fun j : ℕ => (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + j) : ℝ)) /
          (b : ℝ) ^ (j + 1) := by
      ext j
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hval : (∑ k ∈ Finset.range m, (g.coeff k : ℝ) *
        ((b : ℝ) ^ k * (ξ - ⌊ξ⌋) - ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n))) =
        (q_int : ℝ) * (ξ - ⌊ξ⌋) - (P_int : ℝ) := by
      have h1 : (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * ((b : ℝ) ^ k * (ξ - ⌊ξ⌋))) =
          (q_int : ℝ) * (ξ - ⌊ξ⌋) := by
        rw [hgeval, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ k ∈ Finset.range m, (g.coeff k : ℝ) *
          ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n)) = (P_int : ℝ) := by
        simp only [P_int, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hsplit : (∑ k ∈ Finset.range m, (g.coeff k : ℝ) *
          ((b : ℝ) ^ k * (ξ - ⌊ξ⌋) - ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n))) =
          (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * ((b : ℝ) ^ k * (ξ - ⌊ξ⌋))) -
          (∑ k ∈ Finset.range m, (g.coeff k : ℝ) *
            ∑ n ∈ Finset.range k, (a n : ℝ) * (b : ℝ) ^ (k - 1 - n)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsplit, h1, h2]
    rw [hfun, hval] at hcomb
    exact hcomb
  have htail := (hasSum_nat_add_iff' J).mpr hsum_all
  have hpref0 : ∑ i ∈ Finset.range J,
      (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + i) : ℝ)) / (b : ℝ) ^ (i + 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiJ : i < J := Finset.mem_range.mp hi
    have hzi : (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + i) : ℝ)) = 0 := by
      exact_mod_cast hzero i hiJ
    rw [hzi, zero_div]
  rw [hpref0, sub_zero] at htail
  have hmaj : HasSum (fun t : ℕ => (m : ℝ) * (L : ℝ) * (((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)))
      ((m : ℝ) * (L : ℝ) / (b : ℝ) ^ J) := by
    have hgeom : Summable (fun t : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) := by
      have hrew : (fun t : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) =
          fun t : ℕ => (((b : ℝ) - 1) / (b : ℝ) ^ (J + 1)) * ((b : ℝ)⁻¹) ^ t := by
        ext t; rw [pow_add, pow_add, pow_one, inv_pow]; field_simp [hbpos.ne']; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)).mul_left _
    have h1 := (hgeom.hasSum).mul_left ((m : ℝ) * (L : ℝ))
    rw [tsum_geom_tail hb J] at h1
    have hmul_div : (m : ℝ) * (L : ℝ) * (1 / (b : ℝ) ^ J) = (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := by
      ring
    rwa [hmul_div] at h1
  have habs_le : |(q_int : ℝ) * (ξ - ⌊ξ⌋) - (P_int : ℝ)| ≤ (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := by
    rw [← htail.tsum_eq]
    have hle_term : ∀ t : ℕ,
        |(∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (t + J)) : ℝ)) /
            (b : ℝ) ^ (t + J + 1)| ≤
          (m : ℝ) * (L : ℝ) * (((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) := by
      intro t
      rw [abs_div, abs_of_pos (pow_pos hbpos _), Nat.add_comm t J]
      have hnum : |∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (J + t)) : ℝ)| ≤
          (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1) := by
        calc |∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (J + t)) : ℝ)|
            ≤ ∑ k ∈ Finset.range m, |(g.coeff k : ℝ) * (a (k + (J + t)) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range m, (L : ℝ) * ((b : ℝ) - 1) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have ha_nn : (0 : ℝ) ≤ (a (k + (J + t)) : ℝ) := Nat.cast_nonneg _
              rw [abs_mul, abs_of_nonneg ha_nn]
              have hkL : |(g.coeff k : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hbound k
              have hak : (a (k + (J + t)) : ℝ) ≤ (b : ℝ) - 1 := by
                have := ha (k + (J + t))
                have : (a (k + (J + t)) : ℤ) ≤ (b : ℤ) - 1 := by omega
                exact_mod_cast this
              exact mul_le_mul hkL hak (Nat.cast_nonneg _) hLreal
          _ = (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1) := by
              simp [Finset.sum_const]; ring
      calc |∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (J + t)) : ℝ)| / (b : ℝ) ^ (J + t + 1)
          ≤ ((m : ℝ) * (L : ℝ) * ((b : ℝ) - 1)) / (b : ℝ) ^ (J + t + 1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hbpos.le _)
        _ = (m : ℝ) * (L : ℝ) * (((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) := by ring
    have hs_abs : Summable (fun t : ℕ =>
        ‖(∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (t + J)) : ℝ)) /
          (b : ℝ) ^ (t + J + 1)‖) := by
      simp_rw [Real.norm_eq_abs]
      exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_term hmaj.summable
    have hnorm := norm_tsum_le_tsum_norm hs_abs
    simp_rw [Real.norm_eq_abs] at hnorm hs_abs
    calc |∑' t : ℕ, (∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (t + J)) : ℝ)) /
            (b : ℝ) ^ (t + J + 1)|
        ≤ ∑' t : ℕ, |(∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (a (k + (t + J)) : ℝ)) /
            (b : ℝ) ^ (t + J + 1)| := hnorm
      _ ≤ ∑' t : ℕ, (m : ℝ) * (L : ℝ) * (((b : ℝ) - 1) / (b : ℝ) ^ (J + t + 1)) :=
          hs_abs.tsum_le_tsum hle_term hmaj.summable
      _ = (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := hmaj.tsum_eq
  have hq_le : (q_int.natAbs : ℝ) ≤ (L : ℝ) * (b : ℝ) ^ m := by
    have hnat : (q_int.natAbs : ℝ) = |(q_int : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hnat, hgeval]
    have hsum_b : ∑ k ∈ Finset.range m, (b : ℝ) ^ k ≤ (b : ℝ) ^ m := by
      have hgeom := geom_sum_mul (b : ℝ) m
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range m, (b : ℝ) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg hbpos.le k
      nlinarith
    calc |∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (b : ℝ) ^ k|
        ≤ ∑ k ∈ Finset.range m, |(g.coeff k : ℝ) * (b : ℝ) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, (L : ℝ) * (b : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_pos (pow_pos hbpos k)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound k) (pow_nonneg hbpos.le k)
      _ = (L : ℝ) * ∑ k ∈ Finset.range m, (b : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (L : ℝ) * (b : ℝ) ^ m := mul_le_mul_of_nonneg_left hsum_b hLreal
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hgb), hq_le,
    if 0 ≤ q_int then P_int else -P_int, ?_⟩
  split_ifs with hqsign
  · have hqeq_z : (q_int.natAbs : ℤ) = q_int := Int.natAbs_of_nonneg hqsign
    have hqeq : (q_int.natAbs : ℝ) = (q_int : ℝ) := by rw [← Int.cast_natCast, hqeq_z]
    rwa [hqeq]
  · have hqeq_z : (q_int.natAbs : ℤ) = -q_int := Int.ofNat_natAbs_of_nonpos (by omega)
    have hqeq : (q_int.natAbs : ℝ) = -(q_int : ℝ) := by
      rw [← Int.cast_natCast, hqeq_z, Int.cast_neg]
    rw [hqeq, Int.cast_neg]
    have hrew : -(q_int : ℝ) * (ξ - ⌊ξ⌋) - -(P_int : ℝ) =
        -((q_int : ℝ) * (ξ - ⌊ξ⌋) - (P_int : ℝ)) := by ring
    rw [hrew, abs_neg]
    exact habs_le

/-- Existential wrapper around `digit_recurrence_approx_fixed_q`. -/
lemma digit_recurrence_approx_bound {b m J : ℕ} (hb : 2 ≤ b) {L : ℤ} (hL : 0 ≤ L)
    {ξ : ℝ} {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (g : ℤ[X]) (hdeg : g.natDegree < m) (hbound : ∀ k, |g.coeff k| ≤ L)
    (hgb : g.eval (b : ℤ) ≠ 0)
    (hzero : ∀ j < J, ∑ k ∈ Finset.range m, g.coeff k * (a (k + j) : ℤ) = 0) :
    ∃ (q : ℕ) (P : ℤ),
      1 ≤ q ∧
      (q : ℝ) ≤ (L : ℝ) * (b : ℝ) ^ m ∧
      |(q : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)| ≤ (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := by
  obtain ⟨hq1, hq_le, P, hP⟩ :=
    digit_recurrence_approx_fixed_q hb hL hexp g hdeg hbound hgb hzero
  exact ⟨(g.eval (b : ℤ)).natAbs, P, hq1, hq_le, hP⟩

/-! ### 4. Pigeonhole / Siegel's Lemma for Bounded-Entry Low-Rank Matrices -/

/-- Pick a subset `S : Finset ι` of size `A.rank` whose columns span the column space of `A`. -/
lemma exists_col_basis_finset {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) ι ℚ) :
    ∃ S : Finset ι, S.card = A.rank ∧
      ∀ j : ι, A.col j ∈ Submodule.span ℚ (Set.range fun s : S => A.col s.val) := by
  classical
  set V : Submodule ℚ (Fin m → ℚ) := LinearMap.range A.mulVecLin
  have hspan_all : Submodule.span ℚ (Set.range fun j : ι => A.col j) = V :=
    (Matrix.range_mulVecLin A).symm
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun j : ι => A.col j)
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  letI : Fintype t := ht_fin.fintype
  have hchoose : ∀ v ∈ t, ∃ j : ι, A.col j = v := fun v hv => ht_sub hv
  choose f hf using hchoose
  set S : Finset ι := ht_fin.toFinset.attach.image fun v => f v.val (ht_fin.mem_toFinset.mp v.prop)
  have hcard_S : S.card = ht_fin.toFinset.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      dsimp only at hxy
      apply Subtype.ext
      have hx := hf x.val (ht_fin.mem_toFinset.mp x.prop)
      have hy := hf y.val (ht_fin.mem_toFinset.mp y.prop)
      rw [← hx, ← hy, hxy]
  have hrange_S : (Set.range fun s : S => A.col s.val) = t := by
    ext v
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hj
      rcases hj with ⟨w, hw, rfl⟩
      dsimp only
      rw [hf w (ht_fin.mem_toFinset.mp hw)]
      exact ht_fin.mem_toFinset.mp hw
    · intro hv
      have hv' : v ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hv
      have hjS : f v hv ∈ S := by
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨v, hv', rfl⟩
      exact ⟨⟨f v hv, hjS⟩, hf v hv⟩
  have hrank_eq : ht_fin.toFinset.card = A.rank := by
    have hV_eq : Submodule.span ℚ t = V := by rw [ht_span, hspan_all]
    have hfin := finrank_span_set_eq_card (R := ℚ) (s := t) ht_li
    rw [hV_eq] at hfin
    change ht_fin.toFinset.card = Module.finrank ℚ V
    rw [hfin]
    congr 1
  refine ⟨S, by rw [hcard_S, hrank_eq], fun j => ?_⟩
  rw [hrange_S, ht_span]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Pigeonhole / Siegel's Lemma for bounded-entry low-rank rational matrices:
if `A : Matrix (Fin m) ι ℚ` has integer entries in `{0, ..., b - 1}` and rank `ρ` satisfying
`(m * (b - 1) * L + 1)^ρ < (L + 1)^m`, then there exists `λ ∈ ℤ^m \ {0}` with `|λ_k| ≤ L`
and `λ^T A = 0`. -/
lemma siegel_left_kernel {b m L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Fin m → ι → ℕ) (hM : ∀ i j, M i j < b)
    (A : Matrix (Fin m) ι ℚ) (hA : ∀ i j, A i j = (M i j : ℚ))
    (hcard : (m * (b - 1) * L + 1) ^ A.rank < (L + 1) ^ m) :
    ∃ lam : Fin m → ℤ, lam ≠ 0 ∧ (∀ k, |lam k| ≤ L) ∧
      ∀ j : ι, ∑ k : Fin m, (lam k : ℚ) * A k j = 0 := by
  classical
  obtain ⟨S, hScard, hSspan⟩ := exists_col_basis_finset A
  let Φ : (Fin m → Fin (L + 1)) → (S → Fin (m * (b - 1) * L + 1)) := fun v s =>
    ⟨∑ k : Fin m, (v k).val * M k s.val, by
      have hle : ∑ k : Fin m, (v k).val * M k s.val ≤ m * (b - 1) * L := by
        calc ∑ k : Fin m, (v k).val * M k s.val
            ≤ ∑ _k : Fin m, L * (b - 1) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hv : (v k).val ≤ L := Nat.lt_succ_iff.mp (v k).isLt
              have hm : M k s.val ≤ b - 1 := Nat.le_sub_one_of_lt (hM k s.val)
              exact Nat.mul_le_mul hv hm
          _ = m * (L * (b - 1)) := by simp [Finset.sum_const, smul_eq_mul]
          _ = m * (b - 1) * L := by ring
      omega⟩
  have hlt : Fintype.card (S → Fin (m * (b - 1) * L + 1)) <
      Fintype.card (Fin m → Fin (L + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
    exact hcard
  obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hlt
  set lam : Fin m → ℤ := fun k => ((v₁ k).val : ℤ) - ((v₂ k).val : ℤ)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply hne
    ext k
    have hk : lam k = 0 := congrFun h0 k
    simp only [lam] at hk
    omega
  have hlam_bd : ∀ k, |lam k| ≤ (L : ℤ) := by
    intro k
    have h1 : (v₁ k).val ≤ L := Nat.lt_succ_iff.mp (v₁ k).isLt
    have h2 : (v₂ k).val ≤ L := Nat.lt_succ_iff.mp (v₂ k).isLt
    simp only [lam]
    rw [abs_le]
    omega
  have hlam_S : ∀ s : S, ∑ k : Fin m, (lam k : ℚ) * A k s.val = 0 := by
    intro s
    have hval : (Φ v₁ s).val = (Φ v₂ s).val := congrArg Fin.val (congrFun heq s)
    simp only [Φ] at hval
    have hq1 : (∑ k : Fin m, ((v₁ k).val : ℚ) * (M k s.val : ℚ)) =
        (∑ k : Fin m, ((v₂ k).val : ℚ) * (M k s.val : ℚ)) := by
      exact_mod_cast hval
    calc ∑ k : Fin m, (lam k : ℚ) * A k s.val
        = ∑ k : Fin m, (((v₁ k).val : ℚ) - ((v₂ k).val : ℚ)) * (M k s.val : ℚ) := by
          refine Finset.sum_congr rfl fun k _ => by simp [lam, hA]
      _ = (∑ k : Fin m, ((v₁ k).val : ℚ) * (M k s.val : ℚ)) -
          (∑ k : Fin m, ((v₂ k).val : ℚ) * (M k s.val : ℚ)) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hq1
  have hlam_all : ∀ j : ι, ∑ k : Fin m, (lam k : ℚ) * A k j = 0 := by
    intro j
    let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun w => ∑ k : Fin m, (lam k : ℚ) * w k
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    have hker : ∀ v ∈ Submodule.span ℚ (Set.range fun s : S => A.col s.val), φ v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, rfl⟩
        exact hlam_S s
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    exact hker (A.col j) (hSspan j)
  exact ⟨lam, hlam_ne, hlam_bd, hlam_all⟩

/-! ### 5. Elementary Iohvidov–Frobenius Hankel Extension Lemma -/

/-- Helper: `finrank` of the row space of a matrix equals `A.rank`. -/
lemma finrank_rowSpan_eq_rank {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin m => A i)) = A.rank := by
  have h1 : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
  rw [h1]
  have h2 : LinearMap.range Aᵀ.mulVecLin = Submodule.span ℚ (Set.range fun i : Fin m => A i) := by
    rw [Matrix.range_mulVecLin]
    rfl
  rw [← h2]; rfl

/-- Helper: a family of vectors in `Fin N → ℚ` with strictly decreasing first-nonzero
coordinates is linearly independent. -/
lemma linearIndependent_of_decreasing_pivot {N K : ℕ} (W : Fin K → (Fin N → ℚ))
    (p : Fin K → Fin N)
    (hp_strict : StrictAnti p)
    (hzero : ∀ t : Fin K, ∀ j : Fin N, j < p t → W t j = 0)
    (hnez : ∀ t : Fin K, W t (p t) ≠ 0) :
    LinearIndependent ℚ W := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hex : ∃ t : Fin K, g t ≠ 0 := by
    by_contra hall; push Not at hall; exact hne hall
  let T : Finset (Fin K) := Finset.univ.filter fun t => g t ≠ 0
  have hTne : T.Nonempty := by
    rcases hex with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  set t₀ := T.max' hTne
  have ht₀_mem : t₀ ∈ T := Finset.max'_mem T hTne
  have hgt₀ : g t₀ ≠ 0 := (Finset.mem_filter.mp ht₀_mem).2
  have heval := congrFun hg (p t₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsum_single : ∑ t : Fin K, g t * W t (p t₀) = g t₀ * W t₀ (p t₀) := by
    refine Finset.sum_eq_single t₀ ?_ (by simp)
    intro t _ htne
    by_cases hgt : g t = 0
    · simp [hgt]
    · have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle : t ≤ t₀ := Finset.le_max' T t htT
      have hlt : t < t₀ := lt_of_le_of_ne hle htne
      have hplt : p t₀ < p t := hp_strict hlt
      rw [hzero t (p t₀) hplt, mul_zero]
  rw [hsum_single] at heval
  exact mul_ne_zero hgt₀ (hnez t₀) heval

/-- **Iohvidov–Frobenius Hankel Extension Lemma**:
If `H_N = (a_{i+j})_{0 ≤ i, j < N}` has rank `r < N`, there exist `d₁ ≤ r` and `t₀ ≥ N - r`
with `d₁ + t₀ ≤ N` such that:
1. For every `m ≤ d₁ + t₀`, the top `m × N` Hankel submatrix has rank `≤ d₁`.
2. Every left-kernel vector `λ` of `H_{m, N}` (`m ≤ d₁ + t₀`) automatically satisfies
   `∑_{k < m} λ_k a_{k + j} = 0` for all `0 ≤ j < N + t₀ + d₁ - m`. -/
theorem hankel_rank_decomposition (a : ℕ → ℕ) (N : ℕ)
    (hr : (squareHankel a N).rank < N) :
    ∃ d₁ t₀ : ℕ,
      d₁ ≤ (squareHankel a N).rank ∧
      N - (squareHankel a N).rank ≤ t₀ ∧
      d₁ + t₀ ≤ N ∧
      (∀ m ≤ d₁ + t₀, (hankelMatrix a m N).rank ≤ d₁) ∧
      (∀ m ≤ d₁ + t₀, ∀ lam : Fin m → ℚ,
        (∀ j < N, ∑ k : Fin m, lam k * (a (k.val + j) : ℚ) = 0) →
        ∀ j < N + t₀ + d₁ - m, ∑ k : Fin m, lam k * (a (k.val + j) : ℚ) = 0) := by
  classical
  set H := squareHankel a N
  set r := H.rank
  let R : ℕ → (Fin N → ℚ) := fun i j => (a (i + j.val) : ℚ)
  let V : ℕ → Submodule ℚ (Fin N → ℚ) := fun k =>
    Submodule.span ℚ (Set.range fun i : Fin k => R i.val)
  have hrowH : Submodule.span ℚ (Set.range fun i : Fin N => H i) = V N := rfl
  have hdimVN : Module.finrank ℚ (V N) = r := by
    rw [← hrowH]; exact finrank_rowSpan_eq_rank H
  have hVsucc_eq : ∀ k : ℕ, V (k + 1) = V k ⊔ Submodule.span ℚ {R k} := by
    intro k
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hik : i.val < k
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.val, hik⟩, rfl⟩)
      · have hi_eq : i.val = k := by omega
        rw [hi_eq]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have hdim_of_indep : ∀ M : ℕ, (∀ k < M, R k ∉ V k) → Module.finrank ℚ (V M) = M := by
    intro M
    induction M with
    | zero =>
      intro _
      have : V 0 = ⊥ := by simp only [V, Set.range_eq_empty, Submodule.span_empty]
      rw [this, finrank_bot]
    | succ k ih =>
      intro hind
      have hnotmem := hind k (Nat.lt_succ_self k)
      have hdisj : Disjoint (V k) (Submodule.span ℚ {R k}) :=
        Submodule.disjoint_span_singleton.mpr (fun h => (hnotmem h).elim)
      have hne0 : R k ≠ 0 := fun h0 => hnotmem (h0 ▸ Submodule.zero_mem _)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V k) (Submodule.span ℚ {R k})
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne0,
        ih (fun j hj => hind j (Nat.lt_succ_of_lt hj))] at hadd
      rw [hVsucc_eq k, hadd]
  have hex_dep : ∃ k : ℕ, k < N ∧ R k ∈ V k := by
    by_contra hall
    push Not at hall
    have := hdim_of_indep N hall
    omega
  let d₁ := Nat.find hex_dep
  have hd₁_spec : d₁ < N ∧ R d₁ ∈ V d₁ := Nat.find_spec hex_dep
  have hd₁_min : ∀ k < d₁, R k ∉ V k := fun k hk => by
    have hnot := Nat.find_min hex_dep hk
    intro hmem; exact hnot ⟨by omega, hmem⟩
  have hdim_d₁ : Module.finrank ℚ (V d₁) = d₁ := hdim_of_indep d₁ hd₁_min
  have hVd₁_le_VN : V d₁ ≤ V N := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
  have hd₁_le_r : d₁ ≤ r := by
    rw [← hdim_d₁, ← hdimVN]
    exact Submodule.finrank_mono hVd₁_le_VN
  have hRd₁_mem : R d₁ ∈ Submodule.span ℚ (Set.range fun i : Fin d₁ => R i.val) := hd₁_spec.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hRd₁_mem
  rcases hRd₁_mem with ⟨c, hc⟩
  let e : ℕ → ℚ := fun s => (a (d₁ + s) : ℚ) - ∑ i : Fin d₁, c i * (a (i.val + s) : ℚ)
  let W : ℕ → (Fin N → ℚ) := fun t j => e (t + j.val)
  have hW_in_VN : ∀ t, d₁ + t < N → W t ∈ V N := by
    intro t ht
    have hW_eq : W t = R (d₁ + t) - ∑ i : Fin d₁, c i • R (i.val + t) := by
      ext j
      simp only [W, e, R, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : d₁ + (t + j.val) = d₁ + t + j.val := by omega
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : i.val + (t + j.val) = i.val + t + j.val := by omega
      rw [h2]
    rw [hW_eq]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨d₁ + t, ht⟩, rfl⟩) ?_
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val + t, by omega⟩, rfl⟩)
  have hW0 : ∀ j : Fin N, e j.val = 0 := by
    intro j
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R] at hj
    simp only [e]
    linarith
  have hmain : ∃ t₀ : ℕ,
      N - r ≤ t₀ ∧ d₁ + t₀ ≤ N ∧
      (∀ s < N + t₀ - 1, e s = 0) := by
    by_cases hexW : ∃ t : ℕ, d₁ + t < N ∧ W t ≠ 0
    · let t₀ := Nat.find hexW
      have ht₀_spec : d₁ + t₀ < N ∧ W t₀ ≠ 0 := Nat.find_spec hexW
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have ht0 : t₀ = 0 := by omega
        apply ht₀_spec.2
        ext j; simp [W, ht0, hW0 j]
      have he_zero : ∀ s < N + t₀ - 1, e s = 0 := by
        intro s hs
        by_cases hsN : s < N
        · exact hW0 ⟨s, hsN⟩
        · have ht_lt : s - (N - 1) < t₀ := by omega
          have hWt0 : W (s - (N - 1)) = 0 := by
            by_contra hne
            exact Nat.find_min hexW ht_lt ⟨by omega, hne⟩
          have heval := congrFun hWt0 ⟨N - 1, by omega⟩
          simp only [W, Pi.zero_apply] at heval
          have hidx : s - (N - 1) + (N - 1) = s := by omega
          rwa [hidx] at heval
      have he_nez : e (N + t₀ - 1) ≠ 0 := by
        intro h0
        apply ht₀_spec.2
        ext j
        simp only [W, Pi.zero_apply]
        by_cases hlt : t₀ + j.val < N + t₀ - 1
        · exact he_zero _ hlt
        · have heq : t₀ + j.val = N + t₀ - 1 := by omega
          rw [heq]; exact h0
      set K := N - d₁ - t₀
      let Wfam : Fin K → (Fin N → ℚ) := fun u => W (t₀ + u.val)
      let p : Fin K → Fin N := fun u => ⟨N - 1 - u.val, by omega⟩
      have hp_strict : StrictAnti p := by
        intro u₁ u₂ hlt
        change N - 1 - u₂.val < N - 1 - u₁.val
        omega
      have hWfam_zero : ∀ u : Fin K, ∀ j : Fin N, j < p u → Wfam u j = 0 := by
        intro u j hj
        have hjlt : j.val < N - 1 - u.val := hj
        exact he_zero (t₀ + u.val + j.val) (by omega)
      have hWfam_nez : ∀ u : Fin K, Wfam u (p u) ≠ 0 := by
        intro u
        simp only [Wfam, W, p]
        have hidx : t₀ + u.val + (N - 1 - u.val) = N + t₀ - 1 := by omega
        rw [hidx]; exact he_nez
      have hli_W : LinearIndependent ℚ Wfam :=
        linearIndependent_of_decreasing_pivot Wfam p hp_strict hWfam_zero hWfam_nez
      set U₂ : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (Set.range Wfam)
      have hU₂_dim : Module.finrank ℚ U₂ = K := by
        rw [finrank_span_eq_card hli_W, Fintype.card_fin]
      have hU₂_le_VN : U₂ ≤ V N := by
        rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        exact hW_in_VN (t₀ + u.val) (by omega)
      have hU₂_vanish : ∀ v ∈ U₂, ∀ j : Fin N, j.val < d₁ → v j = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨u, rfl⟩ j hj
          exact hWfam_zero u j (by change j.val < N - 1 - u.val; omega)
        · intro j _; simp
        · intro x y _ _ hx hy j hj; simp [hx j hj, hy j hj]
        · intro s x _ hx j hj; simp [hx j hj]
      have hVd₁_disj : Disjoint (V d₁) U₂ := by
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        rw [Submodule.mem_span_range_iff_exists_fun] at hv1
        rcases hv1 with ⟨β, rfl⟩
        have hvan : ∀ (j : ℕ) (hjN : j < N),
            (∑ k : Fin d₁, β k • R k.val) ⟨j, hjN⟩ = 0 := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ih =>
            intro hjN
            by_cases hjd : j < d₁
            · exact hU₂_vanish _ hv2 ⟨j, hjN⟩ hjd
            · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R]
              have hstep : ∀ k : Fin d₁,
                  (a (k.val + j) : ℚ) = ∑ i : Fin d₁, c i * (a (i.val + (k.val + j - d₁)) : ℚ) := by
                intro k
                have hs : e (k.val + j - d₁) = 0 := he_zero _ (by omega)
                simp only [e] at hs
                have hidx : d₁ + (k.val + j - d₁) = k.val + j := by omega
                rw [hidx] at hs
                linarith
              calc ∑ k : Fin d₁, β k * (a (k.val + j) : ℚ)
                  = ∑ k : Fin d₁, β k * ∑ i : Fin d₁, c i * (a (i.val + (k.val + j - d₁)) : ℚ) := by
                    refine Finset.sum_congr rfl fun k _ => by rw [hstep k]
                _ = ∑ i : Fin d₁, c i * ∑ k : Fin d₁, β k * (a (k.val + (j - d₁ + i.val)) : ℚ) := by
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have hidx : i.val + (k.val + j - d₁) = k.val + (j - d₁ + i.val) := by omega
                    rw [hidx]; ring
                _ = 0 := by
                    refine Finset.sum_eq_zero fun i _ => ?_
                    have hprev := ih (j - d₁ + i.val) (by omega) (by omega)
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R] at hprev
                    rw [hprev, mul_zero]
        ext ⟨j, hj⟩
        exact hvan j hj
      have hsup_le : V d₁ ⊔ U₂ ≤ V N := sup_le hVd₁_le_VN hU₂_le_VN
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (V d₁) U₂
      rw [hVd₁_disj.eq_bot, finrank_bot, add_zero, hdim_d₁, hU₂_dim] at hdim_sum
      have hle_r : d₁ + K ≤ r := by
        rw [← hdim_sum, ← hdimVN]
        exact Submodule.finrank_mono hsup_le
      refine ⟨t₀, by omega, by omega, he_zero⟩
    · push Not at hexW
      have he_zero : ∀ s < N + (N - d₁) - 1, e s = 0 := by
        intro s hs
        by_cases hsN : s < N
        · exact hW0 ⟨s, hsN⟩
        · have hWt := hexW (s - (N - 1)) (by omega)
          have heval := congrFun hWt ⟨N - 1, by omega⟩
          simp only [W, Pi.zero_apply] at heval
          have hidx : s - (N - 1) + (N - 1) = s := by omega
          rwa [hidx] at heval
      refine ⟨N - d₁, by omega, by omega, he_zero⟩
  rcases hmain with ⟨t₀, ht₀_ge, hd₁t₀_le, he_zero⟩
  refine ⟨d₁, t₀, hd₁_le_r, ht₀_ge, hd₁t₀_le, ?_, ?_⟩
  · intro m hm
    have hRk_mem : ∀ k < d₁ + t₀, R k ∈ V d₁ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        by_cases hkd : k < d₁
        · exact Submodule.subset_span ⟨⟨k, hkd⟩, rfl⟩
        · have hcomb : R k = ∑ i : Fin d₁, c i • R (i.val + (k - d₁)) := by
            ext j
            simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hs : e (k - d₁ + j.val) = 0 := he_zero _ (by omega)
            simp only [e] at hs
            have h1 : d₁ + (k - d₁ + j.val) = k + j.val := by omega
            have h2 : ∀ i : Fin d₁, i.val + (k - d₁ + j.val) = i.val + (k - d₁) + j.val :=
              fun i => by omega
            simp_rw [h1, h2] at hs
            linarith
          rw [hcomb]
          refine Submodule.sum_mem _ fun i _ => ?_
          exact Submodule.smul_mem _ _ (ih (i.val + (k - d₁)) (by omega) (by omega))
    rw [← finrank_rowSpan_eq_rank (hankelMatrix a m N)]
    have hle : Submodule.span ℚ (Set.range fun i : Fin m => (hankelMatrix a m N) i) ≤ V d₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hRk_mem i.val (by omega)
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin m => (hankelMatrix a m N) i))
        ≤ Module.finrank ℚ (V d₁) := Submodule.finrank_mono hle
      _ = d₁ := hdim_d₁
  · intro m hm lam hlam j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hjN : j < N
      · exact hlam j hjN
      · have hstep : ∀ k : Fin m,
            (a (k.val + j) : ℚ) = ∑ i : Fin d₁, c i * (a (i.val + (k.val + j - d₁)) : ℚ) := by
          intro k
          have hs : e (k.val + j - d₁) = 0 := he_zero _ (by omega)
          simp only [e] at hs
          have hidx : d₁ + (k.val + j - d₁) = k.val + j := by omega
          rw [hidx] at hs
          linarith
        calc ∑ k : Fin m, lam k * (a (k.val + j) : ℚ)
            = ∑ k : Fin m, lam k * ∑ i : Fin d₁, c i * (a (i.val + (k.val + j - d₁)) : ℚ) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hstep k]
          _ = ∑ i : Fin d₁, c i * ∑ k : Fin m, lam k * (a (k.val + (j - d₁ + i.val)) : ℚ) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun k _ => ?_
              have hidx : i.val + (k.val + j - d₁) = k.val + (j - d₁ + i.val) := by omega
              rw [hidx]; ring
          _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hprev := ih (j - d₁ + i.val) (by omega) (by omega)
              rw [hprev, mul_zero]

/-! ### 6. Core Inequality Connecting Recurrence Parameters `(m, L, J)` to Diophantine Bounds -/

/-- Master analytic bridge (single constant): if a nonzero `λ ∈ ℤ^m` with `|λ_k| ≤ L` annihilates
the base-`b` digits of `ξ` on `0 ≤ j < J`, `m * L * (b - 1) < b^J`, and `ξ` satisfies
`|q * (ξ - ⌊ξ⌋) - P| ≥ c * q^(1 - μ)` (`c > 0`, `μ ≥ 1`), then
`c * b^J ≤ m * L^μ * b^((μ - 1) * m)`. -/
lemma master_recurrence_diophantine_bound {b m J : ℕ} (hb : 2 ≤ b) {L : ℕ}
    {ξ μ c : ℝ} (_hc : 0 < c) (hμ : 1 ≤ μ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hdioph : ∀ (q : ℕ), 0 < q → ∀ (P : ℤ),
      c * (q : ℝ) ^ (1 - μ) ≤ |(q : ℝ) * (ξ - ⌊ξ⌋) - (P : ℝ)|)
    (lam : Fin m → ℤ) (hlam_ne : lam ≠ 0) (hlam_bd : ∀ k, |lam k| ≤ (L : ℤ))
    (hJ : (m : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ J)
    (hzero : ∀ j < J, ∑ k : Fin m, (lam k : ℚ) * (a (k.val + j) : ℚ) = 0) :
    c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) ^ μ * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  let f : ℤ[X] := ∑ k : Fin m, C (lam k) * X ^ k.val
  have hf_coeff : ∀ k : ℕ, f.coeff k = if hk : k < m then lam ⟨k, hk⟩ else 0 := by
    intro k
    simp only [f, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hine
        have hne : i.val ≠ k := fun h => hine (Fin.ext h)
        simp [hne.symm]
      · simp
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.val ≠ k := fun h => hk (h ▸ i.isLt)
      simp [hne.symm]
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hlam_ne
    ext k
    have := congrArg (fun p : ℤ[X] => p.coeff k.val) hf0
    simp [hf_coeff, k.isLt] at this
    exact this
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact hlam_ne (funext fun k => Fin.elim0 k)
  have hf_deg : f.natDegree ≤ m - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hf_coeff]
    have : ¬ k < m := by omega
    simp [this]
  have hf_bd : ∀ k, |f.coeff k| ≤ (L : ℤ) := by
    intro k
    rw [hf_coeff]
    split_ifs with hk
    · exact hlam_bd ⟨k, hk⟩
    · simp
  obtain ⟨s, g, hfg, hgb, hdeg_gs, hgu⟩ :=
    factor_out_base_root (by omega : (2 : ℤ) ≤ (b : ℤ)) (m - 1) f hf_ne hf_deg hf_bd
  have hf_zero_int : ∀ j < J, ∑ k ∈ Finset.range m, f.coeff k * (a (k + j) : ℤ) = 0 := by
    intro j hj
    have hq := hzero j hj
    have hsum_eq : (∑ k ∈ Finset.range m, (f.coeff k : ℚ) * (a (k + j) : ℚ)) =
        ∑ k : Fin m, (lam k : ℚ) * (a (k.val + j) : ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [hf_coeff, k.isLt]
    rw [← hsum_eq] at hq
    exact_mod_cast hq
  have hg_zero : ∀ j < J, ∑ k ∈ Finset.range m, g.coeff k * (a (k + j) : ℤ) = 0 := by
    refine kill_shift_minus_base_pow hb (Int.natCast_nonneg L) a hexp.1 g s (by omega) hgu hJ ?_
    intro j hj
    rw [← hfg]
    exact hf_zero_int j hj
  obtain ⟨q, P, hq1, hq_le, happrox⟩ :=
    digit_recurrence_approx_bound hb (Int.natCast_nonneg L) hexp g (by omega)
      (fun k => by simpa using hgu 0 (Nat.zero_le s) k) hgb hg_zero
  have hlow := hdioph q (by omega) P
  have hchain : c * (q : ℝ) ^ (1 - μ) ≤ (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := le_trans hlow happrox
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    by_contra hL0
    have hL_eq : L = 0 := by
      have : (L : ℝ) ≤ 0 := not_lt.mp hL0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg L)
    rw [hL_eq] at hq_le
    simp at hq_le
    linarith
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (μ - 1) := Real.rpow_pos_of_pos hqpos _
  have hbJ_pos : (0 : ℝ) < (b : ℝ) ^ J := pow_pos hbpos J
  have hq_inv : (q : ℝ) ^ (1 - μ) * (q : ℝ) ^ (μ - 1) = 1 := by
    rw [← Real.rpow_add hqpos]
    ring_nf; simp
  have hmul : c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) * (q : ℝ) ^ (μ - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hchain (mul_pos hqpow_pos hbJ_pos).le
    have hlhs : c * (q : ℝ) ^ (1 - μ) * ((q : ℝ) ^ (μ - 1) * (b : ℝ) ^ J) = c * (b : ℝ) ^ J := by
      calc c * (q : ℝ) ^ (1 - μ) * ((q : ℝ) ^ (μ - 1) * (b : ℝ) ^ J)
          = c * ((q : ℝ) ^ (1 - μ) * (q : ℝ) ^ (μ - 1)) * (b : ℝ) ^ J := by ring
        _ = c * (b : ℝ) ^ J := by rw [hq_inv, mul_one]
    have hrhs : (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J * ((q : ℝ) ^ (μ - 1) * (b : ℝ) ^ J) =
        (m : ℝ) * (L : ℝ) * (q : ℝ) ^ (μ - 1) := by
      field_simp [hbJ_pos.ne']
    rwa [hlhs, hrhs] at h1
  have hqpow_le : (q : ℝ) ^ (μ - 1) ≤ (L : ℝ) ^ (μ - 1) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
    calc (q : ℝ) ^ (μ - 1) ≤ ((L : ℝ) * (b : ℝ) ^ m) ^ (μ - 1) :=
          Real.rpow_le_rpow hqpos.le hq_le (by linarith)
      _ = (L : ℝ) ^ (μ - 1) * ((b : ℝ) ^ m) ^ (μ - 1) :=
          Real.mul_rpow hLpos.le (pow_nonneg hbpos.le m)
      _ = (L : ℝ) ^ (μ - 1) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
          rw [← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_mul hbpos.le, mul_comm (m : ℝ) (μ - 1)]
  calc c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) * (q : ℝ) ^ (μ - 1) := hmul
    _ ≤ (m : ℝ) * (L : ℝ) * ((L : ℝ) ^ (μ - 1) * (b : ℝ) ^ ((μ - 1) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hqpow_le (by positivity)
    _ = (m : ℝ) * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (μ - 1)) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = (m : ℝ) * (L : ℝ) ^ μ * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 2; ring_nf

/-- Master analytic bridge (simultaneous tuple): if a single nonzero `λ ∈ ℤ^m` with `|λ_k| ≤ L`
simultaneously annihilates `a t` for all `t : Fin d` on `0 ≤ j < J`, `m * L * (b - 1) < b^J`,
and `max_t |q * (ξ t - ⌊ξ t⌋) - P t| ≥ c * q^(-lam)` (`c > 0`, `0 ≤ lam`), then
`c * b^J ≤ m * L^(1 + lam) * b^(lam * m)`. -/
lemma master_simultaneous_diophantine_bound {d b m J : ℕ} (hb : 2 ≤ b) {L : ℕ}
    {ξ : Fin d → ℝ} {lam_exp c : ℝ} (_hc : 0 < c) (hlam_nn : 0 ≤ lam_exp)
    {a : Fin d → ℕ → ℕ} (hexp : ∀ t, IsBaseExpansion b (ξ t) (a t))
    (hdioph : ∀ (q : ℕ), 0 < q → ∀ (P : Fin d → ℤ),
      ∃ t : Fin d, c * (q : ℝ) ^ (-lam_exp) ≤ |(q : ℝ) * (ξ t - ⌊ξ t⌋) - (P t : ℝ)|)
    (lam : Fin m → ℤ) (hlam_ne : lam ≠ 0) (hlam_bd : ∀ k, |lam k| ≤ (L : ℤ))
    (hJ : (m : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ J)
    (hzero : ∀ t : Fin d, ∀ j < J, ∑ k : Fin m, (lam k : ℚ) * (a t (k.val + j) : ℚ) = 0) :
    c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) ^ (1 + lam_exp) * (b : ℝ) ^ (lam_exp * (m : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  let f : ℤ[X] := ∑ k : Fin m, C (lam k) * X ^ k.val
  have hf_coeff : ∀ k : ℕ, f.coeff k = if hk : k < m then lam ⟨k, hk⟩ else 0 := by
    intro k
    simp only [f, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hine
        have hne : k ≠ i.val := fun h => hine (Fin.ext h.symm)
        simp [hne]
      · simp
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.val := fun h => hk (h.symm ▸ i.isLt)
      simp [hne]
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hlam_ne
    ext k
    have := congrArg (fun p : ℤ[X] => p.coeff k.val) hf0
    simp [hf_coeff, k.isLt] at this
    exact this
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact hlam_ne (funext fun k => Fin.elim0 k)
  have hf_deg : f.natDegree ≤ m - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hf_coeff]
    have hnot : ¬ k < m := by omega
    simp [hnot]
  have hf_bd : ∀ k, |f.coeff k| ≤ (L : ℤ) := by
    intro k
    rw [hf_coeff]
    split_ifs with hk
    · exact hlam_bd ⟨k, hk⟩
    · simp
  obtain ⟨s, g, hfg, hgb, hdeg_gs, hgu⟩ :=
    factor_out_base_root (by omega : (2 : ℤ) ≤ (b : ℤ)) (m - 1) f hf_ne hf_deg hf_bd
  -- Common denominator `q = |g(b)|` works for EVERY `t : Fin d` simultaneously!
  have hg_zero : ∀ t : Fin d, ∀ j < J, ∑ k ∈ Finset.range m, g.coeff k * (a t (k + j) : ℤ) = 0 := by
    intro t
    refine kill_shift_minus_base_pow hb (Int.natCast_nonneg L) (a t) (hexp t).1 g s (by omega) hgu hJ ?_
    intro j hj
    rw [← hfg]
    have hq := hzero t j hj
    have hsum_eq : (∑ k ∈ Finset.range m, (f.coeff k : ℚ) * (a t (k + j) : ℚ)) =
        ∑ k : Fin m, (lam k : ℚ) * (a t (k.val + j) : ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [hf_coeff, k.isLt]
    rw [← hsum_eq] at hq
    exact_mod_cast hq
  -- Extract common denominator `q = |g(b)|` and integers `P t` for each `t : Fin d`
  set q : ℕ := (g.eval (b : ℤ)).natAbs
  have happrox_all : ∀ t : Fin d, ∃ P_t : ℤ,
      |(q : ℝ) * (ξ t - ⌊ξ t⌋) - (P_t : ℝ)| ≤ (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := by
    intro t
    obtain ⟨_, _, P_t, hPt⟩ :=
      digit_recurrence_approx_fixed_q hb (Int.natCast_nonneg L) (hexp t) g (by omega)
        (fun k => by simpa using hgu 0 (Nat.zero_le s) k) hgb (hg_zero t)
    exact ⟨P_t, hPt⟩
  choose P hP using happrox_all
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hgb)
  have hq_le : (q : ℝ) ≤ (L : ℝ) * (b : ℝ) ^ m := by
    set q_int : ℤ := g.eval (b : ℤ)
    have hgeval : (q_int : ℝ) = ∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (b : ℝ) ^ k := by
      have h1 : q_int = ∑ k ∈ Finset.range m, g.coeff k * (b : ℤ) ^ k :=
        Polynomial.eval_eq_sum_range' (p := g) (by omega : g.natDegree < m) (b : ℤ)
      exact_mod_cast h1
    have hnat : (q : ℝ) = |(q_int : ℝ)| := by
      simp only [q, q_int]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hnat, hgeval]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsum_b : ∑ k ∈ Finset.range m, (b : ℝ) ^ k ≤ (b : ℝ) ^ m := by
      have hgeom := geom_sum_mul (b : ℝ) m
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range m, (b : ℝ) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg hbpos.le k
      nlinarith
    calc |∑ k ∈ Finset.range m, (g.coeff k : ℝ) * (b : ℝ) ^ k|
        ≤ ∑ k ∈ Finset.range m, |(g.coeff k : ℝ) * (b : ℝ) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, (L : ℝ) * (b : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_pos (pow_pos hbpos k)]
          have hk : |(g.coeff k : ℝ)| ≤ (L : ℝ) := by
            have := hgu 0 (Nat.zero_le s) k; simp at this; exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hk (pow_nonneg hbpos.le k)
      _ = (L : ℝ) * ∑ k ∈ Finset.range m, (b : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (L : ℝ) * (b : ℝ) ^ m := mul_le_mul_of_nonneg_left hsum_b (Nat.cast_nonneg L)
  obtain ⟨t, ht⟩ := hdioph q (by omega) P
  have hchain : c * (q : ℝ) ^ (-lam_exp) ≤ (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J := le_trans ht (hP t)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    by_contra hL0
    have hL_eq : L = 0 := by
      have : (L : ℝ) ≤ 0 := not_lt.mp hL0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg L)
    rw [hL_eq] at hq_le
    simp at hq_le
    linarith
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ lam_exp := Real.rpow_pos_of_pos hqpos _
  have hbJ_pos : (0 : ℝ) < (b : ℝ) ^ J := pow_pos hbpos J
  have hq_inv : (q : ℝ) ^ (-lam_exp) * (q : ℝ) ^ lam_exp = 1 := by
    rw [← Real.rpow_add hqpos]; ring_nf; simp
  have hmul : c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) * (q : ℝ) ^ lam_exp := by
    have h1 := mul_le_mul_of_nonneg_right hchain (mul_pos hqpow_pos hbJ_pos).le
    have hlhs : c * (q : ℝ) ^ (-lam_exp) * ((q : ℝ) ^ lam_exp * (b : ℝ) ^ J) = c * (b : ℝ) ^ J := by
      calc c * (q : ℝ) ^ (-lam_exp) * ((q : ℝ) ^ lam_exp * (b : ℝ) ^ J)
          = c * ((q : ℝ) ^ (-lam_exp) * (q : ℝ) ^ lam_exp) * (b : ℝ) ^ J := by ring
        _ = c * (b : ℝ) ^ J := by rw [hq_inv, mul_one]
    have hrhs : (m : ℝ) * (L : ℝ) / (b : ℝ) ^ J * ((q : ℝ) ^ lam_exp * (b : ℝ) ^ J) =
        (m : ℝ) * (L : ℝ) * (q : ℝ) ^ lam_exp := by field_simp [hbJ_pos.ne']
    rwa [hlhs, hrhs] at h1
  have hqpow_le : (q : ℝ) ^ lam_exp ≤ (L : ℝ) ^ lam_exp * (b : ℝ) ^ (lam_exp * (m : ℝ)) := by
    calc (q : ℝ) ^ lam_exp ≤ ((L : ℝ) * (b : ℝ) ^ m) ^ lam_exp :=
          Real.rpow_le_rpow hqpos.le hq_le hlam_nn
      _ = (L : ℝ) ^ lam_exp * ((b : ℝ) ^ m) ^ lam_exp :=
          Real.mul_rpow hLpos.le (pow_nonneg hbpos.le m)
      _ = (L : ℝ) ^ lam_exp * (b : ℝ) ^ (lam_exp * (m : ℝ)) := by
          rw [← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_mul hbpos.le, mul_comm (m : ℝ) lam_exp]
  calc c * (b : ℝ) ^ J ≤ (m : ℝ) * (L : ℝ) * (q : ℝ) ^ lam_exp := hmul
    _ ≤ (m : ℝ) * (L : ℝ) * ((L : ℝ) ^ lam_exp * (b : ℝ) ^ (lam_exp * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hqpow_le (by positivity)
    _ = (m : ℝ) * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ lam_exp) * (b : ℝ) ^ (lam_exp * (m : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = (m : ℝ) * (L : ℝ) ^ (1 + lam_exp) * (b : ℝ) ^ (lam_exp * (m : ℝ)) := by
        rw [← Real.rpow_add hLpos]

/-! ### 7. Analytic Growth Helpers & Main Unconditional Theorems -/

/-- Elementary growth helper: for any `B > 1`, `C : ℝ`, and `k : ℕ`, eventually `C * N^k < B^N`. -/
lemma eventually_const_mul_pow_lt_pow {B : ℝ} (hB : 1 < B) (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ k < B ^ N := by
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ k / B ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k hB
  have hbound : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ k / B ^ N < 1 / (|C| + 1) := by
    have hpos : (0 : ℝ) < 1 / (|C| + 1) := by positivity
    exact (tendsto_order.mp htend).2 _ hpos
  filter_upwards [hbound] with N hN
  have hBN : 0 < B ^ N := pow_pos (by linarith) N
  have h1 : (N : ℝ) ^ k < (1 / (|C| + 1)) * B ^ N := (div_lt_iff₀ hBN).mp hN
  have hC : C ≤ |C| := le_abs_self C
  have hC1 : C < |C| + 1 := by linarith
  have hposC1 : 0 < |C| + 1 := by positivity
  calc C * (N : ℝ) ^ k ≤ (|C| + 1) * (N : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hC1.le (pow_nonneg (Nat.cast_nonneg N) k)
    _ < (|C| + 1) * ((1 / (|C| + 1)) * B ^ N) := mul_lt_mul_of_pos_left h1 hposC1
    _ = B ^ N := by field_simp [hposC1.ne']

/-- Helper: integer power ceiling bound for Siegel's Lemma:
if `ρ < m` and `L = (m * (b - 1)) ^ K + 1` with `ρ ≤ K * (m - ρ)`,
then `(m * (b - 1) * L + 1) ^ ρ < (L + 1) ^ m`. -/
lemma siegel_card_bound {b m ρ K : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hρ : ρ < m)
    (hK : ρ ≤ K * (m - ρ)) :
    let L := (m * (b - 1)) ^ K + 1
    (m * (b - 1) * L + 1) ^ ρ < (L + 1) ^ m := by
  intro L
  have hM_pos : 1 ≤ m * (b - 1) := Nat.mul_pos hm (by omega)
  have h1 : m * (b - 1) * L + 1 ≤ m * (b - 1) * (L + 1) := by nlinarith
  have h2 : (m * (b - 1) * L + 1) ^ ρ ≤ (m * (b - 1)) ^ ρ * (L + 1) ^ ρ := by
    calc (m * (b - 1) * L + 1) ^ ρ ≤ (m * (b - 1) * (L + 1)) ^ ρ := Nat.pow_le_pow_left h1 ρ
      _ = (m * (b - 1)) ^ ρ * (L + 1) ^ ρ := mul_pow _ _ _
  have h3 : (m * (b - 1)) ^ ρ < (L + 1) ^ (m - ρ) := by
    have hL_gt : (m * (b - 1)) ^ K < L + 1 := by simp only [L]; omega
    calc (m * (b - 1)) ^ ρ ≤ (m * (b - 1)) ^ (K * (m - ρ)) :=
          Nat.pow_le_pow_right hM_pos hK
      _ = ((m * (b - 1)) ^ K) ^ (m - ρ) := pow_mul _ _ _
      _ < (L + 1) ^ (m - ρ) := Nat.pow_lt_pow_left hL_gt (by omega)
  have hLpos : 0 < (L + 1) ^ ρ := pow_pos (by omega) ρ
  calc (m * (b - 1) * L + 1) ^ ρ ≤ (m * (b - 1)) ^ ρ * (L + 1) ^ ρ := h2
    _ < (L + 1) ^ (m - ρ) * (L + 1) ^ ρ := Nat.mul_lt_mul_of_pos_right h3 hLpos
    _ = (L + 1) ^ m := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hρ)]

set_option maxHeartbeats 400000 in
/-- **Theorem 1 (Sharp Unconditional Linear Hankel-Rank Lower Bound)**:
If `ξ ∈ ℝ` has irrationality exponent `≤ μ` (`2 ≤ μ`) and `a` is a base-`b` digit expansion
of `ξ` (`b ≥ 2`), then for every `ε > 0`, eventually
  `(2 / μ - ε) * N ≤ rank_ℚ H_N(ξ, b)`.
Consequently, `liminf_{N → ∞} rank_ℚ H_N(ξ, b) / N ≥ 2 / μ(ξ)`. -/
theorem hankel_rank_sharp_lower_bound {b : ℕ} (hb : 2 ≤ b) {ξ μ : ℝ} (hμ : 2 ≤ μ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbound : HasIrrationalityBound ξ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (2 / μ - ε) * (N : ℝ) ≤ ((squareHankel a N).rank : ℝ) := by
  obtain ⟨c, hc, hdioph⟩ := linear_form_bound_of_irrationalityBound hbound
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  -- Choose `K ≥ 1` with `4 / (μ * ε) < K`
  obtain ⟨K, hK_real⟩ := exists_nat_gt (4 / (μ * ε))
  have hK_pos : 1 ≤ K := by
    have hpos : (0 : ℝ) < 4 / (μ * ε) := by positivity
    have : (0 : ℝ) < (K : ℝ) := lt_trans hpos hK_real
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hKpos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  set α : ℝ := 1 + 1 / (K : ℝ)
  set θ : ℝ := 2 / μ - ε
  have hgap_pos : 0 < 2 - μ * α * θ := by
    have h1 : μ * α * θ = (1 + 1 / (K : ℝ)) * (2 - μ * ε) := by
      simp only [α, θ]; field_simp [show μ ≠ 0 by linarith]
    have h2 : 2 / (K : ℝ) < μ * ε / 2 := by
      rw [div_lt_iff₀ hKpos_r]
      have hmul : 4 < (K : ℝ) * (μ * ε) := (div_lt_iff₀ (by positivity : 0 < μ * ε)).mp hK_real
      linarith
    have h3 : (1 + 1 / (K : ℝ)) * (2 - μ * ε) = 2 - μ * ε + 2 / (K : ℝ) - μ * ε / (K : ℝ) := by
      ring
    have h4 : 0 ≤ μ * ε / (K : ℝ) := by positivity
    have hμε : 0 < μ * ε := by positivity
    rw [h1, h3]
    linarith only [h2, h4, hμε]
  set δ : ℝ := 2 - μ * α * θ
  -- Subcase 3a also needs `α * θ < 1`: since `μ ≥ 2`, `μ * α * θ < 2` already gives `α * θ < 2 / μ ≤ 1`!
  have hαθ_lt1 : α * θ < 1 := by
    have hαpos : 0 < α := by simp only [α]; positivity
    by_cases hθnn : 0 ≤ θ
    · have hprod : 2 * (α * θ) ≤ μ * (α * θ) :=
        mul_le_mul_of_nonneg_right hμ (mul_nonneg hαpos.le hθnn)
      have hassoc : μ * (α * θ) = μ * α * θ := by ring
      linarith
    · have : α * θ < 0 := mul_neg_of_pos_of_neg hαpos (lt_of_not_ge hθnn)
      linarith
  -- Choose natural exponent `M_pow ≥ ⌈μ⌉` for polynomial upper bound `N * ((N * b)^K + 1)^μ`
  obtain ⟨Mμ, hMμ⟩ := exists_nat_ge μ
  set B : ℝ := (b : ℝ) ^ δ
  have hB1 : 1 < B := Real.one_lt_rpow hb1 hgap_pos
  have hev_step5 := eventually_const_mul_pow_lt_pow hb1 ((b : ℝ) ^ (K + 1) + (b : ℝ)) (K + 1)
  have hev_d1zero := eventually_const_mul_pow_lt_pow hb1 ((b : ℝ) ^ μ / c) 0
  have hev_sub3a : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < (1 - α * θ) * (N : ℝ) := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (1 - α * θ))
    filter_upwards [eventually_ge_atTop N0] with N hN
    have hN' : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : 1 < (1 - α * θ) * (N0 : ℝ) := by
      have := (div_lt_iff₀ (by linarith : 0 < 1 - α * θ)).mp hN0
      linarith
    nlinarith
  have hev_main := eventually_const_mul_pow_lt_pow hB1
    (((b : ℝ) ^ μ / c) * (2 * (b : ℝ) ^ K) ^ Mμ) (K * Mμ + 1)
  filter_upwards [hev_step5, hev_d1zero, hev_sub3a, hev_main, eventually_ge_atTop 2]
    with N hN5 hNd0 hN3a hNmain hN2
  by_contra hlt_r
  push Not at hlt_r
  set r := (squareHankel a N).rank
  have hr_lt_N : r < N := by
    have hθ_lt1 : θ < 1 := by
      have : 2 / μ ≤ 1 := (div_le_one (by linarith)).mpr hμ
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have : (r : ℝ) < (N : ℝ) := lt_trans hlt_r (by nlinarith)
    exact_mod_cast this
  obtain ⟨d₁, t₀, hd₁_le_r, ht₀_ge, hd₁t₀_le, hrank_top, hext⟩ :=
    hankel_rank_decomposition a N hr_lt_N
  -- Case 1: `d₁ = 0`
  by_cases hd₁0 : d₁ = 0
  · have hrank1 : (hankelMatrix a 1 N).rank = 0 := by
      have hle := hrank_top 1 (by omega)
      omega
    have ha_zero : ∀ j < N, a j = 0 := by
      intro j hj
      have hbot : LinearMap.range (hankelMatrix a 1 N).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hrank1
      have hmem : (hankelMatrix a 1 N).mulVecLin (Pi.single ⟨j, hj⟩ 1) ∈
          LinearMap.range (hankelMatrix a 1 N).mulVecLin := ⟨Pi.single ⟨j, hj⟩ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem ⟨0, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMatrix,
        Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zero_add, Pi.zero_apply, Nat.cast_eq_zero] at h0
      exact h0
    have ha_ext : ∀ j < N + t₀ - 1, a j = 0 := by
      intro j hj
      have h1 := hext 1 (by omega) (fun _ => 1) (fun j' hj' => by simp [ha_zero j' hj']) j (by omega)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Fin.val_zero, zero_add, one_mul, Nat.cast_eq_zero] at h1
      exact h1
    have hJ0 : (1 : ℤ) * (1 : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ (N + t₀ - 1) := by
      have hpow_ge : (b : ℤ) ^ 1 ≤ (b : ℤ) ^ (N + t₀ - 1) :=
        pow_le_pow_right₀ (by omega) (by omega)
      have : (b : ℤ) - 1 < (b : ℤ) ^ 1 := by simp
      omega
    have hmaster0 := master_recurrence_diophantine_bound (m := 1) (J := N + t₀ - 1) (L := 1)
      hb hc (by linarith) hexp hdioph (fun _ => 1)
      (fun h => by have := congrFun h ⟨0, by omega⟩; simp at this)
      (fun _ => by simp) hJ0
      (fun j hj => by simp [ha_ext j hj])
    simp only [Nat.cast_one, Real.one_rpow, mul_one, one_mul] at hmaster0
    have hpow_N : (b : ℝ) ^ (N - 1) ≤ (b : ℝ) ^ (N + t₀ - 1) :=
      pow_le_pow_right₀ hb1.le (by omega)
    have hbN_eq : (b : ℝ) ^ N = (b : ℝ) ^ (N - 1) * (b : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hbm_le : (b : ℝ) ^ (μ - 1) * (b : ℝ) = (b : ℝ) ^ μ := by
      calc (b : ℝ) ^ (μ - 1) * (b : ℝ) = (b : ℝ) ^ (μ - 1) * (b : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (b : ℝ) ^ (μ - 1 + 1) := (Real.rpow_add hbpos (μ - 1) 1).symm
        _ = (b : ℝ) ^ μ := by ring_nf
    have h1 : c * (b : ℝ) ^ (N - 1) ≤ (b : ℝ) ^ (μ - 1) := by nlinarith
    have h2 : c * (b : ℝ) ^ N ≤ (b : ℝ) ^ μ := by
      calc c * (b : ℝ) ^ N = (c * (b : ℝ) ^ (N - 1)) * (b : ℝ) := by rw [hbN_eq]; ring
        _ ≤ (b : ℝ) ^ (μ - 1) * (b : ℝ) := mul_le_mul_of_nonneg_right h1 hbpos.le
        _ = (b : ℝ) ^ μ := hbm_le
    simp only [pow_zero, mul_one] at hNd0
    have h3 : (b : ℝ) ^ μ < c * (b : ℝ) ^ N := by
      have := mul_lt_mul_of_pos_left hNd0 hc
      have hrew : c * ((b : ℝ) ^ μ / c) = (b : ℝ) ^ μ := by field_simp [hc.ne']
      linarith
    linarith
  · -- Case 2: `1 ≤ d₁`
    have hd₁_pos : 1 ≤ d₁ := by omega
    set s := (d₁ + K - 1) / K
    have hs_pos : 1 ≤ s := by
      have : K ≤ d₁ + K - 1 := by omega
      exact Nat.div_pos this (by omega)
    have hKs_ge : d₁ ≤ K * s := by
      have hdiv : K * s + (d₁ + K - 1) % K = d₁ + K - 1 := Nat.div_add_mod (d₁ + K - 1) K
      have hmod := Nat.mod_lt (d₁ + K - 1) (by omega : 0 < K)
      omega
    have hs_le_real : (s : ℝ) ≤ (d₁ : ℝ) / (K : ℝ) + 1 := by
      have h1 : K * s ≤ d₁ + K - 1 := Nat.mul_div_le (d₁ + K - 1) K
      have h1r : (K : ℝ) * (s : ℝ) ≤ (d₁ : ℝ) + (K : ℝ) := by exact_mod_cast (by omega : K * s ≤ d₁ + K)
      rw [← mul_le_mul_iff_right₀ hKpos_r]
      field_simp [hKpos_r.ne']
      linarith
    set m := d₁ + s
    have hm_le_real : (m : ℝ) ≤ α * (d₁ : ℝ) + 1 := by
      have hmr : (m : ℝ) = (d₁ : ℝ) + (s : ℝ) := by exact_mod_cast rfl
      have hαd : α * (d₁ : ℝ) = (d₁ : ℝ) + (d₁ : ℝ) / (K : ℝ) := by simp only [α]; ring
      rw [hmr, hαd]; linarith
    -- Subcase 2a: `d₁ + t₀ < m`
    by_cases hm_gt : d₁ + t₀ < m
    · have hN_lt : (N : ℝ) < α * (r : ℝ) + 1 := by
        have h1 : N - r + d₁ ≤ t₀ + d₁ := by omega
        have h2 : N + d₁ ≤ r + (t₀ + d₁) := by omega
        have h3 : (N : ℝ) + (d₁ : ℝ) < (r : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : N + d₁ < r + m)
        have hd₁_le_rr : (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd₁_le_r
        have hα_ge1 : 0 ≤ α - 1 := by
          have : 0 ≤ 1 / (K : ℝ) := by positivity
          simp only [α]; linarith
        nlinarith
      have hαpos : 0 < α := by simp only [α]; positivity
      have : (N : ℝ) < α * (θ * (N : ℝ)) + 1 := lt_trans hN_lt (by nlinarith)
      linarith
    · -- Subcase 2b: `m ≤ d₁ + t₀`
      push Not at hm_gt
      have hm_le_N : m ≤ N := by omega
      have hrank_m : (hankelMatrix a m N).rank ≤ d₁ := hrank_top m hm_gt
      set L := (m * (b - 1)) ^ K + 1
      have hcard : (m * (b - 1) * L + 1) ^ (hankelMatrix a m N).rank < (L + 1) ^ m := by
        have hρ_lt : (hankelMatrix a m N).rank < m := by omega
        have hK_ineq : (hankelMatrix a m N).rank ≤ K * (m - (hankelMatrix a m N).rank) := by
          have : m - d₁ ≤ m - (hankelMatrix a m N).rank := Nat.sub_le_sub_left hrank_m m
          have : s = m - d₁ := by omega
          calc (hankelMatrix a m N).rank ≤ d₁ := hrank_m
            _ ≤ K * s := hKs_ge
            _ ≤ K * (m - (hankelMatrix a m N).rank) := Nat.mul_le_mul_left K (by omega)
        exact siegel_card_bound hb (by omega) hρ_lt hK_ineq
      obtain ⟨lam, hlam_ne, hlam_bd, hlam_ker⟩ :=
        siegel_left_kernel (fun i j : Fin _ => a (i.val + j.val))
          (fun i j => hexp.1 (i.val + j.val)) (hankelMatrix a m N)
          (fun _ _ => rfl) hcard
      set J := N + t₀ + d₁ - m
      have hJ_ge_N : N ≤ J := by omega
      have hlam_ext : ∀ j < J, ∑ k : Fin m, (lam k : ℚ) * (a (k.val + j) : ℚ) = 0 :=
        hext m hm_gt (fun k => (lam k : ℚ))
          (fun j hj => hlam_ker ⟨j, hj⟩)
      -- Verify Step 5 condition `m * L * (b - 1) < b^J`
      have hL_le_r : (L : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K + 1 := by
        have h1 : m * (b - 1) ≤ N * b := Nat.mul_le_mul hm_le_N (by omega)
        have h2 : L ≤ (N * b) ^ K + 1 := by
          simp only [L]; exact Nat.add_le_add_right (Nat.pow_le_pow_left h1 K) 1
        exact_mod_cast h2
      have hStep5 : (m : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ J := by
        apply Int.cast_lt (R := ℝ).mp
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_pow]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hNK : (N : ℝ) ≤ (N : ℝ) ^ (K + 1) := by
          calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (N : ℝ) ^ (K + 1) := pow_le_pow_right₀ hN1 (by omega)
        have hm_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
        have hbJ_ge : (b : ℝ) ^ N ≤ (b : ℝ) ^ J := pow_le_pow_right₀ hb1.le hJ_ge_N
        have hmul_pow : ((N : ℝ) * (b : ℝ)) ^ K = (N : ℝ) ^ K * (b : ℝ) ^ K := mul_pow _ _ _
        have h1 : (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1) ≤
            ((b : ℝ) ^ (K + 1) + (b : ℝ)) * (N : ℝ) ^ (K + 1) := by
          calc (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1)
              ≤ (N : ℝ) * (((N : ℝ) * (b : ℝ)) ^ K + 1) * (b : ℝ) := by
                have hbm1 : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
                have hbm0 : 0 ≤ (b : ℝ) - 1 := by linarith
                have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
                have h1' : (m : ℝ) * (L : ℝ) ≤ (N : ℝ) * (((N : ℝ) * (b : ℝ)) ^ K + 1) :=
                  mul_le_mul hm_r hL_le_r hL0 (Nat.cast_nonneg N)
                exact mul_le_mul h1' hbm1 hbm0 (by positivity)
            _ = (b : ℝ) ^ (K + 1) * (N : ℝ) ^ (K + 1) + (b : ℝ) * (N : ℝ) := by
                rw [hmul_pow, pow_succ (b : ℝ) K, pow_succ (N : ℝ) K]; ring
            _ ≤ ((b : ℝ) ^ (K + 1) + (b : ℝ)) * (N : ℝ) ^ (K + 1) := by
                have h2 : (b : ℝ) * (N : ℝ) ≤ (b : ℝ) * (N : ℝ) ^ (K + 1) :=
                  mul_le_mul_of_nonneg_left hNK hbpos.le
                linarith only [h2]
        linarith only [h1, hN5, hbJ_ge]
      -- Apply master bound
      have hmaster := master_recurrence_diophantine_bound hb hc (by linarith only [hμ]) hexp hdioph
        lam hlam_ne hlam_bd hStep5 hlam_ext
      -- Compare `b^(J - (μ - 1) * m)` with `b^(δ * N - μ)`
      have hexp_ge : δ * (N : ℝ) - μ < (J : ℝ) - (μ - 1) * (m : ℝ) := by
        have hJ_ge_r : 2 * (N : ℝ) - (r : ℝ) + (d₁ : ℝ) - (m : ℝ) ≤ (J : ℝ) := by
          have : 2 * N + d₁ ≤ J + r + m := by omega
          have hr' : (2 * N + d₁ : ℝ) ≤ (J + r + m : ℝ) := by exact_mod_cast this
          linarith only [hr']
        have hd₁_le_rr : (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd₁_le_r
        have hα_ge1 : 1 ≤ α := by
          have : 0 ≤ 1 / (K : ℝ) := by positivity
          simp only [α]; linarith only [this]
        have hμα_ge1 : 0 ≤ μ * α - 1 := by nlinarith only [hμ, hα_ge1]
        have hμα_pos : 0 < μ * α := by nlinarith only [hμ, hα_ge1]
        calc (J : ℝ) - (μ - 1) * (m : ℝ)
            ≥ 2 * (N : ℝ) - (r : ℝ) + (d₁ : ℝ) - μ * (m : ℝ) := by linarith only [hJ_ge_r]
          _ ≥ 2 * (N : ℝ) - (r : ℝ) + (d₁ : ℝ) - μ * (α * (d₁ : ℝ) + 1) := by
              nlinarith only [hμ, hm_le_real]
          _ = 2 * (N : ℝ) - (r : ℝ) - (μ * α - 1) * (d₁ : ℝ) - μ := by ring
          _ ≥ 2 * (N : ℝ) - (r : ℝ) - (μ * α - 1) * (r : ℝ) - μ := by
              nlinarith only [hμα_ge1, hd₁_le_rr]
          _ = 2 * (N : ℝ) - μ * α * (r : ℝ) - μ := by ring
          _ > 2 * (N : ℝ) - μ * α * (θ * (N : ℝ)) - μ := by
              nlinarith only [hμα_pos, hlt_r]
          _ = δ * (N : ℝ) - μ := by simp only [δ]; ring
      -- Bound `(L : ℝ) ^ μ ≤ (2 * b^K)^Mμ * N^(K * Mμ)`
      have hL_pow_le : (L : ℝ) ^ μ ≤ (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hL_le2 : (L : ℝ) ≤ 2 * (b : ℝ) ^ K * (N : ℝ) ^ K := by
          have h1 : (1 : ℝ) ≤ (b : ℝ) ^ K * (N : ℝ) ^ K := by
            have hbK : (1 : ℝ) ≤ (b : ℝ) ^ K := one_le_pow₀ hb1.le
            have hNK : (1 : ℝ) ≤ (N : ℝ) ^ K := one_le_pow₀ hN1
            nlinarith only [hbK, hNK]
          have hmul_pow : ((N : ℝ) * (b : ℝ)) ^ K = (N : ℝ) ^ K * (b : ℝ) ^ K := mul_pow _ _ _
          linarith only [hL_le_r, h1, hmul_pow]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
          have : 1 ≤ L := by simp only [L]; omega
          exact_mod_cast this
        calc (L : ℝ) ^ μ ≤ (L : ℝ) ^ (Mμ : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hMμ
          _ = (L : ℝ) ^ Mμ := Real.rpow_natCast _ _
          _ ≤ (2 * (b : ℝ) ^ K * (N : ℝ) ^ K) ^ Mμ := pow_le_pow_left₀ (by positivity) hL_le2 Mμ
          _ = (2 * (b : ℝ) ^ K) ^ Mμ * ((N : ℝ) ^ K) ^ Mμ := mul_pow _ _ _
          _ = (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ) := by rw [pow_mul]
      -- Combine to get `B^N < B^N`, contradiction!
      have hBN_eq : B ^ N = (b : ℝ) ^ (δ * (N : ℝ)) := by
        simp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
      have hpow_split : (b : ℝ) ^ (δ * (N : ℝ) - μ) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) < (b : ℝ) ^ J := by
        rw [← Real.rpow_add hbpos, ← Real.rpow_natCast (b : ℝ) J]
        exact Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith only [hexp_ge])
      have hbμ_pos : (0 : ℝ) < (b : ℝ) ^ μ := Real.rpow_pos_of_pos hbpos μ
      have hdiv_pow : (b : ℝ) ^ (δ * (N : ℝ) - μ) = B ^ N / (b : ℝ) ^ μ := by
        rw [hBN_eq, Real.rpow_sub hbpos]
      have hcontra : B ^ N < ((b : ℝ) ^ μ / c) * (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
        have hstep1 : c * (B ^ N / (b : ℝ) ^ μ) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) <
            (m : ℝ) * (L : ℝ) ^ μ * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
          have hmul_c := mul_lt_mul_of_pos_left hpow_split hc
          rw [hdiv_pow] at hmul_c
          linarith only [hmul_c, hmaster]
        have hbmm_pos : (0 : ℝ) < (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := Real.rpow_pos_of_pos hbpos _
        have hstep2 : c * (B ^ N / (b : ℝ) ^ μ) < (m : ℝ) * (L : ℝ) ^ μ :=
          lt_of_mul_lt_mul_right hstep1 hbmm_pos.le
        have hm_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
        have hstep3 : (m : ℝ) * (L : ℝ) ^ μ ≤ (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
          calc (m : ℝ) * (L : ℝ) ^ μ
              ≤ (N : ℝ) * ((2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ)) :=
                mul_le_mul hm_r hL_pow_le (Real.rpow_nonneg (Nat.cast_nonneg L) μ) (Nat.cast_nonneg N)
            _ = (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
                rw [pow_succ]; ring
        have hstep4 : c * (B ^ N / (b : ℝ) ^ μ) < (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) :=
          lt_of_lt_of_le hstep2 hstep3
        have hmul_bμ := mul_lt_mul_of_pos_left hstep4 (div_pos hbμ_pos hc)
        have hlhs : ((b : ℝ) ^ μ / c) * (c * (B ^ N / (b : ℝ) ^ μ)) = B ^ N := by
          field_simp [hc.ne', hbμ_pos.ne']
        have hrhs : ((b : ℝ) ^ μ / c) * ((2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1)) =
            ((b : ℝ) ^ μ / c) * (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by ring
        rw [hlhs, hrhs] at hmul_bμ
        exact hmul_bμ
      linarith only [hcontra, hNmain]

/-- **Theorem 2 (Asymptotically Full Hankel Rank for Every Roth Number)**:
If `ξ` has irrationality exponent `≤ 2` (meaning `HasIrrationalityBound ξ (2 + ε)` for every
`ε > 0`), then for every base `b ≥ 2`,
  `lim_{N → ∞} rank_ℚ H_N(ξ, b) / N = 1`. -/
theorem hankel_rank_asymptotically_full_of_roth {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ}
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hroth : ∀ δ : ℝ, 0 < δ → HasIrrationalityBound ξ (2 + δ)) :
    Tendsto (fun N : ℕ => ((squareHankel a N).rank : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` with `2 / (2 + δ) > 1 - ε / 2`
  have hδ_pos : 0 < ε / 2 := by linarith
  have hbound := hroth (ε / 2) hδ_pos
  have hev := hankel_rank_sharp_lower_bound hb (by linarith : (2 : ℝ) ≤ 2 + ε / 2) hexp hbound
    (show 0 < ε / 2 by linarith)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast (by omega : 0 < N)
  have hlow := hN₀ N (le_trans (le_max_left _ _) hN)
  have hrank_le : ((squareHankel a N).rank : ℝ) ≤ (N : ℝ) := by
    have h1 : (squareHankel a N).rank ≤ N := by
      simpa using Matrix.rank_le_card_height (squareHankel a N)
    exact_mod_cast h1
  have hdiv_le : ((squareHankel a N).rank : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hNpos).mpr hrank_le
  have hdiv_ge : 2 / (2 + ε / 2) - ε / 2 ≤ ((squareHankel a N).rank : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hNpos).mpr hlow
  have h1_sub : 1 - ε < 2 / (2 + ε / 2) - ε / 2 := by
    have hdenom : 0 < 2 + ε / 2 := by linarith
    have : 1 - ε / 2 < 2 / (2 + ε / 2) := by
      rw [lt_div_iff₀ hdenom]
      nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 3 (Quantitative `O(√(N log N))` Rank Defect for Badly Approximable Numbers)**:
If `ξ` is badly approximable (`HasIrrationalityBound ξ 2`, e.g. every quadratic irrational
`√2, φ, ...`), then there exists `C > 0` such that eventually
  `N - rank_ℚ H_N(ξ, b) ≤ C * √(N * log N)`. -/
theorem hankel_rank_badly_approximable_defect {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ}
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbad : HasIrrationalityBound ξ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - ((squareHankel a N).rank : ℝ) ≤ C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨c, hc, hdioph⟩ := linear_form_bound_of_irrationalityBound hbad
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  refine ⟨2 + 6 / Real.log (b : ℝ), by positivity, ?_⟩
  -- For large `N`, `log(N * b) ≤ 2 * log N`, `√(N * log N) ≤ N / (4 * log b + 4)`, etc.
  have hev_log : ∀ᶠ N : ℕ in atTop,
      Real.log ((N : ℝ) * (b : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ∧
      Real.log (1 / c) + 4 ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ∧
      (4 : ℝ) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) * Real.log (b : ℝ) / 2 := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop (Real.log (b : ℝ))
    have h2 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop 1
    have h3 : ∀ᶠ N : ℕ in atTop, (Real.log (1 / c) + 4) ^ 2 ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Real.log (1 / c) + 4) ^ 2)
    have h4 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) ≤ (Real.log (b : ℝ) / 8) ^ 2 := by
      have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have ht' : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
      exact (tendsto_order.mp ht').2 _ (by positivity : (0 : ℝ) < (Real.log (b : ℝ) / 8) ^ 2) |>.mono
        fun _ h => le_of_lt h
    filter_upwards [h1, h2, h3, h4, eventually_ge_atTop 4] with N hN1 hN2 hN3 hN4 hNge4
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine ⟨?_, hN2, ?_, ?_⟩
    · rw [Real.log_mul hNpos.ne' hbpos.ne']; linarith
    · have hprod : (Real.log (1 / c) + 4) ^ 2 ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
      calc Real.log (1 / c) + 4 ≤ |Real.log (1 / c) + 4| := le_abs_self _
        _ = Real.sqrt ((Real.log (1 / c) + 4) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := Real.sqrt_le_sqrt hprod
    · have hsq : (N : ℝ) * Real.log (N : ℝ) ≤ ((N : ℝ) * Real.log (b : ℝ) / 8) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hN4 (sq_nonneg (N : ℝ))
        have hrew : (N : ℝ) ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) = (N : ℝ) * Real.log (N : ℝ) := by
          field_simp [hNpos.ne']
        rw [hrew] at hmul
        calc (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ 2 * (Real.log (b : ℝ) / 8) ^ 2 := hmul
          _ = ((N : ℝ) * Real.log (b : ℝ) / 8) ^ 2 := by ring
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      linarith
  filter_upwards [hev_log, eventually_ge_atTop 4] with N ⟨hlogNb, hlog1, hlogc, hsqrt_small⟩ hN4
  set r := (squareHankel a N).rank
  set S_real := Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
  have hS_pos : 0 < S_real := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact Real.sqrt_pos.mpr (mul_pos this (by linarith))
  set s := Nat.ceil S_real
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hS_pos).ne'
  have hs_ge : S_real ≤ (s : ℝ) := Nat.le_ceil S_real
  have hs_le : (s : ℝ) ≤ S_real + 1 := (Nat.ceil_lt_add_one hS_pos.le).le
  -- If `N ≤ r + s`, then `N - r ≤ s ≤ S_real + 1 ≤ (1 + 6 / log b) * S_real`
  by_cases hNm : N ≤ r + s
  · have hS_ge1 : 1 ≤ S_real := by
      have : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        nlinarith
      have hsq := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_one] at hsq
    have hsub : (N : ℝ) - (r : ℝ) ≤ (s : ℝ) := by
      have : (N : ℝ) ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast hNm
      linarith
    have h1_le : 1 ≤ (1 + 6 / Real.log (b : ℝ)) * S_real := by
      have : 0 ≤ (6 / Real.log (b : ℝ)) * S_real := by positivity
      linarith
    linarith
  · -- `m := r + s < N`
    set m := r + s
    have hm_lt_N : m < N := by omega
    have hrank_m : (hankelMatrix a m N).rank ≤ r := by
      change (hankelMatrix a m N).rank ≤ (squareHankel a N).rank
      rw [← finrank_rowSpan_eq_rank (hankelMatrix a m N), ← finrank_rowSpan_eq_rank (squareHankel a N)]
      apply Submodule.finrank_mono
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
    set K := (r + s - 1) / s
    have hKs_ge : r ≤ K * s := by
      have hdiv : s * K + (r + s - 1) % s = r + s - 1 := Nat.div_add_mod (r + s - 1) s
      have hmod := Nat.mod_lt (r + s - 1) (by omega : 0 < s)
      rw [mul_comm] at hdiv
      omega
    have hK_le : (K : ℝ) ≤ (N : ℝ) / S_real := by
      have h1 : K * s ≤ r + s - 1 := by
        rw [mul_comm]; exact Nat.mul_div_le (r + s - 1) s
      have h2 : K * s ≤ N := by omega
      have h2r : (K : ℝ) * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      rw [le_div_iff₀ hS_pos]
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    set L := (m * (b - 1)) ^ K + 1
    have hcard : (m * (b - 1) * L + 1) ^ (hankelMatrix a m N).rank < (L + 1) ^ m := by
      have hρ_lt : (hankelMatrix a m N).rank < m := by omega
      have hK_ineq : (hankelMatrix a m N).rank ≤ K * (m - (hankelMatrix a m N).rank) := by
        have : s ≤ m - (hankelMatrix a m N).rank := by omega
        calc (hankelMatrix a m N).rank ≤ r := hrank_m
          _ ≤ K * s := hKs_ge
          _ ≤ K * (m - (hankelMatrix a m N).rank) := Nat.mul_le_mul_left K this
      exact siegel_card_bound hb (by omega) hρ_lt hK_ineq
    obtain ⟨lam, hlam_ne, hlam_bd, hlam_ker⟩ :=
      siegel_left_kernel (fun i j : Fin _ => a (i.val + j.val))
        (fun i j => hexp.1 (i.val + j.val)) (hankelMatrix a m N)
        (fun _ _ => rfl) hcard
    -- Upper bound `log L ≤ (2 * N / S_real) * log N + 1 = 2 * S_real + 1`
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hlogL : Real.log (L : ℝ) ≤ 2 * S_real + 1 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNb_ge1 : (1 : ℝ) ≤ (N : ℝ) * (b : ℝ) := by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        nlinarith
      have hL_le : (L : ℝ) ≤ 2 * ((N : ℝ) * (b : ℝ)) ^ K := by
        have h1 : m * (b - 1) ≤ N * b := Nat.mul_le_mul (by omega) (by omega)
        have h2 : L ≤ (N * b) ^ K + 1 := by
          simp only [L]; exact Nat.add_le_add_right (Nat.pow_le_pow_left h1 K) 1
        have h2r : (L : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K + 1 := by exact_mod_cast h2
        have h3 : (1 : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K := one_le_pow₀ hNb_ge1
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc Real.log (L : ℝ) ≤ Real.log (2 * ((N : ℝ) * (b : ℝ)) ^ K) := Real.log_le_log hLpos hL_le
        _ = Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) * (b : ℝ)) := by
            rw [Real.log_mul (by norm_num) (pow_pos (by positivity) K).ne', Real.log_pow]
        _ ≤ 1 + ((N : ℝ) / S_real) * (2 * Real.log (N : ℝ)) := by
            have hlogNb_nn : 0 ≤ Real.log ((N : ℝ) * (b : ℝ)) := Real.log_nonneg hNb_ge1
            have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
            have h1 : (K : ℝ) * Real.log ((N : ℝ) * (b : ℝ)) ≤
                ((N : ℝ) / S_real) * (2 * Real.log (N : ℝ)) :=
              mul_le_mul hK_le hlogNb hlogNb_nn (div_nonneg hNpos.le hS_pos.le)
            linarith
        _ = 2 * S_real + 1 := by
            have hsq : S_real * S_real = (N : ℝ) * Real.log (N : ℝ) :=
              Real.mul_self_sqrt (by positivity)
            field_simp [hS_pos.ne']
            linarith
    -- Check Step 5: `m * L * (b - 1) < b^N`
    have hStep5 : (m : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ N := by
      apply Int.cast_lt (R := ℝ).mp
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_pow]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlhs_le : (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) * (L : ℝ) := by
        have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hm_lt_N)
        have hbm : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
        have h1 : (m : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) :=
          mul_le_mul hmN hbm (by linarith) hNpos.le
        nlinarith
      have hlog_lhs : Real.log ((N : ℝ) * (b : ℝ) * (L : ℝ)) < Real.log ((b : ℝ) ^ N) := by
        rw [Real.log_mul (by positivity) hLpos.ne', Real.log_pow]
        have hlogN_le_S : Real.log (N : ℝ) ≤ S_real := by
          have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          have hle : Real.log (N : ℝ) ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
          have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
          calc Real.log (N : ℝ) = Real.sqrt ((Real.log (N : ℝ)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ S_real := Real.sqrt_le_sqrt hsq
        have hS_ge2 : 2 ≤ S_real := by
          have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          have h1 : (4 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
          have h2 := Real.sqrt_le_sqrt h1
          have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have : 4 * S_real + 1 < (N : ℝ) * Real.log (b : ℝ) := by linarith
        linarith
      have hlt := (Real.log_lt_log_iff (by positivity) (pow_pos hbpos N)).mp hlog_lhs
      linarith
    -- Apply master bound with `μ = 2`, `J = N`
    have hmaster := master_recurrence_diophantine_bound (μ := 2) hb hc (by norm_num) hexp hdioph
      lam hlam_ne hlam_bd hStep5 (fun j hj => hlam_ker ⟨j, hj⟩)
    -- Take log: `log c + N * log b ≤ log m + 2 * log L + m * log b`
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_master : Real.log (c * (b : ℝ) ^ N) ≤
        Real.log ((m : ℝ) * (L : ℝ) ^ (2 : ℝ) * (b : ℝ) ^ ((2 - 1 : ℝ) * (m : ℝ))) :=
      Real.log_le_log (by positivity) hmaster
    rw [Real.log_mul hc.ne' (pow_pos hbpos N).ne', Real.log_pow,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbpos _).ne',
      Real.log_mul hm_pos.ne' (Real.rpow_pos_of_pos hLpos _).ne',
      Real.log_rpow hLpos, Real.log_rpow hbpos] at hlog_master
    have hlogm_le : Real.log (m : ℝ) ≤ S_real := by
      have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hm_lt_N)
      have h1 : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hm_pos hmN
      have hle : Real.log (N : ℝ) ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
      have h2 : Real.log (N : ℝ) ≤ S_real := by
        calc Real.log (N : ℝ) = Real.sqrt ((Real.log (N : ℝ)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ S_real := Real.sqrt_le_sqrt hsq
      linarith
    have hneg_logc : -Real.log c = Real.log (1 / c) := by
      rw [Real.log_div one_ne_zero hc.ne', Real.log_one, zero_sub]
    have hm_eq : (m : ℝ) = (r : ℝ) + (s : ℝ) := by exact_mod_cast rfl
    have hdiff : ((N : ℝ) - (r : ℝ)) * Real.log (b : ℝ) ≤
        (s : ℝ) * Real.log (b : ℝ) + Real.log (m : ℝ) + 2 * Real.log (L : ℝ) + Real.log (1 / c) := by
      have hm_mul : (2 - 1 : ℝ) * (m : ℝ) * Real.log (b : ℝ) =
          (r : ℝ) * Real.log (b : ℝ) + (s : ℝ) * Real.log (b : ℝ) := by
        rw [hm_eq]; ring
      rw [← hneg_logc]
      linarith only [hlog_master, hm_mul]
    have hS_ge1 : 1 ≤ S_real := by
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      have : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN4r, hlog1]
      have hsq := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_one] at hsq
    have hbound_rhs : ((N : ℝ) - (r : ℝ)) * Real.log (b : ℝ) ≤
        ((2 + 6 / Real.log (b : ℝ)) * S_real) * Real.log (b : ℝ) := by
      have hrew : ((2 + 6 / Real.log (b : ℝ)) * S_real) * Real.log (b : ℝ) =
          2 * S_real * Real.log (b : ℝ) + 6 * S_real := by
        field_simp [hlogb_pos.ne']
      rw [hrew]
      have h1 : (s : ℝ) * Real.log (b : ℝ) ≤ 2 * S_real * Real.log (b : ℝ) := by
        have : (s : ℝ) ≤ 2 * S_real := by linarith only [hs_le, hS_ge1]
        exact mul_le_mul_of_nonneg_right this hlogb_pos.le
      linarith only [hdiff, h1, hlogm_le, hlogL, hlogc]
    exact (mul_le_mul_iff_left₀ hlogb_pos).mp hbound_rhs

/-- **Theorem 4 (Logarithmic Corank Phase Transition for Joint Digit Hankel Matrices)**:
If a `d`-tuple `ξ : Fin d → ℝ` has simultaneous approximation exponent `λ ∈ (0, 1)`, then for every
base `b ≥ 2` and every `ε > 0`, eventually
  `N - rank_ℚ [H_N(ξ₁, b) | ... | H_N(ξ_d, b)] ≤ ((1 + λ) / (1 - λ) + ε) * log_b N`. -/
theorem joint_hankel_corank_logarithmic {d b : ℕ} (hb : 2 ≤ b)
    {ξ : Fin d → ℝ} {lam_exp : ℝ} (hlam0 : 0 < lam_exp) (hlam1 : lam_exp < 1)
    {a : Fin d → ℕ → ℕ} (hexp : ∀ t, IsBaseExpansion b (ξ t) (a t))
    (hsim : HasSimultaneousBound ξ lam_exp) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - ((jointHankelMatrix a N N).rank : ℝ) ≤
        ((1 + lam_exp) / (1 - lam_exp) + ε) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by
  obtain ⟨c, hc, hdioph⟩ := simultaneous_frac_bound hsim
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  set γ : ℝ := (1 + lam_exp) / (1 - lam_exp) + ε
  have hγ_pos : 0 < γ := by
    have : 0 < (1 + lam_exp) / (1 - lam_exp) := div_pos (by linarith) (by linarith)
    linarith
  -- Strict margin `η := (1 - lam_exp) - (1 + lam_exp) / γ > 0`
  have hη_pos : 0 < (1 - lam_exp) - (1 + lam_exp) / γ := by
    have h1 : (1 + lam_exp) / γ < 1 - lam_exp := by
      rw [div_lt_iff₀ hγ_pos]
      have h2 : (1 + lam_exp) / (1 - lam_exp) * (1 - lam_exp) = 1 + lam_exp :=
        div_mul_cancel₀ _ (by linarith)
      simp only [γ]
      nlinarith
    linarith
  set η : ℝ := (1 - lam_exp) - (1 + lam_exp) / γ
  -- For large `N`, `log(N * b) / log N` is close to `1`, and `O(log N) < (η / 2) * N * log b`
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) > 0 ∧
      Real.log (b : ℝ) / Real.log (N : ℝ) < η / (4 * (1 + lam_exp) / γ) ∧
      Real.log (N : ℝ) + (1 + lam_exp) + |Real.log (1 / c)| < (η / 4) * (N : ℝ) * Real.log (b : ℝ) ∧
      Real.log ((N : ℝ) * (b : ℝ)) + 1 < (η / 4) * (N : ℝ) * Real.log (b : ℝ) := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 0
    have h2 : ∀ᶠ N : ℕ in atTop,
        Real.log (b : ℝ) / Real.log (N : ℝ) < η / (4 * (1 + lam_exp) / γ) := by
      have hpos : (0 : ℝ) < η / (4 * (1 + lam_exp) / γ) := by positivity
      have hgt := hlog_tend.eventually_gt_atTop (Real.log (b : ℝ) / (η / (4 * (1 + lam_exp) / γ)))
      filter_upwards [hgt, h1] with N hN hposN
      rw [div_lt_iff₀ hposN]
      have := (div_lt_iff₀ hpos).mp hN
      linarith
    have hlog_div_N : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
    have h3 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / (N : ℝ) < (η / 8) * Real.log (b : ℝ) :=
      (tendsto_order.mp hlog_div_N).2 _ (by positivity)
    have h4 : ∀ᶠ N : ℕ in atTop,
        ((1 + lam_exp) + |Real.log (1 / c)| + Real.log (b : ℝ) + 1) / ((η / 8) * Real.log (b : ℝ)) < (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [h1, h2, h3, h4, eventually_ge_atTop 2] with N hN1 hN2 hN3 hN4 hNge2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_lt : Real.log (N : ℝ) < (η / 8) * (N : ℝ) * Real.log (b : ℝ) := by
      have := (div_lt_iff₀ hNpos).mp hN3; linarith
    have hconst_lt : (1 + lam_exp) + |Real.log (1 / c)| + Real.log (b : ℝ) + 1 <
        (η / 8) * (N : ℝ) * Real.log (b : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 8) * Real.log (b : ℝ))).mp hN4; linarith
    have hlogNb_eq : Real.log ((N : ℝ) * (b : ℝ)) = Real.log (N : ℝ) + Real.log (b : ℝ) :=
      Real.log_mul hNpos.ne' hbpos.ne'
    refine ⟨hN1, hN2, ?_, ?_⟩
    · linarith [hlogb_pos]
    · rw [hlogNb_eq]; linarith [abs_nonneg (Real.log (1 / c))]
  filter_upwards [hev, eventually_ge_atTop 2] with N ⟨hlogN_pos, hratio, hsmall1, hsmall2⟩ hN2
  by_contra hgt
  push Not at hgt
  set A := jointHankelMatrix a N N
  set r := A.rank
  have hr_le_N : r ≤ N := by simpa [r] using Matrix.rank_le_card_height A
  set k := N - r
  have hk_real : (k : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_N
  have hk_gt : γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) < (k : ℝ) := by rw [hk_real]; exact hgt
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_gt
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hr_lt_N : r < N := by omega
  set K := (N - 1) / k
  have hKk_ge : r ≤ K * k := by
    have hdiv : k * K + (N - 1) % k = N - 1 := Nat.div_add_mod (N - 1) k
    have hmod := Nat.mod_lt (N - 1) (by omega : 0 < k)
    rw [mul_comm] at hdiv
    omega
  have hK_le : (K : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    have h1 : K * k ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) k
    have h2 : (K : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K * k ≤ N)
    exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < (k : ℝ))).mpr h2
  set L := (N * (b - 1)) ^ K + 1
  have hcard : (N * (b - 1) * L + 1) ^ A.rank < (L + 1) ^ N :=
    siegel_card_bound hb (by omega) hr_lt_N hKk_ge
  obtain ⟨lam, hlam_ne, hlam_bd, hlam_ker⟩ :=
    siegel_left_kernel (fun (i : Fin N) (j : Fin d × Fin N) => a j.1 (i.val + j.2.val))
      (fun i j => (hexp j.1).1 (i.val + j.2.val)) A (fun _ _ => rfl) hcard
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNb_ge1 : (1 : ℝ) ≤ (N : ℝ) * (b : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith
  -- Upper bound `log L ≤ (N / γ) * log b * (1 + log b / log N) + 1`
  have hlogL : Real.log (L : ℝ) ≤
      ((N : ℝ) * Real.log (b : ℝ) / γ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1 := by
    have hL_le : (L : ℝ) ≤ 2 * ((N : ℝ) * (b : ℝ)) ^ K := by
      have h1 : N * (b - 1) ≤ N * b := Nat.mul_le_mul_left N (by omega)
      have h2 : L ≤ (N * b) ^ K + 1 := by
        simp only [L]; exact Nat.add_le_add_right (Nat.pow_le_pow_left h1 K) 1
      have h2r : (L : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K + 1 := by exact_mod_cast h2
      have h3 : (1 : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K := one_le_pow₀ hNb_ge1
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hK_bd : (K : ℝ) ≤ (N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ)) := by
      calc (K : ℝ) ≤ (N : ℝ) / (k : ℝ) := hK_le
        _ ≤ (N : ℝ) / (γ * (Real.log (N : ℝ) / Real.log (b : ℝ))) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) hk_gt.le
        _ = (N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ)) := by
            field_simp [hlogb_pos.ne', hlogN_pos.ne', hγ_pos.ne']
    have hlogNb_eq : Real.log ((N : ℝ) * (b : ℝ)) =
        Real.log (N : ℝ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) := by
      rw [Real.log_mul hNpos.ne' hbpos.ne']
      field_simp [hlogN_pos.ne']
    calc Real.log (L : ℝ) ≤ Real.log (2 * ((N : ℝ) * (b : ℝ)) ^ K) := Real.log_le_log hLpos hL_le
      _ = Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) * (b : ℝ)) := by
          rw [Real.log_mul (by norm_num) (pow_pos (by positivity) K).ne', Real.log_pow]
      _ ≤ 1 + ((N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ))) *
          (Real.log (N : ℝ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ))) := by
          rw [← hlogNb_eq]
          have := mul_le_mul_of_nonneg_right hK_bd (Real.log_nonneg hNb_ge1)
          linarith
      _ = ((N : ℝ) * Real.log (b : ℝ) / γ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1 := by
          field_simp [hlogN_pos.ne', hγ_pos.ne']; ring
  -- Check Step 5: `N * L * (b - 1) < b^N`
  have hStep5 : (N : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ N := by
    apply Int.cast_lt (R := ℝ).mp
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_pow]
    have h1 : (N : ℝ) * (L : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) * (L : ℝ) := by
      nlinarith
    have h2 : (1 + lam_exp) * Real.log (L : ℝ) ≤
        ((1 - lam_exp) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + (1 + lam_exp) := by
      have hmul_r : ((1 + lam_exp) / γ) * (Real.log (b : ℝ) / Real.log (N : ℝ)) < η / 4 := by
        have h1' : (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ)) <
            (1 + lam_exp) / γ * (η / (4 * (1 + lam_exp) / γ)) :=
          mul_lt_mul_of_pos_left hratio (by positivity)
        have h2' : (1 + lam_exp) / γ * (η / (4 * (1 + lam_exp) / γ)) = η / 4 := by
          field_simp [hγ_pos.ne', (show (1 + lam_exp) ≠ 0 by linarith)]
        linarith
      have hprod := mul_le_mul_of_nonneg_left hlogL (by linarith : (0 : ℝ) ≤ 1 + lam_exp)
      have hrew : (1 + lam_exp) * (((N : ℝ) * Real.log (b : ℝ) / γ) *
          (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1) =
          ((1 + lam_exp) / γ + (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ))) *
            ((N : ℝ) * Real.log (b : ℝ)) + (1 + lam_exp) := by ring
      rw [hrew] at hprod
      have hcoeff : (1 + lam_exp) / γ + (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ)) ≤
          (1 - lam_exp) - 3 * η / 4 := by simp only [η]; linarith
      have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hNpos.le hlogb_pos.le)
      linarith
    have hlogL_lt : Real.log (L : ℝ) ≤ (1 - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
      have hpos1 : (0 : ℝ) < 1 + lam_exp := by linarith
      have hdiv_raw : Real.log (L : ℝ) ≤
          (((1 - lam_exp) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + (1 + lam_exp)) / (1 + lam_exp) :=
        (le_div_iff₀' hpos1).mpr h2
      have hdiv_eq : (((1 - lam_exp) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + (1 + lam_exp)) /
          (1 + lam_exp) =
          ((1 - lam_exp - 3 * η / 4) / (1 + lam_exp)) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
        field_simp [hpos1.ne']
      have hdiv : Real.log (L : ℝ) ≤
          ((1 - lam_exp - 3 * η / 4) / (1 + lam_exp)) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
        linarith
      have hη_le1 : η ≤ 1 - lam_exp := by
        have hpos_div : 0 ≤ (1 + lam_exp) / γ := by positivity
        simp only [η]
        linarith
      have hfrac : (1 - lam_exp - 3 * η / 4) / (1 + lam_exp) ≤ 1 - 3 * η / 4 := by
        rw [div_le_iff₀ hpos1]
        nlinarith only [hlam0, hlam1, hη_pos, hη_le1]
      have hmul_f := mul_le_mul_of_nonneg_right hfrac (mul_nonneg hNpos.le hlogb_pos.le)
      linarith only [hdiv, hmul_f]
    have hlog_lt : Real.log ((N : ℝ) * (b : ℝ) * (L : ℝ)) < Real.log ((b : ℝ) ^ N) := by
      rw [Real.log_mul (by positivity) hLpos.ne', Real.log_pow]
      have hηNb : 0 < η * (N : ℝ) * Real.log (b : ℝ) := by positivity
      linarith only [hlogL_lt, hsmall2, hηNb]
    have hlt := (Real.log_lt_log_iff (by positivity) (pow_pos hbpos N)).mp hlog_lt
    linarith only [h1, hlt]
  -- Apply simultaneous master bound
  have hmaster := master_simultaneous_diophantine_bound (m := N) (J := N) hb hc hlam0.le hexp hdioph
    lam hlam_ne hlam_bd hStep5 (fun t j hj => hlam_ker (t, ⟨j, hj⟩))
  have hlog_m := Real.log_le_log (by positivity) hmaster
  rw [Real.log_mul hc.ne' (pow_pos hbpos N).ne', Real.log_pow,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbpos _).ne',
    Real.log_mul hNpos.ne' (Real.rpow_pos_of_pos hLpos _).ne',
    Real.log_rpow hLpos, Real.log_rpow hbpos] at hlog_m
  have hneg_logc : -Real.log c ≤ |Real.log (1 / c)| := by
    have : -Real.log c = Real.log (1 / c) := by
      rw [Real.log_div one_ne_zero hc.ne', Real.log_one, zero_sub]
    rw [this]; exact le_abs_self _
  have h2 : (1 + lam_exp) * Real.log (L : ℝ) ≤
      ((1 - lam_exp) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + (1 + lam_exp) := by
    have hmul_r : ((1 + lam_exp) / γ) * (Real.log (b : ℝ) / Real.log (N : ℝ)) < η / 4 := by
      have h1' : (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ)) <
          (1 + lam_exp) / γ * (η / (4 * (1 + lam_exp) / γ)) :=
        mul_lt_mul_of_pos_left hratio (by positivity)
      have h2' : (1 + lam_exp) / γ * (η / (4 * (1 + lam_exp) / γ)) = η / 4 := by
        field_simp [hγ_pos.ne', (show (1 + lam_exp) ≠ 0 by linarith)]
      linarith
    have hprod := mul_le_mul_of_nonneg_left hlogL (by linarith : (0 : ℝ) ≤ 1 + lam_exp)
    have hrew : (1 + lam_exp) * (((N : ℝ) * Real.log (b : ℝ) / γ) *
        (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1) =
        ((1 + lam_exp) / γ + (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ))) *
          ((N : ℝ) * Real.log (b : ℝ)) + (1 + lam_exp) := by ring
    rw [hrew] at hprod
    have hcoeff : (1 + lam_exp) / γ + (1 + lam_exp) / γ * (Real.log (b : ℝ) / Real.log (N : ℝ)) ≤
        (1 - lam_exp) - 3 * η / 4 := by simp only [η]; linarith
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hNpos.le hlogb_pos.le)
    linarith only [hprod, hmul_c]
  have hηNb : 0 < η * (N : ℝ) * Real.log (b : ℝ) := by positivity
  linarith only [hlog_m, hneg_logc, h2, hsmall1, hηNb]

/-- **Theorem 5 (Logarithmic Corank Phase Transition for Higher-Order `d`-Way Hankel Tensors)**:
If `ξ` has irrationality exponent `≤ μ` (`2 ≤ μ`) and `d : ℕ` satisfies `μ < d`, then the
mode-1 unfolding `H_{N, (d - 1) * N}(ξ, b)` of the `d`-way Hankel tensor
`ℋ_N^(d)(ξ, b)_{i₁,...,i_d} = a_{i₁+...+i_d}` has logarithmic corank: for every `ε > 0`, eventually
  `N - rank_ℚ H_{N, (d - 1) * N}(ξ, b) ≤ (μ / (d - μ) + ε) * log_b N`. -/
theorem higher_order_hankel_corank_logarithmic {d b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) (hd : μ < (d : ℝ))
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - ((hankelMatrix a N ((d - 1) * N)).rank : ℝ) ≤
        (μ / ((d : ℝ) - μ) + ε) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by
  obtain ⟨c, hc, hdioph⟩ := linear_form_bound_of_irrationalityBound hbound
  have hd_ge3 : 3 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := lt_of_le_of_lt hμ hd
    have : 2 < d := by exact_mod_cast this
    omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  set γ : ℝ := μ / ((d : ℝ) - μ) + ε
  have hγ_pos : 0 < γ := by
    have : 0 < μ / ((d : ℝ) - μ) := div_pos (by linarith) (by linarith)
    linarith
  set η : ℝ := ((d : ℝ) - μ) - μ / γ
  have hη_pos : 0 < η := by
    have h1 : μ / γ < (d : ℝ) - μ := by
      rw [div_lt_iff₀ hγ_pos]
      have h2 : μ / ((d : ℝ) - μ) * ((d : ℝ) - μ) = μ := div_mul_cancel₀ _ (by linarith)
      simp only [γ]; nlinarith
    simp only [η]; linarith
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) > 0 ∧
      Real.log (b : ℝ) / Real.log (N : ℝ) < η / (4 * μ / γ) ∧
      Real.log (N : ℝ) + μ + |Real.log (1 / c)| < (η / 4) * (N : ℝ) * Real.log (b : ℝ) ∧
      Real.log ((N : ℝ) * (b : ℝ)) + 1 < (η / 4) * (N : ℝ) * Real.log (b : ℝ) := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 0
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (b : ℝ) / Real.log (N : ℝ) < η / (4 * μ / γ) := by
      have hpos : (0 : ℝ) < η / (4 * μ / γ) := by positivity
      have hgt := hlog_tend.eventually_gt_atTop (Real.log (b : ℝ) / (η / (4 * μ / γ)))
      filter_upwards [hgt, h1] with N hN hposN
      rw [div_lt_iff₀ hposN]
      have := (div_lt_iff₀ hpos).mp hN
      linarith
    have hlog_div_N : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
    have h3 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / (N : ℝ) < (η / 8) * Real.log (b : ℝ) :=
      (tendsto_order.mp hlog_div_N).2 _ (by positivity)
    have h4 : ∀ᶠ N : ℕ in atTop,
        (μ + |Real.log (1 / c)| + Real.log (b : ℝ) + 1) / ((η / 8) * Real.log (b : ℝ)) < (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [h1, h2, h3, h4, eventually_ge_atTop 2] with N hN1 hN2 hN3 hN4 hNge2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_lt : Real.log (N : ℝ) < (η / 8) * (N : ℝ) * Real.log (b : ℝ) := by
      have := (div_lt_iff₀ hNpos).mp hN3; linarith
    have hconst_lt : μ + |Real.log (1 / c)| + Real.log (b : ℝ) + 1 <
        (η / 8) * (N : ℝ) * Real.log (b : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 8) * Real.log (b : ℝ))).mp hN4; linarith
    have hlogNb_eq : Real.log ((N : ℝ) * (b : ℝ)) = Real.log (N : ℝ) + Real.log (b : ℝ) :=
      Real.log_mul hNpos.ne' hbpos.ne'
    refine ⟨hN1, hN2, ?_, ?_⟩
    · linarith
    · rw [hlogNb_eq]; linarith [abs_nonneg (Real.log (1 / c))]
  filter_upwards [hev, eventually_ge_atTop 2] with N ⟨hlogN_pos, hratio, hsmall1, hsmall2⟩ hN2
  by_contra hgt
  push Not at hgt
  set A := hankelMatrix a N ((d - 1) * N)
  set r := A.rank
  have hr_le_N : r ≤ N := by simpa [r] using Matrix.rank_le_card_height A
  set k := N - r
  have hk_real : (k : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_N
  have hk_gt : γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) < (k : ℝ) := by rw [hk_real]; exact hgt
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_gt
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hr_lt_N : r < N := by omega
  set K := (N - 1) / k
  have hKk_ge : r ≤ K * k := by
    have hdiv : k * K + (N - 1) % k = N - 1 := Nat.div_add_mod (N - 1) k
    have hmod := Nat.mod_lt (N - 1) (by omega : 0 < k)
    rw [mul_comm] at hdiv
    omega
  have hK_le : (K : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    have h1 : K * k ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) k
    have h2 : (K : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K * k ≤ N)
    exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < (k : ℝ))).mpr h2
  set L := (N * (b - 1)) ^ K + 1
  have hcard : (N * (b - 1) * L + 1) ^ A.rank < (L + 1) ^ N :=
    siegel_card_bound hb (by omega) hr_lt_N hKk_ge
  obtain ⟨lam, hlam_ne, hlam_bd, hlam_ker⟩ :=
    siegel_left_kernel (fun (i : Fin N) (j : Fin ((d - 1) * N)) => a (i.val + j.val))
      (fun i j => hexp.1 (i.val + j.val)) A (fun _ _ => rfl) hcard
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNb_ge1 : (1 : ℝ) ≤ (N : ℝ) * (b : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith
  have hlogL : Real.log (L : ℝ) ≤
      ((N : ℝ) * Real.log (b : ℝ) / γ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1 := by
    have hL_le : (L : ℝ) ≤ 2 * ((N : ℝ) * (b : ℝ)) ^ K := by
      have h1 : N * (b - 1) ≤ N * b := Nat.mul_le_mul_left N (by omega)
      have h2 : L ≤ (N * b) ^ K + 1 := by
        simp only [L]; exact Nat.add_le_add_right (Nat.pow_le_pow_left h1 K) 1
      have h2r : (L : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K + 1 := by exact_mod_cast h2
      have h3 : (1 : ℝ) ≤ ((N : ℝ) * (b : ℝ)) ^ K := one_le_pow₀ hNb_ge1
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hK_bd : (K : ℝ) ≤ (N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ)) := by
      calc (K : ℝ) ≤ (N : ℝ) / (k : ℝ) := hK_le
        _ ≤ (N : ℝ) / (γ * (Real.log (N : ℝ) / Real.log (b : ℝ))) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) hk_gt.le
        _ = (N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ)) := by
            field_simp [hlogb_pos.ne', hlogN_pos.ne', hγ_pos.ne']
    have hlogNb_eq : Real.log ((N : ℝ) * (b : ℝ)) =
        Real.log (N : ℝ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) := by
      rw [Real.log_mul hNpos.ne' hbpos.ne']
      field_simp [hlogN_pos.ne']
    calc Real.log (L : ℝ) ≤ Real.log (2 * ((N : ℝ) * (b : ℝ)) ^ K) := Real.log_le_log hLpos hL_le
      _ = Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) * (b : ℝ)) := by
          rw [Real.log_mul (by norm_num) (pow_pos (by positivity) K).ne', Real.log_pow]
      _ ≤ 1 + ((N : ℝ) * Real.log (b : ℝ) / (γ * Real.log (N : ℝ))) *
          (Real.log (N : ℝ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ))) := by
          rw [← hlogNb_eq]
          have := mul_le_mul_of_nonneg_right hK_bd (Real.log_nonneg hNb_ge1)
          linarith
      _ = ((N : ℝ) * Real.log (b : ℝ) / γ) * (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1 := by
          field_simp [hlogN_pos.ne', hγ_pos.ne']; ring
  have hμlogL : μ * Real.log (L : ℝ) ≤
      (((d : ℝ) - μ) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + μ := by
    have hmul_r : (μ / γ) * (Real.log (b : ℝ) / Real.log (N : ℝ)) < η / 4 := by
      have h1' : (μ / γ) * (Real.log (b : ℝ) / Real.log (N : ℝ)) < (μ / γ) * (η / (4 * μ / γ)) :=
        mul_lt_mul_of_pos_left hratio (by positivity)
      have h2' : (μ / γ) * (η / (4 * μ / γ)) = η / 4 := by
        field_simp [hγ_pos.ne', (show μ ≠ 0 by linarith)]
      linarith
    have hprod := mul_le_mul_of_nonneg_left hlogL (by linarith : (0 : ℝ) ≤ μ)
    have hrew : μ * (((N : ℝ) * Real.log (b : ℝ) / γ) *
        (1 + Real.log (b : ℝ) / Real.log (N : ℝ)) + 1) =
        (μ / γ + μ / γ * (Real.log (b : ℝ) / Real.log (N : ℝ))) *
          ((N : ℝ) * Real.log (b : ℝ)) + μ := by ring
    rw [hrew] at hprod
    have hcoeff : μ / γ + μ / γ * (Real.log (b : ℝ) / Real.log (N : ℝ)) ≤
        ((d : ℝ) - μ) - 3 * η / 4 := by simp only [η]; linarith
    have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hNpos.le hlogb_pos.le)
    linarith
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hStep5 : (N : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ ((d - 1) * N) := by
    apply Int.cast_lt (R := ℝ).mp
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_pow]
    have h1 : (N : ℝ) * (L : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) * (L : ℝ) := by nlinarith
    have hlogL_lt : Real.log (L : ℝ) ≤
        (((d : ℝ) - 1) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
      have hposμ : (0 : ℝ) < μ := by linarith
      have hdiv_raw : Real.log (L : ℝ) ≤
          ((((d : ℝ) - μ) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + μ) / μ :=
        (le_div_iff₀' hposμ).mpr hμlogL
      have hdiv_eq : ((((d : ℝ) - μ) - 3 * η / 4) * (N : ℝ) * Real.log (b : ℝ) + μ) / μ =
          (((d : ℝ) - μ - 3 * η / 4) / μ) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
        field_simp [hposμ.ne']
      have hdiv : Real.log (L : ℝ) ≤
          (((d : ℝ) - μ - 3 * η / 4) / μ) * (N : ℝ) * Real.log (b : ℝ) + 1 := by
        linarith
      have hη_le : η ≤ (d : ℝ) - μ := by
        have hpos_div : 0 ≤ μ / γ := by positivity
        simp only [η]
        linarith
      have hfrac : ((d : ℝ) - μ - 3 * η / 4) / μ ≤ ((d : ℝ) - 1) - 3 * η / 4 := by
        rw [div_le_iff₀ hposμ]
        nlinarith only [hμ, hd, hη_pos, hη_le]
      have hmul_f := mul_le_mul_of_nonneg_right hfrac (mul_nonneg hNpos.le hlogb_pos.le)
      linarith only [hdiv, hmul_f]
    have hlog_lt : Real.log ((N : ℝ) * (b : ℝ) * (L : ℝ)) < Real.log ((b : ℝ) ^ ((d - 1) * N)) := by
      rw [Real.log_mul (by positivity) hLpos.ne', Real.log_pow, Nat.cast_mul, hd1_cast]
      have hηNb : 0 < η * (N : ℝ) * Real.log (b : ℝ) := by positivity
      linarith only [hlogL_lt, hsmall2, hηNb]
    have hlt := (Real.log_lt_log_iff (by positivity) (pow_pos hbpos _)).mp hlog_lt
    linarith only [h1, hlt]
  have hmaster := master_recurrence_diophantine_bound (m := N) (J := (d - 1) * N) hb hc
    (by linarith only [hμ]) hexp hdioph lam hlam_ne hlam_bd hStep5 (fun j hj => hlam_ker ⟨j, hj⟩)
  have hlog_m := Real.log_le_log (by positivity) hmaster
  rw [Real.log_mul hc.ne' (pow_pos hbpos _).ne', Real.log_pow, Nat.cast_mul, hd1_cast,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbpos _).ne',
    Real.log_mul hNpos.ne' (Real.rpow_pos_of_pos hLpos _).ne',
    Real.log_rpow hLpos, Real.log_rpow hbpos] at hlog_m
  have hneg_logc : -Real.log c ≤ |Real.log (1 / c)| := by
    have : -Real.log c = Real.log (1 / c) := by
      rw [Real.log_div one_ne_zero hc.ne', Real.log_one, zero_sub]
    rw [this]; exact le_abs_self _
  have hηNb : 0 < η * (N : ℝ) * Real.log (b : ℝ) := by positivity
  linarith only [hlog_m, hneg_logc, hμlogL, hsmall1, hηNb]

/-- **Theorem 6 (Perturbation / Approximate-Rank Snapping Lemma)**:
If a real rank-`r` matrix `U * V` (`U : Mat m r ℝ`, `V : Mat r N ℝ` with row-norm bound
`∀ t j, |V t j| ≤ 1` and entry bound `∀ i t, |U i t| ≤ B_U`) approximates the integer Hankel
matrix `H_{m, N}(a)` with column-`ℓ¹` error `∀ j, ∑ k, |a (k + j) - (U * V) k j| < 1 / (2 * L)`,
then Pigeonhole snaps a nonzero integer vector `λ ∈ ℤ^m` (`|λ_k| ≤ L`) into the **exact**
left kernel of `H_{m, N}(a)`.
Combined with `master_recurrence_diophantine_bound`, this rules out any inverse-polynomial
low-rank approximation of `H_N(ξ, b)` of rank `r ≤ (1 / (μ - 1) - ε) * N`. -/
theorem hankel_approx_rank_snap {m N r L B_U : ℕ} (hr_pos : 1 ≤ r) (_hBU_pos : 1 ≤ B_U)
    (a : ℕ → ℕ) (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin r) (Fin N) ℝ)
    (hU : ∀ i t, |U i t| ≤ (B_U : ℝ))
    (hV : ∀ t j, |V t j| ≤ 1)
    (hcard : (4 * r * m * B_U * L + 2) ^ r < (L + 1) ^ m)
    (hL_pos : 1 ≤ L)
    (herr : ∀ j : Fin N,
      ∑ k : Fin m, |(a (k.val + j.val) : ℝ) - (U * V) k j| < 1 / (2 * (L : ℝ))) :
    ∃ lam : Fin m → ℤ, lam ≠ 0 ∧ (∀ k, |lam k| ≤ (L : ℤ)) ∧
      ∀ j : Fin N, ∑ k : Fin m, (lam k : ℚ) * (a (k.val + j.val) : ℚ) = 0 := by
  classical
  -- Map `v : Fin m → Fin (L + 1)` to integer grid coordinates `⌊(∑_k v_k U_{k,t} + m*B_U*L) * (2*r)⌋`
  set M_grid : ℕ := 4 * r * m * B_U * L + 2
  have hbound_sum : ∀ (v : Fin m → Fin (L + 1)) (t : Fin r),
      |∑ k : Fin m, ((v k).val : ℝ) * U k t| ≤ (m : ℝ) * (B_U : ℝ) * (L : ℝ) := by
    intro v t
    calc |∑ k : Fin m, ((v k).val : ℝ) * U k t|
        ≤ ∑ k : Fin m, |((v k).val : ℝ) * U k t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, (L : ℝ) * (B_U : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hv : ((v k).val : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (v k).isLt
          exact mul_le_mul hv (hU k t) (abs_nonneg _) (Nat.cast_nonneg L)
      _ = (m : ℝ) * (B_U : ℝ) * (L : ℝ) := by simp [Finset.sum_const]; ring
  let Φ : (Fin m → Fin (L + 1)) → (Fin r → Fin M_grid) := fun v t =>
    let val : ℝ := ((∑ k : Fin m, ((v k).val : ℝ) * U k t) + (m : ℝ) * (B_U : ℝ) * (L : ℝ)) *
      (2 * (r : ℝ))
    ⟨Nat.floor val, by
      have hle_abs := hbound_sum v t
      have hval_le : val ≤ (4 * r * m * B_U * L : ℝ) := by
        simp only [val]
        have h1 : (∑ k : Fin m, ((v k).val : ℝ) * U k t) ≤ (m : ℝ) * (B_U : ℝ) * (L : ℝ) :=
          (abs_le.mp hle_abs).2
        have hr0 : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
        calc ((∑ k : Fin m, ((v k).val : ℝ) * U k t) + (m : ℝ) * (B_U : ℝ) * (L : ℝ)) * (2 * (r : ℝ))
            ≤ ((m : ℝ) * (B_U : ℝ) * (L : ℝ) + (m : ℝ) * (B_U : ℝ) * (L : ℝ)) * (2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hr0
          _ = (4 * r * m * B_U * L : ℝ) := by ring
      have hfl : Nat.floor val ≤ 4 * r * m * B_U * L := by
        exact Nat.floor_le_of_le (by exact_mod_cast hval_le)
      simp only [M_grid]; omega⟩
  have hlt : Fintype.card (Fin r → Fin M_grid) < Fintype.card (Fin m → Fin (L + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, M_grid]
    exact hcard
  obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hlt
  set lam : Fin m → ℤ := fun k => ((v₁ k).val : ℤ) - ((v₂ k).val : ℤ)
  have hlam_ne : lam ≠ 0 := by
    intro h0; apply hne; ext k
    have hk : lam k = 0 := congrFun h0 k
    simp only [lam] at hk; omega
  have hlam_bd : ∀ k, |lam k| ≤ (L : ℤ) := by
    intro k
    have h1 : (v₁ k).val ≤ L := Nat.lt_succ_iff.mp (v₁ k).isLt
    have h2 : (v₂ k).val ≤ L := Nat.lt_succ_iff.mp (v₂ k).isLt
    simp only [lam]; rw [abs_le]; omega
  -- For every `t : Fin r`, `|∑_k lam_k * U_{k,t}| ≤ 1 / (2 * r)`
  have hlamU : ∀ t : Fin r, |∑ k : Fin m, (lam k : ℝ) * U k t| ≤ 1 / (2 * (r : ℝ)) := by
    intro t
    have hfl_eq : (Φ v₁ t).val = (Φ v₂ t).val := congrArg Fin.val (congrFun heq t)
    set x₁ : ℝ := ((∑ k : Fin m, ((v₁ k).val : ℝ) * U k t) + (m : ℝ) * (B_U : ℝ) * (L : ℝ)) * (2 * (r : ℝ))
    set x₂ : ℝ := ((∑ k : Fin m, ((v₂ k).val : ℝ) * U k t) + (m : ℝ) * (B_U : ℝ) * (L : ℝ)) * (2 * (r : ℝ))
    have hx₁_nn : 0 ≤ x₁ := by
      have := (abs_le.mp (hbound_sum v₁ t)).1
      exact mul_nonneg (by linarith) (by positivity)
    have hx₂_nn : 0 ≤ x₂ := by
      have := (abs_le.mp (hbound_sum v₂ t)).1
      exact mul_nonneg (by linarith) (by positivity)
    have hfl1 := Nat.floor_le hx₁_nn
    have hfl1' := Nat.lt_floor_add_one x₁
    have hfl2 := Nat.floor_le hx₂_nn
    have hfl2' := Nat.lt_floor_add_one x₂
    have hfeq_r : ((Nat.floor x₁ : ℕ) : ℝ) = ((Nat.floor x₂ : ℕ) : ℝ) := by
      exact_mod_cast hfl_eq
    have hdiff : |x₁ - x₂| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hdiff_eq : x₁ - x₂ = (∑ k : Fin m, (lam k : ℝ) * U k t) * (2 * (r : ℝ)) := by
      have hsum_lam : (∑ k : Fin m, (lam k : ℝ) * U k t) =
          (∑ k : Fin m, ((v₁ k).val : ℝ) * U k t) - (∑ k : Fin m, ((v₂ k).val : ℝ) * U k t) := by
        simp only [lam, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
      simp only [x₁, x₂]
      rw [hsum_lam]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (r : ℝ))] at hdiff
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))).mpr hdiff
  -- Snap `∑_k lam_k * a (k + j)` to exact `0` for every `j : Fin N`
  refine ⟨lam, hlam_ne, hlam_bd, fun j => ?_⟩
  have hUV : |∑ k : Fin m, (lam k : ℝ) * (U * V) k j| ≤ 1 / 2 := by
    have hrew : ∑ k : Fin m, (lam k : ℝ) * (U * V) k j =
        ∑ t : Fin r, (∑ k : Fin m, (lam k : ℝ) * U k t) * V t j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    calc |∑ t : Fin r, (∑ k : Fin m, (lam k : ℝ) * U k t) * V t j|
        ≤ ∑ t : Fin r, |(∑ k : Fin m, (lam k : ℝ) * U k t) * V t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin r, (1 / (2 * (r : ℝ))) * 1 := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hlamU t) (hV t j) (abs_nonneg _) (by positivity)
      _ = (r : ℝ) * (1 / (2 * (r : ℝ))) := by simp [Finset.sum_const]
      _ = 1 / 2 := by
          have hrpos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
          field_simp [hrpos_r.ne']
  have hE : |∑ k : Fin m, (lam k : ℝ) * ((a (k.val + j.val) : ℝ) - (U * V) k j)| < 1 / 2 := by
    have hLpos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    calc |∑ k : Fin m, (lam k : ℝ) * ((a (k.val + j.val) : ℝ) - (U * V) k j)|
        ≤ ∑ k : Fin m, |(lam k : ℝ) * ((a (k.val + j.val) : ℝ) - (U * V) k j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, (L : ℝ) * |(a (k.val + j.val) : ℝ) - (U * V) k j| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlam_bd k) (abs_nonneg _)
      _ = (L : ℝ) * ∑ k : Fin m, |(a (k.val + j.val) : ℝ) - (U * V) k j| := by rw [← Finset.mul_sum]
      _ < (L : ℝ) * (1 / (2 * (L : ℝ))) := mul_lt_mul_of_pos_left (herr j) hLpos_r
      _ = 1 / 2 := by field_simp [hLpos_r.ne']
  have htot : |∑ k : Fin m, (lam k : ℝ) * (a (k.val + j.val) : ℝ)| < 1 := by
    have hsplit : ∑ k : Fin m, (lam k : ℝ) * (a (k.val + j.val) : ℝ) =
        (∑ k : Fin m, (lam k : ℝ) * (U * V) k j) +
        (∑ k : Fin m, (lam k : ℝ) * ((a (k.val + j.val) : ℝ) - (U * V) k j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have htri := abs_add_le (∑ k : Fin m, (lam k : ℝ) * (U * V) k j)
      (∑ k : Fin m, (lam k : ℝ) * ((a (k.val + j.val) : ℝ) - (U * V) k j))
    linarith
  -- Since the sum is an integer with `|·| < 1`, it must be `0`!
  set S_int : ℤ := ∑ k : Fin m, lam k * (a (k.val + j.val) : ℤ)
  have hS_real : |(S_int : ℝ)| < 1 := by
    have : (S_int : ℝ) = ∑ k : Fin m, (lam k : ℝ) * (a (k.val + j.val) : ℝ) := by
      simp [S_int]
    rwa [this]
  have hS_int : |S_int| < 1 := by exact_mod_cast hS_real
  have hS_zero : S_int = 0 := by
    have := abs_nonneg S_int
    exact abs_eq_zero.mp (by omega)
  have hq : (S_int : ℚ) = 0 := by exact_mod_cast hS_zero
  simpa [S_int] using hq

set_option maxHeartbeats 400000 in
/-- **Corollary 6b (Inverse-Polynomial Spectral / Approximate-Rank Incompressibility)**:
For every irrational `ξ` with irrationality bound `μ ≥ 2`, base `b ≥ 2`, rank fraction
`0 < α < 1 / (μ - 1)`, and factor-growth exponent `P : ℕ` (e.g. `P = 2` for SVD factors of
`H_N(ξ, b)`), there exists a polynomial degree `D : ℕ` (depending ONLY on `α, μ, P`) such
that eventually for all `N`, NO real matrix `U * V` of rank `1 ≤ r ≤ ⌊α N⌋` with
`|U_{i,t}| ≤ N^P` and `|V_{t,j}| ≤ 1` can approximate the `N × N` digit Hankel matrix
`H_N(ξ, b)` to column-`ℓ¹` error `< 1 / (2 * N^D)` on the first `⌊((α + 1/(μ-1))/2) N⌋` rows.
In particular, for every Roth number (`μ = 2`: every algebraic irrational, `e`, and
conditionally `π, log 2, ζ(3)`), `H_N(ξ, b)` resists super-polynomial low-rank approximation
at EVERY rank fraction `α < 1`. -/
theorem hankel_approx_rank_incompressibility {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} {μ : ℝ}
    (hμ : 2 ≤ μ) (hbound : HasIrrationalityBound ξ μ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (μ - 1)) (P : ℕ) :
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop,
      let m := Nat.floor (((α + 1 / (μ - 1)) / 2) * (N : ℝ))
      ∀ (r : ℕ), 1 ≤ r → (r : ℝ) ≤ α * (N : ℝ) →
        ∀ (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin r) (Fin N) ℝ),
          (∀ k t, |U k t| ≤ ((N ^ P : ℕ) : ℝ)) →
          (∀ t j, |V t j| ≤ 1) →
          ∃ j : Fin N,
            1 / (2 * ((N ^ D : ℕ) : ℝ)) ≤
              ∑ k : Fin m, |(a (k.val + j.val) : ℝ) - (U * V) k j| := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hμ1 : (1 : ℝ) ≤ μ - 1 := by linarith
  set β : ℝ := (α + 1 / (μ - 1)) / 2
  have hα_lt_β : α < β := by simp only [β]; linarith
  have hβ_lt : β < 1 / (μ - 1) := by simp only [β]; linarith
  have hβ_pos : 0 < β := lt_trans hα_pos hα_lt_β
  have hβ_le1 : β ≤ 1 := by
    have : 1 / (μ - 1) ≤ 1 := div_le_one_of_le₀ hμ1 (by linarith)
    linarith
  have hgap_pos : 0 < β - α := sub_pos.mpr hα_lt_β
  have hmargin_pos : 0 < 1 - (μ - 1) * β := by
    have h1 : (μ - 1) * β < (μ - 1) * (1 / (μ - 1)) :=
      mul_lt_mul_of_pos_left hβ_lt (by linarith)
    have h2 : (μ - 1) * (1 / (μ - 1)) = 1 := by field_simp [show μ - 1 ≠ 0 by linarith]
    linarith
  -- Choose integer ratio bound `K := ⌈2 * α / (β - α)⌉ + 1` and polynomial degree `D := (P + 3) * K`
  set K : ℕ := Nat.ceil (2 * α / (β - α)) + 1
  have hK_ge : 2 * α / (β - α) ≤ (K : ℝ) := by
    simp only [K]; push_cast; linarith [Nat.le_ceil (2 * α / (β - α))]
  set D : ℕ := (P + 3) * K
  refine ⟨D, ?_⟩
  rcases hbound with ⟨c, hc_pos, hdioph⟩
  -- For large `N`, `((1 - (μ-1)β) * N) * log b` beats `log(1/c) + (μ*D + 1) * log N` and `4*N^(P+2)+2 ≤ N^(P+3)`
  have hlog_oN : ∀ᶠ N : ℕ in atTop,
      ((μ * (D : ℝ) + 2) * Real.log (N : ℝ) + max 0 (Real.log (1 / c)) + Real.log (b : ℝ) + 4) <
        (1 - (μ - 1) * β) * (N : ℝ) * Real.log (b : ℝ) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ht' : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
    set coeff : ℝ := μ * (D : ℝ) + 2
    set rate : ℝ := (1 - (μ - 1) * β) * Real.log (b : ℝ)
    have hrate_pos : 0 < rate := mul_pos hmargin_pos hlogb
    have h1 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < rate / (2 * (coeff + 1)) :=
      (tendsto_order.mp ht').2 _ (by positivity)
    have h2 : ∀ᶠ N : ℕ in atTop,
        (2 * (max 0 (Real.log (1 / c)) + Real.log (b : ℝ) + 4)) / rate < (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [h1, h2, eventually_ge_atTop 2] with N hN1 hN2 hNge2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1' : Real.log (N : ℝ) < rate / (2 * (coeff + 1)) * (N : ℝ) :=
      (div_lt_iff₀ hNpos).mp hN1
    have hterm1 : coeff * Real.log (N : ℝ) ≤ (rate / 2) * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN1'.le (by positivity : (0 : ℝ) ≤ coeff)
      have hle : coeff * (rate / (2 * (coeff + 1)) * (N : ℝ)) ≤ (rate / 2) * (N : ℝ) := by
        have hfrac : coeff / (coeff + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hrew : coeff * (rate / (2 * (coeff + 1)) * (N : ℝ)) =
            (coeff / (coeff + 1)) * ((rate / 2) * (N : ℝ)) := by
          field_simp [show coeff + 1 ≠ 0 by positivity]
        rw [hrew]
        nlinarith [mul_pos hrate_pos hNpos]
      linarith
    have hterm2 : max 0 (Real.log (1 / c)) + Real.log (b : ℝ) + 4 < (rate / 2) * (N : ℝ) := by
      have := (div_lt_iff₀ hrate_pos).mp hN2
      linarith
    have hr_eq : rate * (N : ℝ) = (1 - (μ - 1) * β) * (N : ℝ) * Real.log (b : ℝ) := by
      simp only [rate]; ring
    linarith
  obtain ⟨N_gap, hN_gap⟩ := exists_nat_gt (2 / (β - α))
  filter_upwards [hlog_oN, eventually_ge_atTop (max N_gap 8)] with N hNlog hN_big
  have hN_ge8 : 8 ≤ N := le_trans (le_max_right _ _) hN_big
  have hN_gegap : N_gap ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  dsimp only
  set m : ℕ := Nat.floor (β * (N : ℝ))
  have hm_le : (m : ℝ) ≤ β * (N : ℝ) := Nat.floor_le (by positivity)
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) ≤ (N : ℝ) := le_trans hm_le (by nlinarith)
    exact_mod_cast this
  intro r hr1 hr_le U V hU hV
  by_contra hall
  push Not at hall
  -- Verify Pigeonhole condition `(4 * r * m * N^P * N^D + 2)^r < (N^D + 1)^m`
  have hm_sub_r : ((β - α) / 2) * (N : ℝ) < ((m : ℝ) - (r : ℝ)) := by
    have hfl := Nat.lt_floor_add_one (β * (N : ℝ))
    have h1 : 1 < ((β - α) / 2) * (N : ℝ) := by
      have hgt : 2 / (β - α) < (N : ℝ) := lt_of_lt_of_le hN_gap (by exact_mod_cast hN_gegap)
      have := (div_lt_iff₀ hgap_pos).mp hgt
      linarith
    linarith
  have hr_lt_m : r < m := by
    have hpos : (0 : ℝ) < (m : ℝ) - (r : ℝ) := lt_trans (by positivity) hm_sub_r
    have : (r : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hK_nat : r ≤ K * (m - r) := by
    have h1 : (r : ℝ) ≤ (K : ℝ) * ((m : ℝ) - (r : ℝ)) := by
      have h2 : 2 * α * (N : ℝ) ≤ (K : ℝ) * ((β - α) * (N : ℝ)) := by
        have := (div_le_iff₀ hgap_pos).mp hK_ge
        nlinarith
      have h3 : (K : ℝ) * (((β - α) / 2) * (N : ℝ)) ≤ (K : ℝ) * ((m : ℝ) - (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_sub_r.le (Nat.cast_nonneg K)
      nlinarith
    have hsub_cast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt_m.le
    rw [← hsub_cast] at h1
    exact_mod_cast h1
  have hbase_le : 4 * r * m * N ^ P + 2 ≤ N ^ (P + 3) := by
    have hr_leN : r ≤ N := by omega
    have h1 : 4 * r * m * N ^ P ≤ 4 * N * N * N ^ P := by
      have hrm : r * m ≤ N * N := Nat.mul_le_mul hr_leN hm_le_N
      have := Nat.mul_le_mul_right (N ^ P) (Nat.mul_le_mul_left 4 hrm)
      simpa only [Nat.mul_assoc] using this
    have h2 : 4 * N * N * N ^ P + 2 ≤ N * N * N * N ^ P := by
      have hNP : 1 ≤ N ^ P := Nat.one_le_pow P N (by omega)
      have hN4 : 4 * N * N + 2 ≤ N * N * N := by nlinarith only [hN_ge8]
      have hmul := Nat.mul_le_mul_right (N ^ P) hN4
      nlinarith only [hmul, hNP]
    have h3 : N * N * N * N ^ P = N ^ (P + 3) := by ring
    omega
  have hcard : (4 * r * m * (N ^ P) * (N ^ D) + 2) ^ r < (N ^ D + 1) ^ m := by
    have h1 : 4 * r * m * (N ^ P) * (N ^ D) + 2 ≤ (N ^ (P + 3)) * (N ^ D) := by
      have hND1 : 1 ≤ N ^ D := Nat.one_le_pow D N (by omega)
      have hmul := Nat.mul_le_mul_right (N ^ D) hbase_le
      nlinarith only [hmul, hND1]
    have h2 : (4 * r * m * (N ^ P) * (N ^ D) + 2) ^ r ≤ (N ^ (P + 3)) ^ r * (N ^ D) ^ r := by
      calc (4 * r * m * (N ^ P) * (N ^ D) + 2) ^ r
          ≤ (N ^ (P + 3) * N ^ D) ^ r := Nat.pow_le_pow_left h1 r
        _ = (N ^ (P + 3)) ^ r * (N ^ D) ^ r := mul_pow _ _ _
    have h3 : (N ^ (P + 3)) ^ r ≤ (N ^ D) ^ (m - r) := by
      rw [← pow_mul, ← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      have hDK : D = (P + 3) * K := rfl
      calc (P + 3) * r ≤ (P + 3) * (K * (m - r)) := Nat.mul_le_mul_left _ hK_nat
        _ = D * (m - r) := by rw [hDK]; ring
    have h4 : (N ^ (P + 3)) ^ r * (N ^ D) ^ r ≤ (N ^ D) ^ m := by
      calc (N ^ (P + 3)) ^ r * (N ^ D) ^ r
          ≤ (N ^ D) ^ (m - r) * (N ^ D) ^ r := Nat.mul_le_mul_right _ h3
        _ = (N ^ D) ^ ((m - r) + r) := (pow_add _ _ _).symm
        _ = (N ^ D) ^ m := by rw [Nat.sub_add_cancel hr_lt_m.le]
    have h5 : (N ^ D) ^ m < (N ^ D + 1) ^ m :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    exact lt_of_le_of_lt (le_trans h2 h4) h5
  -- Apply `hankel_approx_rank_snap` to snap a nonzero integer vector into exact left kernel!
  have hNP_pos : 1 ≤ N ^ P := Nat.one_le_pow P N (by omega)
  have hND_pos : 1 ≤ N ^ D := Nat.one_le_pow D N (by omega)
  obtain ⟨lam, hlam_ne, hlam_bd, hzero⟩ :=
    hankel_approx_rank_snap hr1 hNP_pos a U V hU hV hcard hND_pos hall
  -- Apply `master_simultaneous_diophantine_bound` with `d = 1`, `lam_exp = μ - 1`, `J = N`!
  have hJ_cond : (m : ℤ) * ((N ^ D : ℕ) : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ N := by
    have hreal : ((m : ℝ) * ((N ^ D : ℕ) : ℝ) * ((b : ℝ) - 1)) < (b : ℝ) ^ N := by
      have hmpos_n : 0 < m := by omega
      have hbsub : (0 : ℝ) < (b : ℝ) - 1 := by linarith only [hb1]
      rw [← Real.log_lt_log_iff (by positivity) (pow_pos hbpos N)]
      rw [Real.log_mul (by positivity) hbsub.ne',
          Real.log_mul (by positivity) (by positivity),
          Nat.cast_pow, Real.log_pow, Real.log_pow]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hm_le_N)
      have hlogb1 : Real.log ((b : ℝ) - 1) ≤ Real.log (b : ℝ) :=
        Real.log_le_log hbsub (by linarith only [hb1])
      have hNlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hD_le : (D : ℝ) * Real.log (N : ℝ) ≤ μ * (D : ℝ) * Real.log (N : ℝ) := by
        have hDlog_nn : 0 ≤ (D : ℝ) * Real.log (N : ℝ) := mul_nonneg (Nat.cast_nonneg D) hNlog_nn
        have h1 : 1 * ((D : ℝ) * Real.log (N : ℝ)) ≤ μ * ((D : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hμ]) hDlog_nn
        have hrew : μ * ((D : ℝ) * Real.log (N : ℝ)) = μ * (D : ℝ) * Real.log (N : ℝ) := by ring
        linarith only [h1, hrew]
      have h1 : (1 - (μ - 1) * β) * (N : ℝ) * Real.log (b : ℝ) ≤ (N : ℝ) * Real.log (b : ℝ) := by
        have hNlb_nn : 0 ≤ (N : ℝ) * Real.log (b : ℝ) := mul_nonneg hN_pos.le hlogb.le
        have hprod_nn : 0 ≤ (μ - 1) * β := mul_nonneg (by linarith only [hμ1]) hβ_pos.le
        have h2 : (1 - (μ - 1) * β) * ((N : ℝ) * Real.log (b : ℝ)) ≤ 1 * ((N : ℝ) * Real.log (b : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hprod_nn]) hNlb_nn
        have hrew : (1 - (μ - 1) * β) * ((N : ℝ) * Real.log (b : ℝ)) =
            (1 - (μ - 1) * β) * (N : ℝ) * Real.log (b : ℝ) := by ring
        linarith only [h2, hrew]
      have hmax0 : 0 ≤ max 0 (Real.log (1 / c)) := le_max_left _ _
      linarith only [hlogm, hlogb1, hD_le, h1, hmax0, hNlog, hNlog_nn]
    exact_mod_cast hreal
  have hdioph1 : ∀ (q : ℕ), 0 < q → ∀ (P_vec : Fin 1 → ℤ),
      ∃ t : Fin 1, c * (q : ℝ) ^ (-(μ - 1)) ≤ |(q : ℝ) * (ξ - ⌊ξ⌋) - (P_vec t : ℝ)| := by
    intro q hq P_vec
    refine ⟨0, ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 := hdioph q hq (P_vec 0 + (q : ℤ) * ⌊ξ⌋)
    have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hlhs : (q : ℝ) * (c * (q : ℝ) ^ (-μ)) = c * (q : ℝ) ^ (-(μ - 1)) := by
      have hq1 : (q : ℝ) * (q : ℝ) ^ (-μ) = (q : ℝ) ^ (-(μ - 1)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [show (q : ℝ) * (c * (q : ℝ) ^ (-μ)) = c * ((q : ℝ) * (q : ℝ) ^ (-μ)) by ring, hq1]
    have hrhs : (q : ℝ) * |ξ - ((P_vec 0 + (q : ℤ) * ⌊ξ⌋ : ℤ) : ℝ) / (q : ℝ)| =
        |(q : ℝ) * (ξ - ⌊ξ⌋) - (P_vec 0 : ℝ)| := by
      conv_lhs => lhs; rw [← abs_of_pos hq_pos]
      rw [← abs_mul]
      congr 1
      push_cast
      field_simp [hq_pos.ne']
      ring
    linarith only [hmul, hlhs, hrhs]
  have hmaster := master_simultaneous_diophantine_bound (d := 1) hb hc_pos (by linarith only [hμ] : (0 : ℝ) ≤ μ - 1)
    (ξ := fun _ => ξ) (a := fun _ => a) (fun _ => hexp) hdioph1 lam hlam_ne hlam_bd hJ_cond
    (fun _ j hj => hzero ⟨j, hj⟩)
  -- Take logs of `hmaster` to contradict `hNlog`!
  have hLpos : (0 : ℝ) < ((N ^ D : ℕ) : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hlog_m := Real.log_le_log (mul_pos hc_pos (pow_pos hbpos N)) hmaster
  rw [Real.log_mul hc_pos.ne' (pow_pos hbpos N).ne', Real.log_pow,
      Real.log_mul (mul_pos hmpos (Real.rpow_pos_of_pos hLpos _)).ne' (Real.rpow_pos_of_pos hbpos _).ne',
      Real.log_mul hmpos.ne' (Real.rpow_pos_of_pos hLpos _).ne',
      Real.log_rpow hLpos, Real.log_rpow hbpos, Nat.cast_pow, Real.log_pow] at hlog_m
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hmpos (by exact_mod_cast hm_le_N)
  have h1μ : (1 + (μ - 1)) = μ := by ring
  rw [h1μ] at hlog_m
  have hlogc_eq : -Real.log c = Real.log (1 / c) := by
    rw [one_div, Real.log_inv]
  have hlogc_le : Real.log (1 / c) ≤ max 0 (Real.log (1 / c)) := le_max_right _ _
  have hbm_le : (μ - 1) * (m : ℝ) * Real.log (b : ℝ) ≤ (μ - 1) * β * (N : ℝ) * Real.log (b : ℝ) := by
    have h1 : (μ - 1) * (m : ℝ) ≤ (μ - 1) * (β * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hm_le (by linarith only [hμ1])
    have h2 : (μ - 1) * (m : ℝ) * Real.log (b : ℝ) ≤ (μ - 1) * (β * (N : ℝ)) * Real.log (b : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hlogb.le
    have h3 : (μ - 1) * (β * (N : ℝ)) * Real.log (b : ℝ) = (μ - 1) * β * (N : ℝ) * Real.log (b : ℝ) := by ring
    linarith only [h2, h3]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrew1 : (1 - (μ - 1) * β) * (N : ℝ) * Real.log (b : ℝ) =
      (N : ℝ) * Real.log (b : ℝ) - (μ - 1) * β * (N : ℝ) * Real.log (b : ℝ) := by ring
  have hrew2 : (μ * (D : ℝ) + 2) * Real.log (N : ℝ) =
      μ * ((D : ℝ) * Real.log (N : ℝ)) + 2 * Real.log (N : ℝ) := by ring
  linarith only [hlog_m, hlogm_le, hlogc_eq, hlogc_le, hbm_le, hNlog, hlogN_nn, hlogb, hrew1, hrew2]

/-- **Theorem 7 (Exact Sharpness of `2 / μ`)**:
If a digit sequence satisfies `a_n = 0` for all `L ≤ n < 2 * N - 1`, then the `N × N`
Hankel matrix `H_N(a)` has rank at most `L`. (Taking `2N - 1 = ⌊μ L⌋` matches `2 / μ`
asymptotically for every `μ ≥ 2`.) -/
theorem hankel_rank_zero_block_sharpness (a : ℕ → ℕ) (N L : ℕ)
    (hzero : ∀ n, L ≤ n → n < 2 * N - 1 → a n = 0) :
    (squareHankel a N).rank ≤ L := by
  by_cases hLN : N ≤ L
  · exact le_trans (Matrix.rank_le_card_height (squareHankel a N)) (by simpa using hLN)
  · rw [← finrank_rowSpan_eq_rank (squareHankel a N)]
    set U : Submodule ℚ (Fin N → ℚ) :=
      Submodule.span ℚ (Set.range fun i : Fin L => (squareHankel a N) ⟨i.val, by omega⟩)
    have hle : Submodule.span ℚ (Set.range fun i : Fin N => (squareHankel a N) i) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hiL : i.val < L
      · exact Submodule.subset_span ⟨⟨i.val, hiL⟩, rfl⟩
      · have hrow0 : (squareHankel a N) i = 0 := by
          ext j
          simp only [squareHankel, hankelMatrix, Matrix.of_apply, Pi.zero_apply, Nat.cast_eq_zero]
          exact hzero (i.val + j.val) (by omega) (by omega)
        dsimp only
        rw [hrow0]
        exact Submodule.zero_mem U
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin N => (squareHankel a N) i))
        ≤ Module.finrank ℚ U := Submodule.finrank_mono hle
      _ ≤ (Set.range fun i : Fin L => (squareHankel a N) ⟨i.val, by omega⟩).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin L) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = L := Fintype.card_fin L

end HankelDigitRank
