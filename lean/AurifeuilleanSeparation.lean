import Mathlib
import BaseFreeTransference
import CarryControl

/-!
# Base 8 separates the real and function-field irrationality exponents

For a sequence `a` with values in `{0, …, B}` and `b ≥ B + 2`, `BaseFreeTransference` proves
`μ_{ℚ((z⁻¹))}(f_a) ≤ μ(ξ_b(a))`, where `f_a = ∑ a_n z^n` and `ξ_b(a) = ∑ a_n b^{-(n+1)}`.
This file constructs an explicit sequence `seqA` with values in `{0, …, 5}` for which the
inequality is strict in base `8`:

* `ff_approx_bound`: every Padé-type approximation of `f_a` satisfies `M ≤ 6 q + 38`,
  so `μ_{ℚ((z⁻¹))}(f_a) ≤ 6`;
* `not_irrationalityBound`: `ξ_8(a)` has no irrationality bound `μ < 36/5`.

The sequence is `0` except on the windows `[m, 9m + 32)`, `m = 32^L`, `L ≥ 1`, where it repeats
eight times the word `w_s` of length `v = 8s + 4`, `s = m/8`:
`w_s = 4 2^{2s+1} 4^s 3^{s+1} 5^{2s+1} 3^s 4^s`.

The mechanism is Aurifeuillean. As a rational function, `∑ w_i z^i / (1 − z^v)` reduces only
to denominator `(1 − z)(1 + z^{4s+2})`, of degree `v/2 + 1`. As a real number,
`∑_i w_{i mod v} 8^{-(i+1)} = (30T² + 15T + 4)/(7(8T² + 4T + 1))` with `T = 8^s`, where
`8T² + 4T + 1 ≈ 8^{v/4}` is a factor of `8^{v/2} + 1 = 64T⁴ + 1` that exists only because
`64T⁴ + 1 = (8T² + 4T + 1)(8T² − 4T + 1)` (Sophie Germain). So the gcd of the period value and
`8^v − 1` exceeds the value at `8` of the polynomial gcd by a factor of size `8^{v/4}`.
The polynomial side is controlled by the identity `cert_identity`: the only possible common
factor of the reduced numerator and denominator is `1 − 64X²`, whose root `X = 1/8` is the base.
-/

namespace AurifeuilleanSeparation

open Polynomial Finset

/-! ## The period word -/

/-- The period word `w_s = 4 2^{2s+1} 4^s 3^{s+1} 5^{2s+1} 3^s 4^s` (and `0` past its end). -/
def wd (s i : ℕ) : ℕ :=
  if i = 0 then 4 else if i < 2 * s + 2 then 2 else if i < 3 * s + 2 then 4
  else if i < 4 * s + 3 then 3 else if i < 6 * s + 4 then 5 else if i < 7 * s + 4 then 3
  else if i < 8 * s + 4 then 4 else 0

lemma wd_le (s i : ℕ) : wd s i ≤ 5 := by
  unfold wd; split_ifs <;> omega

lemma wd_zero (s : ℕ) : wd s 0 = 4 := by simp [wd]

lemma wd_last {s : ℕ} (hs : 1 ≤ s) : wd s (8 * s + 3) = 4 := by
  unfold wd; split_ifs <;> first | rfl | omega

lemma wd_of_ge (s i : ℕ) (h : 8 * s + 4 ≤ i) : wd s i = 0 := by
  unfold wd; split_ifs <;> omega

/-- Sum of a constant block. -/
lemma block_sum {R : Type*} [CommRing R] (x : R) (f : ℕ → ℕ) (d i0 L : ℕ)
    (h : ∀ i < L, f (i0 + i) = d) :
    ∑ i ∈ range L, (f (i0 + i) : R) * x ^ (i0 + i) = (d : R) * x ^ i0 * ∑ i ∈ range L, x ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi), pow_add]; ring

/-- Telescoping identity for the period word, in any commutative ring:
`(1 − x) ∑_{i<v} w_i x^i = 4 − 2x + 2x^{2s+2} − x^{3s+2} + 2x^{4s+3} − 2x^{6s+4} + x^{7s+4}
− 4x^{8s+4}`. -/
theorem word_telescope {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (1 - x) * ∑ i ∈ range (8 * s + 4), (wd s i : R) * x ^ i =
      4 - 2 * x + 2 * x ^ (2 * s + 2) - x ^ (3 * s + 2) + 2 * x ^ (4 * s + 3)
        - 2 * x ^ (6 * s + 4) + x ^ (7 * s + 4) - 4 * x ^ (8 * s + 4) := by
  have hsplit : 8 * s + 4 = 1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s + s := by ring
  rw [hsplit]
  rw [Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s) s,
    Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1)) s,
    Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1)) (2 * s + 1),
    Finset.sum_range_add _ (1 + (2 * s + 1) + s) (s + 1),
    Finset.sum_range_add _ (1 + (2 * s + 1)) s, Finset.sum_range_add _ 1 (2 * s + 1)]
  have e1 := block_sum x (wd s) 4 0 1 (fun i hi => by unfold wd; split_ifs <;> omega)
  have e2 := block_sum x (wd s) 2 1 (2 * s + 1) (fun i hi => by unfold wd; split_ifs <;> omega)
  have e3 := block_sum x (wd s) 4 (1 + (2 * s + 1)) s
    (fun i hi => by unfold wd; split_ifs <;> omega)
  have e4 := block_sum x (wd s) 3 (1 + (2 * s + 1) + s) (s + 1)
    (fun i hi => by unfold wd; split_ifs <;> omega)
  have e5 := block_sum x (wd s) 5 (1 + (2 * s + 1) + s + (s + 1)) (2 * s + 1)
    (fun i hi => by unfold wd; split_ifs <;> omega)
  have e6 := block_sum x (wd s) 3 (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1)) s
    (fun i hi => by unfold wd; split_ifs <;> omega)
  have e7 := block_sum x (wd s) 4 (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s) s
    (fun i hi => by unfold wd; split_ifs <;> omega)
  simp only [zero_add] at e1
  rw [e1, e2, e3, e4, e5, e6, e7]
  have g : ∀ L : ℕ, (1 - x) * ∑ i ∈ range L, x ^ i = 1 - x ^ L := fun L => by
    rw [mul_comm, geom_sum_mul_neg]
  have key : ∀ (d : ℕ) (i0 L : ℕ), (1 - x) * ((d : R) * x ^ i0 * ∑ i ∈ range L, x ^ i) =
      (d : R) * x ^ i0 * (1 - x ^ L) := fun d i0 L => by rw [← g L]; ring
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, key, key, key, key, key, key, key]
  push_cast
  ring

/-! ## The function-field side: polynomials -/

/-- The period polynomial `w_s(X) = ∑_{i<v} w_i X^i`. -/
noncomputable def wpoly (s : ℕ) : ℚ[X] := ∑ i ∈ range (8 * s + 4), (wd s i : ℚ[X]) * X ^ i

lemma coeff_wpoly (s n : ℕ) : (wpoly s).coeff n = (wd s n : ℚ) := by
  unfold wpoly
  rw [finsetSum_coeff]
  have : ∀ i, ((wd s i : ℚ[X]) * X ^ i).coeff n = if n = i then (wd s i : ℚ) else 0 := by
    intro i; rw [← map_natCast C, coeff_C_mul_X_pow]
  simp only [this]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [wd_of_ge s n (by simpa using h)]; simp

lemma natDegree_wpoly_lt (s : ℕ) : (wpoly s).natDegree < 8 * s + 4 := by
  unfold wpoly
  have : (∑ i ∈ range (8 * s + 4), (wd s i : ℚ[X]) * X ^ i).natDegree ≤ 8 * s + 3 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [← map_natCast C]
    exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)
  omega

/-- `Φ = ∑_{i < 4s+2} X^i`. -/
noncomputable def phi (s : ℕ) : ℚ[X] := ∑ i ∈ range (4 * s + 2), X ^ i

/-- The reduced numerator `B'(X) = 4 − 2X + 2X^{2s+2} − X^{3s+2} + 4X^{4s+2}`. -/
noncomputable def bpoly (s : ℕ) : ℚ[X] :=
  4 - 2 * X + 2 * X ^ (2 * s + 2) - X ^ (3 * s + 2) + 4 * X ^ (4 * s + 2)

/-- The reduced denominator `(1 − X)(1 + X^{4s+2})`. -/
noncomputable def q1poly (s : ℕ) : ℚ[X] := (1 - X) * (1 + X ^ (4 * s + 2))

lemma phi_mul (s : ℕ) : (1 - X) * phi s = 1 - X ^ (4 * s + 2) := by
  unfold phi; rw [mul_comm, geom_sum_mul_neg]

lemma one_sub_X_ne_zero : (1 - X : ℚ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℚ[X] => p.coeff 1) h
  simp [coeff_one] at this

lemma phi_ne_zero (s : ℕ) : phi s ≠ 0 := by
  intro h
  have := phi_mul s
  rw [h, mul_zero] at this
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 0) this
  simp [coeff_X_pow] at h2

/-- `w_s = Φ · B'`. -/
theorem wpoly_eq (s : ℕ) : wpoly s = phi s * bpoly s := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  rw [wpoly, word_telescope, ← mul_assoc, phi_mul, bpoly]
  ring

/-- `1 − X^{8s+4} = Φ · (1 − X)(1 + X^{4s+2})`. -/
theorem one_sub_pow_eq (s : ℕ) : (1 - X ^ (8 * s + 4) : ℚ[X]) = phi s * q1poly s := by
  rw [q1poly, ← mul_assoc, mul_comm (phi s), phi_mul]
  ring

/-- Bézout certificate: `X(1 − X)(1 − 64X²) = U B' + V (1 − X)(1 + X^{4s+2})`. -/
theorem cert_identity {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    x * (1 - x) * (1 - 64 * x ^ 2) =
      ((1 - x) * x ^ 2 * ((x ^ s) ^ 2 + 4 * x ^ s + 8) * (x * (x ^ s) ^ 2 * (2 - x ^ s) + 2)) *
          (4 - 2 * x + 2 * x ^ (2 * s + 2) - x ^ (3 * s + 2) + 4 * x ^ (4 * s + 2))
        + (x * (1 - x ^ 2 * ((x ^ s) ^ 2 + 4 * x ^ s + 8) * (2 - x ^ s) ^ 2)
            - 4 * x ^ 2 * ((x ^ s) ^ 2 + 4 * x ^ s + 8) * (x * (x ^ s) ^ 2 * (2 - x ^ s) + 2)) *
          ((1 - x) * (1 + x ^ (4 * s + 2))) := by
  ring

/-! ## The sequence -/

/-- The sequence: on `[32^L, 9·32^L + 32)`, `L ≥ 1`, it is `w_{s}` repeated (`s = 32^L/8`);
elsewhere it is `0`. -/
def seqA (n : ℕ) : ℕ :=
  if 1 ≤ Nat.log 32 n ∧ n < 9 * 32 ^ Nat.log 32 n + 32 then
    wd (32 ^ Nat.log 32 n / 8) ((n - 32 ^ Nat.log 32 n) % (32 ^ Nat.log 32 n + 4))
  else 0

lemma seqA_le (n : ℕ) : seqA n ≤ 5 := by
  unfold seqA; split_ifs
  · exact wd_le _ _
  · omega

lemma pow32_ge (L : ℕ) (hL : 1 ≤ L) : 32 ≤ 32 ^ L := by
  calc 32 = 32 ^ 1 := by norm_num
    _ ≤ 32 ^ L := Nat.pow_le_pow_right (by norm_num) hL

lemma eight_mul_div (L : ℕ) (hL : 1 ≤ L) : 8 * (32 ^ L / 8) = 32 ^ L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [pow_succ]; omega

lemma log_eq {L n : ℕ} (h1 : 32 ^ L ≤ n) (h2 : n < 32 ^ (L + 1)) : Nat.log 32 n = L :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- Window values. -/
lemma seqA_window {L n : ℕ} (hL : 1 ≤ L) (h1 : 32 ^ L ≤ n) (h2 : n < 9 * 32 ^ L + 32) :
    seqA n = wd (32 ^ L / 8) ((n - 32 ^ L) % (32 ^ L + 4)) := by
  have hm := pow32_ge L hL
  have hlog : Nat.log 32 n = L := log_eq h1 (by rw [pow_succ]; omega)
  unfold seqA; rw [hlog, if_pos ⟨hL, h2⟩]

/-- Gaps after the windows. -/
lemma seqA_gap {L n : ℕ} (h1 : 9 * 32 ^ L + 32 ≤ n) (h2 : n < 32 ^ (L + 1)) :
    seqA n = 0 := by
  have hlog : Nat.log 32 n = L := log_eq (by omega) h2
  unfold seqA; rw [hlog, if_neg (by omega)]

lemma seqA_small {n : ℕ} (h : n < 32) : seqA n = 0 := by
  have hlog : Nat.log 32 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h)
  unfold seqA; rw [hlog, if_neg (by omega)]

/-- The digit just before each window vanishes. -/
lemma seqA_before {L : ℕ} (hL : 1 ≤ L) : seqA (32 ^ L - 1) = 0 := by
  rcases Nat.lt_or_ge L 2 with h | h
  · have : L = 1 := by omega
    subst this; exact seqA_small (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have hk := pow32_ge k (by omega)
    apply seqA_gap (L := k)
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

/-- Window digits repeat with period `v = 32^L + 4`. -/
lemma seqA_period {L n : ℕ} (hL : 1 ≤ L) (h1 : 32 ^ L ≤ n)
    (h2 : n + (32 ^ L + 4) < 9 * 32 ^ L + 32) :
    seqA (n + (32 ^ L + 4)) = seqA n := by
  rw [seqA_window hL (by omega) h2, seqA_window hL h1 (by omega)]
  congr 1
  rw [show n + (32 ^ L + 4) - 32 ^ L = (n - 32 ^ L) + (32 ^ L + 4) by omega, Nat.add_mod_right]

/-! ## Function-field Liouville lemmas -/

/-- Ultrametric Liouville inequality: two inequivalent approximations `P/Q`, `P'/Q'` of `f` to
orders `M`, `M'` satisfy `min M M' < q + q'`. -/
theorem liouville {f : PowerSeries ℚ} {P Q P' Q' : ℚ[X]} {q q' M M' : ℕ}
    (hQ : Q.natDegree ≤ q) (hP : P.natDegree < q) (hQ' : Q'.natDegree ≤ q')
    (hP' : P'.natDegree < q')
    (hM : ∀ n < M, PowerSeries.coeff n ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ)) = 0)
    (hM' : ∀ n < M', PowerSeries.coeff n ((Q' : PowerSeries ℚ) * f - (P' : PowerSeries ℚ)) = 0)
    (hne : Q * P' ≠ Q' * P) : min M M' < q + q' := by
  set D : ℚ[X] := Q * P' - Q' * P with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hDser : (D : PowerSeries ℚ) =
      (Q' : PowerSeries ℚ) * ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ)) -
        (Q : PowerSeries ℚ) * ((Q' : PowerSeries ℚ) * f - (P' : PowerSeries ℚ)) := by
    rw [hD, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]; ring
  have h1 : (PowerSeries.X : PowerSeries ℚ) ^ (min M M') ∣ (Q : PowerSeries ℚ) * f - P :=
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => hM n (lt_of_lt_of_le hn (min_le_left _ _))
  have h2 : (PowerSeries.X : PowerSeries ℚ) ^ (min M M') ∣ (Q' : PowerSeries ℚ) * f - P' :=
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => hM' n (lt_of_lt_of_le hn (min_le_right _ _))
  have h3 : (PowerSeries.X : PowerSeries ℚ) ^ (min M M') ∣ (D : PowerSeries ℚ) := by
    rw [hDser]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hcoef := PowerSeries.X_pow_dvd_iff.mp h3
  have hlead : D.coeff D.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hD0
  have hge : min M M' ≤ D.natDegree := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    exact hlead (by rw [← Polynomial.coeff_coe]; exact hcoef _ hlt)
  have hdeg : D.natDegree < q + q' := by
    rw [hD]
    have := natDegree_sub_le (Q * P') (Q' * P)
    have a1 := natDegree_mul_le (p := Q) (q := P')
    have a2 := natDegree_mul_le (p := Q') (q := P)
    omega
  omega

/-- Equality case: if `P/Q = P_A/Q_A` and `Q_A f − P_A` has exact order `E`, then every
approximation `P/Q` has order at most `E`. -/
theorem order_le_of_eq {f : PowerSeries ℚ} {P Q PA QA : ℚ[X]} {M E : ℕ}
    (hQ0 : Q.coeff 0 ≠ 0) (heq : Q * PA = QA * P)
    (hM : ∀ n < M, PowerSeries.coeff n ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ)) = 0)
    (hA : ∀ n < E, PowerSeries.coeff n ((QA : PowerSeries ℚ) * f - (PA : PowerSeries ℚ)) = 0)
    (hAE : PowerSeries.coeff E ((QA : PowerSeries ℚ) * f - (PA : PowerSeries ℚ)) ≠ 0) :
    M ≤ E := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨χ, hχ⟩ := PowerSeries.X_pow_dvd_iff.mpr (fun n hn => hM n (by omega) : ∀ n < E + 1,
    PowerSeries.coeff n ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ)) = 0)
  obtain ⟨ψ, hψ⟩ := PowerSeries.X_pow_dvd_iff.mpr hA
  have hser : (QA : PowerSeries ℚ) * ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ)) =
      (Q : PowerSeries ℚ) * ((QA : PowerSeries ℚ) * f - (PA : PowerSeries ℚ)) := by
    have : ((Q * PA : ℚ[X]) : PowerSeries ℚ) = ((QA * P : ℚ[X]) : PowerSeries ℚ) := by rw [heq]
    rw [Polynomial.coe_mul, Polynomial.coe_mul] at this
    linear_combination this
  have hl : PowerSeries.coeff E
      ((QA : PowerSeries ℚ) * ((Q : PowerSeries ℚ) * f - (P : PowerSeries ℚ))) = 0 := by
    rw [hχ, show (QA : PowerSeries ℚ) * (PowerSeries.X ^ (E + 1) * χ) =
        ((QA : PowerSeries ℚ) * χ) * PowerSeries.X ^ (E + 1) by ring,
      PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
  have hr : PowerSeries.coeff E
      ((Q : PowerSeries ℚ) * ((QA : PowerSeries ℚ) * f - (PA : PowerSeries ℚ))) =
      Q.coeff 0 * PowerSeries.coeff E ((QA : PowerSeries ℚ) * f - (PA : PowerSeries ℚ)) := by
    rw [hψ, show (Q : PowerSeries ℚ) * (PowerSeries.X ^ E * ψ) =
        ((Q : PowerSeries ℚ) * ψ) * PowerSeries.X ^ E by ring,
      PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [hser, hr] at hl
  exact mul_ne_zero hQ0 hAE hl

/-! ## The two approximant families -/

/-- The digit series `f_a = ∑ a_n X^n` of `seqA`. -/
noncomputable abbrev fA : PowerSeries ℚ := HankelTransference.digitPowerSeries seqA

lemma coeff_fA (n : ℕ) : PowerSeries.coeff n fA = (seqA n : ℚ) := by
  simp [fA, HankelTransference.digitPowerSeries]

/-- Denominator of the repetition approximant at scale `L`: `1 − X^v`, `v = 32^L + 4`. -/
noncomputable def QS (L : ℕ) : ℚ[X] := 1 - X ^ (32 ^ L + 4)

/-- Numerator of the repetition approximant: `(1 − X^v) T + X^m w_s`, `T` the prefix. -/
noncomputable def PS (L : ℕ) : ℚ[X] :=
  QS L * PowerSeries.trunc (32 ^ L) fA + X ^ (32 ^ L) * wpoly (32 ^ L / 8)

/-- Truncation approximant: the prefix of length `9·32^L + 32`. -/
noncomputable def PT (L : ℕ) : ℚ[X] := PowerSeries.trunc (9 * 32 ^ L + 32) fA

lemma coeff_S (L n : ℕ) :
    PowerSeries.coeff n ((QS L : PowerSeries ℚ) * fA - (PS L : PowerSeries ℚ)) =
      (if n < 32 ^ L then 0 else (seqA n : ℚ))
        - (if 32 ^ L + 4 ≤ n then
            (if n - (32 ^ L + 4) < 32 ^ L then 0 else (seqA (n - (32 ^ L + 4)) : ℚ)) else 0)
        - (if 32 ^ L ≤ n then (wd (32 ^ L / 8) (n - 32 ^ L) : ℚ) else 0) := by
  have hexpr : (QS L : PowerSeries ℚ) * fA - (PS L : PowerSeries ℚ) =
      (fA - (PowerSeries.trunc (32 ^ L) fA : PowerSeries ℚ))
        - PowerSeries.X ^ (32 ^ L + 4) * (fA - (PowerSeries.trunc (32 ^ L) fA : PowerSeries ℚ))
        - PowerSeries.X ^ (32 ^ L) * (wpoly (32 ^ L / 8) : PowerSeries ℚ) := by
    simp only [PS, QS, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  have hg : ∀ k, PowerSeries.coeff k (fA - (PowerSeries.trunc (32 ^ L) fA : PowerSeries ℚ)) =
      if k < 32 ^ L then 0 else (seqA k : ℚ) := by
    intro k
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, coeff_fA]
    split_ifs <;> simp
  rw [hexpr, map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', hg]
  congr 1
  · congr 1
    split_ifs <;> simp_all
  · split_ifs <;> simp [Polynomial.coeff_coe, coeff_wpoly]

lemma window_facts {L : ℕ} (hL : 1 ≤ L) :
    32 ≤ 32 ^ L ∧ 8 * (32 ^ L / 8) = 32 ^ L := ⟨pow32_ge L hL, eight_mul_div L hL⟩

/-- The repetition approximant has order exactly `9·32^L + 32`. -/
theorem approx_S {L : ℕ} (hL : 1 ≤ L) :
    (∀ n < 9 * 32 ^ L + 32,
      PowerSeries.coeff n ((QS L : PowerSeries ℚ) * fA - (PS L : PowerSeries ℚ)) = 0) ∧
      PowerSeries.coeff (9 * 32 ^ L + 32)
        ((QS L : PowerSeries ℚ) * fA - (PS L : PowerSeries ℚ)) = -4 := by
  obtain ⟨hm, hs⟩ := window_facts hL
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [coeff_S]
    by_cases h1 : n < 32 ^ L
    · have c2 : ¬ 32 ^ L + 4 ≤ n := by omega
      have c3 : ¬ 32 ^ L ≤ n := by omega
      simp [h1, c2, c3]
    by_cases h2 : n < 32 ^ L + 4
    · have c2 : ¬ 32 ^ L + 4 ≤ n := by omega
      have c3 : 32 ^ L ≤ n := by omega
      rw [seqA_window hL c3 (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [h1, c2, c3]
    by_cases h3 : n < 32 ^ L + (32 ^ L + 4)
    · have c2 : 32 ^ L + 4 ≤ n := by omega
      have c3 : 32 ^ L ≤ n := by omega
      have c4 : n - (32 ^ L + 4) < 32 ^ L := by omega
      rw [seqA_window hL c3 (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [h1, c2, c3, c4]
    · have c2 : 32 ^ L + 4 ≤ n := by omega
      have c3 : 32 ^ L ≤ n := by omega
      have c4 : ¬ n - (32 ^ L + 4) < 32 ^ L := by omega
      rw [wd_of_ge _ (n - 32 ^ L) (by omega)]
      have hper := seqA_period hL (n := n - (32 ^ L + 4)) (by omega) (by omega)
      rw [show n - (32 ^ L + 4) + (32 ^ L + 4) = n by omega] at hper
      simp [h1, c2, c3, c4, hper]
  · have c1 : ¬ 9 * 32 ^ L + 32 < 32 ^ L := by omega
    have c2 : 32 ^ L + 4 ≤ 9 * 32 ^ L + 32 := by omega
    have c3 : 32 ^ L ≤ 9 * 32 ^ L + 32 := by omega
    have c4 : ¬ 9 * 32 ^ L + 32 - (32 ^ L + 4) < 32 ^ L := by omega
    rw [coeff_S, seqA_gap (L := L) le_rfl (by rw [pow_succ]; omega),
      seqA_window hL (by omega) (by omega), wd_of_ge _ (9 * 32 ^ L + 32 - 32 ^ L) (by omega)]
    have hmod : (9 * 32 ^ L + 32 - (32 ^ L + 4) - 32 ^ L) % (32 ^ L + 4) = 0 := by
      rw [show 9 * 32 ^ L + 32 - (32 ^ L + 4) - 32 ^ L = 7 * (32 ^ L + 4) by omega]; simp
    rw [hmod, wd_zero]
    simp only [c1, c2, c3, c4, ↓reduceIte]
    norm_num

lemma natDegree_QS (L : ℕ) : (QS L).natDegree ≤ 2 * 32 ^ L + 4 := by
  unfold QS
  have := natDegree_sub_le (1 : ℚ[X]) (X ^ (32 ^ L + 4))
  rw [natDegree_one, natDegree_X_pow] at this
  omega

lemma natDegree_PS {L : ℕ} (hL : 1 ≤ L) : (PS L).natDegree < 2 * 32 ^ L + 4 := by
  obtain ⟨hm, hs⟩ := window_facts hL
  unfold PS
  have h1 := natDegree_add_le (QS L * PowerSeries.trunc (32 ^ L) fA)
    (X ^ (32 ^ L) * wpoly (32 ^ L / 8))
  have h2 := natDegree_mul_le (p := QS L) (q := PowerSeries.trunc (32 ^ L) fA)
  have h3 := natDegree_mul_le (p := (X : ℚ[X]) ^ (32 ^ L)) (q := wpoly (32 ^ L / 8))
  have h4 : (QS L).natDegree ≤ 32 ^ L + 4 := by
    unfold QS
    have := natDegree_sub_le (1 : ℚ[X]) (X ^ (32 ^ L + 4))
    rw [natDegree_one, natDegree_X_pow] at this; omega
  have h5 : (PowerSeries.trunc (32 ^ L) fA).natDegree < 32 ^ L := by
    have := PowerSeries.natDegree_trunc_lt fA (32 ^ L - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h6 := natDegree_wpoly_lt (32 ^ L / 8)
  rw [natDegree_X_pow] at h3
  omega

/-- The truncation approximant has order exactly `32^{L+1}`. -/
theorem approx_T {L : ℕ} (hL : 1 ≤ L) :
    (∀ n < 32 * 32 ^ L, PowerSeries.coeff n
      (((1 : ℚ[X]) : PowerSeries ℚ) * fA - (PT L : PowerSeries ℚ)) = 0) ∧
      PowerSeries.coeff (32 * 32 ^ L)
        (((1 : ℚ[X]) : PowerSeries ℚ) * fA - (PT L : PowerSeries ℚ)) = 4 := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hc : ∀ n, PowerSeries.coeff n
      (((1 : ℚ[X]) : PowerSeries ℚ) * fA - (PT L : PowerSeries ℚ)) =
      (seqA n : ℚ) - if n < 9 * 32 ^ L + 32 then (seqA n : ℚ) else 0 := by
    intro n
    rw [Polynomial.coe_one, one_mul, map_sub, coeff_fA, PT, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, coeff_fA]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [hc]
    split_ifs with h
    · simp
    · rw [seqA_gap (L := L) (by omega) (by rw [pow_succ]; omega)]; simp
  · rw [hc, if_neg (by omega), sub_zero,
      seqA_window (L := L + 1) (by omega) (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)]
    rw [show 32 * 32 ^ L - 32 ^ (L + 1) = 0 by rw [pow_succ]; omega, Nat.zero_mod, wd_zero]
    norm_num

lemma natDegree_PT (L : ℕ) : (PT L).natDegree < 9 * 32 ^ L + 32 := by
  show (PowerSeries.trunc (9 * 32 ^ L + 31 + 1) fA).natDegree < 9 * 32 ^ L + 31 + 1
  exact PowerSeries.natDegree_trunc_lt fA _

lemma natDegree_of_eq_T {L : ℕ} (hL : 1 ≤ L) {P Q : ℚ[X]} (hQ0 : Q.coeff 0 ≠ 0)
    (heq : Q * PT L = 1 * P) : 9 * 32 ^ L + 31 ≤ P.natDegree := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hQ : Q ≠ 0 := fun h => hQ0 (by rw [h, coeff_zero])
  have hc : (PT L).coeff (9 * 32 ^ L + 31) = 4 := by
    rw [PT, PowerSeries.coeff_trunc, if_pos (by omega), coeff_fA, seqA_window hL (by omega) (by omega)]
    rw [show (9 * 32 ^ L + 31 - 32 ^ L) % (32 ^ L + 4) = 8 * (32 ^ L / 8) + 3 by
      rw [show 9 * 32 ^ L + 31 - 32 ^ L = (32 ^ L + 3) + (32 ^ L + 4) * 7 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega]
    rw [wd_last (by omega)]; norm_num
  have hPT : PT L ≠ 0 := fun h => by rw [h, coeff_zero] at hc; norm_num at hc
  have h1 : 9 * 32 ^ L + 31 ≤ (PT L).natDegree := le_natDegree_of_ne_zero (by rw [hc]; norm_num)
  rw [one_mul] at heq
  rw [← heq, natDegree_mul hQ hPT]
  omega

/-! ## Degree of the reduced repetition approximant -/

lemma coeff_bpoly_top {s : ℕ} (hs : 1 ≤ s) : (bpoly s).coeff (4 * s + 2) = 4 := by
  have hs0 : s ≠ 0 := by omega
  simp [bpoly, coeff_X_pow, coeff_X, hs0]

lemma q1poly_coeff_zero (s : ℕ) : (q1poly s).coeff 0 = 1 := by
  simp [q1poly, mul_coeff_zero, coeff_X_pow]

lemma not_X_dvd_q1poly (s : ℕ) : ¬ (X : ℚ[X]) ∣ q1poly s := by
  rw [X_dvd_iff, q1poly_coeff_zero]; norm_num

/-- The certificate argument: if `P/Q` equals `(q₁ T + X^m B')/q₁` then `deg P ≥ deg − 4`. -/
theorem natDegree_of_eq_abstract {s m : ℕ} (hs : 1 ≤ s) {T P Q : ℚ[X]} (hQ0 : Q.coeff 0 ≠ 0)
    (hTtop : (q1poly s * T).coeff (m + 4 * s + 2) = 0)
    (heq : Q * (q1poly s * T + X ^ m * bpoly s) = q1poly s * P) :
    m + 4 * s + 2 ≤ P.natDegree + 4 := by
  set P1 : ℚ[X] := q1poly s * T + X ^ m * bpoly s with hP1
  have hP1c : P1.coeff (m + 4 * s + 2) = 4 := by
    rw [hP1, coeff_add, hTtop, coeff_X_pow_mul', if_pos (by omega),
      show m + 4 * s + 2 - m = 4 * s + 2 by omega, coeff_bpoly_top hs]
    norm_num
  have hP1ne : P1 ≠ 0 := fun h => by rw [h, coeff_zero] at hP1c; norm_num at hP1c
  have hdegP1 : m + 4 * s + 2 ≤ P1.natDegree := le_natDegree_of_ne_zero (by rw [hP1c]; norm_num)
  have hQ : Q ≠ 0 := fun h => hQ0 (by rw [h, coeff_zero])
  obtain ⟨R1, hR1, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P1 hP1ne 0
  simp only [map_zero, sub_zero] at hR1 hnd
  set e := P1.rootMultiplicity 0
  have hR1ne : R1 ≠ 0 := fun h => hP1ne (by rw [hR1, h, mul_zero])
  have hXe : (X : ℚ[X]) ^ e ≠ 0 := pow_ne_zero _ X_ne_zero
  have hcop : IsCoprime ((X : ℚ[X]) ^ e) (q1poly s) :=
    (irreducible_X.coprime_iff_not_dvd.mpr (not_X_dvd_q1poly s)).pow_left
  have hXeP : (X : ℚ[X]) ^ e ∣ P := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨Q * R1, by rw [← heq, hR1]; ring⟩
  obtain ⟨R, hR⟩ := hXeP
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact mul_ne_zero hQ hP1ne heq
  have hR0 : R ≠ 0 := fun h => hP0 (by rw [hR, h, mul_zero])
  -- the Bézout certificate
  set U : ℚ[X] := (1 - X) * X ^ 2 * ((X ^ s) ^ 2 + 4 * X ^ s + 8) *
    (X * (X ^ s) ^ 2 * (2 - X ^ s) + 2) with hU
  set V : ℚ[X] := X * (1 - X ^ 2 * ((X ^ s) ^ 2 + 4 * X ^ s + 8) * (2 - X ^ s) ^ 2)
    - 4 * X ^ 2 * ((X ^ s) ^ 2 + 4 * X ^ s + 8) * (X * (X ^ s) ^ 2 * (2 - X ^ s) + 2) with hV
  set c : ℚ[X] := X * (1 - X) * (1 - 64 * X ^ 2) with hcdef
  have hc : c = U * bpoly s + V * q1poly s := by
    rw [hcdef, hU, hV, bpoly, q1poly]; exact cert_identity X s
  set Z : ℚ[X] := U * P + (V * X ^ m - U * T) * Q with hZ
  have hkey : c * X ^ m * P = P1 * Z := by
    rw [hZ, hP1]
    rw [hP1] at heq
    linear_combination (X ^ m * P) * hc - (V * X ^ m - U * T) * heq
  have hkey2 : (c * R) * X ^ m = R1 * Z := by
    apply mul_left_cancel₀ hXe
    have : c * X ^ m * (X ^ e * R) = (X ^ e * R1) * Z := by rw [← hR, ← hR1]; exact hkey
    linear_combination this
  have hcopR1 : IsCoprime R1 ((X : ℚ[X]) ^ m) :=
    ((irreducible_X.coprime_iff_not_dvd.mpr hnd).symm).pow_right
  have hdvd : R1 ∣ c * R := hcopR1.dvd_of_dvd_mul_right ⟨Z, hkey2⟩
  have hc0 : c ≠ 0 := by
    have h64 : (1 - 64 * X ^ 2 : ℚ[X]) ≠ 0 := by
      intro h
      have := congrArg (fun p : ℚ[X] => p.coeff 0) h
      simp [coeff_X_pow] at this
    exact mul_ne_zero (mul_ne_zero X_ne_zero one_sub_X_ne_zero) h64
  have hdegc : c.natDegree ≤ 4 := by rw [hcdef]; compute_degree
  have hdegR1 : R1.natDegree ≤ 4 + R.natDegree := by
    have := natDegree_le_of_dvd hdvd (mul_ne_zero hc0 hR0)
    have := natDegree_mul_le (p := c) (q := R)
    omega
  have hP1deg : P1.natDegree = e + R1.natDegree := by
    rw [hR1, natDegree_mul hXe hR1ne, natDegree_X_pow]
  have hPdeg : P.natDegree = e + R.natDegree := by
    rw [hR, natDegree_mul hXe hR0, natDegree_X_pow]
  omega

/-- Equality case for the repetition approximant: `deg P ≥ m + 4s − 2 = 3m/2 − 2`. -/
theorem natDegree_of_eq_S {L : ℕ} (hL : 1 ≤ L) {P Q : ℚ[X]} (hQ0 : Q.coeff 0 ≠ 0)
    (heq : Q * PS L = QS L * P) : 32 ^ L + 4 * (32 ^ L / 8) + 2 ≤ P.natDegree + 4 := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hs1 : 1 ≤ 32 ^ L / 8 := by omega
  have hQS : QS L = phi (32 ^ L / 8) * q1poly (32 ^ L / 8) := by
    rw [QS, show 32 ^ L + 4 = 8 * (32 ^ L / 8) + 4 by omega, one_sub_pow_eq]
  have hPS : PS L = phi (32 ^ L / 8) * (q1poly (32 ^ L / 8) * PowerSeries.trunc (32 ^ L) fA
      + X ^ (32 ^ L) * bpoly (32 ^ L / 8)) := by
    rw [PS, hQS, wpoly_eq]; ring
  have heq' : Q * (q1poly (32 ^ L / 8) * PowerSeries.trunc (32 ^ L) fA
      + X ^ (32 ^ L) * bpoly (32 ^ L / 8)) = q1poly (32 ^ L / 8) * P := by
    apply mul_left_cancel₀ (phi_ne_zero (32 ^ L / 8))
    have := heq
    rw [hPS, hQS] at this
    linear_combination this
  apply natDegree_of_eq_abstract hs1 hQ0 _ heq'
  set s := 32 ^ L / 8
  set T := PowerSeries.trunc (32 ^ L) fA
  have hexp : q1poly s * T = T - X ^ 1 * T + X ^ (4 * s + 2) * T - X ^ (4 * s + 3) * T := by
    rw [q1poly]; ring
  have hTc : ∀ k, T.coeff k = if k < 32 ^ L then (seqA k : ℚ) else 0 := by
    intro k; rw [PowerSeries.coeff_trunc, coeff_fA]
  rw [hexp, coeff_sub, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
    coeff_X_pow_mul', if_pos (by omega), if_pos (by omega), if_pos (by omega), hTc, hTc, hTc,
    hTc, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 32 ^ L + 4 * s + 2 - (4 * s + 3) = 32 ^ L - 1 by omega, seqA_before hL]
  simp

/-! ## The function-field exponent is at most 6 -/

/-- **Function-field bound.** Every approximation `Q f_a − P ≡ 0 mod X^M` with `deg Q ≤ q`,
`Q(0) ≠ 0`, `deg P < q` and `q ≥ 14` satisfies `M ≤ 6q + 38`; so `μ_{ℚ((z⁻¹))}(f_a) ≤ 6`. -/
theorem ff_approx_bound {q : ℕ} (hq : 14 ≤ q) {P Q : ℚ[X]} (hQ : Q.natDegree ≤ q)
    (hQ0 : Q.coeff 0 ≠ 0) (hP : P.natDegree < q) {M : ℕ}
    (hM : ∀ n < M, PowerSeries.coeff n ((Q : PowerSeries ℚ) * fA - (P : PowerSeries ℚ)) = 0) :
    M ≤ 6 * q + 38 := by
  set K := (5 * q - 4) / 2 with hK
  have hK32 : 32 ≤ K := by omega
  set L := Nat.log 32 K with hLdef
  have hL : 1 ≤ L := Nat.log_pos (by norm_num) hK32
  have hmK : 32 ^ L ≤ K := Nat.pow_log_le_self 32 (by omega)
  have hKm : K < 32 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  rw [pow_succ] at hKm
  obtain ⟨hm, hs⟩ := window_facts hL
  by_cases hcase : q ≤ 7 * 32 ^ L + 28
  · -- the repetition approximant
    obtain ⟨hA, hAE⟩ := approx_S hL
    by_cases hne : Q * PS L = QS L * P
    · have h1 := order_le_of_eq hQ0 hne hM hA (by rw [hAE]; norm_num)
      have h2 := natDegree_of_eq_S hL hQ0 hne
      omega
    · have h := liouville hQ hP (natDegree_QS L) (natDegree_PS hL) hM hA hne
      omega
  · -- the truncation approximant
    obtain ⟨hA, hAE⟩ := approx_T hL
    by_cases hne : Q * PT L = 1 * P
    · have h1 := order_le_of_eq hQ0 hne hM hA (by rw [hAE]; norm_num)
      have h2 := natDegree_of_eq_T hL hQ0 hne
      omega
    · have h := liouville (q' := 9 * 32 ^ L + 32) hQ hP (by simp) (natDegree_PT L) hM hA hne
      omega

/-! ## The real side: base 8 -/

open CarryControl in
/-- Splitting a tail: `T_n = ∑_{i<k} a_{n+i} b^{-(i+1)} + b^{-k} T_{n+k}`. -/
lemma tail_split {b : ℕ} (hb : 0 < b) (a : ℕ → ℤ) (ξ : ℝ) (n k : ℕ) :
    tailVal b a ξ n = ∑ i ∈ range k, (a (n + i) : ℝ) / (b : ℝ) ^ (i + 1)
      + tailVal b a ξ (n + k) / (b : ℝ) ^ k := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, show n + (k + 1) = (n + k) + 1 by ring, tailVal_succ]
    field_simp
    ring

/-- One period of the window, as a base-8 fraction. -/
noncomputable def Fv (s : ℕ) : ℝ := ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) / (8 : ℝ) ^ (i + 1)

/-- The value of the periodic expansion: `(30T² + 15T + 4)/(7(8T² + 4T + 1))`, `T = 8^s`. -/
noncomputable def rv (s : ℕ) : ℝ :=
  (30 * ((8 : ℝ) ^ s) ^ 2 + 15 * (8 : ℝ) ^ s + 4) / (7 * (8 * ((8 : ℝ) ^ s) ^ 2 + 4 * (8 : ℝ) ^ s + 1))

lemma rv_pos (s : ℕ) : 0 < rv s := by unfold rv; positivity

lemma rv_lt_one (s : ℕ) : rv s < 1 := by
  unfold rv
  have hT : (0 : ℝ) < (8 : ℝ) ^ s := by positivity
  rw [div_lt_one (by positivity)]
  nlinarith

/-- `r = F_v + 8^{-v} r`: the periodic expansion with period word `w_s` has value `rv s`. -/
theorem rv_eq (s : ℕ) : rv s = Fv s + rv s / (8 : ℝ) ^ (8 * s + 4) := by
  have htel := word_telescope (1 / 8 : ℝ) s
  have hF : Fv s = (1 / 8) * ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) * (1 / 8) ^ i := by
    unfold Fv; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, one_div_pow]; field_simp
  set T : ℝ := (8 : ℝ) ^ s with hT
  have hTpos : 0 < T := by positivity
  have hp : ∀ a b : ℕ, (1 / 8 : ℝ) ^ (a * s + b) = (1 / 8) ^ b / T ^ a := by
    intro a b
    rw [pow_add, mul_comm a s, pow_mul, one_div_pow (8 : ℝ) s, hT, one_div_pow]; ring
  have hp8 : (8 : ℝ) ^ (8 * s + 4) = 8 ^ 4 * T ^ 8 := by rw [pow_add, pow_mul', hT]; ring
  rw [show 2 * s + 2 = 2 * s + 2 from rfl, hp 2 2, hp 3 2, hp 4 3, hp 6 4, hp 7 4, hp 8 4] at htel
  have hsum : ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) * (1 / 8) ^ i =
      (4 - 2 * (1 / 8) + 2 * ((1 / 8) ^ 2 / T ^ 2) - (1 / 8) ^ 2 / T ^ 3 + 2 * ((1 / 8) ^ 3 / T ^ 4)
        - 2 * ((1 / 8) ^ 4 / T ^ 6) + (1 / 8) ^ 4 / T ^ 7 - 4 * ((1 / 8) ^ 4 / T ^ 8)) / (7 / 8) := by
    rw [← htel]; field_simp; ring
  rw [hF, hsum, hp8, rv, ← hT]
  field_simp
  ring

/-- Base-8 window structure: inside the window the tail repeats with period `v`. -/
lemma window_tail {L : ℕ} (hL : 1 ≤ L) {ξ : ℝ} (j : ℕ) (hj : j < 8) :
    CarryControl.tailVal 8 (fun n => (seqA n : ℤ)) ξ (32 ^ L + j * (32 ^ L + 4)) =
      Fv (32 ^ L / 8) + CarryControl.tailVal 8 (fun n => (seqA n : ℤ)) ξ
        (32 ^ L + (j + 1) * (32 ^ L + 4)) / (8 : ℝ) ^ (8 * (32 ^ L / 8) + 4) := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hv : 8 * (32 ^ L / 8) + 4 = 32 ^ L + 4 := by omega
  rw [hv, tail_split (by norm_num) _ ξ _ (32 ^ L + 4),
    show 32 ^ L + j * (32 ^ L + 4) + (32 ^ L + 4) = 32 ^ L + (j + 1) * (32 ^ L + 4) by ring]
  congr 1
  unfold Fv
  rw [hv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hjv : j * (32 ^ L + 4) + i < 8 * (32 ^ L + 4) := by nlinarith
  rw [seqA_window hL (by omega) (by omega)]
  rw [show 32 ^ L + j * (32 ^ L + 4) + i - 32 ^ L = i + (32 ^ L + 4) * j by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  push_cast; rfl

/-- The approximation at scale `L`: `|ξ − P/q| < 8^{-(72s+32)}` with `q ≤ 8^{10s+3}`. -/
theorem real_approx {L : ℕ} (hL : 1 ≤ L) :
    ∃ (q : ℕ) (P : ℤ), 0 < q ∧ (q : ℝ) ≤ (8 : ℝ) ^ (10 * (32 ^ L / 8) + 3) ∧
      |BaseFreeTransference.seriesValue 8 seqA - (P : ℝ) / (q : ℝ)| <
        ((8 : ℝ) ^ (72 * (32 ^ L / 8) + 32))⁻¹ := by
  obtain ⟨hm, hs⟩ := window_facts hL
  set s := 32 ^ L / 8 with hsdef
  set ξ := BaseFreeTransference.seriesValue 8 seqA with hξ
  set aZ : ℕ → ℤ := fun n => (seqA n : ℤ) with haZ
  -- the series
  have hbe := BaseFreeTransference.isBaseExpansion_seriesValue (b := 8) (B := 5) seqA_le (by norm_num)
  have hsum : HasSum (fun n => (aZ n : ℝ) / ((8 : ℕ) : ℝ) ^ (n + 1)) ξ := by
    have h1 : HasSum (fun n => (seqA n : ℝ) / ((8 : ℕ) : ℝ) ^ (n + 1)) ξ := hbe.2.summable.hasSum
    simpa [haZ] using h1
  have ha0 : ∀ n, 0 ≤ aZ n := fun n => by simp [haZ]
  have ha1 : ∀ n, aZ n ≤ ((8 : ℕ) : ℤ) - 2 := fun n => by
    have := seqA_le n; simp only [haZ]; push_cast; omega
  have hmem : ∀ n, 0 ≤ CarryControl.tailVal 8 aZ ξ n ∧
      CarryControl.tailVal 8 aZ ξ n ≤ (((8 : ℕ) : ℝ) - 2) / (((8 : ℕ) : ℝ) - 1) :=
    fun n => CarryControl.tail_mem (b := 8) (by norm_num) ha0 ha1 hsum n
  set T : ℕ := 8 ^ s with hT
  set q0 : ℕ := 8 * T ^ 2 + 4 * T + 1 with hq0
  set A := CarryControl.prefixInt 8 aZ (32 ^ L)
  refine ⟨7 * 8 ^ (32 ^ L) * q0, 7 * A * q0 + (30 * T ^ 2 + 15 * T + 4), by positivity, ?_, ?_⟩
  · have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 7 * q0 ≤ 8 ^ 3 * T ^ 2 := by rw [hq0]; nlinarith
    have h2 : 7 * 8 ^ (32 ^ L) * q0 ≤ 8 ^ (10 * s + 3) := by
      calc 7 * 8 ^ (32 ^ L) * q0 = 8 ^ (32 ^ L) * (7 * q0) := by ring
        _ ≤ 8 ^ (32 ^ L) * (8 ^ 3 * T ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 8 ^ (10 * s + 3) := by
          rw [hT, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    exact_mod_cast h2
  · -- error term
    have hiter : ∀ j ≤ 8, CarryControl.tailVal 8 aZ ξ (32 ^ L) - rv s =
        (CarryControl.tailVal 8 aZ ξ (32 ^ L + j * (32 ^ L + 4)) - rv s) /
          (8 : ℝ) ^ (j * (8 * s + 4)) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ih (by omega), window_tail hL j (by omega)]
        rw [← hsdef, ← haZ]
        have hr : Fv s = rv s - rv s / (8 : ℝ) ^ (8 * s + 4) := by linarith [rv_eq s]
        rw [hr, show (j + 1) * (8 * s + 4) = j * (8 * s + 4) + (8 * s + 4) by ring, pow_add]
        field_simp
        ring
    have h8 := hiter 8 le_rfl
    have hlast := hmem (32 ^ L + 8 * (32 ^ L + 4))
    have hr0 := rv_pos s
    have hr1 := rv_lt_one s
    have habs : |CarryControl.tailVal 8 aZ ξ (32 ^ L + 8 * (32 ^ L + 4)) - rv s| < 1 := by
      rw [abs_lt]; constructor <;> norm_num at hlast <;> linarith [hlast.1, hlast.2]
    have hxi : ξ = ((A : ℝ) + CarryControl.tailVal 8 aZ ξ (32 ^ L)) / (8 : ℝ) ^ (32 ^ L) := by
      simp only [CarryControl.tailVal, A]; field_simp; ring_nf
    have hPq : ((7 * A * q0 + (30 * T ^ 2 + 15 * T + 4) : ℤ) : ℝ) / ((7 * 8 ^ (32 ^ L) * q0 : ℕ) : ℝ)
        = ((A : ℝ) + rv s) / (8 : ℝ) ^ (32 ^ L) := by
      rw [rv, hq0, hT]; push_cast
      field_simp
    rw [hPq, hxi, ← sub_div, add_sub_add_left_eq_sub, h8, div_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (8 : ℝ) ^ (8 * (8 * s + 4)) * (8 : ℝ) ^ (32 ^ L)),
      show 72 * s + 32 = 8 * (8 * s + 4) + 32 ^ L by omega, pow_add,
      div_lt_iff₀ (by positivity), inv_mul_cancel₀ (by positivity)]
    exact habs

/-- Irrationality bounds are monotone in the exponent. -/
lemma irrationalityBound_mono {ξ μ μ' : ℝ} (h : μ ≤ μ')
    (hb : HankelDigitRank.HasIrrationalityBound ξ μ) :
    HankelDigitRank.HasIrrationalityBound ξ μ' := by
  obtain ⟨c, hc, hbd⟩ := hb
  refine ⟨c, hc, fun q hq P => le_trans ?_ (hbd q hq P)⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hc.le

/-- **Real bound.** `ξ_8(a)` has no irrationality bound `μ < 36/5`: its irrationality exponent
is at least `36/5`, which exceeds the function-field bound `6` of `ff_approx_bound`. -/
theorem not_irrationalityBound {μ : ℝ} (hμ : μ < 36 / 5) :
    ¬ HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue 8 seqA) μ := by
  intro hb
  obtain ⟨c, hc, hbd⟩ := irrationalityBound_mono (le_max_left μ 0) hb
  set ν := max μ 0 with hν
  have hν0 : 0 ≤ ν := le_max_right _ _
  have hν1 : ν < 36 / 5 := max_lt hμ (by norm_num)
  set δ : ℝ := 72 - 10 * ν with hδ
  have hδ0 : 0 < δ := by linarith
  set ρ : ℝ := (8 : ℝ) ^ (-δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc hρ1
  -- a scale with `s ≥ n`
  set L := n + 1
  have hL : 1 ≤ L := by omega
  obtain ⟨hm, hs⟩ := window_facts hL
  set s := 32 ^ L / 8
  have hsn : n ≤ s := by
    have h1 : n < 32 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : 32 ^ L = 32 ^ n * 32 := pow_succ 32 n
    omega
  obtain ⟨q, P, hq, hqle, herr⟩ := real_approx hL
  have h1 := hbd q hq P
  -- lower bound for `q^{-ν}`
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : ((8 : ℝ) ^ (10 * s + 3)) ^ (-ν) ≤ (q : ℝ) ^ (-ν) :=
    Real.rpow_le_rpow_of_nonpos hqpos hqle (by linarith)
  have h3 : c * ((8 : ℝ) ^ (10 * s + 3)) ^ (-ν) < ((8 : ℝ) ^ (72 * s + 32))⁻¹ :=
    lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left h2 hc.le) h1) herr
  -- express everything as powers of `8`
  have e1 : ((8 : ℝ) ^ (10 * s + 3)) ^ (-ν) = (8 : ℝ) ^ (-(ν * (10 * s + 3 : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have e2 : ((8 : ℝ) ^ (72 * s + 32))⁻¹ = (8 : ℝ) ^ (-(72 * s + 32 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]; push_cast; ring_nf
  rw [e1, e2] at h3
  have h4 : c < (8 : ℝ) ^ (-(72 * s + 32 : ℝ) + ν * (10 * s + 3 : ℝ)) := by
    have hp : 0 < (8 : ℝ) ^ (ν * (10 * s + 3 : ℝ)) := by positivity
    have hinv : (8 : ℝ) ^ (-(ν * (10 * s + 3 : ℝ))) * (8 : ℝ) ^ (ν * (10 * s + 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    rw [Real.rpow_add (by norm_num)]
    calc c = c * (8 : ℝ) ^ (-(ν * (10 * s + 3 : ℝ))) * (8 : ℝ) ^ (ν * (10 * s + 3 : ℝ)) := by
          rw [mul_assoc, hinv, mul_one]
      _ < (8 : ℝ) ^ (-(72 * s + 32 : ℝ)) * (8 : ℝ) ^ (ν * (10 * s + 3 : ℝ)) :=
          mul_lt_mul_of_pos_right h3 hp
  have h5 : (8 : ℝ) ^ (-(72 * s + 32 : ℝ) + ν * (10 * s + 3 : ℝ)) ≤ (8 : ℝ) ^ (-δ * s) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hδ]; nlinarith
  have h6 : (8 : ℝ) ^ (-δ * s) = ρ ^ s := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h7 : ρ ^ s ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le hsn
  linarith

/-- **Separation.** For the sequence `seqA` (values in `{0,…,5}`, so `b = 8 ≥ B + 2`), the
function-field exponent of `f_a` is at most `6` while the irrationality exponent of `ξ_8(a)` is at
least `36/5`: the reverse of the base-free transference inequality fails. -/
theorem separation :
    (∀ n, seqA n ≤ 5) ∧
    (∀ {q : ℕ}, 14 ≤ q → ∀ {P Q : ℚ[X]}, Q.natDegree ≤ q → Q.coeff 0 ≠ 0 → P.natDegree < q →
      ∀ {M : ℕ}, (∀ n < M, PowerSeries.coeff n
        ((Q : PowerSeries ℚ) * HankelTransference.digitPowerSeries seqA - (P : PowerSeries ℚ))
          = 0) → M ≤ 6 * q + 38) ∧
    (∀ μ : ℝ, μ < 36 / 5 →
      ¬ HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue 8 seqA) μ) :=
  ⟨seqA_le, fun hq _ _ hQ hQ0 hP _ hM => ff_approx_bound hq hQ hQ0 hP hM,
    fun _ hμ => not_irrationalityBound hμ⟩

end AurifeuilleanSeparation
