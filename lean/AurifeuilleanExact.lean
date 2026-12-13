import Mathlib
import AurifeuilleanSeparation

/-!
# Exact irrationality exponents of `ξ_b(seqA)` in every base `b ≥ 7`

For the 2-automatic sequence `seqA` of `AurifeuilleanSeparation` (values in `{0,…,5}`):

* `exact_exponent`: `μ(ξ_8(seqA)) = 36/5`, and `μ(ξ_b(seqA)) = 6` for every `b ≥ 7`, `b ≠ 8`.

So the irrationality exponent of the number with a fixed automatic digit sequence depends on
the base, and it differs from the function-field exponent (`≤ 6`) in exactly one base.

The approximations are the repetition rationals `S_L` (the window completed by periodicity) and
the truncations `T_L` at the end of each window. A Liouville covering argument (`bound_of_cover`)
reduces the upper bound to a lower bound for the denominator of `S_L` in reduced form. That bound
is arithmetic: the period value is `N_b/D_b` with
`N_b = 4b²T⁴ − 2bT⁴ + 2T² − T + 4` and `D_b = (b − 1)(b²T⁴ + 1)`, `T = b^s`, and the integer
identity `cert_int` gives `gcd(N_b, D_b) ∣ (b − 1)(b² − 64)` (bounded unless `b = 8`). In base
`8` instead `N_8/D_8 = (30T² + 15T + 4)/(7(8T² + 4T + 1))`, where the numerator and the
denominator are coprime up to `7`. The `b`-adic part of the denominator is controlled by
`dvd_of_gcd_pow` and the run of zeros before each window.
-/

namespace AurifeuilleanExact

open AurifeuilleanSeparation Finset CarryControl

/-! ## The period value in base `b` -/

/-- Numerator of the period value: `N_b = 4b²T⁴ − 2bT⁴ + 2T² − T + 4`, `T = b^s`. -/
def Nb (b s : ℕ) : ℤ :=
  4 * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 4 - 2 * b * ((b : ℤ) ^ s) ^ 4 + 2 * ((b : ℤ) ^ s) ^ 2
    - (b : ℤ) ^ s + 4

/-- Denominator of the period value: `D_b = (b − 1)(b²T⁴ + 1)`, `T = b^s`. -/
def Dn (b s : ℕ) : ℕ := (b - 1) * (b ^ 2 * (b ^ s) ^ 4 + 1)

/-- The value of the purely periodic base-`b` expansion with period `w_s`. -/
noncomputable def Pib (b s : ℕ) : ℝ := (Nb b s : ℝ) / (Dn b s : ℝ)

/-- One period, as a base-`b` fraction. -/
noncomputable def Fvb (b s : ℕ) : ℝ := ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) / (b : ℝ) ^ (i + 1)

lemma Dn_real {b : ℕ} (hb : 1 ≤ b) (s : ℕ) :
    (Dn b s : ℝ) = ((b : ℝ) - 1) * ((b : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 4 + 1) := by
  unfold Dn; push_cast [Nat.cast_sub hb]; ring

lemma Dn_int {b : ℕ} (hb : 1 ≤ b) (s : ℕ) :
    (Dn b s : ℤ) = ((b : ℤ) - 1) * ((b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 4 + 1) := by
  unfold Dn; push_cast [Nat.cast_sub hb]; ring

lemma Dn_pos {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : 0 < Dn b s := by
  unfold Dn; have : 0 < b - 1 := by omega
  positivity

/-- `Π = F_v + b^{-v} Π`: the periodic expansion with period word `w_s` has value `N_b/D_b`. -/
theorem Pib_eq {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : Pib b s = Fvb b s + Pib b s / (b : ℝ) ^ (8 * s + 4) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have htel := word_telescope (1 / (b : ℝ)) s
  have hF : Fvb b s = (1 / b) * ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) * (1 / b) ^ i := by
    unfold Fvb; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, one_div_pow]; field_simp
  set T : ℝ := (b : ℝ) ^ s with hT
  have hTpos : 0 < T := by positivity
  have hp : ∀ a c : ℕ, (1 / (b : ℝ)) ^ (a * s + c) = (1 / b) ^ c / T ^ a := by
    intro a c
    rw [pow_add, mul_comm a s, pow_mul, one_div_pow (b : ℝ) s, hT, one_div_pow]; ring
  have hp8 : (b : ℝ) ^ (8 * s + 4) = (b : ℝ) ^ 4 * T ^ 8 := by rw [pow_add, pow_mul', hT]; ring
  rw [hp 2 2, hp 3 2, hp 4 3, hp 6 4, hp 7 4, hp 8 4] at htel
  have hx : (1 : ℝ) - 1 / b ≠ 0 := by
    rw [sub_ne_zero]; intro h; field_simp at h; linarith
  have hsum : ∑ i ∈ range (8 * s + 4), (wd s i : ℝ) * (1 / b) ^ i =
      (4 - 2 * (1 / b) + 2 * ((1 / b) ^ 2 / T ^ 2) - (1 / b) ^ 2 / T ^ 3 + 2 * ((1 / b) ^ 3 / T ^ 4)
        - 2 * ((1 / b) ^ 4 / T ^ 6) + (1 / b) ^ 4 / T ^ 7 - 4 * ((1 / b) ^ 4 / T ^ 8))
          / (1 - 1 / b) := by
    rw [← htel]; field_simp
  have hD : (Dn b s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos hb s).ne'
  rw [hF, hsum, hp8, Pib]
  rw [Dn_real (by omega)] at hD ⊢
  unfold Nb; push_cast; rw [← hT]
  field_simp
  ring

lemma Nb_pos {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : (0 : ℝ) < Nb b s := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hT : (1 : ℝ) ≤ (b : ℝ) ^ s := one_le_pow₀ (by linarith)
  unfold Nb; push_cast
  set T := (b : ℝ) ^ s
  have h1 : (2 : ℝ) * b ≤ 4 * b ^ 2 := by nlinarith
  nlinarith [pow_pos (by linarith : (0 : ℝ) < T) 4, mul_le_mul_of_nonneg_right h1
    (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 4)]

lemma Pib_pos {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : 0 < Pib b s := by
  unfold Pib
  exact div_pos (Nb_pos hb s) (by exact_mod_cast Dn_pos hb s)

lemma Pib_lt_one {b : ℕ} (hb : 7 ≤ b) (s : ℕ) : Pib b s < 1 := by
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  have hT : (1 : ℝ) ≤ (b : ℝ) ^ s := one_le_pow₀ (by linarith)
  have hD : (0 : ℝ) < Dn b s := by exact_mod_cast Dn_pos (by omega) s
  unfold Pib
  rw [div_lt_one hD, Dn_real (by omega)]
  unfold Nb; push_cast
  set T := (b : ℝ) ^ s
  have hT4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT
  have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hc : (4 : ℝ) * b ^ 2 - 2 * b + 3 ≤ (b - 1) * b ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ T ^ 4)]

lemma four_div_le_Fvb {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : 4 / (b : ℝ) ≤ Fvb b s := by
  unfold Fvb
  have h0 : (0 : ℕ) ∈ range (8 * s + 4) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun i => (wd s i : ℝ) / (b : ℝ) ^ (i + 1))
    (fun i _ => by positivity) h0
  simpa [wd_zero] using this

lemma four_div_le_Pib {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : 4 / (b : ℝ) ≤ Pib b s := by
  have h := Pib_eq hb s
  have h1 := four_div_le_Fvb hb s
  have h2 : 0 ≤ Pib b s / (b : ℝ) ^ (8 * s + 4) := div_nonneg (Pib_pos hb s).le (by positivity)
  linarith

/-! ## Tails in base `b` -/

/-- The digits of `seqA`, as integers. -/
def aZ (n : ℕ) : ℤ := (seqA n : ℤ)

lemma window_tail_b {b : ℕ} (hb : 0 < b) {L : ℕ} (hL : 1 ≤ L) {ξ : ℝ} (j : ℕ) (hj : j < 8) :
    tailVal b aZ ξ (32 ^ L + j * (32 ^ L + 4)) =
      Fvb b (32 ^ L / 8) + tailVal b aZ ξ (32 ^ L + (j + 1) * (32 ^ L + 4)) /
        (b : ℝ) ^ (8 * (32 ^ L / 8) + 4) := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hv : 8 * (32 ^ L / 8) + 4 = 32 ^ L + 4 := by omega
  rw [hv, tail_split hb _ ξ _ (32 ^ L + 4),
    show 32 ^ L + j * (32 ^ L + 4) + (32 ^ L + 4) = 32 ^ L + (j + 1) * (32 ^ L + 4) by ring]
  congr 1
  unfold Fvb
  rw [hv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hjv : j * (32 ^ L + 4) + i < 8 * (32 ^ L + 4) := by nlinarith
  unfold aZ
  rw [seqA_window hL (by omega) (by omega)]
  rw [show 32 ^ L + j * (32 ^ L + 4) + i - 32 ^ L = i + (32 ^ L + 4) * j by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  rw [Int.cast_natCast]

/-- A run of zero digits divides the tail by a power of `b`. -/
lemma tail_zero_run {b : ℕ} (hb : 0 < b) {ξ : ℝ} {n k : ℕ} (h0 : ∀ i < k, aZ (n + i) = 0) :
    tailVal b aZ ξ n = tailVal b aZ ξ (n + k) / (b : ℝ) ^ k := by
  rw [tail_split hb _ ξ n k, Finset.sum_eq_zero (fun i hi => by
    rw [h0 i (Finset.mem_range.mp hi)]; simp), zero_add]

/-- A run of zero digits multiplies the prefix integer by a power of `b`. -/
lemma prefix_zero_run (b : ℤ) {n k : ℕ} (h0 : ∀ i < k, aZ (n + i) = 0) :
    prefixInt b aZ (n + k) = b ^ k * prefixInt b aZ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by ring, prefixInt, ih (fun i hi => h0 i (by omega)),
      h0 k (by omega)]
    ring

lemma gap_zero {L : ℕ} (i : ℕ) (hi : i < 23 * 32 ^ L - 32) :
    aZ (9 * 32 ^ L + 32 + i) = 0 := by
  unfold aZ
  have h := seqA_gap (L := L) (n := 9 * 32 ^ L + 32 + i) (by omega) (by rw [pow_succ]; omega)
  simp [h]

/-- The `b`-adic part: `b^{s+1}` divides the prefix integer at each window start. -/
lemma pow_dvd_prefix (b : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    b ^ (32 ^ L / 8 + 1) ∣ prefixInt b aZ (32 ^ L) := by
  rcases Nat.lt_or_ge L 2 with h | h
  · have : L = 1 := by omega
    subst this
    have h0 : ∀ i < 32, aZ (0 + i) = 0 := fun i hi => by
      unfold aZ; rw [seqA_small (by omega)]; simp
    rw [show (32 : ℕ) ^ 1 = 0 + 32 by norm_num, prefix_zero_run b h0]
    simp [prefixInt]
  · obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have hk := pow32_ge k (by omega)
    have hsplit : 32 ^ (k + 1) = (9 * 32 ^ k + 32) + (23 * 32 ^ k - 32) := by
      rw [pow_succ]; omega
    rw [hsplit, prefix_zero_run b (fun i hi => gap_zero i hi)]
    apply Dvd.dvd.mul_right
    apply pow_dvd_pow
    rw [← hsplit, pow_succ]; omega

/-! ## The two approximant families in base `b` -/

/-- `ξ_b(seqA)`. -/
noncomputable abbrev xi (b : ℕ) : ℝ := BaseFreeTransference.seriesValue b seqA

lemma hasSum_xi {b : ℕ} (hb : 7 ≤ b) :
    HasSum (fun n => (aZ n : ℝ) / ((b : ℕ) : ℝ) ^ (n + 1)) (xi b) := by
  have hbe := BaseFreeTransference.isBaseExpansion_seriesValue (b := b) (B := 5) seqA_le (by omega)
  have h1 : HasSum (fun n => (seqA n : ℝ) / ((b : ℕ) : ℝ) ^ (n + 1)) (xi b) :=
    hbe.2.summable.hasSum
  simpa [aZ] using h1

lemma tail_bounds {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    0 ≤ tailVal b aZ (xi b) n ∧ tailVal b aZ (xi b) n < 1 := by
  have ha0 : ∀ n, 0 ≤ aZ n := fun n => by simp [aZ]
  have ha1 : ∀ n, aZ n ≤ ((b : ℕ) : ℤ) - 2 := fun n => by
    have := seqA_le n; simp only [aZ]; omega
  have h := tail_mem (b := b) (by omega) ha0 ha1 (hasSum_xi hb) n
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨h.1, lt_of_le_of_lt h.2 ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma xi_eq {b : ℕ} (hb : 0 < b) (n : ℕ) :
    xi b = ((prefixInt b aZ n : ℝ) + tailVal b aZ (xi b) n) / (b : ℝ) ^ n := by
  have : (b : ℝ) ^ n ≠ 0 := by positivity
  unfold tailVal; field_simp; ring

/-- The tail at the end of a window: `T_{9m+32} = T_{32m} / b^{23m−32}`. -/
lemma tail_end {b : ℕ} (hb : 0 < b) {L : ℕ} (hL : 1 ≤ L) :
    tailVal b aZ (xi b) (9 * 32 ^ L + 32) =
      tailVal b aZ (xi b) (32 ^ (L + 1)) / (b : ℝ) ^ (23 * 32 ^ L - 32) := by
  have hm := pow32_ge L hL
  rw [tail_zero_run hb (fun i hi => gap_zero i hi)]
  congr 2; rw [pow_succ]; omega

/-- The first digit of the next window is `4`. -/
lemma tail_next_ge {b : ℕ} (hb : 7 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    4 / (b : ℝ) ≤ tailVal b aZ (xi b) (32 ^ (L + 1)) := by
  have hd : aZ (32 ^ (L + 1)) = 4 := by
    have hm := pow32_ge (L + 1) (by omega)
    unfold aZ; rw [seqA_window (L := L + 1) (by omega) le_rfl (by omega)]
    simp [wd_zero]
  have h1 := tailVal_succ b aZ (xi b) (32 ^ (L + 1))
  have h2 := (tail_bounds hb (32 ^ (L + 1) + 1)).1
  rw [hd] at h1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_iff₀ hb0]; push_cast at h1; linarith

/-- The truncation `T_L = A_{9m+32}/b^{9m+32}`: error between `4 b^{-(32m+1)}` and `b^{-32m}`. -/
theorem T_err {b : ℕ} (hb : 7 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ ≤
        xi b - (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) ∧
      xi b - (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) ≤
        ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ := by
  have hm := pow32_ge L hL
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hx := xi_eq (b := b) (by omega) (9 * 32 ^ L + 32)
  have hpow : (b : ℝ) ^ (9 * 32 ^ L + 32) * (b : ℝ) ^ (23 * 32 ^ L - 32) =
      (b : ℝ) ^ (32 * 32 ^ L) := by rw [← pow_add]; congr 1; omega
  have he : xi b - (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) =
      tailVal b aZ (xi b) (32 ^ (L + 1)) / (b : ℝ) ^ (32 * 32 ^ L) := by
    conv_lhs => rw [hx]
    rw [tail_end (by omega) hL, ← hpow]; field_simp; ring
  rw [he]
  have h1 := tail_next_ge hb hL
  have h2 := (tail_bounds hb (32 ^ (L + 1))).2
  have hp : (0 : ℝ) < (b : ℝ) ^ (32 * 32 ^ L) := by positivity
  constructor
  · rw [pow_succ, mul_inv, ← mul_assoc, le_div_iff₀ hp]
    calc 4 * ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ * (b : ℝ)⁻¹ * (b : ℝ) ^ (32 * 32 ^ L) = 4 / b := by
          field_simp
      _ ≤ _ := h1
  · rw [div_le_iff₀ hp, inv_mul_cancel₀ hp.ne']; exact h2.le

/-- The repetition approximant `S_L = (A_m + Π)/b^m`: error between `b^{-(9m+33)}` and
`b^{-(9m+32)}`. -/
theorem S_err {b : ℕ} (hb : 7 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    |xi b - ((prefixInt b aZ (32 ^ L) : ℝ) + Pib b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L)| <
        ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ ∧
      ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ ≤
        |xi b - ((prefixInt b aZ (32 ^ L) : ℝ) + Pib b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L)| := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set s := 32 ^ L / 8 with hsdef
  set τ := tailVal b aZ (xi b) with hτ
  have hiter : ∀ j ≤ 8, τ (32 ^ L) - Pib b s =
      (τ (32 ^ L + j * (32 ^ L + 4)) - Pib b s) / (b : ℝ) ^ (j * (8 * s + 4)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), hτ, window_tail_b (by omega) hL j (by omega), ← hsdef]
      have hr : Fvb b s = Pib b s - Pib b s / (b : ℝ) ^ (8 * s + 4) := by
        linarith [Pib_eq (b := b) (by omega) s]
      rw [hr, show (j + 1) * (8 * s + 4) = j * (8 * s + 4) + (8 * s + 4) by ring, pow_add]
      field_simp
      ring
  have h8 := hiter 8 le_rfl
  have hidx : 32 ^ L + 8 * (32 ^ L + 4) = 9 * 32 ^ L + 32 := by ring
  rw [hidx] at h8
  have hx := xi_eq (b := b) (by omega) (32 ^ L)
  have hpow : (b : ℝ) ^ (8 * (8 * s + 4)) * (b : ℝ) ^ (32 ^ L) = (b : ℝ) ^ (9 * 32 ^ L + 32) := by
    rw [← pow_add]; congr 1; omega
  have he : xi b - ((prefixInt b aZ (32 ^ L) : ℝ) + Pib b s) / (b : ℝ) ^ (32 ^ L) =
      (τ (9 * 32 ^ L + 32) - Pib b s) / (b : ℝ) ^ (9 * 32 ^ L + 32) := by
    conv_lhs => rw [hx]
    rw [← sub_div, add_sub_add_left_eq_sub, ← hτ, h8, div_div, hpow]
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (9 * 32 ^ L + 32))]
  have ht := tail_bounds hb (9 * 32 ^ L + 32)
  have hP0 := Pib_pos (b := b) (by omega) s
  have hP1 := Pib_lt_one hb s
  have hP4 := four_div_le_Pib (b := b) (by omega) s
  have hp : (0 : ℝ) < (b : ℝ) ^ (9 * 32 ^ L + 32) := by positivity
  constructor
  · rw [div_lt_iff₀ hp, inv_mul_cancel₀ hp.ne', abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · -- the tail at the window end is at most `b^{-(23m−32)} ≤ 1/b`
    have hte : τ (9 * 32 ^ L + 32) ≤ 1 / (b : ℝ) := by
      rw [hτ, tail_end (by omega) hL]
      have h2 := (tail_bounds hb (32 ^ (L + 1))).2
      have h3 : (b : ℝ) ≤ (b : ℝ) ^ (23 * 32 ^ L - 32) :=
        le_self_pow₀ (by linarith) (by omega)
      have h0 := (tail_bounds hb (32 ^ (L + 1))).1
      rw [div_le_div_iff₀ (by positivity) hb0]
      nlinarith
    have hlow : 1 / (b : ℝ) ≤ |τ (9 * 32 ^ L + 32) - Pib b s| := by
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : 4 / (b : ℝ) = 4 * (1 / b) := by ring
      have hpos : (0 : ℝ) < 1 / b := by positivity
      linarith
    rw [pow_succ, mul_inv, le_div_iff₀ hp]
    calc ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ * (b : ℝ)⁻¹ * (b : ℝ) ^ (9 * 32 ^ L + 32) = 1 / b := by
          field_simp
      _ ≤ _ := hlow

/-! ## Arithmetic: denominators of the repetition approximants -/

/-- If `d ∣ b^M` and the part of `d` that divides `b^k` divides `c`, where `c b ∣ b^k`, then
`d ∣ c`. -/
lemma dvd_of_gcd_pow {b d c M k : ℕ} (hb : 0 < b) (hd : d ∣ b ^ M) (he : Nat.gcd d (b ^ k) ∣ c)
    (hc : c * b ∣ b ^ k) : d ∣ c := by
  set e := Nat.gcd d (b ^ k) with hedef
  have he0 : 0 < e := Nat.gcd_pos_of_pos_right _ (by positivity)
  have hed : e ∣ d := Nat.gcd_dvd_left _ _
  obtain ⟨d', hd'⟩ := hed
  have heb : e * b ∣ b ^ k := dvd_trans (Nat.mul_dvd_mul_right he b) hc
  have h1 : Nat.gcd d (e * b) ∣ e := by
    rw [hedef]; exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) heb)
  rw [hd', Nat.gcd_mul_left] at h1
  have h2 : Nat.gcd d' b = 1 := by
    have h3 : e * Nat.gcd d' b ∣ e * 1 := by simpa using h1
    exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left he0).mp h3)
  have h4 : Nat.Coprime d' (b ^ M) := Nat.Coprime.pow_right M h2
  have h5 : d' ∣ b ^ M := dvd_trans (Dvd.intro_left e hd'.symm) hd
  have h6 : d' = 1 := Nat.Coprime.eq_one_of_dvd h4 h5
  rw [hd', h6, mul_one]; exact he

lemma natCast_dvd_of_int {n m : ℕ} (h : (n : ℤ) ∣ (m : ℤ)) : n ∣ m := Int.natCast_dvd_natCast.mp h

/-- A divisor of `4` and of `b^s` (`s ≥ 3`), times `b`, still divides `b^s`. -/
lemma mul_dvd_pow_of_dvd_four {b s c : ℕ} (hs : 3 ≤ s) (hcs : c ∣ b ^ s) (hc4 : c ∣ 4) :
    c * b ∣ b ^ s := by
  have hc : c = 1 ∨ c = 2 ∨ c = 4 := by
    have := Nat.le_of_dvd (by norm_num) hc4
    interval_cases c <;> simp_all
  have h2b : c ≠ 1 → 2 ∣ b := by
    intro h1
    have h2c : 2 ∣ c := by rcases hc with h | h | h <;> simp_all
    exact Nat.prime_two.dvd_of_dvd_pow (dvd_trans h2c hcs)
  rcases hc with h | h | h
  · subst h; rw [one_mul]; exact dvd_pow_self b (by omega)
  · subst h
    obtain ⟨d, rfl⟩ := h2b (by norm_num)
    have : 2 * (2 * d) ∣ (2 * d) ^ 2 := ⟨d, by ring⟩
    exact dvd_trans this (pow_dvd_pow _ (by omega))
  · subst h
    obtain ⟨d, rfl⟩ := h2b (by norm_num)
    have : 4 * (2 * d) ∣ (2 * d) ^ 3 := ⟨d ^ 2, by ring⟩
    exact dvd_trans this (pow_dvd_pow _ hs)

/-- The `b`-adic part of `A D + (4 + b^s Q)` divides `4` when `b^k ∣ A`, `k ≥ s ≥ 3`. -/
lemma gcd_pow_dvd_four {b s k M : ℕ} (hb : 0 < b) (hs : 3 ≤ s) (hk : s ≤ k) {A D Q : ℤ}
    (hA : (b : ℤ) ^ k ∣ A) :
    Int.gcd (A * D + (4 + (b : ℤ) ^ s * Q)) ((b : ℤ) ^ M) ∣ 4 := by
  set N := 4 + (b : ℤ) ^ s * Q with hN
  set c := Int.gcd 4 ((b : ℤ) ^ s) with hcdef
  have hcs : c ∣ b ^ s := by
    have : (c : ℤ) ∣ ((b ^ s : ℕ) : ℤ) := by push_cast; exact Int.gcd_dvd_right _ _
    exact natCast_dvd_of_int this
  have hc4 : c ∣ 4 := by
    have : (c : ℤ) ∣ ((4 : ℕ) : ℤ) := by push_cast; exact Int.gcd_dvd_left _ _
    exact natCast_dvd_of_int this
  have hcbs : c * b ∣ b ^ s := mul_dvd_pow_of_dvd_four hs hcs hc4
  have hcb : c * b ∣ b ^ k := dvd_trans hcbs (pow_dvd_pow b hk)
  have hpow : ∀ j, ((b : ℤ) ^ j) = ((b ^ j : ℕ) : ℤ) := fun j => by push_cast; rfl
  -- step 1: `gcd(N, b^k) ∣ c`
  set d1 := Int.gcd N ((b : ℤ) ^ k) with hd1
  have hd1k : d1 ∣ b ^ k := natCast_dvd_of_int (by rw [← hpow]; exact Int.gcd_dvd_right _ _)
  have hd1c : d1 ∣ c := by
    refine dvd_of_gcd_pow hb hd1k ?_ hcbs
    rw [hcdef]
    apply Int.dvd_gcd
    · have g1 : ((Nat.gcd d1 (b ^ s) : ℕ) : ℤ) ∣ N :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left _ _)
      have g2 : ((Nat.gcd d1 (b ^ s) : ℕ) : ℤ) ∣ (b : ℤ) ^ s := by
        rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have : (4 : ℤ) = N - (b : ℤ) ^ s * Q := by rw [hN]; ring
      rw [this]; exact dvd_sub g1 (Dvd.dvd.mul_right g2 _)
    · rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  -- step 2: `gcd(A D + N, b^M) ∣ c`
  set d2 := Int.gcd (A * D + N) ((b : ℤ) ^ M) with hd2
  have hd2M : d2 ∣ b ^ M := natCast_dvd_of_int (by rw [← hpow]; exact Int.gcd_dvd_right _ _)
  have hd2c : d2 ∣ c := by
    refine dvd_of_gcd_pow hb hd2M (dvd_trans ?_ hd1c) hcb
    rw [hd1]
    have g2 : ((Nat.gcd d2 (b ^ k) : ℕ) : ℤ) ∣ (b : ℤ) ^ k := by
      rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    apply Int.dvd_gcd _ g2
    have g1 : ((Nat.gcd d2 (b ^ k) : ℕ) : ℤ) ∣ A * D + N :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left _ _)
    have : N = (A * D + N) - A * D := by ring
    rw [this]; exact dvd_sub g1 (Dvd.dvd.mul_right (dvd_trans g2 hA) _)
  exact dvd_trans hd2c hc4

/-- Cross-multiplied equality of fractions bounds the denominator by the gcd. -/
lemma denom_le_gcd {B X p : ℤ} {q : ℕ} (hq : 0 < q) (hB : 0 < B) (h : p * B = q * X) :
    B ≤ q * (Int.gcd B X : ℤ) := by
  have h1 : B ∣ (q : ℤ) * B := dvd_mul_left _ _
  have h2 : B ∣ (q : ℤ) * X := ⟨p, by rw [← h]; ring⟩
  have h3 : B ∣ ((Int.gcd ((q : ℤ) * B) ((q : ℤ) * X) : ℕ) : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [Int.gcd_mul_left, Int.natAbs_natCast] at h3
  push_cast at h3
  have hg : 0 < Int.gcd B X := Int.gcd_pos_of_ne_zero_left _ hB.ne'
  exact Int.le_of_dvd (by positivity) h3

/-- **Denominator bound.** If `p/q = (A D + N)/(b^M D)` with `N = 4 + b^s Q`, `b^k ∣ A` (`k ≥ s ≥ 3`), and
`gcd(D, N) ∣ G`, then `b^M D ≤ 4 G q`. -/
theorem S_denom {b s k M : ℕ} (hb : 0 < b) (hs : 3 ≤ s) (hk : s ≤ k) {A D Q : ℤ} (hA : (b : ℤ) ^ k ∣ A)
    (hD : 0 < D) {G : ℕ} (hG0 : 0 < G) (hG : Int.gcd D (4 + (b : ℤ) ^ s * Q) ∣ G)
    {q : ℕ} (hq : 0 < q) {p : ℤ}
    (h : p * ((b : ℤ) ^ M * D) = q * (A * D + (4 + (b : ℤ) ^ s * Q))) :
    (b : ℤ) ^ M * D ≤ q * (4 * G) := by
  set N := 4 + (b : ℤ) ^ s * Q
  have hB : 0 < (b : ℤ) ^ M * D := by positivity
  have h1 := denom_le_gcd hq hB h
  -- `gcd(b^M D, X) ≤ gcd(b^M, X) gcd(D, X)`
  have h2 : Int.gcd ((b : ℤ) ^ M * D) (A * D + N) ∣
      Int.gcd ((b : ℤ) ^ M) (A * D + N) * Int.gcd D (A * D + N) := by
    simp only [Int.gcd, Int.natAbs_mul]
    rw [Nat.gcd_comm, Nat.gcd_comm (Int.natAbs ((b : ℤ) ^ M)), Nat.gcd_comm (Int.natAbs D)]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have h3 : Int.gcd ((b : ℤ) ^ M) (A * D + N) ∣ 4 := by
    rw [Int.gcd_comm]; exact gcd_pow_dvd_four hb hs hk hA
  have h4 : Int.gcd D (A * D + N) = Int.gcd D N := by
    rw [show A * D + N = N + D * A by ring, Int.gcd_add_mul_left_right]
  rw [h4] at h2
  have h5 : Int.gcd ((b : ℤ) ^ M * D) (A * D + N) ≤ 4 * G := by
    refine le_trans (Nat.le_of_dvd (by positivity) (dvd_trans h2 (Nat.mul_dvd_mul h3 hG))) le_rfl
  have h6 : ((Int.gcd ((b : ℤ) ^ M * D) (A * D + N) : ℕ) : ℤ) ≤ 4 * G := by exact_mod_cast h5
  calc (b : ℤ) ^ M * D ≤ q * (Int.gcd ((b : ℤ) ^ M * D) (A * D + N) : ℤ) := h1
    _ ≤ q * (4 * G) := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The arithmetic certificate.** With `N = 4b²t⁴ − 2bt⁴ + 2t² − t + 4` and
`D = (b − 1)(b²t⁴ + 1)`: `U N + V D = b² t⁹ (b − 1)(b² − 64)`. -/
theorem cert_int (b t : ℤ) :
    ((b - 1) * (8 * t ^ 2 + 4 * t + 1) * (2 * b * t ^ 3 + 2 * t - 1)) *
        (4 * b ^ 2 * t ^ 4 - 2 * b * t ^ 4 + 2 * t ^ 2 - t + 4) +
      (b ^ 2 * t ^ 5 - t * (8 * t ^ 2 + 4 * t + 1) * (2 * t - 1) ^ 2
        - 4 * (8 * t ^ 2 + 4 * t + 1) * (2 * b * t ^ 3 + 2 * t - 1)) *
        ((b - 1) * (b ^ 2 * t ^ 4 + 1)) =
      b ^ 2 * t ^ 9 * ((b - 1) * (b ^ 2 - 64)) := by ring

lemma Nb_eq (b s : ℕ) :
    Nb b s = 4 + (b : ℤ) ^ s *
      (4 * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 3 - 2 * b * ((b : ℤ) ^ s) ^ 3 + 2 * (b : ℤ) ^ s - 1) := by
  unfold Nb; ring

/-- Away from base `8`, the period fraction `N_b/D_b` reduces by a bounded factor only. -/
theorem gcd_Dn_Nb {b : ℕ} (hb : 2 ≤ b) (s : ℕ) :
    Int.gcd (Dn b s) (Nb b s) ∣ Int.natAbs (((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 64)) := by
  set g := Int.gcd (Dn b s) (Nb b s)
  have hgD : (g : ℤ) ∣ (Dn b s : ℤ) := Int.gcd_dvd_left _ _
  have hgN : (g : ℤ) ∣ Nb b s := Int.gcd_dvd_right _ _
  rw [Dn_int (by omega)] at hgD
  set t : ℤ := (b : ℤ) ^ s with ht
  have hcert := cert_int (b : ℤ) t
  have h1 : (g : ℤ) ∣ (b : ℤ) ^ 2 * t ^ 9 * (((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 64)) := by
    rw [← hcert]
    exact dvd_add (Dvd.dvd.mul_left (by simpa [Nb] using hgN) _) (Dvd.dvd.mul_left hgD _)
  have hcopD : IsCoprime (((b : ℤ) - 1) * ((b : ℤ) ^ 2 * t ^ 4 + 1)) (b : ℤ) :=
    ⟨-1, ((b : ℤ) - 1) * b * t ^ 4 + 1, by ring⟩
  have hcop : IsCoprime (g : ℤ) ((b : ℤ) ^ 2 * t ^ 9) := by
    have : (b : ℤ) ^ 2 * t ^ 9 = (b : ℤ) ^ (2 + 9 * s) := by rw [ht, pow_add, pow_mul']
    rw [this]
    exact (IsCoprime.pow_right hcopD).of_isCoprime_of_dvd_left hgD
  have h2 : (g : ℤ) ∣ ((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 64) := hcop.dvd_of_dvd_mul_left h1
  exact Int.ofNat_dvd_left.mp h2

/-- In base `8`, `(30T² + 15T + 4)/(7(8T² + 4T + 1))` reduces by a factor dividing `7`. -/
theorem gcd_base8 (T : ℤ) :
    Int.gcd (7 * (8 * T ^ 2 + 4 * T + 1)) (4 + T * (30 * T + 15)) ∣ 7 := by
  set g := Int.gcd (7 * (8 * T ^ 2 + 4 * T + 1)) (4 + T * (30 * T + 15))
  have hgD : (g : ℤ) ∣ 7 * (8 * T ^ 2 + 4 * T + 1) := Int.gcd_dvd_left _ _
  have hgN : (g : ℤ) ∣ 4 + T * (30 * T + 15) := Int.gcd_dvd_right _ _
  have hcop : IsCoprime (4 + T * (30 * T + 15)) (8 * T ^ 2 + 4 * T + 1) := ⟨4, -15, by ring⟩
  have h2 : (g : ℤ) ∣ 7 := (hcop.of_isCoprime_of_dvd_left hgN).dvd_of_dvd_mul_right hgD
  exact Int.ofNat_dvd_left.mp h2

/-! ## The real Liouville covering argument -/

/-- Two distinct fractions `p/q ≠ P/B` are at distance at least `1/(qB)`. -/
lemma liouville_real {p P : ℤ} {q B : ℕ} (hq : 0 < q) (hB : 0 < B)
    (hne : (p : ℝ) / q ≠ (P : ℝ) / B) : 1 / ((q : ℝ) * B) ≤ |(p : ℝ) / q - (P : ℝ) / B| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hz : p * (B : ℤ) - P * q ≠ 0 := by
    intro h; apply hne
    rw [div_eq_div_iff hqpos.ne' hBpos.ne']
    have : ((p * (B : ℤ) : ℤ) : ℝ) = ((P * q : ℤ) : ℝ) := by rw [sub_eq_zero.mp h]
    push_cast at this; linarith
  have hint : (1 : ℝ) ≤ |((p * (B : ℤ) - P * q : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have he : (p : ℝ) / q - (P : ℝ) / B = ((p * (B : ℤ) - P * q : ℤ) : ℝ) / ((q : ℝ) * B) := by
    push_cast; field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * B)]
  exact div_le_div_of_nonneg_right hint (by positivity)

/-- **Covering lemma.** If every `q` is covered by an approximation `P_k/B_k` with
`2 q B_k E_k ≤ 1` and `2 c B_k q ≤ q^μ`, and approximations equal to some `P_k/B_k` satisfy the
bound directly, then `ξ` has irrationality bound `μ` with constant `c`. -/
theorem bound_of_cover {ι : Type*} {ξ μ c : ℝ} (hc : 0 < c) (P : ι → ℤ) (B : ι → ℕ)
    (E : ι → ℝ) (hB : ∀ k, 0 < B k) (hE : ∀ k, |ξ - (P k : ℝ) / B k| ≤ E k)
    (heq : ∀ k (q : ℕ), 0 < q → ∀ p : ℤ, (p : ℝ) / q = (P k : ℝ) / B k →
      c ≤ (q : ℝ) ^ μ * |ξ - (p : ℝ) / q|)
    (hcov : ∀ q : ℕ, 0 < q → ∃ k, 2 * (q : ℝ) * B k * E k ≤ 1 ∧ 2 * c * B k * q ≤ (q : ℝ) ^ μ) :
    HankelDigitRank.HasIrrationalityBound ξ μ := by
  refine ⟨c, hc, fun q hq p => ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqμ : 0 < (q : ℝ) ^ μ := Real.rpow_pos_of_pos hqpos μ
  rw [Real.rpow_neg hqpos.le, ← div_eq_mul_inv, div_le_iff₀ hqμ, mul_comm]
  obtain ⟨k, h1, h2⟩ := hcov q hq
  by_cases hpk : (p : ℝ) / q = (P k : ℝ) / B k
  · exact heq k q hq p hpk
  · have hBpos : (0 : ℝ) < B k := by exact_mod_cast hB k
    have hl := liouville_real hq (hB k) hpk
    have htri : |(p : ℝ) / q - (P k : ℝ) / B k| ≤ |ξ - (p : ℝ) / q| + |ξ - (P k : ℝ) / B k| := by
      have := abs_sub_le ((p : ℝ) / q) ξ ((P k : ℝ) / B k)
      rw [abs_sub_comm ((p : ℝ) / q) ξ] at this; exact this
    have hEk : E k ≤ 1 / (2 * q * B k) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hlow : 1 / (2 * (q : ℝ) * B k) ≤ |ξ - (p : ℝ) / q| := by
      have : 1 / ((q : ℝ) * B k) = 2 * (1 / (2 * q * B k)) := by field_simp
      linarith [hE k]
    have hc' : c ≤ (q : ℝ) ^ μ * (1 / (2 * q * B k)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    exact hc'.trans (mul_le_mul_of_nonneg_left hlow hqμ.le)

lemma pow_le_rpow_of_one_le {x : ℝ} (hx : 1 ≤ x) {μ : ℝ} {n : ℕ} (h : (n : ℝ) ≤ μ) :
    x ^ n ≤ x ^ μ := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx h

/-- **Upper bound from the repetition approximants.** Suppose `P_S(L)/B_S(L)` represents
`S_L = (A_m + Π)/b^m` with `B_S(L) ≤ b^{2m}`, and every fraction equal to `S_L` has a denominator
with `c₀ ≤ q^μ b^{-(9m+33)}`. Then `ξ_b(seqA)` has irrationality bound `μ` (for `μ ≥ 6`). -/
theorem bound_of_S {b : ℕ} (hb : 7 ≤ b) {μ c0 : ℝ} (hμ : 6 ≤ μ) (hc0 : 0 < c0)
    (PS : ℕ → ℤ) (BS : ℕ → ℕ) (hBpos : ∀ L, 0 < BS L)
    (hval : ∀ L, 1 ≤ L → (PS L : ℝ) / BS L =
      ((prefixInt b aZ (32 ^ L) : ℝ) + Pib b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L))
    (hBle : ∀ L, 1 ≤ L → BS L ≤ b ^ (2 * 32 ^ L))
    (heqS : ∀ L, 1 ≤ L → ∀ q : ℕ, 0 < q → ∀ p : ℤ, (p : ℝ) / q = (PS L : ℝ) / BS L →
      c0 ≤ (q : ℝ) ^ μ * ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹) :
    HankelDigitRank.HasIrrationalityBound (xi b) μ := by
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  set c : ℝ := min c0 (1 / (2 * (b : ℝ) ^ 64)) with hcdef
  have hc : 0 < c := lt_min hc0 (by positivity)
  have hcc0 : c ≤ c0 := min_le_left _ _
  have hc64 : c ≤ 1 / (2 * (b : ℝ) ^ 64) := min_le_right _ _
  have hc1 : 2 * c ≤ 1 := by
    have : 1 / (2 * (b : ℝ) ^ 64) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (1 : ℝ) ≤ (b : ℝ) ^ 64 := one_le_pow₀ hb1
      linarith
    linarith
  let ι := Bool × {L : ℕ // 1 ≤ L}
  let P : ι → ℤ := fun i => cond i.1 (PS i.2.1) (prefixInt b aZ (9 * 32 ^ i.2.1 + 32))
  let B : ι → ℕ := fun i => cond i.1 (BS i.2.1) (b ^ (9 * 32 ^ i.2.1 + 32))
  let E : ι → ℝ := fun i => cond i.1 ((b : ℝ) ^ (9 * 32 ^ i.2.1 + 32))⁻¹
    ((b : ℝ) ^ (32 * 32 ^ i.2.1))⁻¹
  have hq6 : ∀ q : ℕ, 0 < q → (q : ℝ) ^ 6 ≤ (q : ℝ) ^ μ := fun q hq =>
    pow_le_rpow_of_one_le (by exact_mod_cast hq) (by norm_num; linarith)
  refine bound_of_cover hc P B E ?_ ?_ ?_ ?_
  · rintro ⟨_ | _, L, hL⟩
    · exact pow_pos (by omega) _
    · exact hBpos L
  · rintro ⟨_ | _, L, hL⟩
    · have h := (T_err hb hL)
      show |xi b - (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) / ((b ^ (9 * 32 ^ L + 32) : ℕ) : ℝ)| ≤
        ((b : ℝ) ^ (32 * 32 ^ L))⁻¹
      push_cast
      have hpos : (0 : ℝ) ≤ 4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ := by positivity
      rw [abs_of_nonneg (by linarith [h.1])]; exact h.2
    · show |xi b - (PS L : ℝ) / (BS L : ℝ)| ≤ ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹
      rw [hval L hL]; exact (S_err hb hL).1.le
  · rintro ⟨_ | _, L, hL⟩ q hq p hpq
    · -- the truncation: compare with `S_L`
      change (p : ℝ) / q = (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) /
        ((b ^ (9 * 32 ^ L + 32) : ℕ) : ℝ) at hpq
      push_cast at hpq
      have hm := pow32_ge L hL
      have hT := T_err hb hL
      have hS := S_err hb hL
      rw [← hval L hL] at hS
      set RT := (prefixInt b aZ (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32)
      set RS := (PS L : ℝ) / (BS L : ℝ)
      have hTabs : |xi b - RT| ≤ ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ := by
        rw [abs_of_nonneg (by linarith [hT.1, (by positivity : (0 : ℝ) ≤
          4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹)])]; exact hT.2
      have hlt : ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ < ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := by
        apply inv_strictAnti₀ (by positivity)
        exact pow_lt_pow_right₀ (by linarith) (by omega)
      have hne : (p : ℝ) / q ≠ RS := by
        intro h; rw [hpq] at h; rw [h] at hTabs; linarith [hS.2]
      have hl := liouville_real hq (hBpos L) hne
      have htri : |(p : ℝ) / q - RS| ≤ |xi b - (p : ℝ) / q| + |xi b - RS| := by
        have := abs_sub_le ((p : ℝ) / q) (xi b) RS
        rw [abs_sub_comm ((p : ℝ) / q) (xi b)] at this; exact this
      have hl' : 1 / ((q : ℝ) * BS L) ≤ |RT - RS| := by rw [hpq] at hl; exact hl
      rw [hpq] at htri ⊢
      have hle2 : ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ ≤ ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hb1 (by omega)
      -- so `b^{9m+32} ≤ 2 q B_S ≤ 2 q b^{2m}`
      have hqB : (b : ℝ) ^ (9 * 32 ^ L + 32) ≤ 2 * ((q : ℝ) * BS L) := by
        have hsum : 1 / ((q : ℝ) * BS L) ≤ 2 * ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ := by
          linarith [hS.1, hl']
        have hqBpos : (0 : ℝ) < q * BS L := by
          have : (0 : ℝ) < BS L := by exact_mod_cast hBpos L
          positivity
        rw [div_le_iff₀ hqBpos] at hsum
        have hp : (0 : ℝ) < (b : ℝ) ^ (9 * 32 ^ L + 32) := by positivity
        calc (b : ℝ) ^ (9 * 32 ^ L + 32) = (b : ℝ) ^ (9 * 32 ^ L + 32) * 1 := by ring
          _ ≤ (b : ℝ) ^ (9 * 32 ^ L + 32) *
              (2 * ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ * ((q : ℝ) * BS L)) :=
            mul_le_mul_of_nonneg_left hsum hp.le
          _ = 2 * ((q : ℝ) * BS L) := by field_simp
      have hBSle : (BS L : ℝ) ≤ (b : ℝ) ^ (2 * 32 ^ L) := by exact_mod_cast hBle L hL
      have hq6m : (b : ℝ) ^ (6 * 32 ^ L) ≤ q := by
        have h1 : (b : ℝ) ^ (9 * 32 ^ L + 32) =
            (b : ℝ) ^ (6 * 32 ^ L) * (b : ℝ) ^ (32 ^ L + 32) * (b : ℝ) ^ (2 * 32 ^ L) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have h2 : (2 : ℝ) ≤ (b : ℝ) ^ (32 ^ L + 32) :=
          le_trans (by linarith) (le_self_pow₀ hb1 (by omega))
        have hq0 : (0 : ℝ) ≤ q := by positivity
        have h3 : 2 * ((q : ℝ) * BS L) ≤ 2 * ((q : ℝ) * (b : ℝ) ^ (2 * 32 ^ L)) := by
          have := mul_le_mul_of_nonneg_left hBSle hq0; linarith
        rw [h1] at hqB
        have hpos : (0 : ℝ) < (b : ℝ) ^ (2 * 32 ^ L) := by positivity
        have h4 : (b : ℝ) ^ (6 * 32 ^ L) * (b : ℝ) ^ (32 ^ L + 32) ≤ 2 * q := by
          have := le_trans hqB h3
          have h5 : (b : ℝ) ^ (6 * 32 ^ L) * (b : ℝ) ^ (32 ^ L + 32) * (b : ℝ) ^ (2 * 32 ^ L) ≤
              (2 * q) * (b : ℝ) ^ (2 * 32 ^ L) := by linarith
          exact le_of_mul_le_mul_right h5 hpos
        have h6 : (0 : ℝ) ≤ (b : ℝ) ^ (6 * 32 ^ L) := by positivity
        nlinarith
      -- `q^μ |ξ − R_T| ≥ b^{36m} · 4 b^{-(32m+1)} ≥ 1 ≥ c`
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have h36 : (b : ℝ) ^ (36 * 32 ^ L) ≤ (q : ℝ) ^ μ := by
        have := pow_le_pow_left₀ (by positivity) hq6m 6
        rw [← pow_mul] at this
        exact le_trans (by rw [show 6 * 32 ^ L * 6 = 36 * 32 ^ L by ring] at this; exact this)
          (hq6 q hq)
      have hT1 : 4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ ≤ |xi b - RT| :=
        le_trans hT.1 (le_abs_self _)
      have hprod : 1 ≤ (b : ℝ) ^ (36 * 32 ^ L) * (4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹) := by
        have hsplit : (b : ℝ) ^ (36 * 32 ^ L) =
            (b : ℝ) ^ (32 * 32 ^ L + 1) * (b : ℝ) ^ (4 * 32 ^ L - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        have : (1 : ℝ) ≤ (b : ℝ) ^ (4 * 32 ^ L - 1) := one_le_pow₀ hb1
        have hp : (0 : ℝ) < (b : ℝ) ^ (32 * 32 ^ L + 1) := by positivity
        field_simp
        nlinarith
      have hc1' : c ≤ 1 := by linarith
      calc c ≤ 1 := hc1'
        _ ≤ (b : ℝ) ^ (36 * 32 ^ L) * (4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹) := hprod
        _ ≤ (q : ℝ) ^ μ * |xi b - RT| :=
          mul_le_mul h36 hT1 (by positivity) (by positivity)
    · change (p : ℝ) / q = (PS L : ℝ) / (BS L : ℝ) at hpq
      have h := heqS L hL q hq p hpq
      have hS := (S_err hb hL).2
      rw [← hval L hL, ← hpq] at hS
      have hqμ : 0 ≤ (q : ℝ) ^ μ := by positivity
      calc c ≤ c0 := hcc0
        _ ≤ _ := h
        _ ≤ _ := mul_le_mul_of_nonneg_left hS hqμ
  · -- covering
    intro q hq
    have hex : ∃ L, 1 ≤ L ∧ q ≤ b ^ (21 * 32 ^ L) := by
      refine ⟨q + 1, by omega, ?_⟩
      have h1 : q + 1 < 32 ^ (q + 1) := Nat.lt_pow_self (by norm_num)
      have h2 : 32 ^ (q + 1) < b ^ (32 ^ (q + 1)) := Nat.lt_pow_self (by omega)
      have h3 : b ^ (32 ^ (q + 1)) ≤ b ^ (21 * 32 ^ (q + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    classical
    set L0 := Nat.find hex with hL0def
    have hL0 : 1 ≤ L0 ∧ q ≤ b ^ (21 * 32 ^ L0) := Nat.find_spec hex
    have hm := pow32_ge L0 hL0.1
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpos : (0 : ℝ) < q := by linarith
    -- `q^6 ≤ q^μ`
    have hq6' := hq6 q hq
    by_cases hsplit : q ≤ b ^ (7 * 32 ^ L0)
    · refine ⟨(true, ⟨L0, hL0.1⟩), ?_, ?_⟩
      · change 2 * (q : ℝ) * (BS L0 : ℝ) * ((b : ℝ) ^ (9 * 32 ^ L0 + 32))⁻¹ ≤ 1
        have h1 : 2 * (q * BS L0) ≤ b ^ (9 * 32 ^ L0 + 32) := by
          have ha := Nat.mul_le_mul hsplit (hBle L0 hL0.1)
          have hb2 : 2 * (b ^ (7 * 32 ^ L0) * b ^ (2 * 32 ^ L0)) ≤ b ^ (9 * 32 ^ L0 + 32) := by
            rw [← pow_add, pow_add b _ 32, show 7 * 32 ^ L0 + 2 * 32 ^ L0 = 9 * 32 ^ L0 by ring,
              mul_comm]
            exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.lt_pow_self (by omega)).le)
          omega
        have h2 : (2 * ((q : ℝ) * BS L0)) ≤ (b : ℝ) ^ (9 * 32 ^ L0 + 32) := by exact_mod_cast h1
        rw [show 2 * (q : ℝ) * (BS L0 : ℝ) * ((b : ℝ) ^ (9 * 32 ^ L0 + 32))⁻¹ =
          (2 * ((q : ℝ) * BS L0)) / (b : ℝ) ^ (9 * 32 ^ L0 + 32) by ring,
          div_le_one (by positivity)]
        exact h2
      · change 2 * c * (BS L0 : ℝ) * q ≤ (q : ℝ) ^ μ
        refine le_trans ?_ hq6'
        rcases Nat.lt_or_ge L0 2 with hlt | hge
        · have hL1 : L0 = 1 := by omega
          have hB64 : (BS L0 : ℝ) ≤ (b : ℝ) ^ 64 := by
            have := hBle L0 hL0.1; rw [hL1] at this ⊢; exact_mod_cast this
          have h2c : 2 * c * (BS L0 : ℝ) ≤ 1 := by
            have hb64 : (0 : ℝ) < (b : ℝ) ^ 64 := by positivity
            have : 2 * c * (b : ℝ) ^ 64 ≤ 1 := by
              rw [le_div_iff₀ (by positivity)] at hc64; linarith
            have hc0' : 0 ≤ 2 * c := by linarith
            nlinarith [mul_le_mul_of_nonneg_left hB64 hc0']
          have hq6 : (q : ℝ) ≤ (q : ℝ) ^ 6 := le_self_pow₀ hq1 (by norm_num)
          nlinarith
        · -- minimality: `q > b^{21·32^{L0-1}}`, so `B_S ≤ b^{2m} ≤ q^5`
          have hprev : ¬ (1 ≤ L0 - 1 ∧ q ≤ b ^ (21 * 32 ^ (L0 - 1))) :=
            Nat.find_min hex (by omega)
          have hgt : b ^ (21 * 32 ^ (L0 - 1)) < q := by
            by_contra h; exact hprev ⟨by omega, by omega⟩
          have hmL : 32 ^ L0 = 32 * 32 ^ (L0 - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hB5 : BS L0 ≤ q ^ 5 := by
            calc BS L0 ≤ b ^ (2 * 32 ^ L0) := hBle L0 hL0.1
              _ ≤ (b ^ (21 * 32 ^ (L0 - 1))) ^ 5 := by
                rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by rw [hmL]; omega)
              _ ≤ q ^ 5 := Nat.pow_le_pow_left hgt.le 5
          have hB5' : (BS L0 : ℝ) ≤ (q : ℝ) ^ 5 := by exact_mod_cast hB5
          have hBnn : (0 : ℝ) ≤ BS L0 := by positivity
          calc 2 * c * (BS L0 : ℝ) * q ≤ 1 * (BS L0 : ℝ) * q := by
                have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hBnn hqpos.le)
                nlinarith
            _ ≤ (q : ℝ) ^ 5 * q := by nlinarith
            _ = (q : ℝ) ^ 6 := by ring
    · rw [not_le] at hsplit
      refine ⟨(false, ⟨L0, hL0.1⟩), ?_, ?_⟩
      · change 2 * (q : ℝ) * ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) * ((b : ℝ) ^ (32 * 32 ^ L0))⁻¹ ≤ 1
        have h1 : 2 * (q * b ^ (9 * 32 ^ L0 + 32)) ≤ b ^ (32 * 32 ^ L0) := by
          have ha : q * b ^ (9 * 32 ^ L0 + 32) ≤ b ^ (21 * 32 ^ L0) * b ^ (9 * 32 ^ L0 + 32) :=
            Nat.mul_le_mul_right _ hL0.2
          have hb2 : 2 * (b ^ (21 * 32 ^ L0) * b ^ (9 * 32 ^ L0 + 32)) ≤ b ^ (32 * 32 ^ L0) := by
            have hb2' : 2 ≤ b ^ (2 * 32 ^ L0 - 32) :=
              le_trans (by omega : 2 ≤ b) (Nat.le_self_pow (by omega) b)
            have he : b ^ (32 * 32 ^ L0) =
                (b ^ (21 * 32 ^ L0) * b ^ (9 * 32 ^ L0 + 32)) * b ^ (2 * 32 ^ L0 - 32) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [he, mul_comm 2]
            exact Nat.mul_le_mul_left _ hb2'
          omega
        have h2 : (2 * ((q : ℝ) * (b : ℝ) ^ (9 * 32 ^ L0 + 32))) ≤ (b : ℝ) ^ (32 * 32 ^ L0) := by
          exact_mod_cast h1
        push_cast
        rw [show 2 * (q : ℝ) * (b : ℝ) ^ (9 * 32 ^ L0 + 32) * ((b : ℝ) ^ (32 * 32 ^ L0))⁻¹ =
          (2 * ((q : ℝ) * (b : ℝ) ^ (9 * 32 ^ L0 + 32))) / (b : ℝ) ^ (32 * 32 ^ L0) by ring,
          div_le_one (by positivity)]
        exact h2
      · change 2 * c * ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) * q ≤ (q : ℝ) ^ μ
        refine le_trans ?_ hq6'
        have hB5 : b ^ (9 * 32 ^ L0 + 32) ≤ q ^ 5 := by
          calc b ^ (9 * 32 ^ L0 + 32) ≤ (b ^ (7 * 32 ^ L0)) ^ 5 := by
                rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ q ^ 5 := Nat.pow_le_pow_left hsplit.le 5
        have hB5' : ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) ≤ (q : ℝ) ^ 5 := by exact_mod_cast hB5
        have hBnn : (0 : ℝ) ≤ ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) := by positivity
        calc 2 * c * ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) * q
            ≤ 1 * ((b ^ (9 * 32 ^ L0 + 32) : ℕ) : ℝ) * q := by
              have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hBnn hqpos.le)
              nlinarith
          _ ≤ (q : ℝ) ^ 5 * q := by nlinarith
          _ = (q : ℝ) ^ 6 := by ring

/-! ## The bases -/

lemma s_ge {L : ℕ} (hL : 1 ≤ L) : 4 ≤ 32 ^ L / 8 := by
  have h := eight_mul_div L hL; have := pow32_ge L hL; omega

lemma Dn_le {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : Dn b s ≤ b ^ (4 * s + 4) := by
  unfold Dn
  have hT : 1 ≤ (b ^ s) ^ 4 := Nat.one_le_pow _ _ (Nat.pow_pos (by omega))
  have h1 : b - 1 ≤ b := Nat.sub_le _ _
  have h2 : b ^ 2 * (b ^ s) ^ 4 + 1 ≤ b ^ 3 * (b ^ s) ^ 4 := by
    have : b ^ 3 = b ^ 2 * b := by ring
    have hx : 1 ≤ b ^ 2 * (b ^ s) ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [this]; nlinarith
  calc (b - 1) * (b ^ 2 * (b ^ s) ^ 4 + 1) ≤ b * (b ^ 3 * (b ^ s) ^ 4) := Nat.mul_le_mul h1 h2
    _ = b ^ (4 * s + 4) := by ring

/-- **Away from base `8`**: `ξ_b(seqA)` has irrationality bound `6`. -/
theorem bound_six {b : ℕ} (hb : 7 ≤ b) (h8 : b ≠ 8) :
    HankelDigitRank.HasIrrationalityBound (xi b) 6 := by
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set K : ℤ := ((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 64)
  have hK : 0 < K.natAbs := by
    rw [Int.natAbs_pos]
    have h1 : (b : ℤ) - 1 ≠ 0 := by omega
    have h2 : (b : ℤ) ^ 2 - 64 ≠ 0 := by
      intro h
      have : ((b : ℤ) - 8) * ((b : ℤ) + 8) = 0 := by linarith [h]
      rcases mul_eq_zero.mp this with h' | h' <;> omega
    exact mul_ne_zero h1 h2
  set G := K.natAbs
  set c0 : ℝ := 1 / ((4 * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21)
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hK
  refine bound_of_S hb (μ := 6) le_rfl (c0 := c0) (by positivity)
    (fun L => prefixInt b aZ (32 ^ L) * Dn b (32 ^ L / 8) + Nb b (32 ^ L / 8))
    (fun L => b ^ (32 ^ L) * Dn b (32 ^ L / 8)) (fun L => by
      have := Dn_pos (by omega : 2 ≤ b) (32 ^ L / 8); positivity) ?_ ?_ ?_
  · intro L hL
    have hD : (Dn b (32 ^ L / 8) : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos (by omega) _).ne'
    unfold Pib; push_cast; field_simp
  · intro L hL
    have hm := pow32_ge L hL
    have h8s := eight_mul_div L hL
    calc b ^ (32 ^ L) * Dn b (32 ^ L / 8) ≤ b ^ (32 ^ L) * b ^ (4 * (32 ^ L / 8) + 4) :=
          Nat.mul_le_mul_left _ (Dn_le (by omega) _)
      _ ≤ b ^ (2 * 32 ^ L) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro L hL q hq p hpq
    set s := 32 ^ L / 8 with hsdef
    have hs := s_ge hL
    have h8s := eight_mul_div L hL
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    -- cross-multiply
    have hDpos : 0 < Dn b s := Dn_pos (by omega) s
    have hcross : p * ((b : ℤ) ^ (32 ^ L) * (Dn b s : ℤ)) =
        q * (prefixInt b aZ (32 ^ L) * (Dn b s : ℤ) +
          (4 + (b : ℤ) ^ s * (4 * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 3 - 2 * b * ((b : ℤ) ^ s) ^ 3
            + 2 * (b : ℤ) ^ s - 1))) := by
      rw [← Nb_eq]
      have hBr : (0 : ℝ) < ((b ^ (32 ^ L) * Dn b s : ℕ) : ℝ) := by positivity
      rw [div_eq_div_iff hqpos.ne' hBr.ne'] at hpq
      rw [mul_comm (q : ℤ)]; exact_mod_cast hpq
    have hden := S_denom (b := b) (s := s) (k := s + 1) (M := 32 ^ L) (by omega) (by omega)
      (by omega) (pow_dvd_prefix (b : ℤ) hL) (by exact_mod_cast hDpos) hK
      (by rw [← Nb_eq]; exact gcd_Dn_Nb (by omega) s) hq hcross
    -- `b^{12s+2} ≤ 4 G q`
    have hlow : (b : ℝ) ^ (12 * s + 2) ≤ 4 * G * q := by
      have h1 : ((b : ℤ) ^ (32 ^ L) * (Dn b s : ℤ) : ℝ) ≤ ((q * (4 * G) : ℤ) : ℝ) := by
        exact_mod_cast hden
      push_cast at h1
      have h2 : (b : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 4 ≤ (Dn b s : ℝ) := by
        rw [Dn_real (by omega)]
        have : (0 : ℝ) ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 4 := by positivity
        nlinarith
      have h3 : (b : ℝ) ^ (12 * s + 2) = (b : ℝ) ^ (32 ^ L) * ((b : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 4) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [h3]
      calc (b : ℝ) ^ (32 ^ L) * ((b : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 4)
          ≤ (b : ℝ) ^ (32 ^ L) * (Dn b s : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ q * (4 * G) := h1
        _ = 4 * G * q := by ring
    -- `c₀ ≤ q^6 b^{-(72s+33)}`
    rw [show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h6 : (b : ℝ) ^ (72 * s + 12) ≤ (4 * G * q) ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hlow 6
      rw [← pow_mul] at this; rw [show 72 * s + 12 = (12 * s + 2) * 6 by ring]; exact this
    have hexp : 9 * 32 ^ L + 33 = (72 * s + 12) + 21 := by omega
    rw [hexp, pow_add]
    have hpos : (0 : ℝ) < (b : ℝ) ^ (72 * s + 12) := by positivity
    have hpos21 : (0 : ℝ) < (b : ℝ) ^ 21 := by positivity
    rw [show c0 = 1 / ((4 * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21) from rfl, div_le_iff₀ (by positivity)]
    rw [mul_pow] at h6
    calc (1 : ℝ) = (b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21 * ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ := by
          field_simp
      _ ≤ ((4 * G) ^ 6 * (q : ℝ) ^ 6) * (b : ℝ) ^ 21 * ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ := by
          gcongr
      _ = (q : ℝ) ^ 6 * ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ * ((4 * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21) := by
          ring

/-- **Base `8`**: `ξ_8(seqA)` has irrationality bound `36/5`. -/
theorem bound_base8 : HankelDigitRank.HasIrrationalityBound (xi 8) (36 / 5) := by
  set c0 : ℝ := (8 : ℝ) ^ ((36 / 5 : ℝ) - 33) / (4 : ℝ) ^ (36 / 5 : ℝ)
  refine bound_of_S (b := 8) (by norm_num) (μ := 36 / 5) (by norm_num) (c0 := c0) (by positivity)
    (fun L => prefixInt 8 aZ (32 ^ L) * (7 * (8 * ((8 : ℤ) ^ (32 ^ L / 8)) ^ 2
      + 4 * (8 : ℤ) ^ (32 ^ L / 8) + 1)) + (4 + (8 : ℤ) ^ (32 ^ L / 8) *
        (30 * (8 : ℤ) ^ (32 ^ L / 8) + 15)))
    (fun L => 8 ^ (32 ^ L) * (7 * (8 * (8 ^ (32 ^ L / 8)) ^ 2 + 4 * 8 ^ (32 ^ L / 8) + 1)))
    (fun L => by positivity) ?_ ?_ ?_
  · intro L hL
    set s := 32 ^ L / 8
    have hPi : Pib 8 s = (30 * ((8 : ℝ) ^ s) ^ 2 + 15 * (8 : ℝ) ^ s + 4) /
        (7 * (8 * ((8 : ℝ) ^ s) ^ 2 + 4 * (8 : ℝ) ^ s + 1)) := by
      unfold Pib
      have hD : (Dn 8 s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos (by norm_num) s).ne'
      rw [div_eq_div_iff hD (by positivity), Dn_real (by norm_num)]
      unfold Nb; push_cast; ring
    rw [hPi]; push_cast; field_simp; ring
  · intro L hL
    have hm := pow32_ge L hL
    have h8s := eight_mul_div L hL
    set s := 32 ^ L / 8
    have hT1 : 1 ≤ 8 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 7 * (8 * (8 ^ s) ^ 2 + 4 * 8 ^ s + 1) ≤ 8 ^ 3 * (8 ^ s) ^ 2 := by nlinarith
    calc 8 ^ (32 ^ L) * (7 * (8 * (8 ^ s) ^ 2 + 4 * 8 ^ s + 1)) ≤ 8 ^ (32 ^ L) * (8 ^ 3 * (8 ^ s) ^ 2) :=
          Nat.mul_le_mul_left _ h1
      _ = 8 ^ (32 ^ L + 3 + 2 * s) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 8 ^ (2 * 32 ^ L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro L hL q hq p hpq
    set s := 32 ^ L / 8 with hsdef
    have hs := s_ge hL
    have h8s := eight_mul_div L hL
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hcross : p * (((8 : ℕ) : ℤ) ^ (32 ^ L) * (7 * (8 * (((8 : ℕ) : ℤ) ^ s) ^ 2
          + 4 * ((8 : ℕ) : ℤ) ^ s + 1))) =
        q * (prefixInt 8 aZ (32 ^ L) * (7 * (8 * (((8 : ℕ) : ℤ) ^ s) ^ 2
          + 4 * ((8 : ℕ) : ℤ) ^ s + 1)) +
          (4 + ((8 : ℕ) : ℤ) ^ s * (30 * ((8 : ℕ) : ℤ) ^ s + 15))) := by
      have hBr : (0 : ℝ) < ((8 ^ (32 ^ L) * (7 * (8 * (8 ^ s) ^ 2 + 4 * 8 ^ s + 1)) : ℕ) : ℝ) := by
        positivity
      rw [div_eq_div_iff hqpos.ne' hBr.ne'] at hpq
      have h3 : (p * ((8 ^ (32 ^ L) * (7 * (8 * (8 ^ s) ^ 2 + 4 * 8 ^ s + 1)) : ℕ) : ℤ)) =
          (prefixInt 8 aZ (32 ^ L) * (7 * (8 * ((8 : ℤ) ^ s) ^ 2 + 4 * (8 : ℤ) ^ s + 1)) +
            (4 + (8 : ℤ) ^ s * (30 * (8 : ℤ) ^ s + 15))) * q := by exact_mod_cast hpq
      push_cast at h3 ⊢
      linear_combination h3
    set T : ℤ := ((8 : ℕ) : ℤ) ^ s
    have hT1 : (1 : ℤ) ≤ T := one_le_pow₀ (by norm_num)
    have hden := S_denom (b := 8) (s := s) (k := s + 1) (M := 32 ^ L) (by norm_num) (by omega)
      (by omega) (by exact_mod_cast pow_dvd_prefix ((8 : ℕ) : ℤ) hL) (by positivity)
      (G := 7) (by norm_num) (by push_cast; exact gcd_base8 T) hq hcross
    -- `8^{10s+1} ≤ 4 q`
    have hlow : (8 : ℝ) ^ (10 * s + 1) ≤ 4 * q := by
      have h1 : (((8 : ℤ) ^ (32 ^ L) * (7 * (8 * T ^ 2 + 4 * T + 1)) : ℤ) : ℝ) ≤
          ((q * (4 * (7 : ℕ)) : ℤ) : ℝ) := by exact_mod_cast hden
      push_cast at h1
      have hTr : ((T : ℤ) : ℝ) = (8 : ℝ) ^ s := by simp [T]
      rw [hTr] at h1
      have h3 : (8 : ℝ) ^ (10 * s + 1) = (8 : ℝ) ^ (32 ^ L) * (8 * ((8 : ℝ) ^ s) ^ 2) := by
        rw [← pow_mul, show (8 : ℝ) * (8 : ℝ) ^ (s * 2) = (8 : ℝ) ^ (s * 2 + 1) by ring,
          ← pow_add]; congr 1; omega
      have h4 : (0 : ℝ) ≤ 4 * (8 : ℝ) ^ s + 1 := by positivity
      have h5 : (0 : ℝ) < (8 : ℝ) ^ (32 ^ L) := by positivity
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) * ((8 : ℝ) ^ s) ^ 2 ≤
        8 * ((8 : ℝ) ^ s) ^ 2 + 4 * (8 : ℝ) ^ s + 1) h5.le]
    -- `c₀ ≤ q^{36/5} 8^{-(72s+33)}`
    have hy : (0 : ℝ) < (8 : ℝ) ^ (10 * s + 1) / 4 := by positivity
    have hq' : (8 : ℝ) ^ (10 * s + 1) / 4 ≤ q := by linarith
    have hr := Real.rpow_le_rpow hy.le hq' (by norm_num : (0 : ℝ) ≤ 36 / 5)
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)] at hr
    have hexp : ((9 * 32 ^ L + 33 : ℕ) : ℝ) = 72 * (s : ℝ) + 33 := by
      have : 9 * 32 ^ L + 33 = 72 * s + 33 := by omega
      rw [this]; push_cast; ring
    simp only [Nat.cast_ofNat]
    rw [← Real.rpow_natCast (8 : ℝ) (9 * 32 ^ L + 33), hexp, ← Real.rpow_neg (by norm_num)]
    have hp : (0 : ℝ) < (8 : ℝ) ^ (-(72 * (s : ℝ) + 33)) := by positivity
    calc c0 = (8 : ℝ) ^ (((10 * s + 1 : ℕ) : ℝ) * (36 / 5)) / (4 : ℝ) ^ (36 / 5 : ℝ) *
          (8 : ℝ) ^ (-(72 * (s : ℝ) + 33)) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num)]
          show (8 : ℝ) ^ ((36 / 5 : ℝ) - 33) / (4 : ℝ) ^ (36 / 5 : ℝ) = _
          congr 2; push_cast; ring
      _ ≤ (q : ℝ) ^ (36 / 5 : ℝ) * (8 : ℝ) ^ (-(72 * (s : ℝ) + 33)) :=
          mul_le_mul_of_nonneg_right hr hp.le

/-! ## Lower bounds -/

/-- A family of approximations `|ξ − P/q| < b^{-(zs+w)}`, `q ≤ b^{xs+y}`, for arbitrarily
large `s` rules out every irrationality bound `μ < z/x`. -/
theorem not_bound_of_approx {ξ : ℝ} {b : ℕ} (hb : 2 ≤ b) {x y z w : ℕ} (hx : 0 < x) (hz : 0 < z)
    {μ : ℝ} (hμ : μ < z / x)
    (happ : ∀ n : ℕ, ∃ s ≥ n, ∃ (q : ℕ) (P : ℤ), 0 < q ∧ (q : ℝ) ≤ (b : ℝ) ^ (x * s + y) ∧
      |ξ - (P : ℝ) / q| < ((b : ℝ) ^ (z * s + w))⁻¹) :
    ¬ HankelDigitRank.HasIrrationalityBound ξ μ := by
  intro hbd
  obtain ⟨c, hc, hbd⟩ := irrationalityBound_mono (le_max_left μ 0) hbd
  set ν := max μ 0 with hν
  have hν0 : 0 ≤ ν := le_max_right _ _
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hν1 : ν * x < z := by
    have : ν < z / x := max_lt hμ (div_pos (by exact_mod_cast hz) hxr)
    rwa [lt_div_iff₀ hxr] at this
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hbpos : (0 : ℝ) < b := by linarith
  set δ : ℝ := z - x * ν with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ρ : ℝ := (b : ℝ) ^ (-δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  set c' : ℝ := c * (b : ℝ) ^ (-(ν * y)) with hc'
  have hc'0 : 0 < c' := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc'0 hρ1
  obtain ⟨s, hsn, q, P, hq, hqle, herr⟩ := happ n
  have h1 := hbd q hq P
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : ((b : ℝ) ^ (x * s + y)) ^ (-ν) ≤ (q : ℝ) ^ (-ν) :=
    Real.rpow_le_rpow_of_nonpos hqpos hqle (by linarith)
  have h3 : c * ((b : ℝ) ^ (x * s + y)) ^ (-ν) < ((b : ℝ) ^ (z * s + w))⁻¹ :=
    lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left h2 hc.le) h1) herr
  have e1 : ((b : ℝ) ^ (x * s + y)) ^ (-ν) = (b : ℝ) ^ (-(ν * (x * s + y : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf
  have e2 : ((b : ℝ) ^ (z * s + w))⁻¹ = (b : ℝ) ^ (-(z * s + w : ℝ)) := by
    rw [Real.rpow_neg hbpos.le, ← Real.rpow_natCast]; push_cast; ring_nf
  rw [e1, e2] at h3
  -- `c b^{-νy} < b^{-(zs+w) + ν(xs+y) - νy} ≤ b^{-δ s} = ρ^s ≤ ρ^n < c b^{-νy}`
  have h4 : c' < (b : ℝ) ^ (-(z * s + w : ℝ) + ν * (x * s + y : ℝ) - ν * y) := by
    have hp : 0 < (b : ℝ) ^ (ν * (x * s + y : ℝ)) := by positivity
    have hinv : (b : ℝ) ^ (-(ν * (x * s + y : ℝ))) * (b : ℝ) ^ (ν * (x * s + y : ℝ)) = 1 := by
      rw [← Real.rpow_add hbpos]; simp
    have h5 : c < (b : ℝ) ^ (-(z * s + w : ℝ)) * (b : ℝ) ^ (ν * (x * s + y : ℝ)) := by
      calc c = c * (b : ℝ) ^ (-(ν * (x * s + y : ℝ))) * (b : ℝ) ^ (ν * (x * s + y : ℝ)) := by
            rw [mul_assoc, hinv, mul_one]
        _ < _ := mul_lt_mul_of_pos_right h3 hp
    rw [sub_eq_add_neg, Real.rpow_add hbpos, Real.rpow_add hbpos, hc']
    exact mul_lt_mul_of_pos_right h5 (by positivity)
  have h6 : (b : ℝ) ^ (-(z * s + w : ℝ) + ν * (x * s + y : ℝ) - ν * y) ≤ (b : ℝ) ^ (-δ * s) := by
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    rw [hδ]
    have : (0 : ℝ) ≤ w := by positivity
    nlinarith
  have h7 : (b : ℝ) ^ (-δ * s) = ρ ^ s := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
  have h8 : ρ ^ s ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le hsn
  linarith

/-- In every base `b ≥ 7`, `ξ_b(seqA)` has no irrationality bound below `6`. -/
theorem not_bound_lt_six {b : ℕ} (hb : 7 ≤ b) {μ : ℝ} (hμ : μ < 6) :
    ¬ HankelDigitRank.HasIrrationalityBound (xi b) μ := by
  refine not_bound_of_approx (b := b) (x := 12) (y := 4) (z := 72) (w := 32) (by omega) (by omega)
    (by norm_num) (by norm_num; linarith) fun n => ?_
  set L := n + 1
  have hL : 1 ≤ L := by omega
  have hm := pow32_ge L hL
  have h8s := eight_mul_div L hL
  set s := 32 ^ L / 8 with hsdef
  have hsn : n ≤ s := by
    have h1 : n < 32 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : 32 ^ L = 32 ^ n * 32 := pow_succ 32 n
    omega
  refine ⟨s, hsn, b ^ (32 ^ L) * Dn b s, prefixInt b aZ (32 ^ L) * Dn b s + Nb b s,
    by have := Dn_pos (by omega : 2 ≤ b) s; positivity, ?_, ?_⟩
  · have h : b ^ (32 ^ L) * Dn b s ≤ b ^ (12 * s + 4) := by
      calc b ^ (32 ^ L) * Dn b s ≤ b ^ (32 ^ L) * b ^ (4 * s + 4) :=
            Nat.mul_le_mul_left _ (Dn_le (by omega) s)
        _ = b ^ (12 * s + 4) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast h
  · have hS := (S_err hb hL).1
    have hD : (Dn b s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos (by omega) s).ne'
    have hv : ((prefixInt b aZ (32 ^ L) * Dn b s + Nb b s : ℤ) : ℝ) /
        ((b ^ (32 ^ L) * Dn b s : ℕ) : ℝ) =
        ((prefixInt b aZ (32 ^ L) : ℝ) + Pib b s) / (b : ℝ) ^ (32 ^ L) := by
      unfold Pib; push_cast; field_simp
    rw [hv]
    have he : 72 * s + 32 = 9 * 32 ^ L + 32 := by omega
    rw [he]; exact hS

/-! ## The theorem -/

/-- **Exact exponents.** For every base `b ≥ 7`, the irrationality exponent of
`ξ_b(seqA) = ∑ seqA(n) b^{-(n+1)}` is `36/5` if `b = 8` and `6` otherwise: there is an
irrationality bound with that exponent, and none with a smaller one. -/
theorem exact_exponent (b : ℕ) (hb : 7 ≤ b) :
    HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue b seqA)
        (if b = 8 then 36 / 5 else 6) ∧
      ∀ μ : ℝ, μ < (if b = 8 then 36 / 5 else 6) →
        ¬ HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue b seqA) μ := by
  split_ifs with h8
  · subst h8
    exact ⟨bound_base8, fun μ hμ => not_irrationalityBound hμ⟩
  · exact ⟨bound_six hb h8, fun μ hμ => not_bound_lt_six hb hμ⟩

end AurifeuilleanExact
