import Mathlib
import AurifeuilleanExact
import AurifeuilleanAutomatic

/-!
# A separating automatic sequence for every base `2w²`

For `w ≥ 2` let `seqW w` be `0` outside the windows `[m, 9m + 32)`, `m = 32^L`, `L ≥ 1`, and on
each window repeat eight times the word
`(2w) w^{2s+1} (2w)^s (2w−1)^{s+1} (3w−1)^{2s+1} (2w−1)^s (2w)^s`, `s = m/8`
(for `w = 2` this is `seqA`). Its digits lie in `{0, …, 3w − 1}`.

* `family_exact`: for every base `b ≥ 3w + 1`, `μ(ξ_b(seqW w)) = 36/5` if `b = 2w²` and `6`
  otherwise.

So every base of the form `2w²` is the unique exceptional base of an explicit sequence.
The mechanism is the Aurifeuillean identity
`4w⁴T⁴ + 1 = (2w²T² + 2wT + 1)(2w²T² − 2wT + 1)`, which holds only when `b² = 4w⁴`. The
integer identity `cert_w` gives `gcd(N, D) ∣ (b − 1)(b − 2w²)w³` in every other base.
-/

namespace AurifeuilleanFamily

open AurifeuilleanSeparation AurifeuilleanExact Finset CarryControl

/-! ## The word and the sequence -/

/-- The period word `(2w) w^{2s+1} (2w)^s (2w−1)^{s+1} (3w−1)^{2s+1} (2w−1)^s (2w)^s`. -/
def wdw (w s i : ℕ) : ℕ :=
  if i = 0 then 2 * w else if i < 2 * s + 2 then w else if i < 3 * s + 2 then 2 * w
  else if i < 4 * s + 3 then 2 * w - 1 else if i < 6 * s + 4 then 3 * w - 1
  else if i < 7 * s + 4 then 2 * w - 1 else if i < 8 * s + 4 then 2 * w else 0

lemma wdw_le {w : ℕ} (hw : 1 ≤ w) (s i : ℕ) : wdw w s i ≤ 3 * w - 1 := by
  unfold wdw; split_ifs <;> omega

lemma wdw_zero (w s : ℕ) : wdw w s 0 = 2 * w := by simp [wdw]

/-- Telescoping identity for the period word. -/
theorem word_telescope_w {R : Type*} [CommRing R] (x : R) {w : ℕ} (hw : 1 ≤ w) (s : ℕ) :
    (1 - x) * ∑ i ∈ range (8 * s + 4), (wdw w s i : R) * x ^ i =
      2 * w - w * x + w * x ^ (2 * s + 2) - x ^ (3 * s + 2) + w * x ^ (4 * s + 3)
        - w * x ^ (6 * s + 4) + x ^ (7 * s + 4) - 2 * w * x ^ (8 * s + 4) := by
  have hsplit : 8 * s + 4 = 1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s + s := by ring
  rw [hsplit]
  rw [Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s) s,
    Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1)) s,
    Finset.sum_range_add _ (1 + (2 * s + 1) + s + (s + 1)) (2 * s + 1),
    Finset.sum_range_add _ (1 + (2 * s + 1) + s) (s + 1),
    Finset.sum_range_add _ (1 + (2 * s + 1)) s, Finset.sum_range_add _ 1 (2 * s + 1)]
  have e1 := block_sum x (wdw w s) (2 * w) 0 1 (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e2 := block_sum x (wdw w s) w 1 (2 * s + 1) (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e3 := block_sum x (wdw w s) (2 * w) (1 + (2 * s + 1)) s
    (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e4 := block_sum x (wdw w s) (2 * w - 1) (1 + (2 * s + 1) + s) (s + 1)
    (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e5 := block_sum x (wdw w s) (3 * w - 1) (1 + (2 * s + 1) + s + (s + 1)) (2 * s + 1)
    (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e6 := block_sum x (wdw w s) (2 * w - 1) (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1)) s
    (fun i hi => by unfold wdw; split_ifs <;> omega)
  have e7 := block_sum x (wdw w s) (2 * w) (1 + (2 * s + 1) + s + (s + 1) + (2 * s + 1) + s) s
    (fun i hi => by unfold wdw; split_ifs <;> omega)
  simp only [zero_add] at e1
  rw [e1, e2, e3, e4, e5, e6, e7]
  have g : ∀ L : ℕ, (1 - x) * ∑ i ∈ range L, x ^ i = 1 - x ^ L := fun L => by
    rw [mul_comm, geom_sum_mul_neg]
  have key : ∀ (d : ℕ) (i0 L : ℕ), (1 - x) * ((d : R) * x ^ i0 * ∑ i ∈ range L, x ^ i) =
      (d : R) * x ^ i0 * (1 - x ^ L) := fun d i0 L => by rw [← g L]; ring
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, key, key, key, key, key, key, key]
  have c1 : ((2 * w - 1 : ℕ) : R) = 2 * (w : R) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((3 * w - 1 : ℕ) : R) = 3 * (w : R) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1, c2]
  push_cast
  ring

/-- The sequence. -/
def seqW (w n : ℕ) : ℕ :=
  if 1 ≤ Nat.log 32 n ∧ n < 9 * 32 ^ Nat.log 32 n + 32 then
    wdw w (32 ^ Nat.log 32 n / 8) ((n - 32 ^ Nat.log 32 n) % (32 ^ Nat.log 32 n + 4))
  else 0

lemma seqW_le {w : ℕ} (hw : 1 ≤ w) (n : ℕ) : seqW w n ≤ 3 * w - 1 := by
  unfold seqW; split_ifs
  · exact wdw_le hw _ _
  · omega

lemma seqW_window {w L n : ℕ} (hL : 1 ≤ L) (h1 : 32 ^ L ≤ n) (h2 : n < 9 * 32 ^ L + 32) :
    seqW w n = wdw w (32 ^ L / 8) ((n - 32 ^ L) % (32 ^ L + 4)) := by
  have hm := pow32_ge L hL
  have hlog : Nat.log 32 n = L := log_eq h1 (by rw [pow_succ]; omega)
  unfold seqW; rw [hlog, if_pos ⟨hL, h2⟩]

lemma seqW_gap {w L n : ℕ} (h1 : 9 * 32 ^ L + 32 ≤ n) (h2 : n < 32 ^ (L + 1)) :
    seqW w n = 0 := by
  have hlog : Nat.log 32 n = L := log_eq (by omega) h2
  unfold seqW; rw [hlog, if_neg (by omega)]

lemma seqW_small {w n : ℕ} (h : n < 32) : seqW w n = 0 := by
  have hlog : Nat.log 32 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h)
  unfold seqW; rw [hlog, if_neg (by omega)]

/-! ## The period value -/

/-- `N = 2w b²T⁴ − w b T⁴ + w T² − T + 2w`, `T = b^s`. -/
def Nw (w b s : ℕ) : ℤ :=
  2 * w * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 4 - w * b * ((b : ℤ) ^ s) ^ 4 + w * ((b : ℤ) ^ s) ^ 2
    - (b : ℤ) ^ s + 2 * w

noncomputable def Piw (w b s : ℕ) : ℝ := (Nw w b s : ℝ) / (Dn b s : ℝ)

noncomputable def Fvw (w b s : ℕ) : ℝ :=
  ∑ i ∈ range (8 * s + 4), (wdw w s i : ℝ) / (b : ℝ) ^ (i + 1)

def aZw (w n : ℕ) : ℤ := (seqW w n : ℤ)

noncomputable abbrev xiw (w b : ℕ) : ℝ := BaseFreeTransference.seriesValue b (seqW w)

variable {w : ℕ}

theorem Piw_eq {b : ℕ} (hw : 1 ≤ w) (hb : 2 ≤ b) (s : ℕ) : Piw w b s = Fvw w b s + Piw w b s / (b : ℝ) ^ (8 * s + 4) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have htel := word_telescope_w (1 / (b : ℝ)) hw s
  have hF : Fvw w b s = (1 / b) * ∑ i ∈ range (8 * s + 4), (wdw w s i : ℝ) * (1 / b) ^ i := by
    unfold Fvw; rw [Finset.mul_sum]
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
  have hsum : ∑ i ∈ range (8 * s + 4), (wdw w s i : ℝ) * (1 / b) ^ i =
      (2 * w - w * (1 / b) + w * ((1 / b) ^ 2 / T ^ 2) - (1 / b) ^ 2 / T ^ 3
        + w * ((1 / b) ^ 3 / T ^ 4) - w * ((1 / b) ^ 4 / T ^ 6) + (1 / b) ^ 4 / T ^ 7
        - 2 * w * ((1 / b) ^ 4 / T ^ 8))
          / (1 - 1 / b) := by
    rw [← htel]; field_simp
  have hD : (Dn b s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos hb s).ne'
  rw [hF, hsum, hp8, Piw]
  rw [Dn_real (by omega)] at hD ⊢
  unfold Nw; push_cast; rw [← hT]
  field_simp
  ring

lemma Nw_pos {b : ℕ} (hw : 1 ≤ w) (hb : 2 ≤ b) (s : ℕ) : (0 : ℝ) < Nw w b s := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hT : (1 : ℝ) ≤ (b : ℝ) ^ s := one_le_pow₀ (by linarith)
  unfold Nw; push_cast
  set T := (b : ℝ) ^ s
  have h1 : (w : ℝ) * b ≤ 2 * w * b ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ w) (by linarith : (0 : ℝ) ≤ b))
      (by linarith : (0 : ℝ) ≤ 2 * b - 1)]
  have h2 : T ≤ (w : ℝ) * T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 4)]

lemma Piw_pos {b : ℕ} (hw : 1 ≤ w) (hb : 2 ≤ b) (s : ℕ) : 0 < Piw w b s := by
  unfold Piw
  exact div_pos (Nw_pos hw hb s) (by exact_mod_cast Dn_pos hb s)

lemma Piw_lt_one {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) (s : ℕ) : Piw w b s < 1 := by
  have hbw : (3 * w + 1 : ℝ) ≤ b := by exact_mod_cast hb.2
  have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast hb.1
  have hT : (1 : ℝ) ≤ (b : ℝ) ^ s := one_le_pow₀ (by linarith)
  have hD : (0 : ℝ) < Dn b s := by exact_mod_cast Dn_pos (by omega) s
  unfold Piw
  rw [div_lt_one hD, Dn_real (by omega)]
  unfold Nw; push_cast
  set T := (b : ℝ) ^ s
  have hT4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT
  have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hc : (w : ℝ) ≤ ((b : ℝ) - 1) * b ^ 2 - 2 * w * b ^ 2 + w * b := by
    have : (0 : ℝ) ≤ (b : ℝ) - 1 - 2 * w - w := by linarith
    nlinarith [sq_nonneg (b : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ T ^ 4),
    mul_le_mul_of_nonneg_left hT2 (by linarith : (0 : ℝ) ≤ w)]

lemma four_div_le_Fvw {b : ℕ} (hw : 2 ≤ w) (hb : 2 ≤ b) (s : ℕ) : 4 / (b : ℝ) ≤ Fvw w b s := by
  unfold Fvw
  have h0 : (0 : ℕ) ∈ range (8 * s + 4) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun i => (wdw w s i : ℝ) / (b : ℝ) ^ (i + 1))
    (fun i _ => by positivity) h0
  simp only [wdw_zero, zero_add, pow_one] at this
  have hw' : (4 : ℝ) ≤ ((2 * w : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * w)
  exact le_trans (div_le_div_of_nonneg_right hw' (by positivity)) this

lemma four_div_le_Piw {b : ℕ} (hw : 2 ≤ w) (hb : 2 ≤ b) (s : ℕ) : 4 / (b : ℝ) ≤ Piw w b s := by
  have h := Piw_eq (w := w) (by omega) hb s
  have h1 := four_div_le_Fvw hw hb s
  have h2 : 0 ≤ Piw w b s / (b : ℝ) ^ (8 * s + 4) :=
    div_nonneg (Piw_pos (w := w) (by omega) hb s).le (by positivity)
  linarith

lemma window_tail_w {b : ℕ} (hb : 0 < b) {L : ℕ} (hL : 1 ≤ L) {ξ : ℝ} (j : ℕ) (hj : j < 8) :
    tailVal b (aZw w) ξ (32 ^ L + j * (32 ^ L + 4)) =
      Fvw w b (32 ^ L / 8) + tailVal b (aZw w) ξ (32 ^ L + (j + 1) * (32 ^ L + 4)) /
        (b : ℝ) ^ (8 * (32 ^ L / 8) + 4) := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hv : 8 * (32 ^ L / 8) + 4 = 32 ^ L + 4 := by omega
  rw [hv, tail_split hb _ ξ _ (32 ^ L + 4),
    show 32 ^ L + j * (32 ^ L + 4) + (32 ^ L + 4) = 32 ^ L + (j + 1) * (32 ^ L + 4) by ring]
  congr 1
  unfold Fvw
  rw [hv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hjv : j * (32 ^ L + 4) + i < 8 * (32 ^ L + 4) := by nlinarith
  unfold aZw
  rw [seqW_window hL (by omega) (by omega)]
  rw [show 32 ^ L + j * (32 ^ L + 4) + i - 32 ^ L = i + (32 ^ L + 4) * j by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  rw [Int.cast_natCast]

/-- A run of zero digits divides the tail by a power of `b`. -/
lemma tail_zero_run_w {b : ℕ} (hb : 0 < b) {ξ : ℝ} {n k : ℕ} (h0 : ∀ i < k, (aZw w) (n + i) = 0) :
    tailVal b (aZw w) ξ n = tailVal b (aZw w) ξ (n + k) / (b : ℝ) ^ k := by
  rw [tail_split hb _ ξ n k, Finset.sum_eq_zero (fun i hi => by
    rw [h0 i (Finset.mem_range.mp hi)]; simp), zero_add]

/-- A run of zero digits multiplies the prefix integer by a power of `b`. -/
lemma prefix_zero_run_w (b : ℤ) {n k : ℕ} (h0 : ∀ i < k, (aZw w) (n + i) = 0) :
    prefixInt b (aZw w) (n + k) = b ^ k * prefixInt b (aZw w) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by ring, prefixInt, ih (fun i hi => h0 i (by omega)),
      h0 k (by omega)]
    ring

lemma gap_zero_w {L : ℕ} (i : ℕ) (hi : i < 23 * 32 ^ L - 32) :
    (aZw w) (9 * 32 ^ L + 32 + i) = 0 := by
  unfold aZw
  have h := seqW_gap (w := w) (L := L) (n := 9 * 32 ^ L + 32 + i) (by omega) (by rw [pow_succ]; omega)
  simp [h]

/-- The `b`-adic part: `b^{s+1}` divides the prefix integer at each window start. -/
lemma pow_dvd_prefix_w (b : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    b ^ (32 ^ L / 8 + 1) ∣ prefixInt b (aZw w) (32 ^ L) := by
  rcases Nat.lt_or_ge L 2 with h | h
  · have : L = 1 := by omega
    subst this
    have h0 : ∀ i < 32, (aZw w) (0 + i) = 0 := fun i hi => by
      unfold aZw; rw [seqW_small (by omega)]; simp
    rw [show (32 : ℕ) ^ 1 = 0 + 32 by norm_num, prefix_zero_run_w b h0]
    simp [prefixInt]
  · obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have hk := pow32_ge k (by omega)
    have hsplit : 32 ^ (k + 1) = (9 * 32 ^ k + 32) + (23 * 32 ^ k - 32) := by
      rw [pow_succ]; omega
    rw [hsplit, prefix_zero_run_w b (fun i hi => gap_zero_w i hi)]
    apply Dvd.dvd.mul_right
    apply pow_dvd_pow
    rw [← hsplit, pow_succ]; omega


lemma hasSum_xiw {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) :
    HasSum (fun n => ((aZw w) n : ℝ) / ((b : ℕ) : ℝ) ^ (n + 1)) (xiw w b) := by
  have hbe := BaseFreeTransference.isBaseExpansion_seriesValue (b := b) (B := 3 * w - 1) (seqW_le (by omega)) (by omega)
  have h1 : HasSum (fun n => ((seqW w) n : ℝ) / ((b : ℕ) : ℝ) ^ (n + 1)) (xiw w b) :=
    hbe.2.summable.hasSum
  simpa [aZw] using h1

lemma tail_bounds_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) (n : ℕ) :
    0 ≤ tailVal b (aZw w) (xiw w b) n ∧ tailVal b (aZw w) (xiw w b) n < 1 := by
  have ha0 : ∀ n, 0 ≤ (aZw w) n := fun n => by simp [aZw]
  have ha1 : ∀ n, (aZw w) n ≤ ((b : ℕ) : ℤ) - 2 := fun n => by
    have := seqW_le (w := w) (by omega) n; simp only [aZw]; omega
  have h := tail_mem (b := b) (by omega) ha0 ha1 (hasSum_xiw hb) n
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
  refine ⟨h.1, lt_of_le_of_lt h.2 ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma xiw_eq {b : ℕ} (hb : 0 < b) (n : ℕ) :
    xiw w b = ((prefixInt b (aZw w) n : ℝ) + tailVal b (aZw w) (xiw w b) n) / (b : ℝ) ^ n := by
  have : (b : ℝ) ^ n ≠ 0 := by positivity
  unfold tailVal; field_simp; ring

/-- The tail at the end of a window: `T_{9m+32} = T_{32m} / b^{23m−32}`. -/
lemma tail_end_w {b : ℕ} (hb : 0 < b) {L : ℕ} (hL : 1 ≤ L) :
    tailVal b (aZw w) (xiw w b) (9 * 32 ^ L + 32) =
      tailVal b (aZw w) (xiw w b) (32 ^ (L + 1)) / (b : ℝ) ^ (23 * 32 ^ L - 32) := by
  have hm := pow32_ge L hL
  rw [tail_zero_run_w hb (fun i hi => gap_zero_w i hi)]
  congr 2; rw [pow_succ]; omega

/-- The first digit of the next window is `4`. -/
lemma tail_next_ge_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    4 / (b : ℝ) ≤ tailVal b (aZw w) (xiw w b) (32 ^ (L + 1)) := by
  have hd : (aZw w) (32 ^ (L + 1)) = 2 * w := by
    have hm := pow32_ge (L + 1) (by omega)
    unfold aZw; rw [seqW_window (L := L + 1) (by omega) le_rfl (by omega)]
    simp [wdw_zero]
  have h1 := tailVal_succ b (aZw w) (xiw w b) (32 ^ (L + 1))
  have h2 := (tail_bounds_w hb (32 ^ (L + 1) + 1)).1
  rw [hd] at h1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hw4 : (4 : ℝ) ≤ 2 * (w : ℝ) := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hb.1
    linarith
  rw [div_le_iff₀ hb0]; push_cast at h1; linarith

/-- The truncation `T_L = A_{9m+32}/b^{9m+32}`: error between `4 b^{-(32m+1)}` and `b^{-32m}`. -/
theorem T_err_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ ≤
        xiw w b - (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) ∧
      xiw w b - (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) ≤
        ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ := by
  have hm := pow32_ge L hL
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hx := xiw_eq (w := w) (b := b) (by omega) (9 * 32 ^ L + 32)
  have hpow : (b : ℝ) ^ (9 * 32 ^ L + 32) * (b : ℝ) ^ (23 * 32 ^ L - 32) =
      (b : ℝ) ^ (32 * 32 ^ L) := by rw [← pow_add]; congr 1; omega
  have he : xiw w b - (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32) =
      tailVal b (aZw w) (xiw w b) (32 ^ (L + 1)) / (b : ℝ) ^ (32 * 32 ^ L) := by
    conv_lhs => rw [hx]
    rw [tail_end_w (by omega) hL, ← hpow]; field_simp; ring
  rw [he]
  have h1 := tail_next_ge_w hb hL
  have h2 := (tail_bounds_w hb (32 ^ (L + 1))).2
  have hp : (0 : ℝ) < (b : ℝ) ^ (32 * 32 ^ L) := by positivity
  constructor
  · rw [pow_succ, mul_inv, ← mul_assoc, le_div_iff₀ hp]
    calc 4 * ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ * (b : ℝ)⁻¹ * (b : ℝ) ^ (32 * 32 ^ L) = 4 / b := by
          field_simp
      _ ≤ _ := h1
  · rw [div_le_iff₀ hp, inv_mul_cancel₀ hp.ne']; exact h2.le

/-- The repetition approximant `S_L = (A_m + Π)/b^m`: error between `b^{-(9m+33)}` and
`b^{-(9m+32)}`. -/
theorem S_err_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    |xiw w b - ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L)| <
        ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ ∧
      ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ ≤
        |xiw w b - ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L)| := by
  obtain ⟨hm, hs⟩ := window_facts hL
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  set s := 32 ^ L / 8 with hsdef
  set τ := tailVal b (aZw w) (xiw w b) with hτ
  have hiter : ∀ j ≤ 8, τ (32 ^ L) - Piw w b s =
      (τ (32 ^ L + j * (32 ^ L + 4)) - Piw w b s) / (b : ℝ) ^ (j * (8 * s + 4)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), hτ, window_tail_w (by omega) hL j (by omega), ← hsdef]
      have hr : Fvw w b s = Piw w b s - Piw w b s / (b : ℝ) ^ (8 * s + 4) := by
        linarith [Piw_eq (w := w) (b := b) (by omega) (by omega) s]
      rw [hr, show (j + 1) * (8 * s + 4) = j * (8 * s + 4) + (8 * s + 4) by ring, pow_add]
      field_simp
      ring
  have h8 := hiter 8 le_rfl
  have hidx : 32 ^ L + 8 * (32 ^ L + 4) = 9 * 32 ^ L + 32 := by ring
  rw [hidx] at h8
  have hx := xiw_eq (w := w) (b := b) (by omega) (32 ^ L)
  have hpow : (b : ℝ) ^ (8 * (8 * s + 4)) * (b : ℝ) ^ (32 ^ L) = (b : ℝ) ^ (9 * 32 ^ L + 32) := by
    rw [← pow_add]; congr 1; omega
  have he : xiw w b - ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b s) / (b : ℝ) ^ (32 ^ L) =
      (τ (9 * 32 ^ L + 32) - Piw w b s) / (b : ℝ) ^ (9 * 32 ^ L + 32) := by
    conv_lhs => rw [hx]
    rw [← sub_div, add_sub_add_left_eq_sub, ← hτ, h8, div_div, hpow]
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (9 * 32 ^ L + 32))]
  have ht := tail_bounds_w hb (9 * 32 ^ L + 32)
  have hP0 := Piw_pos (w := w) (b := b) (by omega) (by omega) s
  have hP1 := Piw_lt_one hb s
  have hP4 := four_div_le_Piw (w := w) (b := b) hb.1 (by omega) s
  have hp : (0 : ℝ) < (b : ℝ) ^ (9 * 32 ^ L + 32) := by positivity
  constructor
  · rw [div_lt_iff₀ hp, inv_mul_cancel₀ hp.ne', abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · -- the tail at the window end is at most `b^{-(23m−32)} ≤ 1/b`
    have hte : τ (9 * 32 ^ L + 32) ≤ 1 / (b : ℝ) := by
      rw [hτ, tail_end_w (by omega) hL]
      have h2 := (tail_bounds_w hb (32 ^ (L + 1))).2
      have h3 : (b : ℝ) ≤ (b : ℝ) ^ (23 * 32 ^ L - 32) :=
        le_self_pow₀ (by linarith) (by omega)
      have h0 := (tail_bounds_w hb (32 ^ (L + 1))).1
      rw [div_le_div_iff₀ (by positivity) hb0]
      nlinarith
    have hlow : 1 / (b : ℝ) ≤ |τ (9 * 32 ^ L + 32) - Piw w b s| := by
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : 4 / (b : ℝ) = 4 * (1 / b) := by ring
      have hpos : (0 : ℝ) < 1 / b := by positivity
      linarith
    rw [pow_succ, mul_inv, le_div_iff₀ hp]
    calc ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹ * (b : ℝ)⁻¹ * (b : ℝ) ^ (9 * 32 ^ L + 32) = 1 / b := by
          field_simp
      _ ≤ _ := hlow

theorem bound_of_S_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) {μ c0 : ℝ} (hμ : 6 ≤ μ) (hc0 : 0 < c0)
    (PS : ℕ → ℤ) (BS : ℕ → ℕ) (hBpos : ∀ L, 0 < BS L)
    (hval : ∀ L, 1 ≤ L → (PS L : ℝ) / BS L =
      ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L))
    (hBle : ∀ L, 1 ≤ L → BS L ≤ b ^ (2 * 32 ^ L))
    (heqS : ∀ L, 1 ≤ L → ∀ q : ℕ, 0 < q → ∀ p : ℤ, (p : ℝ) / q = (PS L : ℝ) / BS L →
      c0 ≤ (q : ℝ) ^ μ * ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹) :
    HankelDigitRank.HasIrrationalityBound (xiw w b) μ := by
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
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
  let P : ι → ℤ := fun i => cond i.1 (PS i.2.1) (prefixInt b (aZw w) (9 * 32 ^ i.2.1 + 32))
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
    · have h := (T_err_w hb hL)
      show |xiw w b - (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) / ((b ^ (9 * 32 ^ L + 32) : ℕ) : ℝ)| ≤
        ((b : ℝ) ^ (32 * 32 ^ L))⁻¹
      push_cast
      have hpos : (0 : ℝ) ≤ 4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ := by positivity
      rw [abs_of_nonneg (by linarith [h.1])]; exact h.2
    · show |xiw w b - (PS L : ℝ) / (BS L : ℝ)| ≤ ((b : ℝ) ^ (9 * 32 ^ L + 32))⁻¹
      rw [hval L hL]; exact (S_err_w hb hL).1.le
  · rintro ⟨_ | _, L, hL⟩ q hq p hpq
    · -- the truncation: compare with `S_L`
      change (p : ℝ) / q = (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) /
        ((b ^ (9 * 32 ^ L + 32) : ℕ) : ℝ) at hpq
      push_cast at hpq
      have hm := pow32_ge L hL
      have hT := T_err_w hb hL
      have hS := S_err_w hb hL
      rw [← hval L hL] at hS
      set RT := (prefixInt b (aZw w) (9 * 32 ^ L + 32) : ℝ) / (b : ℝ) ^ (9 * 32 ^ L + 32)
      set RS := (PS L : ℝ) / (BS L : ℝ)
      have hTabs : |xiw w b - RT| ≤ ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ := by
        rw [abs_of_nonneg (by linarith [hT.1, (by positivity : (0 : ℝ) ≤
          4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹)])]; exact hT.2
      have hlt : ((b : ℝ) ^ (32 * 32 ^ L))⁻¹ < ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := by
        apply inv_strictAnti₀ (by positivity)
        exact pow_lt_pow_right₀ (by linarith) (by omega)
      have hne : (p : ℝ) / q ≠ RS := by
        intro h; rw [hpq] at h; rw [h] at hTabs; linarith [hS.2]
      have hl := liouville_real hq (hBpos L) hne
      have htri : |(p : ℝ) / q - RS| ≤ |xiw w b - (p : ℝ) / q| + |xiw w b - RS| := by
        have := abs_sub_le ((p : ℝ) / q) (xiw w b) RS
        rw [abs_sub_comm ((p : ℝ) / q) (xiw w b)] at this; exact this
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
      have hT1 : 4 * ((b : ℝ) ^ (32 * 32 ^ L + 1))⁻¹ ≤ |xiw w b - RT| :=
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
        _ ≤ (q : ℝ) ^ μ * |xiw w b - RT| :=
          mul_le_mul h36 hT1 (by positivity) (by positivity)
    · change (p : ℝ) / q = (PS L : ℝ) / (BS L : ℝ) at hpq
      have h := heqS L hL q hq p hpq
      have hS := (S_err_w hb hL).2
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

theorem not_bound_lt_six_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) {μ : ℝ} (hμ : μ < 6) :
    ¬ HankelDigitRank.HasIrrationalityBound (xiw w b) μ := by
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
  refine ⟨s, hsn, b ^ (32 ^ L) * Dn b s, prefixInt b (aZw w) (32 ^ L) * Dn b s + Nw w b s,
    Nat.mul_pos (Nat.pow_pos (by omega)) (Dn_pos (by omega) s), ?_, ?_⟩
  · have h : b ^ (32 ^ L) * Dn b s ≤ b ^ (12 * s + 4) := by
      calc b ^ (32 ^ L) * Dn b s ≤ b ^ (32 ^ L) * b ^ (4 * s + 4) :=
            Nat.mul_le_mul_left _ (Dn_le (by omega) s)
        _ = b ^ (12 * s + 4) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast h
  · have hS := (S_err_w hb hL).1
    have hD : (Dn b s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos (by omega) s).ne'
    have hv : ((prefixInt b (aZw w) (32 ^ L) * Dn b s + Nw w b s : ℤ) : ℝ) /
        ((b ^ (32 ^ L) * Dn b s : ℕ) : ℝ) =
        ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b s) / (b : ℝ) ^ (32 ^ L) := by
      unfold Piw; push_cast; field_simp
    rw [hv]
    have he : 72 * s + 32 = 9 * 32 ^ L + 32 := by omega
    rw [he]; exact hS

/-! ## Arithmetic -/

/-- A common divisor of `c` and `b^s`, with `0 < c < s`, times `b`, still divides `b^s`. -/
lemma mul_dvd_pow_of_dvd_small {b s c e : ℕ} (hb : 0 < b) (hc : 0 < c) (hcs : c < s)
    (hes : e ∣ b ^ s) (hec : e ∣ c) : e * b ∣ b ^ s := by
  have he0 : e ≠ 0 := by rintro rfl; simp at hec; omega
  have hb0 : b ≠ 0 := by omega
  have h1 : e ∣ b ^ (s - 1) := by
    rw [← Nat.factorization_le_iff_dvd he0 (pow_ne_zero _ hb0)]
    have hes' := (Nat.factorization_le_iff_dvd he0 (pow_ne_zero _ hb0)).mpr hes
    have hec' := (Nat.factorization_le_iff_dvd he0 (by omega)).mpr hec
    intro p
    have hs1 := hes' p
    rw [Nat.factorization_pow] at hs1 ⊢
    simp only [Finsupp.smul_apply, smul_eq_mul] at hs1 ⊢
    rcases Nat.eq_zero_or_pos (b.factorization p) with h0 | h0
    · rw [h0] at hs1 ⊢; simpa using hs1
    · have h2 := hec' p
      have h3 := Nat.factorization_lt p (show c ≠ 0 by omega)
      have h4 : s - 1 ≤ (s - 1) * b.factorization p := Nat.le_mul_of_pos_right _ h0
      omega
  have h2 : b ^ s = b ^ (s - 1) * b := by rw [← pow_succ]; congr 1; omega
  rw [h2]; exact Nat.mul_dvd_mul_right h1 b

/-- The `b`-adic part of `A D + (c + b^s Q)` divides `c` when `b^k ∣ A`, `k ≥ s > c > 0`. -/
lemma gcd_pow_dvd_c {b s k M c : ℕ} (hb : 0 < b) (hc : 0 < c) (hcs : c < s) (hk : s ≤ k)
    {A D Q : ℤ} (hA : (b : ℤ) ^ k ∣ A) :
    Int.gcd (A * D + (c + (b : ℤ) ^ s * Q)) ((b : ℤ) ^ M) ∣ c := by
  set N := (c : ℤ) + (b : ℤ) ^ s * Q with hN
  set e := Int.gcd c ((b : ℤ) ^ s) with hedef
  have hpow : ∀ j, ((b : ℤ) ^ j) = ((b ^ j : ℕ) : ℤ) := fun j => by push_cast; rfl
  have hes : e ∣ b ^ s := by
    have : (e : ℤ) ∣ ((b ^ s : ℕ) : ℤ) := by rw [← hpow]; exact Int.gcd_dvd_right _ _
    exact natCast_dvd_of_int this
  have hec : e ∣ c := natCast_dvd_of_int (Int.gcd_dvd_left _ _)
  have hebs : e * b ∣ b ^ s := mul_dvd_pow_of_dvd_small hb hc hcs hes hec
  have heb : e * b ∣ b ^ k := dvd_trans hebs (pow_dvd_pow b hk)
  set d1 := Int.gcd N ((b : ℤ) ^ k) with hd1
  have hd1k : d1 ∣ b ^ k := natCast_dvd_of_int (by rw [← hpow]; exact Int.gcd_dvd_right _ _)
  have hd1e : d1 ∣ e := by
    refine dvd_of_gcd_pow hb hd1k ?_ hebs
    rw [hedef]
    apply Int.dvd_gcd
    · have g1 : ((Nat.gcd d1 (b ^ s) : ℕ) : ℤ) ∣ N :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left _ _)
      have g2 : ((Nat.gcd d1 (b ^ s) : ℕ) : ℤ) ∣ (b : ℤ) ^ s := by
        rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have : (c : ℤ) = N - (b : ℤ) ^ s * Q := by rw [hN]; ring
      rw [this]; exact dvd_sub g1 (Dvd.dvd.mul_right g2 _)
    · rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  set d2 := Int.gcd (A * D + N) ((b : ℤ) ^ M) with hd2
  have hd2M : d2 ∣ b ^ M := natCast_dvd_of_int (by rw [← hpow]; exact Int.gcd_dvd_right _ _)
  have hd2e : d2 ∣ e := by
    refine dvd_of_gcd_pow hb hd2M (dvd_trans ?_ hd1e) heb
    rw [hd1]
    have g2 : ((Nat.gcd d2 (b ^ k) : ℕ) : ℤ) ∣ (b : ℤ) ^ k := by
      rw [hpow]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    apply Int.dvd_gcd _ g2
    have g1 : ((Nat.gcd d2 (b ^ k) : ℕ) : ℤ) ∣ A * D + N :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left _ _)
    have : N = (A * D + N) - A * D := by ring
    rw [this]; exact dvd_sub g1 (Dvd.dvd.mul_right (dvd_trans g2 hA) _)
  exact dvd_trans hd2e hec

/-- **Denominator bound** with leading digit constant `c`: if `p/q = (A D + N)/(b^M D)` with
`N = c + b^s Q`, `b^k ∣ A` (`k ≥ s > c > 0`) and `gcd(D, N) ∣ G`, then `b^M D ≤ c G q`. -/
theorem S_denom_c {b s k M c : ℕ} (hb : 0 < b) (hc : 0 < c) (hcs : c < s) (hk : s ≤ k)
    {A D Q : ℤ} (hA : (b : ℤ) ^ k ∣ A)
    (hD : 0 < D) {G : ℕ} (hG0 : 0 < G) (hG : Int.gcd D (c + (b : ℤ) ^ s * Q) ∣ G)
    {q : ℕ} (hq : 0 < q) {p : ℤ}
    (h : p * ((b : ℤ) ^ M * D) = q * (A * D + (c + (b : ℤ) ^ s * Q))) :
    (b : ℤ) ^ M * D ≤ q * (c * G) := by
  set N := (c : ℤ) + (b : ℤ) ^ s * Q
  have hB : 0 < (b : ℤ) ^ M * D := by positivity
  have h1 := denom_le_gcd hq hB h
  have h2 : Int.gcd ((b : ℤ) ^ M * D) (A * D + N) ∣
      Int.gcd ((b : ℤ) ^ M) (A * D + N) * Int.gcd D (A * D + N) := by
    simp only [Int.gcd, Int.natAbs_mul]
    rw [Nat.gcd_comm, Nat.gcd_comm (Int.natAbs ((b : ℤ) ^ M)), Nat.gcd_comm (Int.natAbs D)]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have h3 : Int.gcd ((b : ℤ) ^ M) (A * D + N) ∣ c := by
    rw [Int.gcd_comm]; exact gcd_pow_dvd_c hb hc hcs hk hA
  have h4 : Int.gcd D (A * D + N) = Int.gcd D N := by
    rw [show A * D + N = N + D * A by ring, Int.gcd_add_mul_left_right]
  rw [h4] at h2
  have h5 : Int.gcd ((b : ℤ) ^ M * D) (A * D + N) ≤ c * G :=
    Nat.le_of_dvd (by positivity) (dvd_trans h2 (Nat.mul_dvd_mul h3 hG))
  have h6 : ((Int.gcd ((b : ℤ) ^ M * D) (A * D + N) : ℕ) : ℤ) ≤ c * G := by exact_mod_cast h5
  calc (b : ℤ) ^ M * D ≤ q * (Int.gcd ((b : ℤ) ^ M * D) (A * D + N) : ℤ) := h1
    _ ≤ q * (c * G) := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The certificate.** With `N = 2w b²t⁴ − w b t⁴ + w t² − t + 2w`, `D = (b − 1)(b²t⁴ + 1)`,
`M = w² b t² + w b t + b − w²`, `Φ = (b − 2w²) b + (b(wt − 1) + w²) M`, `Ψ = (b(wt − 1) + w²) w³`:
`(b − 1) b² Φ · N − ((2w b² − w b) Φ + b Ψ) · D = (b − 1) b (b − 2w²) w³`. -/
theorem cert_w (w b t : ℤ) :
    ((b - 1) * b ^ 2 * ((b - 2 * w ^ 2) * b + (b * (w * t - 1) + w ^ 2) *
        (w ^ 2 * b * t ^ 2 + w * b * t + b - w ^ 2))) *
        (2 * w * b ^ 2 * t ^ 4 - w * b * t ^ 4 + w * t ^ 2 - t + 2 * w) -
      ((2 * w * b ^ 2 - w * b) * ((b - 2 * w ^ 2) * b + (b * (w * t - 1) + w ^ 2) *
          (w ^ 2 * b * t ^ 2 + w * b * t + b - w ^ 2)) + b * ((b * (w * t - 1) + w ^ 2) * w ^ 3)) *
        ((b - 1) * (b ^ 2 * t ^ 4 + 1)) =
      (b - 1) * b * (b - 2 * w ^ 2) * w ^ 3 := by ring

lemma Nw_eq (w b s : ℕ) :
    Nw w b s = (2 * w : ℕ) + (b : ℤ) ^ s *
      (2 * w * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 3 - w * b * ((b : ℤ) ^ s) ^ 3 + w * (b : ℤ) ^ s - 1) := by
  unfold Nw; push_cast; ring

/-- Away from base `2w²`, the period fraction reduces by a bounded factor only. -/
theorem gcd_Dn_Nw {b : ℕ} (hb : 2 ≤ b) (w s : ℕ) :
    Int.gcd (Dn b s) (Nw w b s) ∣
      Int.natAbs (((b : ℤ) - 1) * b * ((b : ℤ) - 2 * (w : ℤ) ^ 2) * (w : ℤ) ^ 3) := by
  set g := Int.gcd (Dn b s) (Nw w b s)
  have hgD : (g : ℤ) ∣ (Dn b s : ℤ) := Int.gcd_dvd_left _ _
  have hgN : (g : ℤ) ∣ Nw w b s := Int.gcd_dvd_right _ _
  rw [Dn_int (by omega)] at hgD
  have hcert := cert_w (w : ℤ) (b : ℤ) ((b : ℤ) ^ s)
  have h1 : (g : ℤ) ∣ ((b : ℤ) - 1) * b * ((b : ℤ) - 2 * (w : ℤ) ^ 2) * (w : ℤ) ^ 3 := by
    rw [← hcert]
    exact dvd_sub (Dvd.dvd.mul_left (by simpa [Nw] using hgN) _) (Dvd.dvd.mul_left hgD _)
  exact Int.ofNat_dvd_left.mp h1

/-- **Base `2w²`**: `N = n₀ p`, `b²T⁴ + 1 = q₀ p` with `p = 2w²T² − 2wT + 1`, and
`2w n₀ − (4w² − 1) q₀ = 1`. -/
theorem aurifeuille_w (w T : ℤ) :
    2 * w * (2 * w ^ 2) ^ 2 * T ^ 4 - w * (2 * w ^ 2) * T ^ 4 + w * T ^ 2 - T + 2 * w =
        ((4 * w ^ 3 - w) * T ^ 2 + (4 * w ^ 2 - 1) * T + 2 * w) * (2 * w ^ 2 * T ^ 2 - 2 * w * T + 1) ∧
      (2 * w ^ 2) ^ 2 * T ^ 4 + 1 =
        (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1) * (2 * w ^ 2 * T ^ 2 - 2 * w * T + 1) ∧
      2 * w * ((4 * w ^ 3 - w) * T ^ 2 + (4 * w ^ 2 - 1) * T + 2 * w) -
        (4 * w ^ 2 - 1) * (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1) = 1 :=
  ⟨by ring, by ring, by ring⟩

/-- In base `2w²` the reduced period fraction `n₀/((b − 1) q₀)` reduces by a factor dividing `b − 1`. -/
theorem gcd_base_w (w T : ℤ) (K : ℤ) :
    Int.gcd (K * (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1))
        (2 * w + T * ((4 * w ^ 3 - w) * T + (4 * w ^ 2 - 1))) ∣ K.natAbs := by
  set g := Int.gcd (K * (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1))
    (2 * w + T * ((4 * w ^ 3 - w) * T + (4 * w ^ 2 - 1)))
  have hgD : (g : ℤ) ∣ K * (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1) := Int.gcd_dvd_left _ _
  have hgN : (g : ℤ) ∣ 2 * w + T * ((4 * w ^ 3 - w) * T + (4 * w ^ 2 - 1)) := Int.gcd_dvd_right _ _
  have hcop : IsCoprime (2 * w + T * ((4 * w ^ 3 - w) * T + (4 * w ^ 2 - 1)))
      (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1) := ⟨2 * w, -(4 * w ^ 2 - 1), by ring⟩
  have h2 : (g : ℤ) ∣ K := (hcop.of_isCoprime_of_dvd_left hgN).dvd_of_dvd_mul_right hgD
  exact Int.ofNat_dvd_left.mp h2

/-! ## The bases -/

/-- Small scales: a constant below `b^{-(9·32^{L₀}+33)}` handles every `L ≤ L₀`. -/
lemma small_scale {b : ℕ} (hb : 2 ≤ b) {μ : ℝ} (hμ : 0 ≤ μ) {L L0 q : ℕ} (hL : L ≤ L0)
    (hq : 0 < q) :
    ((b : ℝ) ^ (9 * 32 ^ L0 + 33))⁻¹ ≤ (q : ℝ) ^ μ * ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ μ := Real.one_le_rpow hq1 hμ
  have h2 : ((b : ℝ) ^ (9 * 32 ^ L0 + 33))⁻¹ ≤ ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ hb1
    have := Nat.pow_le_pow_right (by norm_num : 0 < 32) hL
    omega
  calc _ ≤ ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := h2
    _ = 1 * ((b : ℝ) ^ (9 * 32 ^ L + 33))⁻¹ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

lemma two_w_lt {w L : ℕ} (hw : 1 ≤ w) (hL : w ≤ L) : 2 * w < 32 ^ L / 8 := by
  have h1 : w - 1 < 32 ^ (w - 1) := Nat.lt_pow_self (by norm_num)
  have h2 : 32 ^ w = 32 ^ (w - 1) * 32 := by rw [← pow_succ]; congr 1; omega
  have h3 : 32 ^ w ≤ 32 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  omega

/-- **Away from base `2w²`**: irrationality bound `6`. -/
theorem bound_six_w {b : ℕ} (hb : 2 ≤ w ∧ 3 * w + 1 ≤ b) (hne : b ≠ 2 * w ^ 2) :
    HankelDigitRank.HasIrrationalityBound (xiw w b) 6 := by
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  set K : ℤ := ((b : ℤ) - 1) * b * ((b : ℤ) - 2 * (w : ℤ) ^ 2) * (w : ℤ) ^ 3
  have hK : 0 < K.natAbs := by
    rw [Int.natAbs_pos]
    have h1 : (b : ℤ) - 1 ≠ 0 := by omega
    have h2 : (b : ℤ) ≠ 0 := by omega
    have h3 : (b : ℤ) - 2 * (w : ℤ) ^ 2 ≠ 0 := by
      intro h; apply hne; have : (b : ℤ) = ((2 * w ^ 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : (w : ℤ) ^ 3 ≠ 0 := pow_ne_zero _ (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  set G := K.natAbs
  set c1 : ℝ := 1 / ((2 * (w : ℝ) * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21)
  set c0 : ℝ := min c1 ((b : ℝ) ^ (9 * 32 ^ w + 33))⁻¹
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hK
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  refine bound_of_S_w hb (μ := 6) le_rfl (c0 := c0) (lt_min (by positivity) (by positivity))
    (fun L => prefixInt b (aZw w) (32 ^ L) * Dn b (32 ^ L / 8) + Nw w b (32 ^ L / 8))
    (fun L => b ^ (32 ^ L) * Dn b (32 ^ L / 8))
    (fun L => Nat.mul_pos (Nat.pow_pos (by omega)) (Dn_pos (by omega) _)) ?_ ?_ ?_
  · intro L hL
    have hD : (Dn b (32 ^ L / 8) : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos (by omega) _).ne'
    unfold Piw; push_cast; field_simp
  · intro L hL
    have hm := pow32_ge L hL
    have h8s := eight_mul_div L hL
    calc b ^ (32 ^ L) * Dn b (32 ^ L / 8) ≤ b ^ (32 ^ L) * b ^ (4 * (32 ^ L / 8) + 4) :=
          Nat.mul_le_mul_left _ (Dn_le (by omega) _)
      _ ≤ b ^ (2 * 32 ^ L) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro L hL q hq p hpq
    rcases Nat.lt_or_ge L w with hLw | hLw
    · exact le_trans (min_le_right _ _) (small_scale (by omega) (by norm_num) hLw.le hq)
    refine le_trans (min_le_left _ _) ?_
    set s := 32 ^ L / 8 with hsdef
    have hs := s_ge hL
    have h8s := eight_mul_div L hL
    have hcs := two_w_lt (by omega) hLw
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hDpos : 0 < Dn b s := Dn_pos (by omega) s
    have hcross : p * ((b : ℤ) ^ (32 ^ L) * (Dn b s : ℤ)) =
        q * (prefixInt b (aZw w) (32 ^ L) * (Dn b s : ℤ) +
          (((2 * w : ℕ) : ℤ) + (b : ℤ) ^ s * (2 * w * (b : ℤ) ^ 2 * ((b : ℤ) ^ s) ^ 3
            - w * b * ((b : ℤ) ^ s) ^ 3 + w * (b : ℤ) ^ s - 1))) := by
      rw [← Nw_eq]
      have hBr : (0 : ℝ) < ((b ^ (32 ^ L) * Dn b s : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) hDpos
      rw [div_eq_div_iff hqpos.ne' hBr.ne'] at hpq
      rw [mul_comm (q : ℤ)]; exact_mod_cast hpq
    have hden := S_denom_c (b := b) (s := s) (k := s + 1) (M := 32 ^ L) (c := 2 * w) (by omega)
      (by omega) hcs (by omega) (pow_dvd_prefix_w (b : ℤ) hL) (by exact_mod_cast hDpos) hK
      (by rw [← Nw_eq]; exact gcd_Dn_Nw (by omega) w s) hq hcross
    have hlow : (b : ℝ) ^ (12 * s + 2) ≤ 2 * w * G * q := by
      have h1 : ((b : ℤ) ^ (32 ^ L) * (Dn b s : ℤ) : ℝ) ≤ ((q * ((2 * w : ℕ) * G) : ℤ) : ℝ) := by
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
        _ ≤ q * (2 * w * G) := h1
        _ = 2 * w * G * q := by ring
    rw [show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h6 : (b : ℝ) ^ (72 * s + 12) ≤ (2 * w * G * q) ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hlow 6
      rw [← pow_mul] at this; rw [show 72 * s + 12 = (12 * s + 2) * 6 by ring]; exact this
    have hexp : 9 * 32 ^ L + 33 = (72 * s + 12) + 21 := by omega
    rw [hexp, pow_add]
    have hpos : (0 : ℝ) < (b : ℝ) ^ (72 * s + 12) := by positivity
    have hpos21 : (0 : ℝ) < (b : ℝ) ^ 21 := by positivity
    rw [show c1 = 1 / ((2 * (w : ℝ) * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21) from rfl,
      div_le_iff₀ (by positivity)]
    rw [mul_pow] at h6
    calc (1 : ℝ) = (b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21 *
          ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ := by field_simp
      _ ≤ ((2 * w * G) ^ 6 * (q : ℝ) ^ 6) * (b : ℝ) ^ 21 *
          ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ := by gcongr
      _ = (q : ℝ) ^ 6 * ((b : ℝ) ^ (72 * s + 12) * (b : ℝ) ^ 21)⁻¹ *
          ((2 * (w : ℝ) * (G : ℝ)) ^ 6 * (b : ℝ) ^ 21) := by ring

/-! ## Base `2w²` -/

/-- In base `b = 2w²` the period value is `n₀/((b − 1) q₀)`. -/
lemma Piw_base {b : ℕ} (hw : 1 ≤ w) (hbw : b = 2 * w ^ 2) (s : ℕ) :
    Piw w b s = (2 * (w : ℝ) + (b : ℝ) ^ s * ((4 * (w : ℝ) ^ 3 - w) * (b : ℝ) ^ s
        + (4 * (w : ℝ) ^ 2 - 1))) /
      (((b : ℝ) - 1) * (2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 + 2 * w * (b : ℝ) ^ s + 1)) := by
  have hb2 : 2 ≤ b := by subst hbw; nlinarith
  have hbR : (b : ℝ) = 2 * (w : ℝ) ^ 2 := by rw [hbw]; push_cast; ring
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    linarith
  unfold Piw
  have hD : (Dn b s : ℝ) ≠ 0 := by exact_mod_cast (Dn_pos hb2 s).ne'
  have hq : ((b : ℝ) - 1) * (2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 + 2 * w * (b : ℝ) ^ s + 1) ≠ 0 :=
    (mul_pos hb1 (by positivity)).ne'
  rw [div_eq_div_iff hD hq, Dn_real (by omega)]
  unfold Nw; push_cast
  set T := (b : ℝ) ^ s
  rw [hbR]
  ring

/-- The reduced repetition approximants in base `2w²`. -/
def PSw (w b L : ℕ) : ℤ :=
  prefixInt b (aZw w) (32 ^ L) * (((b : ℤ) - 1) * (2 * (w : ℤ) ^ 2 * ((b : ℤ) ^ (32 ^ L / 8)) ^ 2
      + 2 * w * (b : ℤ) ^ (32 ^ L / 8) + 1)) +
    (((2 * w : ℕ) : ℤ) + (b : ℤ) ^ (32 ^ L / 8) * ((4 * (w : ℤ) ^ 3 - w) * (b : ℤ) ^ (32 ^ L / 8)
      + (4 * (w : ℤ) ^ 2 - 1)))

def BSw (w b L : ℕ) : ℕ :=
  b ^ (32 ^ L) * ((b - 1) * (2 * w ^ 2 * (b ^ (32 ^ L / 8)) ^ 2 + 2 * w * b ^ (32 ^ L / 8) + 1))

lemma BSw_pos {b : ℕ} (hb : 2 ≤ b) (L : ℕ) : 0 < BSw w b L :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by positivity))

lemma BSw_cast {b : ℕ} (hb : 2 ≤ b) (L : ℕ) :
    ((BSw w b L : ℕ) : ℤ) = (b : ℤ) ^ (32 ^ L) * (((b : ℤ) - 1) *
      (2 * (w : ℤ) ^ 2 * ((b : ℤ) ^ (32 ^ L / 8)) ^ 2 + 2 * w * (b : ℤ) ^ (32 ^ L / 8) + 1)) := by
  unfold BSw; push_cast [Nat.cast_sub (show 1 ≤ b by omega)]; ring

lemma val_base {b : ℕ} (hw : 1 ≤ w) (hbw : b = 2 * w ^ 2) (L : ℕ) :
    (PSw w b L : ℝ) / BSw w b L =
      ((prefixInt b (aZw w) (32 ^ L) : ℝ) + Piw w b (32 ^ L / 8)) / (b : ℝ) ^ (32 ^ L) := by
  have hb2 : 2 ≤ b := by subst hbw; nlinarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    linarith
  have hc : ((BSw w b L : ℕ) : ℝ) = (((BSw w b L : ℕ) : ℤ) : ℝ) := rfl
  rw [hc, BSw_cast hb2, Piw_base hw hbw]
  set T := (b : ℝ) ^ (32 ^ L / 8)
  have hq : (0 : ℝ) < 2 * (w : ℝ) ^ 2 * T ^ 2 + 2 * w * T + 1 := by positivity
  unfold PSw
  push_cast
  rw [← show T = (b : ℝ) ^ (32 ^ L / 8) from rfl]
  have hX : ((b : ℝ) - 1) * (2 * (w : ℝ) ^ 2 * T ^ 2 + 2 * w * T + 1) ≠ 0 :=
    (mul_pos hb1 hq).ne'
  have hM : (b : ℝ) ^ (32 ^ L) ≠ 0 := by positivity
  rw [add_div' _ _ _ hX, div_div, div_eq_div_iff (mul_ne_zero hM hX) (mul_ne_zero hX hM)]
  ring

lemma BSw_le {b : ℕ} (hbw : b = 2 * w ^ 2) (hb : 3 ≤ b) {L : ℕ} (hL : 1 ≤ L) :
    BSw w b L ≤ b ^ (10 * (32 ^ L / 8) + 3) := by
  have h8s := eight_mul_div L hL
  set s := 32 ^ L / 8
  set T := b ^ s
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have h2w : 2 * w ≤ b := by subst hbw; nlinarith
  have hX : 2 * w ^ 2 * T ^ 2 + 2 * w * T + 1 ≤ b ^ 2 * T ^ 2 := by
    rw [← hbw]
    have h1 : 2 * w * T ≤ b * T ^ 2 := by
      calc 2 * w * T ≤ b * T := Nat.mul_le_mul_right _ h2w
        _ ≤ b * T ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : 1 ≤ b * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h3 : 3 * (b * T ^ 2) ≤ b ^ 2 * T ^ 2 := by
      rw [show b ^ 2 * T ^ 2 = b * (b * T ^ 2) by ring]; exact Nat.mul_le_mul_right _ hb
    omega
  unfold BSw
  calc b ^ (32 ^ L) * ((b - 1) * (2 * w ^ 2 * T ^ 2 + 2 * w * T + 1))
      ≤ b ^ (32 ^ L) * (b * (b ^ 2 * T ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hX)
    _ = b ^ (10 * s + 3) := by
        rw [show T = b ^ s from rfl, ← pow_mul, show b * (b ^ 2 * b ^ (s * 2)) = b ^ (2 * s + 3) by
          ring, ← pow_add]; congr 1; omega

/-- **Base `2w²`**: irrationality bound `36/5`. -/
theorem bound_base_w {b : ℕ} (hw : 2 ≤ w) (hbw : b = 2 * w ^ 2) :
    HankelDigitRank.HasIrrationalityBound (xiw w b) (36 / 5) := by
  have hb : 2 ≤ w ∧ 3 * w + 1 ≤ b := ⟨hw, by subst hbw; nlinarith⟩
  have hb2 : 2 ≤ b := by omega
  have hbR0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  set c1 : ℝ := (b : ℝ) ^ ((36 / 5 : ℝ) - 33) / (2 * (w : ℝ)) ^ (36 / 5 : ℝ)
  set c0 : ℝ := min c1 ((b : ℝ) ^ (9 * 32 ^ w + 33))⁻¹
  refine bound_of_S_w hb (μ := 36 / 5) (by norm_num) (c0 := c0)
    (lt_min (by positivity) (by positivity)) (PSw w b) (BSw w b) (BSw_pos hb2)
    (fun L _ => val_base (by omega) hbw L) ?_ ?_
  · intro L hL
    have hm := pow32_ge L hL
    have h8s := eight_mul_div L hL
    exact le_trans (BSw_le hbw (by omega) hL) (Nat.pow_le_pow_right (by omega) (by omega))
  · intro L hL q hq p hpq
    rcases Nat.lt_or_ge L w with hLw | hLw
    · exact le_trans (min_le_right _ _) (small_scale hb2 (by norm_num) hLw.le hq)
    refine le_trans (min_le_left _ _) ?_
    set s := 32 ^ L / 8 with hsdef
    have hs := s_ge hL
    have h8s := eight_mul_div L hL
    have hcs := two_w_lt (by omega) hLw
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    set T : ℤ := (b : ℤ) ^ s with hTdef
    have hT1 : (1 : ℤ) ≤ T := one_le_pow₀ (by omega)
    set D : ℤ := ((b : ℤ) - 1) * (2 * (w : ℤ) ^ 2 * T ^ 2 + 2 * w * T + 1) with hDdef
    have hb1Z : (0 : ℤ) < (b : ℤ) - 1 := by omega
    have hDpos : 0 < D := mul_pos hb1Z (by positivity)
    have hcross : p * ((b : ℤ) ^ (32 ^ L) * D) =
        q * (prefixInt b (aZw w) (32 ^ L) * D +
          (((2 * w : ℕ) : ℤ) + (b : ℤ) ^ s * ((4 * (w : ℤ) ^ 3 - w) * T + (4 * (w : ℤ) ^ 2 - 1)))) := by
      have hBr : (0 : ℝ) < ((BSw w b L : ℕ) : ℝ) := by exact_mod_cast BSw_pos hb2 L
      rw [div_eq_div_iff hqpos.ne' hBr.ne'] at hpq
      have h3 : p * ((BSw w b L : ℕ) : ℤ) = PSw w b L * q := by exact_mod_cast hpq
      rw [BSw_cast hb2] at h3
      unfold PSw at h3
      rw [hDdef, hTdef]
      linear_combination h3
    have hden := S_denom_c (b := b) (s := s) (k := s + 1) (M := 32 ^ L) (c := 2 * w) (by omega)
      (by omega) hcs (by omega) (pow_dvd_prefix_w (b : ℤ) hL) hDpos (G := b - 1) (by omega)
      (by
        have h := gcd_base_w (w : ℤ) T ((b : ℤ) - 1)
        rw [show ((b : ℤ) - 1).natAbs = b - 1 by omega] at h
        push_cast
        exact h) hq hcross
    -- `b^{10s+1} ≤ 2w q`
    have hlow : (b : ℝ) ^ (10 * s + 1) ≤ 2 * w * q := by
      have h1 : (((b : ℤ) ^ (32 ^ L) * D : ℤ) : ℝ) ≤ ((q * ((2 * w : ℕ) * (b - 1 : ℕ)) : ℤ) : ℝ) := by
        exact_mod_cast hden
      push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at h1
      have hTr : ((T : ℤ) : ℝ) = (b : ℝ) ^ s := by simp [T]
      rw [hDdef] at h1
      push_cast at h1
      rw [hTr] at h1
      have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
        linarith
      have hbR : (b : ℝ) = 2 * (w : ℝ) ^ 2 := by rw [hbw]; push_cast; ring
      have h2 : (b : ℝ) ^ (32 ^ L) * (2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 + 2 * w * (b : ℝ) ^ s + 1)
          ≤ 2 * w * q := by
        have h4 : ((b : ℝ) - 1) * ((b : ℝ) ^ (32 ^ L) *
            (2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 + 2 * w * (b : ℝ) ^ s + 1)) ≤
            ((b : ℝ) - 1) * (2 * w * q) := by linarith
        exact le_of_mul_le_mul_left h4 hb1
      have h3 : (b : ℝ) ^ (10 * s + 1) = (b : ℝ) ^ (32 ^ L) * (2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2) := by
        rw [← hbR, ← pow_mul, show (b : ℝ) * (b : ℝ) ^ (s * 2) = (b : ℝ) ^ (s * 2 + 1) by ring,
          ← pow_add]; congr 1; omega
      have h5 : (0 : ℝ) ≤ 2 * w * (b : ℝ) ^ s + 1 := by positivity
      have h6 : (0 : ℝ) < (b : ℝ) ^ (32 ^ L) := by positivity
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 ≤
        2 * (w : ℝ) ^ 2 * ((b : ℝ) ^ s) ^ 2 + 2 * w * (b : ℝ) ^ s + 1) h6.le]
    -- `c₁ ≤ q^{36/5} b^{-(72s+33)}`
    have hy : (0 : ℝ) < (b : ℝ) ^ (10 * s + 1) / (2 * w) := by positivity
    have hq' : (b : ℝ) ^ (10 * s + 1) / (2 * w) ≤ q := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hr := Real.rpow_le_rpow hy.le hq' (by norm_num : (0 : ℝ) ≤ 36 / 5)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hbR0.le] at hr
    have hexp : ((9 * 32 ^ L + 33 : ℕ) : ℝ) = 72 * (s : ℝ) + 33 := by
      have : 9 * 32 ^ L + 33 = 72 * s + 33 := by omega
      rw [this]; push_cast; ring
    rw [← Real.rpow_natCast (b : ℝ) (9 * 32 ^ L + 33), hexp, ← Real.rpow_neg hbR0.le]
    have hp : (0 : ℝ) < (b : ℝ) ^ (-(72 * (s : ℝ) + 33)) := by positivity
    calc c1 = (b : ℝ) ^ (((10 * s + 1 : ℕ) : ℝ) * (36 / 5)) / (2 * (w : ℝ)) ^ (36 / 5 : ℝ) *
          (b : ℝ) ^ (-(72 * (s : ℝ) + 33)) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hbR0]
          show (b : ℝ) ^ ((36 / 5 : ℝ) - 33) / (2 * (w : ℝ)) ^ (36 / 5 : ℝ) = _
          congr 2; push_cast; ring
      _ ≤ (q : ℝ) ^ (36 / 5 : ℝ) * (b : ℝ) ^ (-(72 * (s : ℝ) + 33)) :=
          mul_le_mul_of_nonneg_right hr hp.le

/-- **Base `2w²`**: no irrationality bound below `36/5`. -/
theorem not_bound_base_w {b : ℕ} (hw : 2 ≤ w) (hbw : b = 2 * w ^ 2) {μ : ℝ} (hμ : μ < 36 / 5) :
    ¬ HankelDigitRank.HasIrrationalityBound (xiw w b) μ := by
  have hb : 2 ≤ w ∧ 3 * w + 1 ≤ b := ⟨hw, by subst hbw; nlinarith⟩
  refine not_bound_of_approx (b := b) (x := 10) (y := 3) (z := 72) (w := 32) (by omega) (by omega)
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
  refine ⟨s, hsn, BSw w b L, PSw w b L, BSw_pos (by omega) L, ?_, ?_⟩
  · exact_mod_cast BSw_le hbw (by omega) hL
  · have hS := (S_err_w hb hL).1
    rw [val_base (by omega) hbw L]
    have he : 72 * s + 32 = 9 * 32 ^ L + 32 := by omega
    rw [he]; exact hS

/-! ## The theorem -/

/-- **Exact exponents for the family.** For `w ≥ 2` and every base `b ≥ 3w + 1`, the
irrationality exponent of `ξ_b(seqW w)` is `36/5` if `b = 2w²` and `6` otherwise. -/
theorem family_exact (w : ℕ) (hw : 2 ≤ w) (b : ℕ) (hb : 3 * w + 1 ≤ b) :
    HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue b (seqW w))
        (if b = 2 * w ^ 2 then 36 / 5 else 6) ∧
      ∀ μ : ℝ, μ < (if b = 2 * w ^ 2 then 36 / 5 else 6) →
        ¬ HankelDigitRank.HasIrrationalityBound (BaseFreeTransference.seriesValue b (seqW w)) μ := by
  split_ifs with hbw
  · exact ⟨bound_base_w hw hbw, fun μ hμ => not_bound_base_w hw hbw hμ⟩
  · exact ⟨bound_six_w ⟨hw, hb⟩ hbw, fun μ hμ => not_bound_lt_six_w ⟨hw, hb⟩ hμ⟩

/-! ## Automaticity -/

/-- The coding `0 ↦ 0, 2 ↦ w, 3 ↦ 2w − 1, 4 ↦ 2w, 5 ↦ 3w − 1`. -/
def code (w d : ℕ) : ℕ :=
  if d = 2 then w else if d = 3 then 2 * w - 1 else if d = 4 then 2 * w
  else if d = 5 then 3 * w - 1 else 0

lemma wdw_eq_code (w s i : ℕ) : wdw w s i = code w (wd s i) := by
  unfold wdw wd; split_ifs <;> simp [code]

lemma seqW_eq_code (w : ℕ) : seqW w = code w ∘ seqA := by
  funext n
  simp only [Function.comp]
  unfold seqW seqA
  split_ifs
  · exact wdw_eq_code _ _ _
  · simp [code]

/-- A letter-to-letter coding of a `k`-automatic sequence is `k`-automatic. -/
lemma isAutomatic_comp {k : ℕ} {a : ℕ → ℕ} (φ : ℕ → ℕ)
    (ha : AurifeuilleanAutomatic.IsAutomatic k a) :
    AurifeuilleanAutomatic.IsAutomatic k (φ ∘ a) := by
  unfold AurifeuilleanAutomatic.IsAutomatic at ha ⊢
  refine (ha.image (fun f => φ ∘ f)).subset ?_
  rintro f ⟨e, r, hr, rfl⟩
  exact ⟨fun n => a (k ^ e * n + r), ⟨e, r, hr, rfl⟩, rfl⟩

/-- **Every `seqW w` is `2`-automatic.** -/
theorem isAutomatic_seqW (w : ℕ) : AurifeuilleanAutomatic.IsAutomatic 2 (seqW w) := by
  rw [seqW_eq_code]; exact isAutomatic_comp _ AurifeuilleanAutomatic.isAutomatic_seqA

end AurifeuilleanFamily
