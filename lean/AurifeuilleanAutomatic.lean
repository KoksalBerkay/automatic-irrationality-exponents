import Mathlib
import AurifeuilleanSeparation

/-!
# The separating sequence is 2-automatic

A sequence `a : ℕ → ℕ` is `k`-automatic iff its `k`-kernel
`{n ↦ a(k^e n + r) : e ≥ 0, 0 ≤ r < k^e}` is finite (Eilenberg; Allouche–Shallit,
*Automatic Sequences*, Theorem 6.6.2). This file takes the finite kernel as the definition
(`IsAutomatic`) and proves:

* `dfao_of_isAutomatic`: a sequence with finite `k`-kernel is the output of a finite automaton
  reading the base-`k` digits of `n`, least significant digit first;
* `isAutomatic_seqA`: the sequence `seqA` of `AurifeuilleanSeparation` is 2-automatic.

The proof writes `seqA` through the signs of finitely many linear forms `8n − K·32^L − c`,
where `L = ⌊log₃₂ n⌋` (`seqA_eq_dig`): the digit changes only at the block boundaries
`32^L + j(32^L + 4) + a_t s + b_t` of the windows. Replacing `n` by `32^e n + r` multiplies
`32^L` by `32^e`, and each sign condition becomes `8n − K·32^L ≥ κ` with `κ` an integer in
`[−7, 9]` determined by `(e, r)` (`seqA_kernel`). So the 32-kernel is finite, and hence so is
the 2-kernel.
-/

namespace AurifeuilleanAutomatic

open AurifeuilleanSeparation Finset

/-! ## Kernels and automata -/

/-- The `k`-kernel of a sequence. -/
def kernel (k : ℕ) (a : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {f | ∃ e r, r < k ^ e ∧ f = fun n => a (k ^ e * n + r)}

/-- A sequence is `k`-automatic if its `k`-kernel is finite. -/
def IsAutomatic (k : ℕ) (a : ℕ → ℕ) : Prop := (kernel k a).Finite

lemma kernel_step {k : ℕ} {a f : ℕ → ℕ} (hf : f ∈ kernel k a) {d : ℕ} (hd : d < k) :
    (fun n => f (k * n + d)) ∈ kernel k a := by
  obtain ⟨e, r, hr, rfl⟩ := hf
  refine ⟨e + 1, k ^ e * d + r, ?_, ?_⟩
  · calc k ^ e * d + r < k ^ e * d + k ^ e := by omega
      _ = k ^ e * (d + 1) := by ring
      _ ≤ k ^ e * k := Nat.mul_le_mul_left _ hd
      _ = k ^ (e + 1) := by ring
  · funext n
    show a (k ^ e * (k * n + d) + r) = a (k ^ (e + 1) * n + (k ^ e * d + r))
    congr 1; ring

lemma self_mem_kernel (k : ℕ) (a : ℕ → ℕ) : a ∈ kernel k a :=
  ⟨0, 0, by simp, by funext n; simp⟩

/-- **Automaton.** A sequence with finite `k`-kernel is computed by a finite automaton with
output, reading the base-`k` digits of `n` from the least significant one: the states are the
kernel elements, the digit `d` sends `f` to `n ↦ f(kn + d)`, and the output of `f` is `f 0`. -/
theorem dfao_of_isAutomatic {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ} (h : IsAutomatic k a) :
    ∃ (σ : Type) (_ : Finite σ) (δ : σ → ℕ → σ) (s₀ : σ) (out : σ → ℕ),
      ∀ n, a n = out ((Nat.digits k n).foldl δ s₀) := by
  classical
  let σ := ↥(kernel k a)
  haveI : Finite σ := h.to_subtype
  let δ : σ → ℕ → σ := fun f d =>
    if hd : d < k then ⟨fun n => f.1 (k * n + d), kernel_step f.2 hd⟩ else f
  let out : σ → ℕ := fun f => f.1 0
  refine ⟨σ, inferInstance, δ, ⟨a, self_mem_kernel k a⟩, out, fun n => ?_⟩
  suffices H : ∀ n (f : σ), out ((Nat.digits k n).foldl δ f) = f.1 n from (H n ⟨a, self_mem_kernel k a⟩).symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [out]
    · rw [Nat.digits_def' (by omega) hn, List.foldl_cons,
        ih (n / k) (Nat.div_lt_self hn (by omega))]
      have hd : n % k < k := Nat.mod_lt _ (by omega)
      simp only [δ, dif_pos hd]
      rw [Nat.div_add_mod]

/-! ## `seqA` through boundary conditions -/

/-- Block start offsets `a_t s + b_t` of the period word, `t < 7`. -/
def oa : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | _ => 7

def ob : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 4

/-- Digit jumps at the block starts. -/
def od : ℕ → ℤ
  | 0 => 0 | 1 => -2 | 2 => 2 | 3 => -1 | 4 => 2 | 5 => -2 | _ => 1

/-- The boundary `8 · (32^L + j(32^L + 4) + a_t s + b_t) = K_{j,t} 32^L + c_{j,t}`. -/
def Kc (j t : ℕ) : ℕ := 8 + 8 * j + oa t

def cc (j t : ℕ) : ℕ := 32 * j + 8 * ob t

/-- Jump weights: the 8 periods, then the end of the window (`−4` at `j = 8`, `t = 0`). -/
def wt (j t : ℕ) : ℤ := if j < 8 then od t else if t = 0 then -4 else 0

/-- The digit selected by a table of boundary conditions. -/
def dig (P : ℕ → ℕ → Bool) : ℤ :=
  4 + ∑ j ∈ range 9, ∑ t ∈ range 7, cond (P j t) (wt j t) 0

lemma sum_od : ∑ t ∈ range 7, od t = 0 := by simp [Finset.sum_range_succ, od]

/-- The period word as a sum of jumps. -/
lemma wd_eq_jumps {s k : ℕ} (hk : k < 8 * s + 4) :
    (wd s k : ℤ) = 4 + ∑ t ∈ range 7, if oa t * s + ob t ≤ k then od t else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, oa, ob, od, wd]
  split_ifs <;> omega

lemma boundary_iff {s m j t n : ℕ} (hm : m = 8 * s) :
    Kc j t * m + cc j t ≤ 8 * n ↔ m + j * (m + 4) + (oa t * s + ob t) ≤ n := by
  have : Kc j t * m + cc j t = 8 * (m + j * (m + 4) + (oa t * s + ob t)) := by
    subst hm; unfold Kc cc; ring
  rw [this]; omega

lemma oa_lt {s t : ℕ} (hs : 1 ≤ s) (ht : t < 7) : oa t * s + ob t < 8 * s + 4 := by
  have h1 : oa t ≤ 7 := by unfold oa; split <;> omega
  have h2 : ob t ≤ 4 := by unfold ob; split <;> omega
  have h3 : oa t * s ≤ 7 * s := Nat.mul_le_mul_right s h1
  omega

/-- Inside the window and in the gap after it, `seqA` is the digit selected by the boundary
conditions at scale `L`. -/
theorem seqA_eq_dig {L n : ℕ} (hL : 1 ≤ L) (h1 : 32 ^ L ≤ n) (h2 : n < 32 ^ (L + 1)) :
    (seqA n : ℤ) = dig (fun j t => decide (Kc j t * 32 ^ L + cc j t ≤ 8 * n)) := by
  obtain ⟨hm, h8⟩ := window_facts hL
  set m := 32 ^ L with hmdef
  set s := m / 8 with hsdef
  have hs1 : 1 ≤ s := by omega
  have hms : m = 8 * s := h8.symm
  set v := m + 4 with hv
  have hcond : ∀ j t, (Kc j t * m + cc j t ≤ 8 * n) ↔ m + j * v + (oa t * s + ob t) ≤ n :=
    fun j t => boundary_iff hms
  unfold dig
  simp only [hcond]
  by_cases hw : n < 9 * m + 32
  · -- inside the window: only the period `j₀ = (n − m)/v` contributes
    rw [seqA_window hL h1 hw]
    set i := n - m with hi
    set j0 := i / v
    set k := i % v
    have hdiv : i = j0 * v + k := by rw [mul_comm]; exact (Nat.div_add_mod i v).symm
    have hk : k < v := Nat.mod_lt _ (by omega)
    have hj0 : j0 < 8 := by
      by_contra h
      have : 8 * v ≤ j0 * v := Nat.mul_le_mul_right v (by omega)
      omega
    rw [Finset.sum_eq_single j0]
    · rw [wd_eq_jumps (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      simp only [wt, if_pos hj0]
      by_cases hc : oa t * s + ob t ≤ k
      · rw [if_pos hc, decide_eq_true (by omega)]; rfl
      · rw [if_neg hc, decide_eq_false (by omega)]; rfl
    · intro j hj hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · -- earlier periods: all boundaries passed, the jumps sum to `0`
        have hj8 : j < 8 := by omega
        have hjv : (j + 1) * v ≤ j0 * v := Nat.mul_le_mul_right v hlt
        rw [← sum_od]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        have hlt' := oa_lt hs1 ht'
        have : m + j * v + (oa t * s + ob t) ≤ n := by
          have : j * v + v = (j + 1) * v := by ring
          omega
        rw [decide_eq_true this]; simp [wt, hj8]
      · -- later periods: no boundary passed
        refine Finset.sum_eq_zero fun t ht => ?_
        have hjv : (j0 + 1) * v ≤ j * v := Nat.mul_le_mul_right v hgt
        have : ¬ m + j * v + (oa t * s + ob t) ≤ n := by
          have : j0 * v + v = (j0 + 1) * v := by ring
          omega
        rw [decide_eq_false this]; rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · -- the gap after the window: every boundary passed, total `4 + 0 − 4 = 0`
    rw [not_lt] at hw
    have hgap := seqA_gap (L := L) (n := n) hw h2
    rw [hgap]
    rw [Finset.sum_eq_single 8]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, wt]
      have h0 : m + 8 * v + (oa 0 * s + ob 0) ≤ n := by simp [oa, ob]; omega
      rw [decide_eq_true h0]
      simp
    · intro j hj hne
      have hj8 : j < 8 := by have := Finset.mem_range.mp hj; omega
      rw [← sum_od]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      have hlt' := oa_lt hs1 ht'
      have hjv : (j + 1) * v ≤ 8 * v := Nat.mul_le_mul_right v (by omega)
      have : m + j * v + (oa t * s + ob t) ≤ n := by
        have : j * v + v = (j + 1) * v := by ring
        omega
      rw [decide_eq_true this]; simp [wt, hj8]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ## The 32-kernel -/

/-- The scale `32^{⌊log₃₂ n⌋}`. -/
def mm (n : ℕ) : ℕ := 32 ^ Nat.log 32 n

/-- The shifted thresholds `κ = ⌈(c − 8r)/32^e⌉`. -/
def kap (e r j t : ℕ) : ℤ := -((((8 * r : ℕ) : ℤ) - (cc j t : ℤ)) / ((32 ^ e : ℕ) : ℤ))

/-- The kernel element with value `x` at `0` and thresholds `κ`. -/
def Gk (x : ℕ) (κ : ℕ → ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then x else
    (dig (fun j t => decide (κ j t ≤ 8 * (n : ℤ) - (Kc j t : ℤ) * (mm n : ℤ)))).toNat

lemma ceil_iff {E y z : ℤ} (hE : 0 < E) : z ≤ E * y ↔ -((-z) / E) ≤ y := by
  rw [neg_le, Int.le_ediv_iff_mul_le hE]; constructor <;> intro h <;> linarith

lemma log_scale {e r n : ℕ} (hr : r < 32 ^ e) (hn : 1 ≤ n) :
    32 ^ (e + Nat.log 32 n) ≤ 32 ^ e * n + r ∧ 32 ^ e * n + r < 32 ^ (e + Nat.log 32 n + 1) := by
  have h1 : 32 ^ Nat.log 32 n ≤ n := Nat.pow_log_le_self 32 (by omega)
  have h2 : n < 32 ^ (Nat.log 32 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  constructor
  · rw [pow_add]; exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
  · calc 32 ^ e * n + r < 32 ^ e * n + 32 ^ e := by omega
      _ = 32 ^ e * (n + 1) := by ring
      _ ≤ 32 ^ e * 32 ^ (Nat.log 32 n + 1) := Nat.mul_le_mul_left _ h2
      _ = 32 ^ (e + Nat.log 32 n + 1) := by rw [← pow_add]; ring_nf

/-- **Kernel step.** For `e ≥ 1`, `r < 32^e`, `n ≥ 1`, the value `seqA(32^e n + r)` is the digit
selected by the conditions `8n − K·32^{⌊log₃₂ n⌋} ≥ κ(e, r)`. -/
theorem seqA_kernel {e r n : ℕ} (he : 1 ≤ e) (hr : r < 32 ^ e) (hn : 1 ≤ n) :
    seqA (32 ^ e * n + r) = Gk (seqA r) (kap e r) n := by
  obtain ⟨h1, h2⟩ := log_scale hr hn
  have hd := seqA_eq_dig (L := e + Nat.log 32 n) (by omega) h1 h2
  unfold Gk
  rw [if_neg (by omega), ← Int.toNat_natCast (seqA _), hd]
  congr 2
  funext j t
  congr 1
  apply propext
  have hE : (0 : ℤ) < ((32 ^ e : ℕ) : ℤ) := by positivity
  rw [kap, show ((8 * r : ℕ) : ℤ) - (cc j t : ℤ) = -((cc j t : ℤ) - ((8 * r : ℕ) : ℤ)) by ring,
    ← ceil_iff hE]
  unfold mm
  constructor
  · intro h
    have h' : ((Kc j t * 32 ^ (e + Nat.log 32 n) + cc j t : ℕ) : ℤ) ≤
        ((8 * (32 ^ e * n + r) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢; rw [pow_add] at h'; linarith
  · intro h
    have h' : ((Kc j t * 32 ^ (e + Nat.log 32 n) + cc j t : ℕ) : ℤ) ≤
        ((8 * (32 ^ e * n + r) : ℕ) : ℤ) := by
      push_cast at h ⊢; rw [pow_add]; linarith
    exact_mod_cast h'

lemma cc_le {j t : ℕ} (hj : j < 9) (ht : t < 7) : cc j t ≤ 288 := by
  have : ob t ≤ 4 := by unfold ob; split <;> omega
  unfold cc; omega

lemma kap_bounds {e r j t : ℕ} (he : 1 ≤ e) (hr : r < 32 ^ e) (hj : j < 9) (ht : t < 7) :
    -7 ≤ kap e r j t ∧ kap e r j t ≤ 9 := by
  have hc := cc_le hj ht
  have hE32 : 32 ≤ 32 ^ e := by
    calc 32 = 32 ^ 1 := by norm_num
      _ ≤ 32 ^ e := Nat.pow_le_pow_right (by norm_num) he
  set E : ℤ := ((32 ^ e : ℕ) : ℤ) with hEdef
  have hE : (0 : ℤ) < E := by positivity
  have hE32' : (32 : ℤ) ≤ E := by rw [hEdef]; exact_mod_cast hE32
  have hrE : (r : ℤ) < E := by rw [hEdef]; exact_mod_cast hr
  have h8r : ((8 * r : ℕ) : ℤ) = 8 * (r : ℤ) := by push_cast; ring
  have hc' : (cc j t : ℤ) ≤ 288 := by exact_mod_cast hc
  have hc0 : (0 : ℤ) ≤ (cc j t : ℤ) := by positivity
  unfold kap
  rw [← hEdef, h8r]
  constructor
  · have : (8 * (r : ℤ) - (cc j t : ℤ)) / E < 8 := by
      rw [Int.ediv_lt_iff_lt_mul hE]; linarith
    omega
  · have : -9 ≤ (8 * (r : ℤ) - (cc j t : ℤ)) / E := by
      rw [Int.le_ediv_iff_mul_le hE]; nlinarith
    omega

lemma dig_congr {P Q : ℕ → ℕ → Bool} (h : ∀ j < 9, ∀ t < 7, P j t = Q j t) : dig P = dig Q := by
  unfold dig
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun t ht => ?_
  rw [h j (Finset.mem_range.mp hj) t (Finset.mem_range.mp ht)]

/-- The 32-kernel of `seqA` is finite. -/
theorem kernel32_finite : (kernel 32 seqA).Finite := by
  classical
  let F : Fin 6 × (Fin 9 → Fin 7 → Fin 17) → (ℕ → ℕ) := fun p =>
    Gk p.1 (fun j t => if h : j < 9 ∧ t < 7 then ((p.2 ⟨j, h.1⟩ ⟨t, h.2⟩ : ℕ) : ℤ) - 7 else 0)
  refine ((Set.finite_range F).insert seqA).subset ?_
  rintro f ⟨e, r, hr, rfl⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · left; funext n; simp at hr; subst hr; simp
  · right
    refine ⟨(⟨seqA r, by have := seqA_le r; omega⟩, fun j t =>
      ⟨(kap e r j t + 7).toNat, by have := kap_bounds he hr j.2 t.2; omega⟩), ?_⟩
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, Gk]
    · rw [seqA_kernel he hr hn]
      simp only [F, Gk, if_neg (by omega : n ≠ 0)]
      congr 1
      apply dig_congr
      intro j hj t ht
      have hb := kap_bounds he hr hj ht
      simp only [hj, ht, and_self, dif_pos]
      congr 2
      omega

/-- **`seqA` is 2-automatic**: its 2-kernel is finite. -/
theorem isAutomatic_seqA : IsAutomatic 2 seqA := by
  classical
  let F : (ℕ → ℕ) × Fin 5 × Fin 32 → (ℕ → ℕ) := fun p n => p.1 (2 ^ (p.2.1 : ℕ) * n + p.2.2)
  refine ((kernel32_finite.prod (Set.finite_univ (α := Fin 5 × Fin 32))).image F).subset ?_
  rintro f ⟨e, r, hr, rfl⟩
  set q := e / 5
  set t := e % 5
  have he : e = 5 * q + t := (Nat.div_add_mod e 5).symm
  have h2e : 2 ^ e = 32 ^ q * 2 ^ t := by
    rw [he, pow_add, pow_mul]; norm_num
  have ht5 : t < 5 := Nat.mod_lt _ (by norm_num)
  have h2t : 2 ^ t ≤ 16 := by
    calc 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 := by norm_num
  set r0 := r % 32 ^ q
  set r' := r / 32 ^ q
  have hr' : r' < 2 ^ t := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← h2e]; exact hr
  have hr0 : r0 < 32 ^ q := Nat.mod_lt _ (by positivity)
  refine ⟨((fun n => seqA (32 ^ q * n + r0)), (⟨t, ht5⟩, ⟨r', by omega⟩)),
    ⟨⟨q, r0, hr0, rfl⟩, Set.mem_univ _⟩, ?_⟩
  funext n
  simp only [F]
  congr 1
  have : r = 32 ^ q * r' + r0 := (Nat.div_add_mod r (32 ^ q)).symm
  rw [h2e, this]; ring

/-- **`seqA` is generated by a finite automaton** reading the binary digits of `n`, least
significant first. -/
theorem seqA_dfao :
    ∃ (σ : Type) (_ : Finite σ) (δ : σ → ℕ → σ) (s₀ : σ) (out : σ → ℕ),
      ∀ n, seqA n = out ((Nat.digits 2 n).foldl δ s₀) :=
  dfao_of_isAutomatic le_rfl isAutomatic_seqA

end AurifeuilleanAutomatic
