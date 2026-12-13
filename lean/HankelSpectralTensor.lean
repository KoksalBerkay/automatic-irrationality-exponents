import Mathlib
import HankelDigitRank

open scoped BigOperators Matrix RealInnerProductSpace
open Filter Topology

/-! # Rectangular Hankel matrices, tensor unfoldings and singular values
-/

namespace HankelSpectralTensor

open CurvePeriodComplexity HankelDigitRank

/-! ### 1. Characteristic-Zero Linear Complexity (Berlekamp–Massey) Bridge -/

/-- If a sequence `a : ℕ → ℕ` satisfies a rational linear recurrence of order `L` on the prefix
`0 ≤ n < 2 * N - 1`, i.e. `a (L + j) = ∑ i < L, c i * a (i + j)` for all `j` with `L + j < 2 * N - 1`,
then `rank_ℚ H_N(a) ≤ L`. -/
theorem linear_recurrence_order_ge_hankel_rank (a : ℕ → ℕ) (N L : ℕ) (c : Fin L → ℚ)
    (hrec : ∀ j, L + j < 2 * N - 1 →
      (a (L + j) : ℚ) = ∑ i : Fin L, c i * (a (i.val + j) : ℚ)) :
    (squareHankel a N).rank ≤ L := by
  by_cases hLN : N ≤ L
  · exact le_trans (Matrix.rank_le_card_height (squareHankel a N)) (by simpa using hLN)
  · rw [← finrank_rowSpan_eq_rank (squareHankel a N)]
    let R : ℕ → (Fin N → ℚ) := fun i j => (a (i + j.val) : ℚ)
    set U : Submodule ℚ (Fin N → ℚ) :=
      Submodule.span ℚ (Set.range fun i : Fin L => R i.val)
    have hRk_mem : ∀ k < N, R k ∈ U := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        by_cases hkL : k < L
        · exact Submodule.subset_span ⟨⟨k, hkL⟩, rfl⟩
        · have hcomb : R k = ∑ i : Fin L, c i • R (i.val + (k - L)) := by
            ext j
            simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hidx : L + (k - L + j.val) = k + j.val := by omega
            have hlt : L + (k - L + j.val) < 2 * N - 1 := by omega
            have h1 := hrec (k - L + j.val) hlt
            rw [hidx] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h2 : i.val + (k - L + j.val) = i.val + (k - L) + j.val := by omega
            rw [h2]
          rw [hcomb]
          refine Submodule.sum_mem _ fun i _ => ?_
          exact Submodule.smul_mem _ _ (ih (i.val + (k - L)) (by omega) (by omega))
    have hle : Submodule.span ℚ (Set.range fun i : Fin N => (squareHankel a N) i) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hRk_mem i.val i.isLt
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin N => (squareHankel a N) i))
        ≤ Module.finrank ℚ U := Submodule.finrank_mono hle
      _ ≤ (Set.range fun i : Fin L => R i.val).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin L) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = L := Fintype.card_fin L

/-! ### 2. Rectangular Iohvidov–Frobenius Extension & Complete Subcritical Phase Diagram -/

/-- **Rectangular Iohvidov–Frobenius Hankel Extension Lemma**:
If `N ≤ J₀` and `H_{N, J₀}(a)` has rank `r < N`, then there exist `d₁ ≤ r` and `t₀ ≥ N - r`
with `d₁ + t₀ ≤ N` such that:
1. Every top submatrix `H_{m, J₀}` (`m ≤ d₁ + t₀`) has rank `≤ d₁`.
2. Every left-kernel vector `λ` of `H_{m, J₀}` (`m ≤ d₁ + t₀`) automatically satisfies
   `∑_{k < m} λ_k a_{k + j} = 0` for all `0 ≤ j < J₀ + t₀ + d₁ - m`. -/
theorem hankel_rect_decomposition (a : ℕ → ℕ) (N J₀ : ℕ) (hNJ : N ≤ J₀)
    (hr : (hankelMatrix a N J₀).rank < N) :
    ∃ d₁ t₀ : ℕ,
      d₁ ≤ (hankelMatrix a N J₀).rank ∧
      N - (hankelMatrix a N J₀).rank ≤ t₀ ∧
      d₁ + t₀ ≤ N ∧
      (∀ m ≤ d₁ + t₀, (hankelMatrix a m J₀).rank ≤ d₁) ∧
      (∀ m ≤ d₁ + t₀, ∀ lam : Fin m → ℚ,
        (∀ j < J₀, ∑ k : Fin m, lam k * (a (k.val + j) : ℚ) = 0) →
        ∀ j < J₀ + t₀ + d₁ - m, ∑ k : Fin m, lam k * (a (k.val + j) : ℚ) = 0) := by
  classical
  set H := hankelMatrix a N J₀
  set r := H.rank
  let R : ℕ → (Fin J₀ → ℚ) := fun i j => (a (i + j.val) : ℚ)
  let V : ℕ → Submodule ℚ (Fin J₀ → ℚ) := fun k =>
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
  let W : ℕ → (Fin J₀ → ℚ) := fun t j => e (t + j.val)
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
  have hW0 : ∀ j : Fin J₀, e j.val = 0 := by
    intro j
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R] at hj
    simp only [e]
    linarith
  have hmain : ∃ t₀ : ℕ,
      N - r ≤ t₀ ∧ d₁ + t₀ ≤ N ∧
      (∀ s < J₀ + t₀ - 1, e s = 0) := by
    by_cases hexW : ∃ t : ℕ, d₁ + t < N ∧ W t ≠ 0
    · let t₀ := Nat.find hexW
      have ht₀_spec : d₁ + t₀ < N ∧ W t₀ ≠ 0 := Nat.find_spec hexW
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have ht0 : t₀ = 0 := by omega
        apply ht₀_spec.2
        ext j; simp [W, ht0, hW0 j]
      have he_zero : ∀ s < J₀ + t₀ - 1, e s = 0 := by
        intro s hs
        by_cases hsJ : s < J₀
        · exact hW0 ⟨s, hsJ⟩
        · have ht_lt : s - (J₀ - 1) < t₀ := by omega
          have hWt0 : W (s - (J₀ - 1)) = 0 := by
            by_contra hne
            exact Nat.find_min hexW ht_lt ⟨by omega, hne⟩
          have heval := congrFun hWt0 ⟨J₀ - 1, by omega⟩
          simp only [W, Pi.zero_apply] at heval
          have hidx : s - (J₀ - 1) + (J₀ - 1) = s := by omega
          rwa [hidx] at heval
      have he_nez : e (J₀ + t₀ - 1) ≠ 0 := by
        intro h0
        apply ht₀_spec.2
        ext j
        simp only [W, Pi.zero_apply]
        by_cases hlt : t₀ + j.val < J₀ + t₀ - 1
        · exact he_zero _ hlt
        · have heq : t₀ + j.val = J₀ + t₀ - 1 := by omega
          rw [heq]; exact h0
      set K := N - d₁ - t₀
      let Wfam : Fin K → (Fin J₀ → ℚ) := fun u => W (t₀ + u.val)
      let p : Fin K → Fin J₀ := fun u => ⟨J₀ - 1 - u.val, by omega⟩
      have hp_strict : StrictAnti p := by
        intro u₁ u₂ hlt
        change J₀ - 1 - u₂.val < J₀ - 1 - u₁.val
        omega
      have hWfam_zero : ∀ u : Fin K, ∀ j : Fin J₀, j < p u → Wfam u j = 0 := by
        intro u j hj
        have hjlt : j.val < J₀ - 1 - u.val := hj
        exact he_zero (t₀ + u.val + j.val) (by omega)
      have hWfam_nez : ∀ u : Fin K, Wfam u (p u) ≠ 0 := by
        intro u
        simp only [Wfam, W, p]
        have hidx : t₀ + u.val + (J₀ - 1 - u.val) = J₀ + t₀ - 1 := by omega
        rw [hidx]; exact he_nez
      have hli_W : LinearIndependent ℚ Wfam :=
        linearIndependent_of_decreasing_pivot Wfam p hp_strict hWfam_zero hWfam_nez
      set U₂ : Submodule ℚ (Fin J₀ → ℚ) := Submodule.span ℚ (Set.range Wfam)
      have hU₂_dim : Module.finrank ℚ U₂ = K := by
        rw [finrank_span_eq_card hli_W, Fintype.card_fin]
      have hU₂_le_VN : U₂ ≤ V N := by
        rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        exact hW_in_VN (t₀ + u.val) (by omega)
      have hU₂_vanish : ∀ v ∈ U₂, ∀ j : Fin J₀, j.val < d₁ → v j = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨u, rfl⟩ j hj
          exact hWfam_zero u j (by change j.val < J₀ - 1 - u.val; omega)
        · intro j _; simp
        · intro x y _ _ hx hy j hj; simp [hx j hj, hy j hj]
        · intro s x _ hx j hj; simp [hx j hj]
      have hVd₁_disj : Disjoint (V d₁) U₂ := by
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        rw [Submodule.mem_span_range_iff_exists_fun] at hv1
        rcases hv1 with ⟨β, rfl⟩
        have hvan : ∀ (j : ℕ) (hjJ : j < J₀),
            (∑ k : Fin d₁, β k • R k.val) ⟨j, hjJ⟩ = 0 := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ih =>
            intro hjJ
            by_cases hjd : j < d₁
            · exact hU₂_vanish _ hv2 ⟨j, hjJ⟩ hjd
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
      have he_zero : ∀ s < J₀ + (N - d₁) - 1, e s = 0 := by
        intro s hs
        by_cases hsJ : s < J₀
        · exact hW0 ⟨s, hsJ⟩
        · have hWt := hexW (s - (J₀ - 1)) (by omega)
          have heval := congrFun hWt ⟨J₀ - 1, by omega⟩
          simp only [W, Pi.zero_apply] at heval
          have hidx : s - (J₀ - 1) + (J₀ - 1) = s := by omega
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
    rw [← finrank_rowSpan_eq_rank (hankelMatrix a m J₀)]
    have hle : Submodule.span ℚ (Set.range fun i : Fin m => (hankelMatrix a m J₀) i) ≤ V d₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hRk_mem i.val (by omega)
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin m => (hankelMatrix a m J₀) i))
        ≤ Module.finrank ℚ (V d₁) := Submodule.finrank_mono hle
      _ = d₁ := hdim_d₁
  · intro m hm lam hlam j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hjJ : j < J₀
      · exact hlam j hjJ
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

set_option maxHeartbeats 400000 in
/-- **Sharp Rectangular / Subcritical `d`-Way Unfolding Lower Bound**:
For every integer `d ≥ 2`, base `b ≥ 2`, irrational `ξ` with `HasIrrationalityBound ξ μ`
(`2 ≤ μ`), and `ε > 0`, eventually
  `(min 1 (d / μ) - ε) * N ≤ rank_ℚ H_{N, (d - 1) * (N - 1) + 1}(ξ, b)`.
In the subcritical regime `2 ≤ d < μ`, this yields the exact sharp slope `d / μ`. -/
theorem hankel_rect_sharp_lower_bound {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (min 1 ((d : ℝ) / μ) - ε) * (N : ℝ) ≤
        ((hankelMatrix a N ((d - 1) * (N - 1) + 1)).rank : ℝ) := by
  obtain ⟨c, hc, hdioph⟩ := linear_form_bound_of_irrationalityBound hbound
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set θ : ℝ := min 1 ((d : ℝ) / μ) - ε
  have hθ_lt1 : θ < 1 := by
    have : min 1 ((d : ℝ) / μ) ≤ 1 := min_le_left _ _
    simp only [θ]; linarith
  have hθ_lt_dμ : θ ≤ (d : ℝ) / μ - ε := by
    have : min 1 ((d : ℝ) / μ) ≤ (d : ℝ) / μ := min_le_right _ _
    simp only [θ]; linarith
  -- Choose `K ≥ 1` with `1 / K` small enough that BOTH `α * θ < 1` AND `μ * α * θ < d`!
  set gap1 : ℝ := min (1 - θ) (μ * ε)
  have hgap1_pos : 0 < gap1 := lt_min (by linarith) (by positivity)
  obtain ⟨K, hK_real⟩ := exists_nat_gt (4 * max 1 (d : ℝ) / gap1)
  have hK_pos : 1 ≤ K := by
    have hpos : (0 : ℝ) < 4 * max 1 (d : ℝ) / gap1 := by positivity
    have : (0 : ℝ) < (K : ℝ) := lt_trans hpos hK_real
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hKpos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  set α : ℝ := 1 + 1 / (K : ℝ)
  have hK_inv_small : 1 / (K : ℝ) < gap1 / (4 * max 1 (d : ℝ)) := by
    rw [div_lt_div_iff₀ hKpos_r (by positivity)]
    have h1 := (div_lt_iff₀ hgap1_pos).mp hK_real
    linarith
  have hαθ_lt1 : α * θ < 1 := by
    by_cases hθnn : 0 ≤ θ
    · have hθ_le1 : θ ≤ 1 := le_of_lt hθ_lt1
      have hgap_le : gap1 ≤ 1 - θ := min_le_left _ _
      have hmax_ge1 : (1 : ℝ) ≤ max 1 (d : ℝ) := le_max_left _ _
      have hinv : 1 / (K : ℝ) < (1 - θ) / 4 := by
        have h1 : gap1 / (4 * max 1 (d : ℝ)) ≤ (1 - θ) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hgap_le, hmax_ge1, hgap1_pos]
        linarith only [hK_inv_small, h1]
      have hprod : θ / (K : ℝ) ≤ 1 / (K : ℝ) := by
        have h1 : θ * (1 / (K : ℝ)) ≤ 1 * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hθ_le1 (by positivity)
        simpa only [mul_one_div, one_mul] using h1
      have hrew : α * θ = θ + θ / (K : ℝ) := by simp only [α]; ring
      linarith only [hrew, hprod, hinv, hθ_lt1]
    · have hαpos : 0 < α := by simp only [α]; positivity
      have : α * θ < 0 := mul_neg_of_pos_of_neg hαpos (lt_of_not_ge hθnn)
      linarith
  have hgap_pos : 0 < (d : ℝ) - μ * α * θ := by
    have hαpos : 0 < α := by simp only [α]; positivity
    have h1 : μ * θ ≤ (d : ℝ) - μ * ε := by
      have hmul := mul_le_mul_of_nonneg_left hθ_lt_dμ (by linarith : (0 : ℝ) ≤ μ)
      have hrew : μ * ((d : ℝ) / μ - ε) = (d : ℝ) - μ * ε := by
        field_simp [show μ ≠ 0 by linarith]
      linarith only [hmul, hrew]
    have hgap_le : gap1 ≤ μ * ε := min_le_right _ _
    have hmax_ged : (d : ℝ) ≤ max 1 (d : ℝ) := le_max_right _ _
    have hinv : (d : ℝ) / (K : ℝ) < μ * ε / 4 := by
      have h1' : (d : ℝ) * (1 / (K : ℝ)) < (d : ℝ) * (gap1 / (4 * max 1 (d : ℝ))) :=
        mul_lt_mul_of_pos_left hK_inv_small hd_pos
      have h2' : (d : ℝ) * (gap1 / (4 * max 1 (d : ℝ))) ≤ μ * ε / 4 := by
        have hdm : (d : ℝ) / max 1 (d : ℝ) ≤ 1 := div_le_one_of_le₀ hmax_ged (by positivity)
        have hrew : (d : ℝ) * (gap1 / (4 * max 1 (d : ℝ))) = ((d : ℝ) / max 1 (d : ℝ)) * (gap1 / 4) := by
          field_simp [show max 1 (d : ℝ) ≠ 0 by positivity]
        rw [hrew]
        nlinarith only [hdm, hgap_le, hgap1_pos]
      have hrew2 : (d : ℝ) * (1 / (K : ℝ)) = (d : ℝ) / (K : ℝ) := by ring
      linarith only [h1', h2', hrew2]
    have hrew : μ * α * θ = μ * θ + (μ * θ) / (K : ℝ) := by simp only [α]; ring
    have hdiv_le : (μ * θ) / (K : ℝ) ≤ (d : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [h1, (show 0 < μ * ε by positivity)]) hKpos_r.le
    linarith only [hrew, h1, hdiv_le, hinv, (show 0 < μ * ε by positivity)]
  set δ : ℝ := (d : ℝ) - μ * α * θ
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
    (((b : ℝ) ^ (μ + (d : ℝ)) / c) * (2 * (b : ℝ) ^ K) ^ Mμ) (K * Mμ + 1)
  filter_upwards [hev_step5, hev_d1zero, hev_sub3a, hev_main, eventually_ge_atTop 2]
    with N hN5 hNd0 hN3a hNmain hN2
  by_contra hlt_r
  push Not at hlt_r
  set J₀ : ℕ := (d - 1) * (N - 1) + 1
  have hNJ : N ≤ J₀ := by
    have h1 : 1 * (N - 1) ≤ (d - 1) * (N - 1) := Nat.mul_le_mul_right (N - 1) (by omega)
    omega
  set r := (hankelMatrix a N J₀).rank
  have hr_lt_N : r < N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have : (r : ℝ) < (N : ℝ) := lt_trans hlt_r (by nlinarith)
    exact_mod_cast this
  obtain ⟨d₁, t₀, hd₁_le_r, ht₀_ge, hd₁t₀_le, hrank_top, hext⟩ :=
    hankel_rect_decomposition a N J₀ hNJ hr_lt_N
  by_cases hd₁0 : d₁ = 0
  · have hrank1 : (hankelMatrix a 1 J₀).rank = 0 := by
      have hle := hrank_top 1 (by omega)
      omega
    have ha_zero : ∀ j < J₀, a j = 0 := by
      intro j hj
      have hbot : LinearMap.range (hankelMatrix a 1 J₀).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hrank1
      have hmem : (hankelMatrix a 1 J₀).mulVecLin (Pi.single ⟨j, hj⟩ 1) ∈
          LinearMap.range (hankelMatrix a 1 J₀).mulVecLin := ⟨Pi.single ⟨j, hj⟩ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem ⟨0, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMatrix,
        Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zero_add, Pi.zero_apply, Nat.cast_eq_zero] at h0
      exact h0
    have hJ0_cond : (1 : ℤ) * (1 : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ J₀ := by
      have hpow_ge : (b : ℤ) ^ 1 ≤ (b : ℤ) ^ J₀ := pow_le_pow_right₀ (by omega) (by omega)
      have : (b : ℤ) - 1 < (b : ℤ) ^ 1 := by simp
      omega
    have hmaster0 := master_recurrence_diophantine_bound (m := 1) (J := J₀) (L := 1)
      hb hc (by linarith) hexp hdioph (fun _ => 1)
      (fun h => by have := congrFun h ⟨0, by omega⟩; simp at this)
      (fun _ => by simp) hJ0_cond
      (fun j hj => by simp [ha_zero j hj])
    simp only [Nat.cast_one, Real.one_rpow, mul_one, one_mul] at hmaster0
    have hpow_N : (b : ℝ) ^ N ≤ (b : ℝ) ^ J₀ := pow_le_pow_right₀ hb1.le hNJ
    have h1 : c * (b : ℝ) ^ N ≤ (b : ℝ) ^ (μ - 1) := by nlinarith
    have hbm_le : (b : ℝ) ^ (μ - 1) ≤ (b : ℝ) ^ μ :=
      Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
    simp only [pow_zero, mul_one] at hNd0
    have h3 : (b : ℝ) ^ μ < c * (b : ℝ) ^ N := by
      have := mul_lt_mul_of_pos_left hNd0 hc
      have hrew : c * ((b : ℝ) ^ μ / c) = (b : ℝ) ^ μ := by field_simp [hc.ne']
      linarith
    linarith
  · have hd₁_pos : 1 ≤ d₁ := by omega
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
    by_cases hm_gt : d₁ + t₀ < m
    · have hN_lt : (N : ℝ) < α * (r : ℝ) + 1 := by
        have h3 : (N : ℝ) + (d₁ : ℝ) < (r : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : N + d₁ < r + m)
        have hd₁_le_rr : (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd₁_le_r
        have hα_ge1 : 0 ≤ α - 1 := by
          have : 0 ≤ 1 / (K : ℝ) := by positivity
          simp only [α]; linarith
        nlinarith
      have hαpos : 0 < α := by simp only [α]; positivity
      have : (N : ℝ) < α * (θ * (N : ℝ)) + 1 := lt_trans hN_lt (by nlinarith)
      linarith
    · push Not at hm_gt
      have hm_le_N : m ≤ N := by omega
      have hrank_m : (hankelMatrix a m J₀).rank ≤ d₁ := hrank_top m hm_gt
      set L := (m * (b - 1)) ^ K + 1
      have hcard : (m * (b - 1) * L + 1) ^ (hankelMatrix a m J₀).rank < (L + 1) ^ m := by
        have hρ_lt : (hankelMatrix a m J₀).rank < m := by omega
        have hK_ineq : (hankelMatrix a m J₀).rank ≤ K * (m - (hankelMatrix a m J₀).rank) := by
          calc (hankelMatrix a m J₀).rank ≤ d₁ := hrank_m
            _ ≤ K * s := hKs_ge
            _ ≤ K * (m - (hankelMatrix a m J₀).rank) := Nat.mul_le_mul_left K (by omega)
        exact siegel_card_bound hb (by omega) hρ_lt hK_ineq
      obtain ⟨lam, hlam_ne, hlam_bd, hlam_ker⟩ :=
        siegel_left_kernel (fun (i : Fin m) (j : Fin J₀) => a (i.val + j.val))
          (fun i j => hexp.1 (i.val + j.val)) (hankelMatrix a m J₀)
          (fun _ _ => rfl) hcard
      set J := J₀ + t₀ + d₁ - m
      have hJ_ge_N : N ≤ J := by omega
      have hlam_ext : ∀ j < J, ∑ k : Fin m, (lam k : ℚ) * (a (k.val + j) : ℚ) = 0 :=
        hext m hm_gt (fun k => (lam k : ℚ)) (fun j hj => hlam_ker ⟨j, hj⟩)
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
      have hmaster := master_recurrence_diophantine_bound hb hc (by linarith only [hμ]) hexp hdioph
        lam hlam_ne hlam_bd hStep5 hlam_ext
      -- Compare `J - (μ - 1) * m` with `δ * N - (μ + d)`
      have hexp_ge : δ * (N : ℝ) - (μ + (d : ℝ)) < (J : ℝ) - (μ - 1) * (m : ℝ) := by
        have hJ0_ge_r : ((d : ℝ) - 1) * (N : ℝ) - (d : ℝ) ≤ (J₀ : ℝ) := by
          have hd1_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hN1_r : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hJ0_eq : (J₀ : ℝ) = ((d : ℝ) - 1) * ((N : ℝ) - 1) + 1 := by
            simp only [J₀, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hd1_r, hN1_r]
          linarith only [hJ0_eq]
        have hJ_ge_r : (J₀ : ℝ) + (N : ℝ) - (r : ℝ) + (d₁ : ℝ) - (m : ℝ) ≤ (J : ℝ) := by
          have : J₀ + N + d₁ ≤ J + r + m := by omega
          have hr' : (J₀ + N + d₁ : ℝ) ≤ (J + r + m : ℝ) := by exact_mod_cast this
          linarith only [hr']
        have hd₁_le_rr : (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd₁_le_r
        have hα_ge1 : 1 ≤ α := by
          have : 0 ≤ 1 / (K : ℝ) := by positivity
          simp only [α]; linarith only [this]
        have hμα_ge1 : 0 ≤ μ * α - 1 := by nlinarith only [hμ, hα_ge1]
        have hμα_pos : 0 < μ * α := by nlinarith only [hμ, hα_ge1]
        calc (J : ℝ) - (μ - 1) * (m : ℝ)
            ≥ (J₀ : ℝ) + (N : ℝ) - (r : ℝ) + (d₁ : ℝ) - μ * (m : ℝ) := by linarith only [hJ_ge_r]
          _ ≥ (d : ℝ) * (N : ℝ) - (d : ℝ) - (r : ℝ) + (d₁ : ℝ) - μ * (m : ℝ) := by
              linarith only [hJ0_ge_r]
          _ ≥ (d : ℝ) * (N : ℝ) - (d : ℝ) - (r : ℝ) + (d₁ : ℝ) - μ * (α * (d₁ : ℝ) + 1) := by
              nlinarith only [hμ, hm_le_real]
          _ = (d : ℝ) * (N : ℝ) - (d : ℝ) - (r : ℝ) - (μ * α - 1) * (d₁ : ℝ) - μ := by ring
          _ ≥ (d : ℝ) * (N : ℝ) - (d : ℝ) - (r : ℝ) - (μ * α - 1) * (r : ℝ) - μ := by
              nlinarith only [hμα_ge1, hd₁_le_rr]
          _ = (d : ℝ) * (N : ℝ) - μ * α * (r : ℝ) - (μ + (d : ℝ)) := by ring
          _ > (d : ℝ) * (N : ℝ) - μ * α * (θ * (N : ℝ)) - (μ + (d : ℝ)) := by
              nlinarith only [hμα_pos, hlt_r]
          _ = δ * (N : ℝ) - (μ + (d : ℝ)) := by simp only [δ]; ring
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
      have hBN_eq : B ^ N = (b : ℝ) ^ (δ * (N : ℝ)) := by
        simp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
      have hpow_split : (b : ℝ) ^ (δ * (N : ℝ) - (μ + (d : ℝ))) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) < (b : ℝ) ^ J := by
        rw [← Real.rpow_add hbpos, ← Real.rpow_natCast (b : ℝ) J]
        exact Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith only [hexp_ge])
      have hbμd_pos : (0 : ℝ) < (b : ℝ) ^ (μ + (d : ℝ)) := Real.rpow_pos_of_pos hbpos _
      have hdiv_pow : (b : ℝ) ^ (δ * (N : ℝ) - (μ + (d : ℝ))) = B ^ N / (b : ℝ) ^ (μ + (d : ℝ)) := by
        rw [hBN_eq, Real.rpow_sub hbpos]
      have hcontra : B ^ N < ((b : ℝ) ^ (μ + (d : ℝ)) / c) * (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
        have hstep1 : c * (B ^ N / (b : ℝ) ^ (μ + (d : ℝ))) * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) <
            (m : ℝ) * (L : ℝ) ^ μ * (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := by
          have hmul_c := mul_lt_mul_of_pos_left hpow_split hc
          rw [hdiv_pow] at hmul_c
          linarith only [hmul_c, hmaster]
        have hbmm_pos : (0 : ℝ) < (b : ℝ) ^ ((μ - 1) * (m : ℝ)) := Real.rpow_pos_of_pos hbpos _
        have hstep2 : c * (B ^ N / (b : ℝ) ^ (μ + (d : ℝ))) < (m : ℝ) * (L : ℝ) ^ μ :=
          lt_of_mul_lt_mul_right hstep1 hbmm_pos.le
        have hm_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
        have hstep3 : (m : ℝ) * (L : ℝ) ^ μ ≤ (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
          calc (m : ℝ) * (L : ℝ) ^ μ
              ≤ (N : ℝ) * ((2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ)) :=
                mul_le_mul hm_r hL_pow_le (Real.rpow_nonneg (Nat.cast_nonneg L) μ) (Nat.cast_nonneg N)
            _ = (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by
                rw [pow_succ]; ring
        have hstep4 : c * (B ^ N / (b : ℝ) ^ (μ + (d : ℝ))) < (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) :=
          lt_of_lt_of_le hstep2 hstep3
        have hmul_bμ := mul_lt_mul_of_pos_left hstep4 (div_pos hbμd_pos hc)
        have hlhs : ((b : ℝ) ^ (μ + (d : ℝ)) / c) * (c * (B ^ N / (b : ℝ) ^ (μ + (d : ℝ)))) = B ^ N := by
          field_simp [hc.ne', hbμd_pos.ne']
        have hrhs : ((b : ℝ) ^ (μ + (d : ℝ)) / c) * ((2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1)) =
            ((b : ℝ) ^ (μ + (d : ℝ)) / c) * (2 * (b : ℝ) ^ K) ^ Mμ * (N : ℝ) ^ (K * Mμ + 1) := by ring
        rw [hlhs, hrhs] at hmul_bμ
        exact hmul_bμ
      linarith only [hcontra, hNmain]

/-! ### 3. True `d`-Way Symmetric Hankel Tensor Unfolding, Logarithmic Corank, and CP Rank -/

/-- Exact `N × N^(d - 1)` mode-1 unfolding of the `d`-way symmetric digit Hankel tensor
`ℋ_N^(d)(a)_{i₁, ..., i_d} = a_{i₁ + ... + i_d}`. -/
def hankelTensorUnfolding (d : ℕ) (a : ℕ → ℕ) (N : ℕ) :
    Matrix (Fin N) (Fin (d - 1) → Fin N) ℚ :=
  Matrix.of fun i idx => (a (i.val + ∑ t : Fin (d - 1), (idx t).val) : ℚ)

/-- Every integer `j ≤ k * (N - 1)` can be written as a sum of `k` elements of `Fin N` (`1 ≤ N`). -/
lemma exists_fin_sum_eq {k N : ℕ} (hN : 1 ≤ N) :
    ∀ j ≤ k * (N - 1), ∃ idx : Fin k → Fin N, ∑ t : Fin k, (idx t).val = j := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    refine ⟨Fin.elim0, by simp [hj0]⟩
  | succ k ih =>
    intro j hj
    set step := min j (N - 1)
    have hstep_lt : step < N := by omega
    have hrem : j - step ≤ k * (N - 1) := by
      have h1 : (k + 1) * (N - 1) = k * (N - 1) + (N - 1) := by ring
      omega
    obtain ⟨idx', hidx'⟩ := ih (j - step) hrem
    refine ⟨Fin.cons ⟨step, hstep_lt⟩ idx', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hidx']
    omega

/-- The mode-1 unfolding of the `d`-way `N × ... × N` symmetric Hankel tensor has the **exact
same** rational rank as the rectangular Hankel matrix `H_{N, (d - 1)(N - 1) + 1}(a)`. -/
theorem hankel_tensor_unfolding_rank_eq (d : ℕ) (a : ℕ → ℕ) (N : ℕ) (hN : 1 ≤ N) :
    (hankelTensorUnfolding d a N).rank = (hankelMatrix a N ((d - 1) * (N - 1) + 1)).rank := by
  set J₀ := (d - 1) * (N - 1) + 1
  change Module.finrank ℚ (LinearMap.range (hankelTensorUnfolding d a N).mulVecLin) =
    Module.finrank ℚ (LinearMap.range (hankelMatrix a N J₀).mulVecLin)
  have hrange : LinearMap.range (hankelTensorUnfolding d a N).mulVecLin =
      LinearMap.range (hankelMatrix a N J₀).mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      have hsum_le : ∑ t : Fin (d - 1), (idx t).val ≤ (d - 1) * (N - 1) := by
        calc ∑ t : Fin (d - 1), (idx t).val
            ≤ ∑ _t : Fin (d - 1), (N - 1) := by
              refine Finset.sum_le_sum fun t _ => by have := (idx t).isLt; omega
          _ = (d - 1) * (N - 1) := by simp [Finset.sum_const, smul_eq_mul]
      refine Submodule.subset_span ⟨⟨∑ t : Fin (d - 1), (idx t).val, by omega⟩, ?_⟩
      ext i
      simp [hankelMatrix, hankelTensorUnfolding]
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨idx, hidx⟩ := exists_fin_sum_eq (k := d - 1) hN j.val (by omega)
      refine Submodule.subset_span ⟨idx, ?_⟩
      ext i
      simp [hankelMatrix, hankelTensorUnfolding, hidx]
  rw [hrange]

/-- Removing at most `c` trailing columns from `hankelMatrix a N (J₁ + c)` lowers its rank by at most `c`. -/
lemma hankelMatrix_rank_sub_cols_le (a : ℕ → ℕ) (N J₁ c : ℕ) :
    (hankelMatrix a N (J₁ + c)).rank ≤ (hankelMatrix a N J₁).rank + c := by
  set A := hankelMatrix a N (J₁ + c)
  set B := hankelMatrix a N J₁
  set V₁ : Submodule ℚ (Fin N → ℚ) := LinearMap.range B.mulVecLin
  set V₂ : Submodule ℚ (Fin N → ℚ) :=
    Submodule.span ℚ (Set.range fun t : Fin c => A.col ⟨J₁ + t.val, by omega⟩)
  have hle : LinearMap.range A.mulVecLin ≤ V₁ ⊔ V₂ := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < J₁
    · apply Submodule.mem_sup_left
      simp only [V₁, Matrix.range_mulVecLin]
      refine Submodule.subset_span ⟨⟨j.val, hj⟩, ?_⟩
      ext i; simp [A, B, hankelMatrix]
    · apply Submodule.mem_sup_right
      refine Submodule.subset_span ⟨⟨j.val - J₁, by omega⟩, ?_⟩
      ext i
      have hidx : J₁ + (j.val - J₁) = j.val := by omega
      simp [A, hankelMatrix, hidx]
  have hdim2 : Module.finrank ℚ V₂ ≤ c := by
    calc Module.finrank ℚ V₂
        ≤ (Set.range fun t : Fin c => A.col ⟨J₁ + t.val, by omega⟩).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin c) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = c := Fintype.card_fin c
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have hmono : Module.finrank ℚ (LinearMap.range A.mulVecLin) ≤
      Module.finrank ℚ (↥(V₁ ⊔ V₂)) := Submodule.finrank_mono hle
  change Module.finrank ℚ (LinearMap.range A.mulVecLin) ≤ Module.finrank ℚ V₁ + c
  omega

/-- **Exact Logarithmic Corank for the True `d`-Way Symmetric Hankel Tensor Unfolding**:
If `ξ` has irrationality bound `μ ≥ 2` and `d > μ`, then for every `ε > 0`, eventually
  `N - rank_ℚ Mat₁(ℋ_N^(d)(ξ, b)) ≤ (μ / (d - μ) + ε) * log_b N`. -/
theorem hankel_tensor_unfolding_corank_logarithmic {d b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) (hd : μ < (d : ℝ))
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - ((hankelTensorUnfolding d a N).rank : ℝ) ≤
        (μ / ((d : ℝ) - μ) + ε) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by
  have hd_ge3 : 3 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := lt_of_le_of_lt hμ hd
    have : 2 < d := by exact_mod_cast this
    omega
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hprev := higher_order_hankel_corank_logarithmic hb hμ hd hexp hbound (ε := ε / 2) (by linarith)
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      ((d - 2 : ℕ) : ℝ) ≤ (ε / 2) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hgt := hlog_tend.eventually_ge_atTop (((d - 2 : ℕ) : ℝ) * Real.log (b : ℝ) / (ε / 2))
    filter_upwards [hgt] with N hN
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hN
    have h2 : ((d - 2 : ℕ) : ℝ) * Real.log (b : ℝ) ≤ (ε / 2) * Real.log (N : ℝ) := by linarith
    have h3 := (le_div_iff₀ hlogb).mpr h2
    calc ((d - 2 : ℕ) : ℝ) ≤ ((ε / 2) * Real.log (N : ℝ)) / Real.log (b : ℝ) := h3
      _ = (ε / 2) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by ring
  filter_upwards [hprev, hlog_big, eventually_ge_atTop 1] with N hN hlogN hN1
  rw [hankel_tensor_unfolding_rank_eq d a N hN1]
  have hcol_eq : (d - 1) * (N - 1) + 1 + (d - 2) = (d - 1) * N := by
    have h1 : (d - 1) * N = (d - 1) * (N - 1) + (d - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      ring
    omega
  have hsub := hankelMatrix_rank_sub_cols_le a N ((d - 1) * (N - 1) + 1) (d - 2)
  rw [hcol_eq] at hsub
  have hsub_r : ((hankelMatrix a N ((d - 1) * N)).rank : ℝ) ≤
      ((hankelMatrix a N ((d - 1) * (N - 1) + 1)).rank : ℝ) + ((d - 2 : ℕ) : ℝ) := by
    exact_mod_cast hsub
  linarith

/-- **CP Tensor Rank Lower Bound (over any field `K` of characteristic 0, e.g. `ℚ` or `ℝ`)**:
If the `d`-way `N × ... × N` symmetric digit Hankel tensor `ℋ_N^(d)(a)` is expressed as a sum
of `R` rank-1 tensors over a field `K` of characteristic `0`, then
  `rank_ℚ Mat₁(ℋ_N^(d)(a)) ≤ R`.
(Because matrix rank over `ℚ` equals matrix rank over `K` by invariance under field extension,
and any CP decomposition of rank `R` restricts the column space of `Mat₁` to a span of `R` vectors.) -/
theorem hankel_tensor_cp_rank_lower_bound {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℕ) (N R : ℕ)
    (v : Fin R → Fin d → Fin N → K)
    (hcp : ∀ idx : Fin d → Fin N,
      (a (∑ s : Fin d, (idx s).val) : K) = ∑ t : Fin R, ∏ s : Fin d, v t s (idx s)) :
    (hankelTensorUnfolding d a N).rank ≤ R := by
  classical
  set A_Q := hankelTensorUnfolding d a N
  set A_K : Matrix (Fin N) (Fin (d - 1) → Fin N) K := A_Q.map (Rat.castHom K)
  -- First, `A_Q.rank ≤ A_K.rank` (in fact equal, since `ℚ → K` is injective!)
  have hrank_le_K : A_Q.rank ≤ A_K.rank := by
    obtain ⟨S, hScard, _⟩ := exists_col_basis_finset A_Q
    -- Pick a linearly independent subset of `A_Q.rank` columns of `A_Q`
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
      exists_linearIndependent ℚ (Set.range fun j : (Fin (d - 1) → Fin N) => A_Q.col j)
    have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
    letI : Fintype t := ht_fin.fintype
    have hchoose : ∀ w ∈ t, ∃ j, A_Q.col j = w := fun w hw => ht_sub hw
    choose f hf using hchoose
    have hli_f : LinearIndependent ℚ (fun w : t => A_Q.col (f w.val w.prop)) := by
      have heq : (fun w : t => A_Q.col (f w.val w.prop)) = (Subtype.val : t → (Fin N → ℚ)) := by
        ext w i; exact congrFun (hf w.val w.prop) i
      rw [heq]; exact ht_li
    -- Lift `ℚ`-linear independence of columns of `A_Q` to `K`-linear independence of columns of `A_K`
    have hli_K : LinearIndependent K (fun w : t => A_K.col (f w.val w.prop)) := by
      -- Express as a square/tall matrix `B_Q : Fin N → t → ℚ` with injective `mulVecLin`
      let B_Q : Matrix (Fin N) t ℚ := Matrix.of fun i w => A_Q i (f w.val w.prop)
      let B_K : Matrix (Fin N) t K := B_Q.map (Rat.castHom K)
      have hcol_eq : (fun w : t => A_K.col (f w.val w.prop)) = fun w : t => B_K.col w := rfl
      rw [hcol_eq]
      -- A matrix over `ℚ` has linearly independent columns iff it has a left inverse over `ℚ`!
      have hinj_Q : Function.Injective B_Q.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        have hsum : ∑ w : t, x w • A_Q.col (f w.val w.prop) = 0 := by
          ext i
          have hi := congrFun hx i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B_Q, Matrix.of_apply,
            Pi.zero_apply] at hi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply]
          rw [← hi]
          refine Finset.sum_congr rfl fun w _ => mul_comm _ _
        have hzero := (Fintype.linearIndependent_iff.mp hli_f) x hsum
        ext w; exact hzero w
      obtain ⟨L_Q, hLQ⟩ := B_Q.mulVecLin.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hinj_Q)
      set L_mat : Matrix t (Fin N) ℚ := LinearMap.toMatrix' L_Q
      have hmul_Q : L_mat * B_Q = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        exact hLQ
      have hmul_K : L_mat.map (Rat.castHom K) * B_K = 1 := by
        have h1 := congrArg (Matrix.map · (Rat.castHom K)) hmul_Q
        rw [Matrix.map_mul, Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _)] at h1
        exact h1
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul0 : B_K.mulVec g = 0 := by
        ext i
        have hi := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply] at hi
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← hi]
        refine Finset.sum_congr rfl fun w _ => mul_comm _ _
      have hg0 : g = 0 := by
        calc g = (1 : Matrix t t K).mulVec g := (Matrix.one_mulVec g).symm
          _ = (L_mat.map (Rat.castHom K) * B_K).mulVec g := by rw [hmul_K]
          _ = (L_mat.map (Rat.castHom K)).mulVec (B_K.mulVec g) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
      intro w; exact congrFun hg0 w
    have hcard_Q : Fintype.card t = A_Q.rank := by
      have hV_eq : Submodule.span ℚ t = LinearMap.range A_Q.mulVecLin := by
        rw [ht_span, Matrix.range_mulVecLin]
      have hfin := finrank_span_set_eq_card (R := ℚ) (s := t) ht_li
      rw [hV_eq] at hfin
      change Fintype.card t = Module.finrank ℚ (LinearMap.range A_Q.mulVecLin)
      rw [hfin, Set.toFinset_card]
    have hsub_K : Submodule.span K (Set.range fun w : t => A_K.col (f w.val w.prop)) ≤
        LinearMap.range A_K.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨f w.val w.prop, rfl⟩
    have hdim_t := finrank_span_eq_card hli_K
    have hmono := Submodule.finrank_mono hsub_K
    rw [hdim_t, hcard_Q] at hmono
    exact hmono
  -- Second, `A_K.rank ≤ R`, because every column of `A_K` lies in `span_K {v t 0 | t : Fin R}`!
  have hrank_K_le : A_K.rank ≤ R := by
    let idx0 : Fin d := ⟨0, by omega⟩
    let castTail : Fin (d - 1) → Fin d := fun s => ⟨s.val + 1, by omega⟩
    set W : Submodule K (Fin N → K) := Submodule.span K (Set.range fun t : Fin R => v t idx0)
    have hrange_le : LinearMap.range A_K.mulVecLin ≤ W := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨tail, rfl⟩
      have hcol_eq : A_K.col tail =
          ∑ t : Fin R, (∏ s : Fin (d - 1), v t (castTail s) (tail s)) • v t idx0 := by
        ext i
        let full : Fin d → Fin N := fun s =>
          if h0 : s.val = 0 then i else tail ⟨s.val - 1, by omega⟩
        have hsum_idx : ∑ s : Fin d, (full s).val = i.val + ∑ s : Fin (d - 1), (tail s).val := by
          have hd_eq : d = (d - 1) + 1 := by omega
          have hfin_split : ∀ (m : ℕ) (g : Fin (m + 1) → ℕ),
              ∑ s : Fin (m + 1), g s = g 0 + ∑ s : Fin m, g s.succ := fun m g => Fin.sum_univ_succ g
          have h1 : ∑ s : Fin d, (full s).val =
              ∑ s : Fin ((d - 1) + 1), (full (Fin.cast hd_eq.symm s)).val := by
            refine Fintype.sum_equiv (finCongr hd_eq) _ _ fun s => ?_
            simp
          rw [h1, hfin_split]
          have h0 : (full (Fin.cast hd_eq.symm 0)).val = i.val := by simp [full]
          rw [h0]
          have htail : ∑ s : Fin (d - 1), (full (Fin.cast hd_eq.symm s.succ)).val =
              ∑ s : Fin (d - 1), (tail s).val := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [full]
          rw [htail]
        have hprod_idx : ∀ t : Fin R,
            ∏ s : Fin d, v t s (full s) =
              v t idx0 i * ∏ s : Fin (d - 1), v t (castTail s) (tail s) := by
          intro t
          have hd_eq : d = (d - 1) + 1 := by omega
          have h1 : ∏ s : Fin d, v t s (full s) =
              ∏ s : Fin ((d - 1) + 1), v t (Fin.cast hd_eq.symm s) (full (Fin.cast hd_eq.symm s)) := by
            refine Fintype.prod_equiv (finCongr hd_eq) _ _ fun s => ?_
            simp
          rw [h1, Fin.prod_univ_succ]
          have hidx0 : Fin.cast hd_eq.symm (0 : Fin ((d - 1) + 1)) = idx0 := by
            ext; simp [idx0]
          have h0 : v t (Fin.cast hd_eq.symm 0) (full (Fin.cast hd_eq.symm 0)) = v t idx0 i := by
            rw [hidx0]; simp [full, idx0]
          rw [h0]
          have htail : ∏ s : Fin (d - 1), v t (Fin.cast hd_eq.symm s.succ) (full (Fin.cast hd_eq.symm s.succ)) =
              ∏ s : Fin (d - 1), v t (castTail s) (tail s) := by
            refine Finset.prod_congr rfl fun s _ => ?_
            have hs_eq : Fin.cast hd_eq.symm s.succ = castTail s := by ext; simp [castTail]
            rw [hs_eq]; simp [full, castTail]
          rw [htail]
        have hcp_full := hcp full
        rw [hsum_idx] at hcp_full
        simp only [Matrix.col_apply, A_K, A_Q, hankelTensorUnfolding, Matrix.map_apply,
          Matrix.of_apply, map_natCast, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcp_full]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hprod_idx t, mul_comm]
      rw [hcol_eq]
      refine Submodule.sum_mem _ fun t _ => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    calc A_K.rank = Module.finrank K (LinearMap.range A_K.mulVecLin) := rfl
      _ ≤ Module.finrank K W := Submodule.finrank_mono hrange_le
      _ ≤ (Set.range fun t : Fin R => v t idx0).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin R) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = R := Fintype.card_fin R
  exact le_trans hrank_le_K hrank_K_le

/-! ### 4. Orthonormal Row-Space Factorization & Factor-Free Spectral Incompressibility -/

/-- **Orthonormal Row-Space Factorization**:
Every real matrix `M : Matrix (Fin m) (Fin J) ℝ` of rank `r = M.rank` admits a factorization
`M = U * V` (`U : Matrix (Fin m) (Fin r) ℝ`, `V : Matrix (Fin r) (Fin J) ℝ`) with:
- `|V t j| ≤ 1` for all `t, j`, and
- `|U i t| ≤ √(∑ j, (M i j)²)` for all `i, t`. -/
theorem matrix_orthonormal_row_factorization {m J : ℕ} (M : Matrix (Fin m) (Fin J) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin M.rank) ℝ) (V : Matrix (Fin M.rank) (Fin J) ℝ),
      M = U * V ∧
      (∀ t j, |V t j| ≤ 1) ∧
      (∀ i t, |U i t| ≤ Real.sqrt (∑ j : Fin J, (M i j) ^ 2)) := by
  classical
  let eLp : (Fin J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin J) :=
    (WithLp.linearEquiv 2 ℝ (Fin J → ℝ)).symm
  set R_plain : Submodule ℝ (Fin J → ℝ) := Submodule.span ℝ (Set.range fun i : Fin m => M i)
  set R : Submodule ℝ (EuclideanSpace ℝ (Fin J)) := R_plain.map eLp.toLinearMap
  have hdim_plain : Module.finrank ℝ R_plain = M.rank := by
    have h1 : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    rw [h1]
    have h2 : LinearMap.range Mᵀ.mulVecLin = R_plain := by
      rw [Matrix.range_mulVecLin]; rfl
    rw [← h2]; rfl
  have hdim_R : Module.finrank ℝ R = M.rank := by
    rw [LinearEquiv.finrank_map_eq, hdim_plain]
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ R)) ℝ R := stdOrthonormalBasis ℝ R
  let b : OrthonormalBasis (Fin M.rank) ℝ R := b₀.reindex (finCongr hdim_R)
  let U : Matrix (Fin m) (Fin M.rank) ℝ :=
    Matrix.of fun i t => inner ℝ (b t : EuclideanSpace ℝ (Fin J)) (eLp (M i))
  let V : Matrix (Fin M.rank) (Fin J) ℝ :=
    Matrix.of fun t j => (b t : EuclideanSpace ℝ (Fin J)).ofLp j
  have hMi_mem : ∀ i : Fin m, eLp (M i) ∈ R := fun i =>
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i j
    set xi : R := ⟨eLp (M i), hMi_mem i⟩
    have hrepr : ∑ t : Fin M.rank, inner ℝ (b t) xi • b t = xi := b.sum_repr' xi
    have hcoe := congrArg (fun z : R => eLp.symm (z : EuclideanSpace ℝ (Fin J)) j) hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, xi, LinearEquiv.symm_apply_apply] at hcoe
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
    have hinner : ∀ t : Fin M.rank,
        inner ℝ (b t) ⟨eLp (M i), hMi_mem i⟩ = inner ℝ (b t : EuclideanSpace ℝ (Fin J)) (eLp (M i)) :=
      fun _ => rfl
    have hofLp : ∀ t : Fin M.rank,
        eLp.symm (b t : EuclideanSpace ℝ (Fin J)) j = (b t : EuclideanSpace ℝ (Fin J)).ofLp j :=
      fun _ => rfl
    simp_rw [hinner, hofLp] at hcoe
    exact hcoe.symm
  · intro t j
    simp only [V, Matrix.of_apply]
    have hnorm1 : ‖(b t : EuclideanSpace ℝ (Fin J))‖ = 1 := b.orthonormal.1 t
    have hle := PiLp.norm_apply_le (b t : EuclideanSpace ℝ (Fin J)) j
    rw [Real.norm_eq_abs, hnorm1] at hle
    exact hle
  · intro i t
    simp only [U, Matrix.of_apply]
    have hcs := abs_real_inner_le_norm (b t : EuclideanSpace ℝ (Fin J)) (eLp (M i))
    have hnorm1 : ‖(b t : EuclideanSpace ℝ (Fin J))‖ = 1 := b.orthonormal.1 t
    rw [hnorm1, one_mul] at hcs
    have hnorm_xi : ‖eLp (M i)‖ = Real.sqrt (∑ j : Fin J, (M i j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eLp, Real.norm_eq_abs, sq_abs]
    rwa [hnorm_xi] at hcs

/-- Helper: Cauchy–Schwarz `∑_{k < m} |x k| ≤ √m * √(∑_{k < m} (x k)²)`. -/
lemma sum_abs_le_sqrt_mul_l2 {m : ℕ} (x : Fin m → ℝ) :
    ∑ k : Fin m, |x k| ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ k : Fin m, (x k) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) (fun k => |x k|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => abs_nonneg (x k)),
    Real.sqrt_mul (Nat.cast_nonneg m)] at hrt
  exact hrt

/-- Helper: if `ξ` has an irrationality bound, then `ξ - ⌊ξ⌋ ≠ 0`, so some base-`b` digit is nonzero. -/
lemma exists_nonzero_digit_of_irrationalityBound {b : ℕ} {ξ μ : ℝ}
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbound : HasIrrationalityBound ξ μ) :
    ∃ n₀ : ℕ, 1 ≤ a n₀ := by
  by_contra hall
  push Not at hall
  have ha0 : ∀ n, a n = 0 := fun n => Nat.lt_one_iff.mp (hall n)
  have hsum0 : ξ - ⌊ξ⌋ = 0 := by
    have h1 := hexp.2
    have hfn : (fun k : ℕ => (a k : ℝ) / (b : ℝ) ^ (k + 1)) = fun _ => 0 := by
      ext k; simp [ha0 k]
    rw [hfn] at h1
    exact (hasSum_zero.unique h1).symm
  rcases hbound with ⟨c, hc, hdioph⟩
  have h := hdioph 1 (by omega) ⌊ξ⌋
  simp only [Nat.cast_one, Real.one_rpow, mul_one, div_one] at h
  rw [hsum0, abs_zero] at h
  linarith

/-- Helper: a single squared term in a finite sum of squares is bounded by the sum. -/
lemma single_sq_le_sum_sq {α : Type*} [Fintype α] (f : α → ℝ) (i : α) :
    (f i) ^ 2 ≤ ∑ x : α, (f x) ^ 2 :=
  Finset.single_le_sum (f := fun x : α => (f x) ^ 2) (fun x _ => sq_nonneg (f x)) (Finset.mem_univ i)

set_option maxHeartbeats 400000 in
/-- **Theorem (Factor-Free Spectral / Frobenius Incompressibility of Square Digit Hankel Matrices)**:
For every irrational `ξ` with irrationality bound `μ ≥ 2`, base `b ≥ 2`, and rank fraction
`0 < α < 1 / (μ - 1)`, there exists `D : ℕ` (depending only on `α, μ`) such that eventually
for all `N` and **every** real matrix `M : Matrix (Fin N) (Fin N) ℝ` with `rank_ℝ(M) ≤ α * N`,
there exists a column `j : Fin N` with
  `1 / (2 * N^D) ≤ √(∑ i : Fin N, (a (i + j) - M i j)²)`
(and hence `‖H_N(ξ, b) - M‖_op ≥ 1 / (2 * N^D)`, `‖H_N(ξ, b) - M‖_F ≥ 1 / (2 * N^D)`,
and `σ_{⌊α N⌋ + 1}(H_N(ξ, b)) ≥ 1 / (2 * N^D)`). -/
theorem hankel_spectral_incompressibility {b : ℕ} (hb : 2 ≤ b) {ξ μ : ℝ}
    (hμ : 2 ≤ μ) (hbound : HasIrrationalityBound ξ μ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (μ - 1)) :
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Fin N) ℝ, (M.rank : ℝ) ≤ α * (N : ℝ) →
        ∃ j : Fin N,
          1 / (2 * ((N ^ D : ℕ) : ℝ)) ≤
            Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) := by
  obtain ⟨n₀, hn₀⟩ := exists_nonzero_digit_of_irrationalityBound hexp hbound
  obtain ⟨D₀, hD₀⟩ := hankel_approx_rank_incompressibility hb hμ hbound hexp hα_pos hα_lt (P := 1)
  refine ⟨D₀ + 1, ?_⟩
  set β : ℝ := (α + 1 / (μ - 1)) / 2
  have hβ_pos : 0 < β := by
    have : 0 < 1 / (μ - 1) := div_pos one_pos (by linarith)
    simp only [β]; linarith
  have hβ_le1 : β ≤ 1 := by
    have : 1 / (μ - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    simp only [β]; linarith
  obtain ⟨N_m, hN_m⟩ := exists_nat_gt (1 / β)
  filter_upwards [hD₀, eventually_ge_atTop (max (max (n₀ + 1) (b * b + 4)) N_m)] with N hND hNbig
  have hN_n0 : n₀ + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
  have hN_bb : b * b + 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
  have hN_Nm : N_m ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℕ := Nat.floor (β * (N : ℝ))
  have hm_pos : 1 ≤ m := by
    have h1 : 1 / β < (N : ℝ) := lt_of_lt_of_le hN_m (by exact_mod_cast hN_Nm)
    have h2 : 1 < β * (N : ℝ) := by
      have := (div_lt_iff₀ hβ_pos).mp h1
      linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h2.le).ne'
  have hm_le_N : m ≤ N := by
    have h1 : (m : ℝ) ≤ β * (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : (m : ℝ) ≤ (N : ℝ) := le_trans h1 (by nlinarith)
    exact_mod_cast h2
  intro M hMrank
  by_contra hall
  push Not at hall
  -- Define top `m × N` submatrix `M_top`
  let M_top : Matrix (Fin m) (Fin N) ℝ :=
    Matrix.of fun k j => M ⟨k.val, lt_of_lt_of_le k.isLt hm_le_N⟩ j
  have hMtop_rank_le : M_top.rank ≤ M.rank := by
    have h1 : M_top.rank = M_topᵀ.rank := (Matrix.rank_transpose M_top).symm
    have h2 : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    rw [h1, h2]
    change Module.finrank ℝ (LinearMap.range M_topᵀ.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin)
    apply Submodule.finrank_mono
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩
  -- Check `M_top.rank = 0` vs `1 ≤ M_top.rank`
  by_cases hr0 : M_top.rank = 0
  · -- `M_top = 0`: row 0 is zero, contradicting `a n₀ ≥ 1` in column `n₀`!
    have hMtop0 : ∀ k j, M_top k j = 0 := by
      intro k j
      have hbot : LinearMap.range M_top.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M_top.mulVecLin (Pi.single j 1) ∈ LinearMap.range M_top.mulVecLin :=
        ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hk := congrFun hmem k
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hk
    have hcol := hall ⟨n₀, by omega⟩
    have hterm_ge1 : (1 : ℝ) ≤ ((a (0 + n₀) : ℝ) - M ⟨0, by omega⟩ ⟨n₀, by omega⟩) ^ 2 := by
      have hM0 : M ⟨0, by omega⟩ ⟨n₀, by omega⟩ = 0 := hMtop0 ⟨0, by omega⟩ ⟨n₀, by omega⟩
      rw [hM0, zero_add, sub_zero]
      have ha1 : (1 : ℝ) ≤ (a n₀ : ℝ) := by exact_mod_cast hn₀
      nlinarith
    have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin N, ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2 :=
      le_trans hterm_ge1
        (Finset.single_le_sum (f := fun i : Fin N => ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin N)))
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (∑ i : Fin N, ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2) := by
      have := Real.sqrt_le_sqrt hsum_ge1
      rwa [Real.sqrt_one] at this
    have hND_ge1 : (1 : ℝ) ≤ 2 * ((N ^ (D₀ + 1) : ℕ) : ℝ) := by
      have : 1 ≤ N ^ (D₀ + 1) := Nat.one_le_pow _ _ (by omega)
      have : (1 : ℝ) ≤ ((N ^ (D₀ + 1) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hinv_le1 : 1 / (2 * ((N ^ (D₀ + 1) : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ hND_ge1 (by positivity)
    linarith
  · have hr1 : 1 ≤ M_top.rank := by omega
    have hr_le : (M_top.rank : ℝ) ≤ α * (N : ℝ) :=
      le_trans (by exact_mod_cast hMtop_rank_le) hMrank
    obtain ⟨U, V, hUV, hV, hU_row⟩ := matrix_orthonormal_row_factorization M_top
    -- Bound every entry of `U` by `N^1 = N`
    have hU : ∀ k t, |U k t| ≤ ((N ^ 1 : ℕ) : ℝ) := by
      intro k t
      have hrow_err : Real.sqrt (∑ j : Fin N, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2) ≤ 1 := by
        have hsq_le : ∑ j : Fin N, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2 ≤ 1 := by
          have hterm : ∀ j : Fin N,
              ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 := by
            intro j
            have hj := hall j
            have hND_ge : (N : ℝ) ≤ ((N ^ (D₀ + 1) : ℕ) : ℝ) := by
              have : N ≤ N ^ (D₀ + 1) := Nat.le_self_pow (by omega) N
              exact_mod_cast this
            have hj_le : Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) ≤ 1 / (2 * (N : ℝ)) := by
              have hdiv : 1 / (2 * ((N ^ (D₀ + 1) : ℕ) : ℝ)) ≤ 1 / (2 * (N : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) (by linarith only [hND_ge])
              linarith only [hj, hdiv]
            have hle_sum : ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2 ≤
                ∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2 := by
              let kN : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hm_le_N⟩
              change ((a (kN.val + j.val) : ℝ) - M kN j) ^ 2 ≤
                ∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2
              exact single_sq_le_sum_sq (fun i : Fin N => (a (i.val + j.val) : ℝ) - M i j) kN
            have hsq_rt : ∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj_le 2
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
            linarith only [hle_sum, hsq_rt]
          have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          calc ∑ j : Fin N, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2
              ≤ ∑ _j : Fin N, (1 / (2 * (N : ℝ))) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
            _ = (N : ℝ) * (1 / (2 * (N : ℝ))) ^ 2 := by simp [Finset.sum_const]
            _ = 1 / (4 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
            _ ≤ 1 := div_le_one_of_le₀ (by linarith only [hN1_r]) (by positivity)
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_one] at this
      have hrow_H : Real.sqrt (∑ j : Fin N, (a (k.val + j.val) : ℝ) ^ 2) ≤ ((b : ℝ) - 1) * Real.sqrt (N : ℝ) := by
        have hsq : ∑ j : Fin N, (a (k.val + j.val) : ℝ) ^ 2 ≤ ((b : ℝ) - 1) ^ 2 * (N : ℝ) := by
          calc ∑ j : Fin N, (a (k.val + j.val) : ℝ) ^ 2
              ≤ ∑ _j : Fin N, ((b : ℝ) - 1) ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                have ha_le : (a (k.val + j.val) : ℝ) ≤ (b : ℝ) - 1 := by
                  have := hexp.1 (k.val + j.val)
                  have : (a (k.val + j.val) : ℤ) ≤ (b : ℤ) - 1 := by omega
                  exact_mod_cast this
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
            _ = (N : ℝ) * ((b : ℝ) - 1) ^ 2 := by simp [Finset.sum_const]
            _ = ((b : ℝ) - 1) ^ 2 * (N : ℝ) := by ring
        have hrt := Real.sqrt_le_sqrt hsq
        have hbsub : (0 : ℝ) ≤ (b : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          linarith
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbsub] at hrt
        exact hrt
      -- Minkowski / triangle inequality on `EuclideanSpace ℝ (Fin N)`: `‖M_top k‖₂ ≤ ‖H k‖₂ + ‖H k - M_top k‖₂`
      have hrow_M : Real.sqrt (∑ j : Fin N, (M_top k j) ^ 2) ≤ ((b : ℝ) - 1) * Real.sqrt (N : ℝ) + 1 := by
        let xH : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N => (a (k.val + j.val) : ℝ))
        let xE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N => (a (k.val + j.val) : ℝ) - M_top k j)
        let xM : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N => M_top k j)
        have hsub_eq : xM = xH - xE := by ext j; simp [xM, xH, xE]
        have htri : ‖xM‖ ≤ ‖xH‖ + ‖xE‖ := by rw [hsub_eq]; exact norm_sub_le xH xE
        have hnM : ‖xM‖ = Real.sqrt (∑ j : Fin N, (M_top k j) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xM, Real.norm_eq_abs, sq_abs]
        have hnH : ‖xH‖ = Real.sqrt (∑ j : Fin N, (a (k.val + j.val) : ℝ) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xH]
        have hnE : ‖xE‖ = Real.sqrt (∑ j : Fin N, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xE, Real.norm_eq_abs, sq_abs]
        rw [hnM, hnH, hnE] at htri
        linarith
      have hN_dom : ((b : ℝ) - 1) * Real.sqrt (N : ℝ) + 1 ≤ (N : ℝ) := by
        have hb_le_rt : (b : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have h1 : (b : ℝ) ^ 2 ≤ (N : ℝ) := by
            have : b * b ≤ N := by omega
            have hr : (b * b : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
            linarith [sq (b : ℝ)]
          have hrt := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (Nat.cast_nonneg b)] at hrt
        have hrt_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have h1 : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by
            have : 4 ≤ N := by omega
            have hr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
            linarith
          have hrt := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by norm_num)] at hrt
        have hsq_rt : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        nlinarith only [hb_le_rt, hrt_ge2, hsq_rt]
      simp only [pow_one]
      exact le_trans (hU_row k t) (le_trans hrow_M hN_dom)
    -- Apply `hankel_approx_rank_incompressibility`!
    obtain ⟨j, hj⟩ := hND M_top.rank hr1 hr_le U V hU hV
    have hj_l1 : 1 / (2 * ((N ^ D₀ : ℕ) : ℝ)) ≤
        ∑ k : Fin m, |(a (k.val + j.val) : ℝ) - M_top k j| := by
      simpa only [← hUV] using hj
    have hcs := sum_abs_le_sqrt_mul_l2 (fun k : Fin m => (a (k.val + j.val) : ℝ) - M_top k j)
    have hrt_m : Real.sqrt (m : ℝ) ≤ (N : ℝ) := by
      have h1 : (m : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      have hrt := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hNpos.le] at hrt
    have hsub_sum : ∑ k : Fin m, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2 ≤
        ∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2 := by
      let f : Fin m ↪ Fin N := ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : ∑ k : Fin m, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2 =
          ∑ i ∈ Finset.univ.map f, ((a (i.val + j.val) : ℝ) - M i j) ^ 2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => rfl
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    have hrt_sub : Real.sqrt (∑ k : Fin m, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2) ≤
        Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) :=
      Real.sqrt_le_sqrt hsub_sum
    have hcomb : 1 / (2 * ((N ^ D₀ : ℕ) : ℝ)) ≤
        (N : ℝ) * Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) := by
      calc 1 / (2 * ((N ^ D₀ : ℕ) : ℝ))
          ≤ ∑ k : Fin m, |(a (k.val + j.val) : ℝ) - M_top k j| := hj_l1
        _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ k : Fin m, ((a (k.val + j.val) : ℝ) - M_top k j) ^ 2) := hcs
        _ ≤ (N : ℝ) * Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) :=
            mul_le_mul hrt_m hrt_sub (Real.sqrt_nonneg _) hNpos.le
    have hdiv : 1 / (2 * ((N ^ (D₀ + 1) : ℕ) : ℝ)) ≤
        Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) := by
      have hND0_pos : (0 : ℝ) < ((N ^ D₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero D₀ (by omega))
      have hpow_eq : 2 * ((N ^ (D₀ + 1) : ℕ) : ℝ) = (N : ℝ) * (2 * ((N ^ D₀ : ℕ) : ℝ)) := by
        push_cast; rw [pow_succ]; ring
      rw [hpow_eq, div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((N ^ D₀ : ℕ) : ℝ))).mp hcomb
      linarith
    linarith [hall j]

/-! ### 5. Exponential Spectral Incompressibility up to Logarithmic Corank for `d > μ` -/

set_option maxHeartbeats 800000 in
/-- **Theorem (Exponential Spectral Incompressibility of Supercritical `d`-Way Hankel Unfoldings)**:
Let `ξ` have irrationality bound `μ ≥ 2`, let `d : ℕ` satisfy `μ < d`, and let
`γ > 3 * μ / (d - μ)`. Then there exists `η > 0` (with `η < (d - μ) / μ`) such that
eventually for all `N` and **every** real matrix `M : Matrix (Fin N) (Fin ((d - 1) * (N - 1) + 1)) ℝ`
of rank `r ≤ N - γ * log_b N`, there exists a column `j` with
  `(b : ℝ) ^ (-η * (N : ℝ)) ≤ √(∑ i : Fin N, (a (i + j) - M i j)²)`.
In particular, even at **logarithmic corank** `O(log_b N)`, the `d`-way digit Hankel unfolding
cannot be approximated in spectral or Frobenius norm within `b^(-η * N)`. -/
theorem higher_order_hankel_exp_spectral_incompressibility {d b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) (hd : μ < (d : ℝ))
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ)
    {γ : ℝ} (hγ : 3 * μ / ((d : ℝ) - μ) < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      let J₀ := (d - 1) * (N - 1) + 1
      ∀ M : Matrix (Fin N) (Fin J₀) ℝ,
        (M.rank : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) →
        ∃ j : Fin J₀,
          (b : ℝ) ^ (-η * (N : ℝ)) ≤
            Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) := by
  obtain ⟨n₀, hn₀⟩ := exists_nonzero_digit_of_irrationalityBound hexp hbound
  obtain ⟨c, hc, hdioph⟩ := linear_form_bound_of_irrationalityBound hbound
  have hd_ge3 : 3 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := lt_of_le_of_lt hμ hd
    have : 2 < d := by exact_mod_cast this
    omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hγ_pos : 0 < γ := lt_trans (div_pos (by linarith) (by linarith)) hγ
  have h3_lt : 3 / γ < ((d : ℝ) - μ) / μ := by
    rw [div_lt_div_iff₀ hγ_pos (by linarith)]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - μ)).mp hγ
    linarith
  -- Choose inner exponent `η₀ ∈ (3 / γ, (d - μ) / μ)` and outer `η := (η₀ + (d - μ) / μ) / 2`
  set η₀ : ℝ := (2 * (3 / γ) + ((d : ℝ) - μ) / μ) / 3
  set η : ℝ := ((3 / γ) + 2 * (((d : ℝ) - μ) / μ)) / 3
  have hη₀_gt : 3 / γ < η₀ := by simp only [η₀]; linarith
  have hη₀_pos : 0 < η₀ := lt_trans (div_pos (by norm_num) hγ_pos) hη₀_gt
  have hη₀_lt_η : η₀ < η := by simp only [η₀, η]; linarith
  have hη_pos : 0 < η := lt_trans hη₀_pos hη₀_lt_η
  have hη₀_lt_max : η₀ < ((d : ℝ) - μ) / μ := by simp only [η₀]; linarith
  have hgap_pigeon : 0 < η₀ * γ - 3 := by
    have := (div_lt_iff₀ hγ_pos).mp hη₀_gt
    linarith
  have hgap_dioph : 0 < ((d : ℝ) - μ) - μ * η₀ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < μ)).mp hη₀_lt_max
    linarith
  refine ⟨η, hη_pos, ?_⟩
  -- Asymptotic inequalities for large `N`
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) > 1 ∧
      2 * (N : ℝ) * (b : ℝ) ^ (η₀ * (N : ℝ)) ≤ (b : ℝ) ^ (η * (N : ℝ)) ∧
      (4 : ℝ) * ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 10 ≤ (N : ℝ) ∧
      2 * Real.log 2 / Real.log (N : ℝ) < η₀ * γ - 3 ∧
      Real.log (N : ℝ) + Real.log (b : ℝ) * ((d : ℝ) + 2) + max 0 (Real.log (1 / c)) + 4 <
        (((d : ℝ) - μ) - μ * η₀) * (N : ℝ) * Real.log (b : ℝ) ∧
      2 ≤ (b : ℝ) ^ (η₀ * (N : ℝ)) := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 1
    have h2 : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) * (b : ℝ) ^ (η₀ * (N : ℝ)) ≤ (b : ℝ) ^ (η * (N : ℝ)) := by
      have hB : 1 < (b : ℝ) ^ (η - η₀) := Real.one_lt_rpow hb1 (by linarith)
      have he := eventually_const_mul_pow_lt_pow hB 2 1
      filter_upwards [he] with N hN
      simp only [pow_one] at hN
      have hpow : ((b : ℝ) ^ (η - η₀)) ^ N = (b : ℝ) ^ ((η - η₀) * (N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
      rw [hpow] at hN
      have hmul := mul_le_mul_of_nonneg_right hN.le (Real.rpow_nonneg hbpos.le (η₀ * (N : ℝ)))
      have hrhs : (b : ℝ) ^ ((η - η₀) * (N : ℝ)) * (b : ℝ) ^ (η₀ * (N : ℝ)) = (b : ℝ) ^ (η * (N : ℝ)) := by
        rw [← Real.rpow_add hbpos]; congr 1; ring
      linarith only [hmul, hrhs]
    have h3 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) * ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 10 ≤ (N : ℝ) := by
      set C0 : ℝ := 4 * ((b : ℝ) - 1) * Real.sqrt (d : ℝ) + 10
      obtain ⟨N3, hN3⟩ := exists_nat_gt (C0 ^ 2 + 4)
      filter_upwards [eventually_ge_atTop (max N3 4)] with N hN
      have hN_ge4 : 4 ≤ N := le_trans (le_max_right _ _) hN
      have hN_gt : C0 ^ 2 + 4 < (N : ℝ) := lt_of_lt_of_le hN3 (by exact_mod_cast le_trans (le_max_left _ _) hN)
      have hC0_nn : 0 ≤ C0 := by
        have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        positivity
      have hrt_gt : C0 ≤ Real.sqrt (N : ℝ) := by
        have := Real.sqrt_le_sqrt (by linarith : C0 ^ 2 ≤ (N : ℝ))
        rwa [Real.sqrt_sq hC0_nn] at this
      have hrt_ge2 : 2 ≤ Real.sqrt (N : ℝ) := by
        have h4 : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
        have := Real.sqrt_le_sqrt h4
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hrt_mul : Real.sqrt ((d : ℝ) * (N : ℝ)) = Real.sqrt (d : ℝ) * Real.sqrt (N : ℝ) :=
        Real.sqrt_mul (Nat.cast_nonneg d) (N : ℝ)
      have hsq_rt : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg N)
      rw [hrt_mul]
      have hC0_def : 4 * ((b : ℝ) - 1) * Real.sqrt (d : ℝ) + 10 = C0 := rfl
      have hstep : 4 * ((b : ℝ) - 1) * (Real.sqrt (d : ℝ) * Real.sqrt (N : ℝ)) + 10 ≤
          C0 * Real.sqrt (N : ℝ) := by
        have : (10 : ℝ) ≤ 10 * Real.sqrt (N : ℝ) := by linarith
        nlinarith only [hC0_def, this]
      nlinarith only [hstep, hrt_gt, hrt_ge2, hsq_rt]
    have h4 : ∀ᶠ N : ℕ in atTop, 2 * Real.log 2 / Real.log (N : ℝ) < η₀ * γ - 3 := by
      have hgt := hlog_tend.eventually_gt_atTop (2 * Real.log 2 / (η₀ * γ - 3))
      filter_upwards [hgt, h1] with N hN hlog1
      rw [div_lt_iff₀ (by linarith)]
      have := (div_lt_iff₀ hgap_pigeon).mp hN
      linarith
    have h5 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) + Real.log (b : ℝ) * ((d : ℝ) + 2) + max 0 (Real.log (1 / c)) + 4 <
          (((d : ℝ) - μ) - μ * η₀) * (N : ℝ) * Real.log (b : ℝ) := by
      set rate := (((d : ℝ) - μ) - μ * η₀) * Real.log (b : ℝ)
      have hrate_pos : 0 < rate := mul_pos hgap_dioph hlogb
      have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
        have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
      have ha' : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < rate / 2 :=
        (tendsto_order.mp hlog_div).2 _ (by positivity)
      have hb' : ∀ᶠ N : ℕ in atTop,
          (Real.log (b : ℝ) * ((d : ℝ) + 2) + max 0 (Real.log (1 / c)) + 4) / (rate / 2) < (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_gt_atTop _
      filter_upwards [ha', hb', eventually_ge_atTop 2] with N hNa hNb hN2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hA := (div_lt_iff₀ hNpos).mp hNa
      have hB := (div_lt_iff₀ (by positivity : (0 : ℝ) < rate / 2)).mp hNb
      have hr : rate * (N : ℝ) = (((d : ℝ) - μ) - μ * η₀) * (N : ℝ) * Real.log (b : ℝ) := by
        simp only [rate]; ring
      linarith only [hA, hB, hr]
    have h6 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (b : ℝ) ^ (η₀ * (N : ℝ)) := by
      have hB : 1 < (b : ℝ) ^ η₀ := Real.one_lt_rpow hb1 hη₀_pos
      have hgt := (tendsto_pow_atTop_atTop_of_one_lt hB).eventually_ge_atTop 2
      filter_upwards [hgt] with N hN
      have hpow : ((b : ℝ) ^ η₀) ^ N = (b : ℝ) ^ (η₀ * (N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
      rwa [hpow] at hN
    filter_upwards [h1, h2, h3, h4, h5, h6] with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  filter_upwards [hev, eventually_ge_atTop (max (n₀ + 1) 8)] with N ⟨hlog1, h2Nb, hBU_dom, hlog2_gap, hdioph_gap, hb_ge2⟩ hNbig
  dsimp only
  set J₀ : ℕ := (d - 1) * (N - 1) + 1
  have hN_n0 : n₀ + 1 ≤ N := le_trans (le_max_left _ _) hNbig
  have hN_ge8 : 8 ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNJ : N ≤ J₀ := by
    have h1 : 1 * (N - 1) ≤ (d - 1) * (N - 1) := Nat.mul_le_mul_right (N - 1) (by omega)
    omega
  intro M hMrank
  by_contra hall
  push Not at hall
  -- Case `M.rank = 0` (`M = 0`): impossible since `a n₀ ≥ 1` and `b^(-η N) ≤ 1`!
  by_cases hr0 : M.rank = 0
  · have hM0 : ∀ i j, M i j = 0 := by
      intro i j
      have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hcol := hall ⟨n₀, by omega⟩
    have hterm_ge1 : (1 : ℝ) ≤ ((a (0 + n₀) : ℝ) - M ⟨0, by omega⟩ ⟨n₀, by omega⟩) ^ 2 := by
      rw [hM0, zero_add, sub_zero]
      have ha1 : (1 : ℝ) ≤ (a n₀ : ℝ) := by exact_mod_cast hn₀
      nlinarith
    have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin N, ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2 :=
      le_trans hterm_ge1
        (Finset.single_le_sum (f := fun i : Fin N => ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin N)))
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (∑ i : Fin N, ((a (i.val + n₀) : ℝ) - M i ⟨n₀, by omega⟩) ^ 2) := by
      have := Real.sqrt_le_sqrt hsum_ge1
      rwa [Real.sqrt_one] at this
    have hb_le1 : (b : ℝ) ^ (-η * (N : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb1.le (by nlinarith)
    linarith
  · have hr1 : 1 ≤ M.rank := by omega
    set r := M.rank
    have hr_le_N : r ≤ N := by simpa [r] using Matrix.rank_le_card_height M
    set k := N - r
    have hk_real : (k : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_N
    have hk_ge : γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) ≤ (k : ℝ) := by linarith
    have hk_pos : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
    -- Choose `L := Nat.floor (b^(η₀ * N))`
    set L : ℕ := Nat.floor ((b : ℝ) ^ (η₀ * (N : ℝ)))
    have hL_ge2 : 2 ≤ L := Nat.le_floor hb_ge2
    have hL_le : (L : ℝ) ≤ (b : ℝ) ^ (η₀ * (N : ℝ)) := Nat.floor_le (Real.rpow_nonneg hbpos.le _)
    have hL_gt : (b : ℝ) ^ (η₀ * (N : ℝ)) / 2 ≤ (L : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((b : ℝ) ^ (η₀ * (N : ℝ)))
      linarith
    -- Factor `M = U * V` via `matrix_orthonormal_row_factorization`
    obtain ⟨U, V, hUV, hV, hU_row⟩ := matrix_orthonormal_row_factorization M
    set B_U : ℕ := Nat.ceil (((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 1)
    have hBU_pos : 1 ≤ B_U := by
      have hpos : (0 : ℝ) < ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 1 := by
        have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hJ0_le_dN : (J₀ : ℝ) ≤ (d : ℝ) * (N : ℝ) := by
      have h1 : J₀ ≤ d * N := by
        have : (d - 1) * (N - 1) ≤ (d - 1) * N := Nat.mul_le_mul_left (d - 1) (by omega)
        have : (d - 1) * N + N = d * N := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv_rhs => rw [hd1]
          ring
        omega
      exact_mod_cast h1
    -- Bound every entry of `U` by `B_U`
    have hU : ∀ i t, |U i t| ≤ (B_U : ℝ) := by
      intro i t
      have hrow_err : Real.sqrt (∑ j : Fin J₀, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) ≤ 1 := by
        have hsq_le : ∑ j : Fin J₀, ((a (i.val + j.val) : ℝ) - M i j) ^ 2 ≤ 1 := by
          have hterm : ∀ j : Fin J₀,
              ((a (i.val + j.val) : ℝ) - M i j) ^ 2 ≤ ((b : ℝ) ^ (-η * (N : ℝ))) ^ 2 := by
            intro j
            have hj := hall j
            have hle_sum : ((a (i.val + j.val) : ℝ) - M i j) ^ 2 ≤
                ∑ i' : Fin N, ((a (i'.val + j.val) : ℝ) - M i' j) ^ 2 :=
              single_sq_le_sum_sq (fun i' : Fin N => (a (i'.val + j.val) : ℝ) - M i' j) i
            have hsq_rt : ∑ i' : Fin N, ((a (i'.val + j.val) : ℝ) - M i' j) ^ 2 ≤
                ((b : ℝ) ^ (-η * (N : ℝ))) ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj.le 2
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun i' _ => sq_nonneg _)] at h1
            linarith
          have hb_eta_le : (b : ℝ) ^ (-η * (N : ℝ)) ≤ 1 / (2 * (N : ℝ)) := by
            have h1 : 2 * (N : ℝ) * 1 ≤ 2 * (N : ℝ) * (b : ℝ) ^ (η₀ * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h2 : 2 * (N : ℝ) ≤ (b : ℝ) ^ (η * (N : ℝ)) := by linarith
            rw [show -η * (N : ℝ) = -(η * (N : ℝ)) by ring, Real.rpow_neg hbpos.le, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by positivity) h2
          -- Actually use `J₀ * b^(-2 η N) ≤ d N / (4 N²) ≤ 1`? Wait: `d` could exceed `4 N`!
          -- Better: use `J₀ * (b^(-η N))² ≤ (d * N) * (b^(-2 η N))`? Even simpler:
          -- Wait: `b^(η N) ≥ 2 * N * b^(η₀ N)` already gives `b^(2 η N) ≥ 4 * N² * b^(2 η₀ N)`!
          -- And `b^(η₀ N) ≥ 2` might not beat `d` if `d` is huge, wait: `hdioph_gap` has `d * log b < (d - μ) * N * log b`!
          -- Check: `(b : ℝ) ^ (η₀ * N) ≥ (d : ℝ)`? Wait, we didn't put `d ≤ b^(η₀ N)` in `hev`, let's just check:
          -- We know `d * N ≤ (d * N) * 1`, let's use `4 * ((b - 1) * √(d * N)) + 6 ≤ N`, which ALREADY implies `d * N ≤ N²`!!
          have hdN_le_N2 : (d : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            have hb2 : (1 : ℝ) ≤ (b : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
              linarith
            have hrt_le : Real.sqrt ((d : ℝ) * (N : ℝ)) ≤ (N : ℝ) := by
              have h1 : Real.sqrt ((d : ℝ) * (N : ℝ)) ≤ 4 * ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
                nlinarith [Real.sqrt_nonneg ((d : ℝ) * (N : ℝ))]
              linarith
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
            rwa [Real.sq_sqrt (by positivity)] at hsq
          calc ∑ j : Fin J₀, ((a (i.val + j.val) : ℝ) - M i j) ^ 2
              ≤ ∑ _j : Fin J₀, ((b : ℝ) ^ (-η * (N : ℝ))) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
            _ = (J₀ : ℝ) * ((b : ℝ) ^ (-η * (N : ℝ))) ^ 2 := by simp [Finset.sum_const]
            _ ≤ ((d : ℝ) * (N : ℝ)) * (1 / (2 * (N : ℝ))) ^ 2 :=
                mul_le_mul hJ0_le_dN (pow_le_pow_left₀ (Real.rpow_nonneg hbpos.le _) hb_eta_le 2)
                  (sq_nonneg _) (by positivity)
            _ ≤ (N : ℝ) ^ 2 * (1 / (2 * (N : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_right hdN_le_N2 (sq_nonneg _)
            _ = 1 / 4 := by field_simp [hNpos.ne']; ring
            _ ≤ 1 := by norm_num
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_one] at this
      have hrow_H : Real.sqrt (∑ j : Fin J₀, (a (i.val + j.val) : ℝ) ^ 2) ≤
          ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) := by
        have hsq : ∑ j : Fin J₀, (a (i.val + j.val) : ℝ) ^ 2 ≤ ((b : ℝ) - 1) ^ 2 * ((d : ℝ) * (N : ℝ)) := by
          calc ∑ j : Fin J₀, (a (i.val + j.val) : ℝ) ^ 2
              ≤ ∑ _j : Fin J₀, ((b : ℝ) - 1) ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                have ha_le : (a (i.val + j.val) : ℝ) ≤ (b : ℝ) - 1 := by
                  have := hexp.1 (i.val + j.val)
                  have : (a (i.val + j.val) : ℤ) ≤ (b : ℤ) - 1 := by omega
                  exact_mod_cast this
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
            _ = (J₀ : ℝ) * ((b : ℝ) - 1) ^ 2 := by simp [Finset.sum_const]
            _ ≤ ((d : ℝ) * (N : ℝ)) * ((b : ℝ) - 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hJ0_le_dN (sq_nonneg _)
            _ = ((b : ℝ) - 1) ^ 2 * ((d : ℝ) * (N : ℝ)) := by ring
        have hrt := Real.sqrt_le_sqrt hsq
        have hbsub : (0 : ℝ) ≤ (b : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          linarith
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbsub] at hrt
        exact hrt
      have hrow_M : Real.sqrt (∑ j : Fin J₀, (M i j) ^ 2) ≤
          ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 1 := by
        let xH : EuclideanSpace ℝ (Fin J₀) := WithLp.toLp 2 (fun j : Fin J₀ => (a (i.val + j.val) : ℝ))
        let xE : EuclideanSpace ℝ (Fin J₀) := WithLp.toLp 2 (fun j : Fin J₀ => (a (i.val + j.val) : ℝ) - M i j)
        let xM : EuclideanSpace ℝ (Fin J₀) := WithLp.toLp 2 (fun j : Fin J₀ => M i j)
        have hsub_eq : xM = xH - xE := by ext j; simp [xM, xH, xE]
        have htri : ‖xM‖ ≤ ‖xH‖ + ‖xE‖ := by rw [hsub_eq]; exact norm_sub_le xH xE
        have hnM : ‖xM‖ = Real.sqrt (∑ j : Fin J₀, (M i j) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xM, Real.norm_eq_abs, sq_abs]
        have hnH : ‖xH‖ = Real.sqrt (∑ j : Fin J₀, (a (i.val + j.val) : ℝ) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xH]
        have hnE : ‖xE‖ = Real.sqrt (∑ j : Fin J₀, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [xE, Real.norm_eq_abs, sq_abs]
        rw [hnM, hnH, hnE] at htri
        linarith
      exact le_trans (hU_row i t) (le_trans hrow_M (Nat.le_ceil _))
    -- Verify Pigeonhole condition `(4 * r * N * B_U * L + 2)^r < (L + 1)^N`
    have hbase_le : 4 * r * N * B_U + 2 ≤ N ^ 3 := by
      have hBU_le_r : (4 * (B_U : ℝ) + 2) ≤ (N : ℝ) := by
        have harg_nn : (0 : ℝ) ≤ ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 1 := by
          have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          nlinarith [Real.sqrt_nonneg ((d : ℝ) * (N : ℝ))]
        have hceil : (B_U : ℝ) < ((b : ℝ) - 1) * Real.sqrt ((d : ℝ) * (N : ℝ)) + 2 := by
          have := Nat.ceil_lt_add_one harg_nn
          linarith
        linarith only [hceil, hBU_dom]
      have hBU_le : 4 * B_U + 2 ≤ N := by exact_mod_cast hBU_le_r
      have h1 : 4 * r * N * B_U ≤ N * N * (4 * B_U) := by
        have hmul := Nat.mul_le_mul_right (4 * N * B_U) hr_le_N
        have hl : 4 * r * N * B_U = r * (4 * N * B_U) := by ring
        have hr : N * N * (4 * B_U) = N * (4 * N * B_U) := by ring
        omega
      have h2 : N * N * (4 * B_U) + 2 ≤ N * N * N := by
        have hNN : 1 ≤ N * N := by nlinarith
        nlinarith
      have h3 : N * N * N = N ^ 3 := by ring
      omega
    have hcard : (4 * r * N * B_U * L + 2) ^ r < (L + 1) ^ N := by
      have h1 : 4 * r * N * B_U * L + 2 ≤ N ^ 3 * L := by
        have hL1 : 1 ≤ L := by omega
        have hmul := Nat.mul_le_mul_right L hbase_le
        nlinarith only [hmul, hL1]
      have h2 : (4 * r * N * B_U * L + 2) ^ r ≤ (N ^ 3) ^ r * L ^ r := by
        calc (4 * r * N * B_U * L + 2) ^ r
            ≤ (N ^ 3 * L) ^ r := Nat.pow_le_pow_left h1 r
          _ = (N ^ 3) ^ r * L ^ r := mul_pow _ _ _
      have h3 : (N ^ 3) ^ r ≤ L ^ k := by
        -- Prove via logs: `3 * r * log N ≤ k * log L`
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        have hlogL_ge : η₀ * (N : ℝ) * Real.log (b : ℝ) - Real.log 2 ≤ Real.log (L : ℝ) := by
          have h1' := Real.log_le_log (by positivity) hL_gt
          rw [Real.log_div (Real.rpow_pos_of_pos hbpos _).ne' (by norm_num), Real.log_rpow hbpos] at h1'
          linarith
        have hlog_ineq : Real.log (((N ^ 3) ^ r : ℕ) : ℝ) ≤ Real.log ((L ^ k : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Real.log_pow]
          have hr_le_r : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_le_N
          have hlhs : (r : ℝ) * ((3 : ℕ) * Real.log (N : ℝ)) ≤ 3 * (N : ℝ) * Real.log (N : ℝ) := by
            push_cast; nlinarith only [hr_le_r, hlog1]
          -- Lower bound `k * log L ≥ k * (η₀ N log b - log 2)`
          have hk_mul : (k : ℝ) * (η₀ * (N : ℝ) * Real.log (b : ℝ) - Real.log 2) ≤ (k : ℝ) * Real.log (L : ℝ) :=
            mul_le_mul_of_nonneg_left hlogL_ge (Nat.cast_nonneg k)
          -- Compare `k * η₀ * N * log b ≥ γ * η₀ * N * log N` and `k * log 2 ≤ N * log 2`
          have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k ≤ N)
          have hterm1 : η₀ * γ * (N : ℝ) * Real.log (N : ℝ) ≤ (k : ℝ) * (η₀ * (N : ℝ) * Real.log (b : ℝ)) := by
            have h1' := mul_le_mul_of_nonneg_right hk_ge (mul_nonneg (mul_nonneg hη₀_pos.le hNpos.le) hlogb.le)
            have hrew : γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) * (η₀ * (N : ℝ) * Real.log (b : ℝ)) =
                η₀ * γ * (N : ℝ) * Real.log (N : ℝ) := by field_simp [hlogb.ne']
            linarith only [h1', hrew]
          have hterm2 : (k : ℝ) * Real.log 2 ≤ (N : ℝ) * (2 * Real.log 2) := by
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            nlinarith only [hk_le_N, hlog2_pos, hNpos]
          have hlog2_mul : 2 * Real.log 2 < (η₀ * γ - 3) * Real.log (N : ℝ) := by
            have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hlog1]
            have := (div_lt_iff₀ hlogN_pos).mp hlog2_gap
            linarith only [this]
          have hN_log2 : (N : ℝ) * (2 * Real.log 2) < (N : ℝ) * ((η₀ * γ - 3) * Real.log (N : ℝ)) :=
            mul_lt_mul_of_pos_left hlog2_mul hNpos
          have hrew_k : (k : ℝ) * (η₀ * (N : ℝ) * Real.log (b : ℝ) - Real.log 2) =
              (k : ℝ) * (η₀ * (N : ℝ) * Real.log (b : ℝ)) - (k : ℝ) * Real.log 2 := by ring
          have hrew_N : (N : ℝ) * ((η₀ * γ - 3) * Real.log (N : ℝ)) =
              η₀ * γ * (N : ℝ) * Real.log (N : ℝ) - 3 * (N : ℝ) * Real.log (N : ℝ) := by ring
          linarith only [hlhs, hk_mul, hterm1, hterm2, hN_log2, hrew_k, hrew_N]
        have hreal := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
        exact_mod_cast hreal
      have h4 : (N ^ 3) ^ r * L ^ r ≤ L ^ N := by
        calc (N ^ 3) ^ r * L ^ r ≤ L ^ k * L ^ r := Nat.mul_le_mul_right _ h3
          _ = L ^ (k + r) := (pow_add L k r).symm
          _ = L ^ N := by rw [Nat.sub_add_cancel hr_le_N]
      have h5 : L ^ N < (L + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self L) (by omega)
      exact lt_of_le_of_lt (le_trans h2 h4) h5
    -- Verify column-`ℓ¹` error `< 1 / (2 * L)` for every `j : Fin J₀`
    have herr_l1 : ∀ j : Fin J₀,
        ∑ i : Fin N, |(a (i.val + j.val) : ℝ) - (U * V) i j| < 1 / (2 * (L : ℝ)) := by
      intro j
      rw [← hUV]
      have hcs := sum_abs_le_sqrt_mul_l2 (fun i : Fin N => (a (i.val + j.val) : ℝ) - M i j)
      have hrtN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hNpos.le] at this
      have hj := hall j
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have h1 : (N : ℝ) * (b : ℝ) ^ (-η * (N : ℝ)) ≤ 1 / (2 * (L : ℝ)) := by
        have h2L : 2 * (N : ℝ) * (L : ℝ) ≤ (b : ℝ) ^ (η * (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
          linarith only [this, h2Nb]
        rw [show -η * (N : ℝ) = -(η * (N : ℝ)) by ring, Real.rpow_neg hbpos.le]
        rw [le_div_iff₀ (by positivity)]
        have hinv := mul_le_mul_of_nonneg_right h2L (inv_nonneg.mpr (Real.rpow_nonneg hbpos.le (η * (N : ℝ))))
        have hcancel : (b : ℝ) ^ (η * (N : ℝ)) * ((b : ℝ) ^ (η * (N : ℝ)))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hbpos _).ne'
        rw [hcancel] at hinv
        have hrew : (N : ℝ) * ((b : ℝ) ^ (η * (N : ℝ)))⁻¹ * (2 * (L : ℝ)) =
            2 * (N : ℝ) * (L : ℝ) * ((b : ℝ) ^ (η * (N : ℝ)))⁻¹ := by ring
        linarith only [hinv, hrew]
      have hlt : Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, ((a (i.val + j.val) : ℝ) - M i j) ^ 2) <
          (N : ℝ) * (b : ℝ) ^ (-η * (N : ℝ)) := by
        have hmul1 := mul_lt_mul_of_pos_left hj (Real.sqrt_pos.mpr hNpos)
        have hmul2 := mul_le_mul_of_nonneg_right hrtN (Real.rpow_nonneg hbpos.le (-η * (N : ℝ)))
        linarith only [hmul1, hmul2]
      linarith only [hcs, hlt, h1]
    -- Snap a nonzero integer left-kernel vector `lam ∈ ℤ^N` with `|lam_i| ≤ L`!
    obtain ⟨lam, hlam_ne, hlam_bd, hzero⟩ :=
      hankel_approx_rank_snap hr1 hBU_pos a U V hU hV hcard (by omega) herr_l1
    -- Check Step 5: `N * L * (b - 1) < b^J₀`
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlogL_le : Real.log (L : ℝ) ≤ η₀ * (N : ℝ) * Real.log (b : ℝ) := by
      have h1 := Real.log_le_log hLpos hL_le
      rwa [Real.log_rpow hbpos] at h1
    have hJ0_ge : ((d : ℝ) - 1) * (N : ℝ) - (d : ℝ) ≤ (J₀ : ℝ) := by
      have hd1_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hN1_r : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hJ0_eq : (J₀ : ℝ) = ((d : ℝ) - 1) * ((N : ℝ) - 1) + 1 := by
        simp only [J₀, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hd1_r, hN1_r]
      linarith only [hJ0_eq]
    have hStep5 : (N : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ J₀ := by
      have hreal : (N : ℝ) * (L : ℝ) * ((b : ℝ) - 1) < (b : ℝ) ^ J₀ := by
        have hbsub : (0 : ℝ) < (b : ℝ) - 1 := by linarith only [hb1]
        rw [← Real.log_lt_log_iff (by positivity) (pow_pos hbpos J₀)]
        rw [Real.log_mul (by positivity) hbsub.ne', Real.log_mul hNpos.ne' hLpos.ne', Real.log_pow]
        have hlogb1 : Real.log ((b : ℝ) - 1) ≤ Real.log (b : ℝ) :=
          Real.log_le_log hbsub (by linarith only [hb1])
        have h1 : (((d : ℝ) - μ) - μ * η₀) * (N : ℝ) * Real.log (b : ℝ) ≤
            (((d : ℝ) - 1) - η₀) * (N : ℝ) * Real.log (b : ℝ) := by
          have hcoeff : ((d : ℝ) - μ) - μ * η₀ ≤ ((d : ℝ) - 1) - η₀ := by
            nlinarith only [hμ, hη₀_pos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hNpos.le) hlogb.le
        have hJ0_log : (((d : ℝ) - 1) * (N : ℝ) - (d : ℝ)) * Real.log (b : ℝ) ≤ (J₀ : ℝ) * Real.log (b : ℝ) :=
          mul_le_mul_of_nonneg_right hJ0_ge hlogb.le
        have hmax0 : 0 ≤ max 0 (Real.log (1 / c)) := le_max_left _ _
        linarith only [hlogL_le, hlogb1, hdioph_gap, h1, hJ0_log, hmax0, hlogb]
      exact_mod_cast hreal
    -- Apply `master_recurrence_diophantine_bound` and take logs for contradiction!
    have hmaster := master_recurrence_diophantine_bound (m := N) (J := J₀) hb hc (by linarith only [hμ])
      hexp hdioph lam hlam_ne hlam_bd hStep5 (fun j hj => hzero ⟨j, hj⟩)
    have hlog_m := Real.log_le_log (mul_pos hc (pow_pos hbpos J₀)) hmaster
    rw [Real.log_mul hc.ne' (pow_pos hbpos J₀).ne', Real.log_pow,
        Real.log_mul (mul_pos hNpos (Real.rpow_pos_of_pos hLpos _)).ne' (Real.rpow_pos_of_pos hbpos _).ne',
        Real.log_mul hNpos.ne' (Real.rpow_pos_of_pos hLpos _).ne',
        Real.log_rpow hLpos, Real.log_rpow hbpos] at hlog_m
    have hlogc_eq : -Real.log c = Real.log (1 / c) := by rw [one_div, Real.log_inv]
    have hlogc_le : Real.log (1 / c) ≤ max 0 (Real.log (1 / c)) := le_max_right _ _
    have hμL : μ * Real.log (L : ℝ) ≤ μ * η₀ * (N : ℝ) * Real.log (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlogL_le (by linarith only [hμ] : (0 : ℝ) ≤ μ)
      have hrew : μ * (η₀ * (N : ℝ) * Real.log (b : ℝ)) = μ * η₀ * (N : ℝ) * Real.log (b : ℝ) := by ring
      linarith only [h1, hrew]
    have hJ0_log : (((d : ℝ) - 1) * (N : ℝ) - (d : ℝ)) * Real.log (b : ℝ) ≤ (J₀ : ℝ) * Real.log (b : ℝ) :=
      mul_le_mul_of_nonneg_right hJ0_ge hlogb.le
    have hrew_diff : (((d : ℝ) - μ) - μ * η₀) * (N : ℝ) * Real.log (b : ℝ) =
        ((d : ℝ) - 1) * (N : ℝ) * Real.log (b : ℝ) - (μ - 1) * (N : ℝ) * Real.log (b : ℝ) -
          μ * η₀ * (N : ℝ) * Real.log (b : ℝ) := by ring
    linarith only [hlog_m, hlogc_eq, hlogc_le, hμL, hJ0_log, hdioph_gap, hrew_diff, hlogb]

end HankelSpectralTensor
