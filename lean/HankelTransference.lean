import Mathlib
import HankelDigitRank
import HankelSpectralTensor
import EffectiveAlgebraicDigitRuns

open scoped BigOperators Matrix RealInnerProductSpace
open Filter Topology

/-! # Formal approximation, determinant gaps and spectral bounds
-/

namespace HankelTransference

open CurvePeriodComplexity HankelDigitRank HankelSpectralTensor EffectiveAlgebraicDigitRuns

/-! ### Section 1: Universal Determinant–AM–GM Singular-Value Transfer Theorem -/

/-- For any rational matrix `A : Matrix m n ℚ`, there is an injective column selection
`g : Fin A.rank → n` whose selected columns are linearly independent over `ℚ`. -/
lemma exists_linIndep_cols_submatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) :
    ∃ g : Fin A.rank → n, Function.Injective g ∧
      LinearIndependent ℚ (A.submatrix id g).col := by
  classical
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℚ (Set.range A.col) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsum : A.mulVecLin x = ∑ j : n, x j • A.col j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℚ (Set.range A.col)
  have hs_fin : s.Finite := (Set.finite_range A.col).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = A.rank := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ s) = Fintype.card s := by
      have hrange_s : Set.range (fun x : s => x.val) = s := Subtype.range_coe
      conv_lhs => rw [← hrange_s]
      exact finrank_span_eq_card hs_indep
    have h2 : A.rank = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
    rw [h2, hrange, ← hs_span, h1]
  let e : Fin A.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ k : Fin A.rank, ∃ j : n, A.col j = (e k).val := fun k => hs_sub (e k).property
  let g : Fin A.rank → n := fun k => Classical.choose (hmem k)
  have hg_col : ∀ k : Fin A.rank, A.col (g k) = (e k).val := fun k => Classical.choose_spec (hmem k)
  refine ⟨g, ?_, ?_⟩
  · intro k₁ k₂ hEq
    have hval : (e k₁).val = (e k₂).val := by rw [← hg_col k₁, ← hg_col k₂, hEq]
    exact e.injective (Subtype.ext hval)
  · have hcol_eq : (A.submatrix id g).col = (fun x : s => x.val) ∘ e := by
      ext k i
      simp only [Function.comp_apply, Matrix.col_apply, Matrix.submatrix_apply, id_eq]
      exact congrFun (hg_col k) i
    rw [hcol_eq]
    exact hs_indep.comp e e.injective

/-- Any rational matrix `A` of rank `r` contains an invertible `r × r` submatrix. -/
theorem exists_invertible_submatrix_of_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      Function.Injective f ∧ Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨g, hg_inj, hg_indep⟩ := exists_linIndep_cols_submatrix A
  let B : Matrix m (Fin A.rank) ℚ := A.submatrix id g
  have hB_inj : Function.Injective B.mulVecLin :=
    Matrix.mulVec_injective_iff.mpr hg_indep
  have hB_rank : B.rank = A.rank := by
    change Module.finrank ℚ (LinearMap.range B.mulVecLin) = A.rank
    rw [LinearMap.finrank_range_of_inj hB_inj, Module.finrank_pi, Fintype.card_fin]
  have hBt_rank : B.transpose.rank = A.rank := by
    rw [Matrix.rank_transpose, hB_rank]
  obtain ⟨f', hf'_inj, hf'_indep⟩ := exists_linIndep_cols_submatrix B.transpose
  let f : Fin A.rank → m := fun k => f' (Fin.cast hBt_rank.symm k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    have := hf'_inj hEq
    exact Fin.cast_injective hBt_rank.symm this
  have hrow_indep : LinearIndependent ℚ (A.submatrix f g).row := by
    have hEq : (A.submatrix f g).row = (B.transpose.submatrix id f').col ∘ (Fin.cast hBt_rank.symm) := by
      ext k j
      simp [B, f, Matrix.row_apply, Matrix.col_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [hEq]
    exact hf'_indep.comp _ (Fin.cast_injective hBt_rank.symm)
  have hunit : IsUnit (A.submatrix f g).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hrow_indep)
  exact ⟨f, g, hf_inj, hg_inj, hunit.ne_zero⟩

/-- Elementary top-`k` selection on `Fin r_H`: for any `f : Fin r_H → ℝ` and `k ≤ r_H`,
there exists a subset `T` of cardinality `k` whose elements are all `≥` every element outside `T`. -/
lemma exists_top_k_finset {r_H : ℕ} (f : Fin r_H → ℝ) :
    ∀ k ≤ r_H, ∃ T : Finset (Fin r_H), T.card = k ∧ ∀ a ∈ T, ∀ b ∉ T, f b ≤ f a := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.card_empty, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hTcard, hTprop⟩ := ih (Nat.le_of_succ_le hk)
    have hcomp_ne : (Finset.univ \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hTcard]
      omega
    obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image (Finset.univ \ T) f hcomp_ne
    have hx_not : x ∉ T := (Finset.mem_sdiff.mp hx_mem).2
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hx_not, hTcard], ?_⟩
    intro a ha b hb
    have hb_not_T : b ∉ T := fun h => hb (Finset.mem_insert_of_mem h)
    have hb_comp : b ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_T⟩
    have hbx : f b ≤ f x := hx_max b hb_comp
    rcases Finset.mem_insert.mp ha with rfl | haT
    · exact hbx
    · exact le_trans hbx (hTprop a haT x hx_not)

/-- **Universal Determinant–AM–GM Singular-Value Transfer Theorem**:
Let `H : Matrix m n ℤ` be any integer matrix with entries bounded in magnitude by `B ≥ 1`
and rational rank `r_H = (H.map (Int.castRingHom ℚ)).rank ≥ 1`.
For **every** real matrix `M : Matrix m n ℝ` with `M.rank < r_H`, there exists a unit vector
`u : n → ℝ` (`∑ j, (u j)^2 = 1`) such that
  `((B * r_H) / √(max 1 M.rank)) ^ (-M.rank / (r_H - M.rank)) ≤ ‖(H - M) u‖₂`. -/
theorem int_matrix_singular_value_lower_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m n ℤ) {B : ℝ} (hB : 1 ≤ B)
    (hH_bound : ∀ i j, |(H i j : ℝ)| ≤ B)
    (hrH_pos : 1 ≤ (H.map (Int.castRingHom ℚ)).rank)
    (M : Matrix m n ℝ) (hr_lt : M.rank < (H.map (Int.castRingHom ℚ)).rank) :
    ∃ u : n → ℝ, (∑ j : n, (u j) ^ 2 = 1) ∧
      ((B * ((H.map (Int.castRingHom ℚ)).rank : ℝ)) / Real.sqrt (max 1 (M.rank : ℝ))) ^
        (-((M.rank : ℝ)) / (((H.map (Int.castRingHom ℚ)).rank : ℝ) - (M.rank : ℝ))) ≤
        Real.sqrt (∑ i : m, (((H.map (Int.castRingHom ℝ) - M).mulVec u) i) ^ 2) := by
  classical
  set r_H : ℕ := (H.map (Int.castRingHom ℚ)).rank
  set r : ℕ := M.rank
  have hrH_real_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast (by omega : 0 < r_H)
  have hr_diff_pos : (0 : ℝ) < (r_H : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (r_H : ℝ) := by exact_mod_cast hr_lt
    linarith
  -- Step 1: Extract an invertible `r_H × r_H` integer submatrix `A_int`.
  obtain ⟨f, g, hf_inj, hg_inj, hdet_q_ne⟩ :=
    exists_invertible_submatrix_of_rank (H.map (Int.castRingHom ℚ))
  let A_int : Matrix (Fin r_H) (Fin r_H) ℤ := H.submatrix f g
  let A : Matrix (Fin r_H) (Fin r_H) ℝ := A_int.map (Int.castRingHom ℝ)
  have hdet_int_ne : A_int.det ≠ 0 := by
    intro h0
    apply hdet_q_ne
    have hmap : (H.map (Int.castRingHom ℚ)).submatrix f g = (Int.castRingHom ℚ).mapMatrix A_int := rfl
    rw [hmap, ← RingHom.map_det (Int.castRingHom ℚ) A_int, h0, map_zero]
  have hdet_real_sq : (1 : ℝ) ≤ A.det ^ 2 := by
    have h1 : (1 : ℤ) ≤ |A_int.det| := Int.one_le_abs hdet_int_ne
    have h2 : (1 : ℝ) ≤ |(A_int.det : ℝ)| := by exact_mod_cast h1
    have h3 : A.det = (A_int.det : ℝ) := by
      simpa [A] using (RingHom.map_det (Int.castRingHom ℝ) A_int).symm
    rw [h3, ← sq_abs]
    nlinarith [abs_nonneg (A_int.det : ℝ)]
  -- Step 2: Spectral decomposition of the symmetric PSD Gram matrix `G = Aᵀ * A`.
  let G : Matrix (Fin r_H) (Fin r_H) ℝ := A.transpose * A
  have hG : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [G, Matrix.transpose_mul]
  let lam : Fin r_H → ℝ := hG.eigenvalues
  let v : Fin r_H → (Fin r_H → ℝ) := fun k => (hG.eigenvectorBasis k).ofLp
  have hquad_eq : ∀ w : Fin r_H → ℝ, w ⬝ᵥ G.mulVec w = ∑ i : Fin r_H, (A.mulVec w i) ^ 2 := by
    intro w
    calc w ⬝ᵥ G.mulVec w
        = w ⬝ᵥ (A.transpose.mulVec (A.mulVec w)) := by simp [G, Matrix.mulVec_mulVec]
      _ = (A.mulVec w) ⬝ᵥ (A.mulVec w) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ i : Fin r_H, (A.mulVec w i) ^ 2 := by
          simp [dotProduct, sq]
  have hlam_nonneg : ∀ k : Fin r_H, 0 ≤ lam k := by
    intro k
    have heq := hG.eigenvalues_eq k
    simp only [RCLike.re_to_real, star_trivial] at heq
    change 0 ≤ hG.eigenvalues k
    rw [heq, hquad_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hprod_ge1 : (1 : ℝ) ≤ ∏ k : Fin r_H, lam k := by
    have hdetG : G.det = ∏ k : Fin r_H, lam k := by
      simpa [lam] using hG.det_eq_prod_eigenvalues
    rw [← hdetG]
    have hGdet : G.det = A.det ^ 2 := by
      simp [G, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hGdet]
    exact hdet_real_sq
  have hsum_le : ∑ k : Fin r_H, lam k ≤ (B * (r_H : ℝ)) ^ 2 := by
    have htrG : G.trace = ∑ k : Fin r_H, lam k := by
      simpa [lam] using hG.trace_eq_sum_eigenvalues
    rw [← htrG]
    calc G.trace
        = ∑ j : Fin r_H, ∑ i : Fin r_H, (A i j) ^ 2 := by
            simp [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      _ ≤ ∑ _j : Fin r_H, ∑ _i : Fin r_H, B ^ 2 := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            have habs : |A i j| ≤ B := hH_bound (f i) (g j)
            rw [← sq_abs (A i j)]
            nlinarith [abs_nonneg (A i j)]
      _ = (B * (r_H : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  -- Step 3: Select the top `r + 1` eigenvalues and lower-bound their minimum `lam k_*` via AM–GM.
  obtain ⟨T, hTcard, hTprop⟩ := exists_top_k_finset lam (r + 1) (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k_star, hk_star_mem, hk_star_min⟩ := Finset.exists_min_image T lam hTne
  have hlam_star_lb :
      ((B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))) ^ (-2 * (r : ℝ) / ((r_H : ℝ) - (r : ℝ))) ≤
        lam k_star := by
    set S : Finset (Fin r_H) := T.erase k_star
    set R : Finset (Fin r_H) := Finset.univ \ S
    have hScard : S.card = r := by
      rw [Finset.card_erase_of_mem hk_star_mem, hTcard]; omega
    have hRcard : R.card = r_H - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    have hR_le : ∀ k ∈ R, lam k ≤ lam k_star := by
      intro k hk
      have hk_not_S : k ∉ S := (Finset.mem_sdiff.mp hk).2
      by_cases hkT : k ∈ T
      · have hkeq : k = k_star := by
          by_contra hne
          exact hk_not_S (Finset.mem_erase.mpr ⟨hne, hkT⟩)
        rw [hkeq]
      · exact hTprop k_star hk_star_mem k hkT
    have hprod_split : (∏ k : Fin r_H, lam k) = (∏ k ∈ S, lam k) * (∏ k ∈ R, lam k) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hprod_R_le : ∏ k ∈ R, lam k ≤ (lam k_star) ^ (r_H - r) := by
      calc ∏ k ∈ R, lam k
          ≤ ∏ _k ∈ R, lam k_star := Finset.prod_le_prod (fun k _ => hlam_nonneg k) hR_le
        _ = (lam k_star) ^ R.card := Finset.prod_const _
        _ = (lam k_star) ^ (r_H - r) := by rw [hRcard]
    have hlam_star_pos : 0 < lam k_star := by
      by_contra hle
      have h0 : lam k_star = 0 := le_antisymm (not_lt.mp hle) (hlam_nonneg k_star)
      rw [h0, zero_pow (by omega : r_H - r ≠ 0)] at hprod_R_le
      have hS_nonneg : 0 ≤ ∏ k ∈ S, lam k := Finset.prod_nonneg fun k _ => hlam_nonneg k
      have htot_le0 : ∏ k : Fin r_H, lam k ≤ 0 := by
        rw [hprod_split]
        nlinarith
      linarith
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1_le_pow : (1 : ℝ) ≤ (lam k_star) ^ r_H := by
        have h1 : (1 : ℝ) ≤ (∏ k ∈ S, lam k) * (∏ k ∈ R, lam k) := by
          rw [← hprod_split]; exact hprod_ge1
        rw [hS_empty, Finset.prod_empty, one_mul] at h1
        have h2 : ∏ k ∈ R, lam k ≤ (lam k_star) ^ r_H := by simpa [hr0] using hprod_R_le
        exact le_trans h1 h2
      have h1_le_star : (1 : ℝ) ≤ lam k_star := by
        by_contra hlt
        have hlt1 : lam k_star < 1 := not_le.mp hlt
        have hpow_lt1 : (lam k_star) ^ r_H < 1 := pow_lt_one₀ (le_of_lt hlam_star_pos) hlt1 (by omega)
        linarith
      simp [hr0, h1_le_star]
    · have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hmax_eq : max (1 : ℝ) (r : ℝ) = (r : ℝ) :=
        max_eq_right (by exact_mod_cast hr_pos)
      -- Apply weighted AM–GM on `S` with equal weights `1 / r`.
      have hsum_w : ∑ _k ∈ S, (1 / (r : ℝ)) = 1 := by
        rw [Finset.sum_const, hScard, nsmul_eq_mul]
        field_simp [hr_real_pos.ne']
      have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => 1 / (r : ℝ)) lam
        (fun _ _ => by positivity) hsum_w (fun k _ => hlam_nonneg k)
      have hgm_eq : ∏ k ∈ S, lam k ^ (1 / (r : ℝ)) = (∏ k ∈ S, lam k) ^ (1 / (r : ℝ)) :=
        Real.finsetProd_rpow S lam (fun k _ => hlam_nonneg k) (1 / (r : ℝ))
      have ham_le : ∑ k ∈ S, (1 / (r : ℝ)) * lam k ≤ (B * (r_H : ℝ)) ^ 2 / (r : ℝ) := by
        rw [← Finset.mul_sum]
        have hS_sum : ∑ k ∈ S, lam k ≤ ∑ k : Fin r_H, lam k :=
          Finset.sum_le_univ_sum_of_nonneg hlam_nonneg
        have hS_le : ∑ k ∈ S, lam k ≤ (B * (r_H : ℝ)) ^ 2 := le_trans hS_sum hsum_le
        calc (1 / (r : ℝ)) * ∑ k ∈ S, lam k
            ≤ (1 / (r : ℝ)) * (B * (r_H : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hS_le (by positivity)
          _ = (B * (r_H : ℝ)) ^ 2 / (r : ℝ) := by ring
      have hprod_S_rpow : (∏ k ∈ S, lam k) ^ (1 / (r : ℝ)) ≤ (B * (r_H : ℝ)) ^ 2 / (r : ℝ) := by
        rw [← hgm_eq]; exact le_trans hamgm ham_le
      set Q : ℝ := (B * (r_H : ℝ)) / Real.sqrt (r : ℝ)
      have hQ_pos : 0 < Q := by positivity
      have hQ_sq : Q ^ 2 = (B * (r_H : ℝ)) ^ 2 / (r : ℝ) := by
        simp only [Q, div_pow, Real.sq_sqrt (le_of_lt hr_real_pos)]
      have hprod_S_le : ∏ k ∈ S, lam k ≤ (Q ^ 2) ^ r := by
        have hS_nonneg : 0 ≤ ∏ k ∈ S, lam k := Finset.prod_nonneg fun k _ => hlam_nonneg k
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hprod_S_rpow (le_of_lt hr_real_pos)
        rw [← Real.rpow_mul hS_nonneg, one_div_mul_cancel hr_real_pos.ne', Real.rpow_one,
            ← hQ_sq, Real.rpow_natCast] at hpow
        exact hpow
      have h1_le : (1 : ℝ) ≤ (Q ^ 2) ^ r * (lam k_star) ^ (r_H - r) := by
        have h1 : (1 : ℝ) ≤ (∏ k ∈ S, lam k) * (∏ k ∈ R, lam k) := by
          rw [← hprod_split]; exact hprod_ge1
        exact le_trans h1 (mul_le_mul hprod_S_le hprod_R_le
          (Finset.prod_nonneg fun k _ => hlam_nonneg k) (by positivity))
      -- Solve `1 ≤ Q^(2r) * (lam k_*)^(r_H - r)` for `lam k_*`.
      have hpow_le : Q ^ (-(2 * (r : ℝ))) ≤ (lam k_star) ^ ((r_H : ℝ) - (r : ℝ)) := by
        have hQ2r : (Q ^ 2) ^ r = Q ^ (2 * (r : ℝ)) := by
          rw [← Real.rpow_natCast (Q ^ 2), ← Real.rpow_natCast Q 2, ← Real.rpow_mul (le_of_lt hQ_pos)]
          norm_cast
        have hlam_cast : (lam k_star) ^ (r_H - r) = (lam k_star) ^ ((r_H : ℝ) - (r : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_sub (le_of_lt hr_lt)]
        rw [hQ2r, hlam_cast] at h1_le
        rw [Real.rpow_neg (le_of_lt hQ_pos), inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hQ_pos _)]
        linarith
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hQ_pos) _) hpow_le
        (le_of_lt (inv_pos.mpr hr_diff_pos))
      rw [← Real.rpow_mul (le_of_lt hQ_pos), ← Real.rpow_mul (le_of_lt hlam_star_pos),
          mul_inv_cancel₀ hr_diff_pos.ne', Real.rpow_one] at hfinal
      rw [hmax_eq]
      have hexp_eq : -(2 * (r : ℝ)) * ((r_H : ℝ) - (r : ℝ))⁻¹ =
          -2 * (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) := by ring
      simpa [Q, hexp_eq] using hfinal
  -- Step 4: Intersect `ker(M ∘ embed)` with the `(r + 1)`-dimensional top eigenspace `W`.
  let W : Submodule ℝ (Fin r_H → ℝ) := Submodule.span ℝ (Set.range fun k : T => v k.val)
  have hv_indep : LinearIndependent ℝ (fun k : T => v k.val) := by
    have hbasis_indep : LinearIndependent ℝ (fun k : Fin r_H => hG.eigenvectorBasis k) :=
      hG.eigenvectorBasis.toBasis.linearIndependent
    have hsub : LinearIndependent ℝ (fun k : T => hG.eigenvectorBasis k.val) :=
      hbasis_indep.comp (fun k : T => k.val) Subtype.val_injective
    have hlin : LinearIndependent ℝ
        (fun k : T => (WithLp.linearEquiv 2 ℝ (Fin r_H → ℝ)) (hG.eigenvectorBasis k.val)) :=
      hsub.map' (WithLp.linearEquiv 2 ℝ (Fin r_H → ℝ)).toLinearMap
        (WithLp.linearEquiv 2 ℝ (Fin r_H → ℝ)).ker
    exact hlin
  have hfinrank_W : Module.finrank ℝ W = r + 1 := by
    rw [finrank_span_eq_card hv_indep, Fintype.card_coe, hTcard]
  -- Linear embedding `embed : (Fin r_H → ℝ) →ₗ[ℝ] (n → ℝ)` along the injective map `g`.
  let embed : (Fin r_H → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun w j => if h : ∃ k : Fin r_H, g k = j then w (Classical.choose h) else 0
      map_add' := fun w₁ w₂ => by
        ext j; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c w => by
        ext j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hembed_g : ∀ (w : Fin r_H → ℝ) (k : Fin r_H), embed w (g k) = w k := by
    intro w k
    have hex : ∃ k' : Fin r_H, g k' = g k := ⟨k, rfl⟩
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex]
    congr 1
    exact hg_inj (Classical.choose_spec hex)
  have hembed_zero : ∀ (w : Fin r_H → ℝ) (j : n), (∀ k : Fin r_H, g k ≠ j) → embed w j = 0 := by
    intro w j hj
    have hnot : ¬ ∃ k : Fin r_H, g k = j := fun ⟨k, hk⟩ => hj k hk
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hnot]
  have hembed_norm : ∀ w : Fin r_H → ℝ, ∑ j : n, (embed w j) ^ 2 = ∑ k : Fin r_H, (w k) ^ 2 := by
    intro w
    calc ∑ j : n, (embed w j) ^ 2
        = ∑ j ∈ Finset.univ.image g, (embed w j) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hnot : ∀ k : Fin r_H, g k ≠ j := fun k hk =>
              hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
            rw [hembed_zero w j hnot, zero_pow two_ne_zero]
      _ = ∑ k : Fin r_H, (embed w (g k)) ^ 2 :=
            Finset.sum_image (fun k₁ _ k₂ _ h => hg_inj h)
      _ = ∑ k : Fin r_H, (w k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => by rw [hembed_g]
  let φ : W →ₗ[ℝ] (m → ℝ) := (M.mulVecLin.comp embed).comp W.subtype
  have hrange_φ : LinearMap.range φ ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨embed w.val, rfl⟩
  have hfinrank_range_φ : Module.finrank ℝ (LinearMap.range φ) ≤ r :=
    Submodule.finrank_mono hrange_φ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfinrank_W] at hnull
    omega
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hw₀_val_ne : w₀.val ≠ 0 := fun h => hw₀_ne (Subtype.ext h)
  have hnorm_pos : 0 < ∑ k : Fin r_H, (w₀.val k) ^ 2 := by
    have hex : ∃ k : Fin r_H, w₀.val k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀_val_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hpos : 0 < (w₀.val k₀) ^ 2 := sq_pos_of_ne_zero hk₀
    calc (0 : ℝ) < (w₀.val k₀) ^ 2 := hpos
      _ ≤ ∑ k : Fin r_H, (w₀.val k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (w₀.val k)) (Finset.mem_univ k₀)
  let α_scale : ℝ := (Real.sqrt (∑ k : Fin r_H, (w₀.val k) ^ 2))⁻¹
  let w : Fin r_H → ℝ := α_scale • w₀.val
  have hw_mem : w ∈ W := W.smul_mem α_scale w₀.property
  have hw_norm : ∑ k : Fin r_H, (w k) ^ 2 = 1 := by
    have hsq_sum : ∑ k : Fin r_H, (w k) ^ 2 = α_scale ^ 2 * ∑ k : Fin r_H, (w₀.val k) ^ 2 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hsq_sum]
    simp only [α_scale, inv_pow, Real.sq_sqrt (le_of_lt hnorm_pos)]
    field_simp [hnorm_pos.ne']
  let u : n → ℝ := embed w
  have hu_norm : ∑ j : n, (u j) ^ 2 = 1 := by rw [hembed_norm, hw_norm]
  have hMu : M.mulVec u = 0 := by
    have h0 : M.mulVec (embed w₀.val) = 0 := hw₀_ker
    change M.mulVecLin (embed (α_scale • w₀.val)) = 0
    rw [map_smul, map_smul, show M.mulVecLin (embed w₀.val) = 0 from h0, smul_zero]
  -- Step 5: Rayleigh quotient lower bound `w ⬝ᵥ G w ≥ lam k_star` on `W`.
  have hw_quad_lb : lam k_star ≤ w ⬝ᵥ G.mulVec w := by
    -- Express `w` in the orthonormal eigenbasis `hG.eigenvectorBasis`.
    let wE : EuclideanSpace ℝ (Fin r_H) := (WithLp.equiv 2 (Fin r_H → ℝ)).symm w
    let c : Fin r_H → ℝ := fun k => inner ℝ (hG.eigenvectorBasis k) wE
    have hc_zero : ∀ k ∉ T, c k = 0 := by
      intro k hkT
      have horth : ∀ y ∈ W, inner ℝ (hG.eigenvectorBasis k) ((WithLp.equiv 2 (Fin r_H → ℝ)).symm y) = 0 := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          have hne : k ≠ j.val := fun h => hkT (h ▸ j.property)
          have hEq : (WithLp.equiv 2 (Fin r_H → ℝ)).symm (v j.val) = hG.eigenvectorBasis j.val := rfl
          rw [hEq, hG.eigenvectorBasis.orthonormal.2 hne]
        · simp
        · intro x y _ _ hx hy
          have hadd : (WithLp.equiv 2 (Fin r_H → ℝ)).symm (x + y) =
              (WithLp.equiv 2 (Fin r_H → ℝ)).symm x + (WithLp.equiv 2 (Fin r_H → ℝ)).symm y := rfl
          rw [hadd, inner_add_right, hx, hy, add_zero]
        · intro a x _ hx
          have hsmul : (WithLp.equiv 2 (Fin r_H → ℝ)).symm (a • x) =
              a • (WithLp.equiv 2 (Fin r_H → ℝ)).symm x := rfl
          rw [hsmul, inner_smul_right, hx, mul_zero]
      exact horth w hw_mem
    have hw_expand : w = ∑ k : Fin r_H, c k • v k := by
      have hrep := hG.eigenvectorBasis.sum_repr' wE
      have h1 := congrArg (WithLp.equiv 2 (Fin r_H → ℝ)) hrep
      simpa [wE, c, v] using h1.symm
    have hGw_expand : G.mulVec w = ∑ k : Fin r_H, (c k * lam k) • v k := by
      conv_lhs => rw [hw_expand]
      change G.mulVecLin (∑ k : Fin r_H, c k • v k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      change c k • G.mulVec (v k) = _
      rw [hG.mulVec_eigenvectorBasis k, smul_smul]
    have hv_dot : ∀ k₁ k₂ : Fin r_H, v k₁ ⬝ᵥ v k₂ = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      have hin : inner ℝ (hG.eigenvectorBasis k₁) (hG.eigenvectorBasis k₂) = v k₁ ⬝ᵥ v k₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, dotProduct_comm]
      rw [← hin]
      by_cases h : k₁ = k₂
      · subst h
        simp [hG.eigenvectorBasis.orthonormal.1 k₁]
      · simp [h, hG.eigenvectorBasis.orthonormal.2 h]
    have hdot_lin : ∀ (α β : Fin r_H → ℝ),
        (∑ k : Fin r_H, α k • v k) ⬝ᵥ (∑ j : Fin r_H, β j • v j) = ∑ k : Fin r_H, α k * β k := by
      intro α β
      have hstep : ∀ x y : Fin r_H → ℝ,
          (∑ k : Fin r_H, α k • v k) ⬝ᵥ y = ∑ k : Fin r_H, α k * (v k ⬝ᵥ y) := by
        intro _ y
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have hstepR : ∀ (k : Fin r_H),
          v k ⬝ᵥ (∑ j : Fin r_H, β j • v j) = ∑ j : Fin r_H, β j * (v k ⬝ᵥ v j) := by
        intro k
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hstep (∑ j : Fin r_H, β j • v j) (∑ j : Fin r_H, β j • v j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hstepR k]
      simp [hv_dot]
    have hquad_sum : w ⬝ᵥ G.mulVec w = ∑ k : Fin r_H, lam k * (c k) ^ 2 := by
      rw [hGw_expand, hw_expand, hdot_lin]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hc_sum_sq : ∑ k : Fin r_H, (c k) ^ 2 = 1 := by
      have hww : w ⬝ᵥ w = ∑ k : Fin r_H, (c k) ^ 2 := by
        rw [hw_expand, hdot_lin]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [← hww]
      simpa [dotProduct, sq] using hw_norm
    rw [hquad_sum]
    calc lam k_star
        = lam k_star * ∑ k : Fin r_H, (c k) ^ 2 := by rw [hc_sum_sq, mul_one]
      _ = ∑ k : Fin r_H, lam k_star * (c k) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin r_H, lam k * (c k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hkT : k ∈ T
          · exact mul_le_mul_of_nonneg_right (hk_star_min k hkT) (sq_nonneg _)
          · rw [hc_zero k hkT, zero_pow two_ne_zero, mul_zero, mul_zero]
  -- Step 6: Compare `‖(H - M) u‖₂²` with `‖A w‖₂² = w ⬝ᵥ G w` and take square roots.
  have hnorm_ge : lam k_star ≤ ∑ i : m, (((H.map (Int.castRingHom ℝ) - M).mulVec u) i) ^ 2 := by
    have hsub_u : (H.map (Int.castRingHom ℝ) - M).mulVec u = (H.map (Int.castRingHom ℝ)).mulVec u := by
      rw [Matrix.sub_mulVec, hMu, sub_zero]
    rw [hsub_u]
    have hAw : ∀ i : Fin r_H, (H.map (Int.castRingHom ℝ)).mulVec u (f i) = A.mulVec w i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, A, A_int, Matrix.map_apply, Matrix.submatrix_apply,
        Int.coe_castRingHom]
      calc ∑ j : n, (H (f i) j : ℝ) * u j
          = ∑ j ∈ Finset.univ.image g, (H (f i) j : ℝ) * u j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
              have hnot : ∀ k : Fin r_H, g k ≠ j := fun k hk =>
                hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
              rw [show u j = 0 from hembed_zero w j hnot, mul_zero]
        _ = ∑ k : Fin r_H, (H (f i) (g k) : ℝ) * u (g k) :=
              Finset.sum_image (fun k₁ _ k₂ _ h => hg_inj h)
        _ = ∑ k : Fin r_H, (H (f i) (g k) : ℝ) * w k := by
              refine Finset.sum_congr rfl fun k _ => by rw [show u (g k) = w k from hembed_g w k]
    calc lam k_star
        ≤ w ⬝ᵥ G.mulVec w := hw_quad_lb
      _ = ∑ i : Fin r_H, (A.mulVec w i) ^ 2 := hquad_eq w
      _ = ∑ i : Fin r_H, ((H.map (Int.castRingHom ℝ)).mulVec u (f i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by rw [hAw i]
      _ = ∑ i ∈ Finset.univ.image f, ((H.map (Int.castRingHom ℝ)).mulVec u i) ^ 2 :=
          (Finset.sum_image (f := fun i => ((H.map (Int.castRingHom ℝ)).mulVec u i) ^ 2)
            (fun i₁ _ i₂ _ h => hf_inj h)).symm
      _ ≤ ∑ i : m, ((H.map (Int.castRingHom ℝ)).mulVec u i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  refine ⟨u, hu_norm, ?_⟩
  have hbase_pos : 0 < (B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := by
    have : (0 : ℝ) < max 1 (r : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hsqrt_lhs :
      Real.sqrt (((B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))) ^
        (-2 * (r : ℝ) / ((r_H : ℝ) - (r : ℝ)))) =
      ((B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))) ^
        (-((r : ℝ)) / ((r_H : ℝ) - (r : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hbase_pos)]
    congr 1
    ring
  rw [← hsqrt_lhs]
  exact Real.sqrt_le_sqrt (le_trans hlam_star_lb hnorm_ge)

/-- Any unit vector lower bound on `‖E u‖₂` immediately implies a max-entry lower bound
`‖E u‖₂ / √(|m| * |n|) ≤ max_{i, j} |E_{i, j}|`. -/
lemma exists_entry_ge_of_l2_lower_bound {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (E : Matrix m n ℝ) (u : n → ℝ) (hu : ∑ j : n, (u j) ^ 2 = 1)
    {δ : ℝ} (hδ : δ ≤ Real.sqrt (∑ i : m, (E.mulVec u i) ^ 2)) :
    ∃ i : m, ∃ j : n, δ / Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) ≤ |E i j| := by
  by_contra h
  push Not at h
  set M_max : ℝ := δ / Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))
  have hcm : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcn : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M_max := by
    have h0 : 0 ≤ Real.sqrt (∑ i : m, (E.mulVec u i) ^ 2) := Real.sqrt_nonneg _
    obtain ⟨i0⟩ := ‹Nonempty m›
    obtain ⟨j0⟩ := ‹Nonempty n›
    exact lt_of_le_of_lt (abs_nonneg (E i0 j0)) (h i0 j0)
  have hrow_lt : ∀ i : m, (E.mulVec u i) ^ 2 < (Fintype.card n : ℝ) * M_max ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j => E i j) u
    have hE_lt : ∑ j : n, (E i j) ^ 2 < (Fintype.card n : ℝ) * M_max ^ 2 := by
      calc ∑ j : n, (E i j) ^ 2
          < ∑ _j : n, M_max ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
              rw [← sq_abs (E i j)]
              exact sq_lt_sq' (by linarith [abs_nonneg (E i j)]) (h i j)
        _ = (Fintype.card n : ℝ) * M_max ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have h1 : (E.mulVec u i) ^ 2 = (∑ j : n, E i j * u j) ^ 2 := rfl
    rw [h1]
    calc (∑ j : n, E i j * u j) ^ 2
        ≤ (∑ j : n, (E i j) ^ 2) * (∑ j : n, (u j) ^ 2) := hcs
      _ = ∑ j : n, (E i j) ^ 2 := by rw [hu, mul_one]
      _ < (Fintype.card n : ℝ) * M_max ^ 2 := hE_lt
  have hsum_lt : ∑ i : m, (E.mulVec u i) ^ 2 < δ ^ 2 := by
    calc ∑ i : m, (E.mulVec u i) ^ 2
        < ∑ _i : m, (Fintype.card n : ℝ) * M_max ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hrow_lt i
      _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * M_max ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = δ ^ 2 := by
            simp only [M_max, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ))]
            field_simp [hcm.ne', hcn.ne']
  have hδ_pos : 0 < δ := by
    have : 0 < Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by positivity
    have h1 := mul_pos hM_pos this
    simp only [M_max] at h1
    rwa [div_mul_cancel₀ _ this.ne'] at h1
  have hsq : δ ^ 2 ≤ ∑ i : m, (E.mulVec u i) ^ 2 := by
    have h1 := mul_self_le_mul_self (le_of_lt hδ_pos) hδ
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
    simpa [sq] using h1
  linarith

/-! ### Section 2: Sharp Spectral Incompressibility Across All Regimes -/

/-- Integer rectangular Hankel matrix `H_{N, J}(a)` with entries in `ℤ`. -/
def hankelMatrixInt (a : ℕ → ℕ) (N J : ℕ) : Matrix (Fin N) (Fin J) ℤ :=
  Matrix.of fun i j => (a (i.val + j.val) : ℤ)

/-- Integer joint Hankel matrix `[H_{N, N}(a_1) | ... | H_{N, N}(a_d)]` with entries in `ℤ`. -/
def jointHankelMatrixInt {d : ℕ} (a : Fin d → ℕ → ℕ) (N : ℕ) :
    Matrix (Fin N) (Fin d × Fin N) ℤ :=
  Matrix.of fun i j => (a j.1 (i.val + j.2.val) : ℤ)

lemma hankelMatrixInt_map_rat (a : ℕ → ℕ) (N J : ℕ) :
    (hankelMatrixInt a N J).map (Int.castRingHom ℚ) = hankelMatrix a N J := by
  ext i j
  simp [hankelMatrixInt, hankelMatrix]

lemma jointHankelMatrixInt_map_rat {d : ℕ} (a : Fin d → ℕ → ℕ) (N : ℕ) :
    (jointHankelMatrixInt a N).map (Int.castRingHom ℚ) = jointHankelMatrix a N N := by
  ext i j
  simp [jointHankelMatrixInt, jointHankelMatrix]

/-- **Sharp Theorem 3 (Subcritical Spectral Incompressibility Up to the Exact Rank Threshold)**:
For every tensor order `d ≥ 2`, base `b ≥ 2`, irrational `ξ` with `HasIrrationalityBound ξ μ`
(`μ ≥ 2`), EVERY `0 < α < min(1, d / μ)`, and EVERY `ε > 0`, eventually for all `N` and
**every** real matrix `M : Matrix (Fin N) (Fin ((d - 1) * (N - 1) + 1)) ℝ` of rank `≤ α * N`,
there exists a unit vector `u` (`∑ j, (u j)^2 = 1`) such that
  `N ^ (-(α / (2 * (min 1 (d / μ) - α)) + ε)) ≤ ‖(H_{N, (d - 1)(N - 1) + 1}(ξ, b) - M) u‖₂`. -/
theorem hankel_sharp_spectral_incompressibility {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ)
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < min 1 ((d : ℝ) / μ)) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Fin ((d - 1) * (N - 1) + 1)) ℝ,
        (M.rank : ℝ) ≤ α * (N : ℝ) →
        ∃ u : Fin ((d - 1) * (N - 1) + 1) → ℝ,
          (∑ j, (u j) ^ 2 = 1) ∧
          (N : ℝ) ^ (-(α / (2 * (min 1 ((d : ℝ) / μ) - α)) + ε)) ≤
            Real.sqrt (∑ i : Fin N,
              (((hankelMatrixInt a N ((d - 1) * (N - 1) + 1)).map (Int.castRingHom ℝ) - M).mulVec u i) ^ 2) := by
  set θ : ℝ := min 1 ((d : ℝ) / μ)
  have hθ_sub_pos : 0 < θ - α := sub_pos.mpr hα
  set E₀ : ℝ := α / (2 * (θ - α))
  have hE₀_pos : 0 < E₀ := by positivity
  -- Choose `δ_rank > 0` small enough that `α / (2 * (θ - δ_rank - α)) < E₀ + ε / 2`.
  have hδ_exists : ∃ δ_rank : ℝ, 0 < δ_rank ∧ δ_rank < (θ - α) / 2 ∧
      α / (2 * (θ - δ_rank - α)) ≤ E₀ + ε / 2 := by
    let δ₁ : ℝ := min ((θ - α) / 4) ((θ - α) ^ 2 * ε / (2 * α + 1))
    refine ⟨δ₁, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    have h1 : δ₁ ≤ (θ - α) / 4 := min_le_left _ _
    have h2 : δ₁ ≤ (θ - α) ^ 2 * ε / (2 * α + 1) := min_le_right _ _
    have hden_pos : 0 < θ - δ₁ - α := by linarith
    have hdiff : α / (2 * (θ - δ₁ - α)) - α / (2 * (θ - α)) =
        α * δ₁ / (2 * (θ - δ₁ - α) * (θ - α)) := by
      field_simp [hden_pos.ne', hθ_sub_pos.ne']; ring
    have hbound_diff : α * δ₁ / (2 * (θ - δ₁ - α) * (θ - α)) ≤ ε / 2 := by
      have hden_ge : (θ - α) ^ 2 ≤ 2 * (θ - δ₁ - α) * (θ - α) := by nlinarith
      have hnum_le : α * δ₁ ≤ (θ - α) ^ 2 * (ε / 2) := by
        have h2' : δ₁ * (2 * α + 1) ≤ (θ - α) ^ 2 * ε := (le_div_iff₀ (by positivity)).mp h2
        nlinarith [sq_nonneg (θ - α)]
      rw [div_le_iff₀ (by positivity)]
      calc α * δ₁ ≤ (θ - α) ^ 2 * (ε / 2) := hnum_le
        _ ≤ 2 * (θ - δ₁ - α) * (θ - α) * (ε / 2) :=
            mul_le_mul_of_nonneg_right hden_ge (by positivity)
        _ = ε / 2 * (2 * (θ - δ₁ - α) * (θ - α)) := by ring
    linarith [hdiff, hbound_diff]
  obtain ⟨δ_rank, hδ_pos, hδ_lt, hE_close⟩ := hδ_exists
  -- Choose `δ₁ > 0` for the small-`r` split `r ≤ δ₁ * N` vs `δ₁ * N < r ≤ α * N`.
  set δ₁ : ℝ := min (α / 2) (E₀ * (θ - δ_rank - α) / 4)
  have hδ₁_pos : 0 < δ₁ := by
    have : 0 < θ - δ_rank - α := by linarith
    positivity
  have hδ₁_le_α : δ₁ ≤ α / 2 := min_le_left _ _
  have hδ₁_small : δ₁ / (θ - δ_rank - δ₁) ≤ E₀ / 2 := by
    have h1 : δ₁ ≤ E₀ * (θ - δ_rank - α) / 4 := min_le_right _ _
    have hden_pos : 0 < θ - δ_rank - δ₁ := by linarith
    rw [div_le_iff₀ hden_pos]
    have h2 : θ - δ_rank - α ≤ θ - δ_rank - δ₁ := by linarith
    nlinarith
  have hrank := hankel_rect_sharp_lower_bound hd hb hμ hexp hbound hδ_pos
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧
      1 < Real.log (N : ℝ) ∧
      Real.log (b : ℝ) ≤ Real.log (N : ℝ) ∧
      (α / (θ - δ_rank - α)) * Real.log ((b : ℝ) / Real.sqrt δ₁) ≤ (ε / 2) * Real.log (N : ℝ) ∧
      (1 : ℝ) ≤ (θ - δ_rank) * (N : ℝ) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hden_pos : 0 < θ - δ_rank - α := by linarith
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 1
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop (Real.log (b : ℝ))
    have h4 : ∀ᶠ N : ℕ in atTop,
        ((α / (θ - δ_rank - α)) * Real.log ((b : ℝ) / Real.sqrt δ₁)) / (ε / 2) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    have h5 : ∀ᶠ N : ℕ in atTop, 1 / (θ - δ_rank) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, h2, h3, h4, h5] with N hN1 hN2 hN3 hN4 hN5
    refine ⟨hN1, hN2, hN3, ?_, ?_⟩
    · have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hN4
      linarith
    · have hθδ_pos : 0 < θ - δ_rank := by linarith
      have := (div_le_iff₀ hθδ_pos).mp hN5
      linarith
  filter_upwards [hrank, hlog_big] with N hrankN ⟨hN2, hlog1, hlogb, hlog_c, hrH_ge1⟩
  intro M hMrank
  set H := hankelMatrixInt a N ((d - 1) * (N - 1) + 1)
  have hH_rank_eq : (H.map (Int.castRingHom ℚ)).rank =
      (hankelMatrix a N ((d - 1) * (N - 1) + 1)).rank := by
    rw [hankelMatrixInt_map_rat]
  set r_H : ℕ := (H.map (Int.castRingHom ℚ)).rank
  set r : ℕ := M.rank
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrH_lb : (θ - δ_rank) * (N : ℝ) ≤ (r_H : ℝ) := by
    simpa [r_H, hH_rank_eq, θ] using hrankN
  have hrH_le_N : (r_H : ℝ) ≤ (N : ℝ) := by
    have : r_H ≤ N := by
      simpa [r_H] using Matrix.rank_le_card_height (H.map (Int.castRingHom ℚ))
    exact_mod_cast this
  have hrH_pos : 1 ≤ r_H := by
    have : (1 : ℝ) ≤ (r_H : ℝ) := le_trans hrH_ge1 hrH_lb
    exact_mod_cast this
  have hr_lt : r < r_H := by
    have h1 : (r : ℝ) < (r_H : ℝ) := by
      have : α < θ - δ_rank := by linarith
      calc (r : ℝ) ≤ α * (N : ℝ) := hMrank
        _ < (θ - δ_rank) * (N : ℝ) := mul_lt_mul_of_pos_right this hNpos
        _ ≤ (r_H : ℝ) := hrH_lb
    exact_mod_cast h1
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hH_bound : ∀ i j, |(H i j : ℝ)| ≤ (b : ℝ) := by
    intro i j
    have hlt := hexp.1 (i.val + j.val)
    have hnn : (0 : ℝ) ≤ (a (i.val + j.val) : ℝ) := Nat.cast_nonneg _
    have hle : (a (i.val + j.val) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hlt
    simpa [H, hankelMatrixInt, abs_of_nonneg hnn] using hle
  obtain ⟨u, hu_norm, hu_lb⟩ :=
    int_matrix_singular_value_lower_bound H hB1 hH_bound hrH_pos M hr_lt
  refine ⟨u, hu_norm, le_trans ?_ hu_lb⟩
  -- Compare `N^(-(E₀ + ε))` with `((b * r_H) / √(max 1 r)) ^ (-r / (r_H - r))` via logarithms.
  set Q : ℝ := ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (r : ℝ) := le_max_left _ _
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast (by omega : 0 < r_H)
    positivity
  have hdiff_pos : 0 < (r_H : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (r_H : ℝ) := by exact_mod_cast hr_lt
    linarith
  rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hQ_pos]
  apply Real.exp_le_exp.mpr
  -- Need `((r : ℝ) / (r_H - r)) * log Q ≤ (E₀ + ε) * log N`.
  suffices hlog_ineq : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ (E₀ + ε) * Real.log (N : ℝ) by
    have h1 : Real.log (N : ℝ) * -(E₀ + ε) = -((E₀ + ε) * Real.log (N : ℝ)) := by ring
    have h2 : Real.log Q * (-(r : ℝ) / ((r_H : ℝ) - (r : ℝ))) =
        -(((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q) := by ring
    rw [h1, h2]
    linarith
  by_cases hr_small : (r : ℝ) ≤ δ₁ * (N : ℝ)
  · -- Case 1: `r ≤ δ₁ * N`
    have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤ E₀ / 2 := by
      have hden_ge : (θ - δ_rank - δ₁) * (N : ℝ) ≤ (r_H : ℝ) - (r : ℝ) := by linarith
      have hden1_pos : 0 < (θ - δ_rank - δ₁) * (N : ℝ) := by
        have : 0 < θ - δ_rank - δ₁ := by linarith
        positivity
      calc (r : ℝ) / ((r_H : ℝ) - (r : ℝ))
          ≤ (δ₁ * (N : ℝ)) / ((θ - δ_rank - δ₁) * (N : ℝ)) := by
              exact div_le_div₀ (by positivity) hr_small hden1_pos hden_ge
        _ = δ₁ / (θ - δ_rank - δ₁) := by field_simp [hNpos.ne']
        _ ≤ E₀ / 2 := hδ₁_small
    have hQ_le : Q ≤ (b : ℝ) * (N : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (max 1 (r : ℝ)) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max 1 (r : ℝ)) := Real.sqrt_le_sqrt hmax_ge1
      calc Q = ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ ((b : ℝ) * (r_H : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq1
        _ = (b : ℝ) * (r_H : ℝ) := div_one _
        _ ≤ (b : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
    have hlogQ_le : Real.log Q ≤ 2 * Real.log (N : ℝ) := by
      have h1 : Real.log Q ≤ Real.log ((b : ℝ) * (N : ℝ)) := Real.log_le_log hQ_pos hQ_le
      rw [Real.log_mul (by positivity) hNpos.ne'] at h1
      linarith
    -- Cleanly avoid `ε ≤ 4` assumption by checking `hlogQ` with `1 + ε / 4`:
    calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
        ≤ (E₀ / 2) * (2 * Real.log (N : ℝ)) := by
            by_cases hQ1 : Real.log Q ≤ 0
            · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ1
              have : 0 ≤ (E₀ / 2) * (2 * Real.log (N : ℝ)) := by positivity
              linarith
            · exact mul_le_mul hratio hlogQ_le (le_of_lt (not_le.mp hQ1)) (by positivity)
      _ = E₀ * Real.log (N : ℝ) := by ring
      _ ≤ (E₀ + ε) * Real.log (N : ℝ) := by nlinarith
  · -- Case 2: `δ₁ * N < r ≤ α * N`
    have hr_gt : δ₁ * (N : ℝ) < (r : ℝ) := not_le.mp hr_small
    have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤ α / (θ - δ_rank - α) := by
      have hden_ge : (θ - δ_rank - α) * (N : ℝ) ≤ (r_H : ℝ) - (r : ℝ) := by linarith
      have hden1_pos : 0 < (θ - δ_rank - α) * (N : ℝ) := by
        have : 0 < θ - δ_rank - α := by linarith
        positivity
      calc (r : ℝ) / ((r_H : ℝ) - (r : ℝ))
          ≤ (α * (N : ℝ)) / ((θ - δ_rank - α) * (N : ℝ)) :=
              div_le_div₀ (by positivity) hMrank hden1_pos hden_ge
        _ = α / (θ - δ_rank - α) := by field_simp [hNpos.ne']
    have hQ_le : Q ≤ ((b : ℝ) / Real.sqrt δ₁) * Real.sqrt (N : ℝ) := by
      have hsq_ge : Real.sqrt δ₁ * Real.sqrt (N : ℝ) ≤ Real.sqrt (max 1 (r : ℝ)) := by
        rw [← Real.sqrt_mul (le_of_lt hδ₁_pos)]
        exact Real.sqrt_le_sqrt (le_trans (le_of_lt hr_gt) (le_max_right _ _))
      have hnum_le : (b : ℝ) * (r_H : ℝ) ≤ (b : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
      calc Q = ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ ((b : ℝ) * (N : ℝ)) / (Real.sqrt δ₁ * Real.sqrt (N : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
        _ = ((b : ℝ) / Real.sqrt δ₁) * Real.sqrt (N : ℝ) := by
            have hN_div : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr hNpos).ne', Real.mul_self_sqrt (le_of_lt hNpos)]
            calc ((b : ℝ) * (N : ℝ)) / (Real.sqrt δ₁ * Real.sqrt (N : ℝ))
                = ((b : ℝ) / Real.sqrt δ₁) * ((N : ℝ) / Real.sqrt (N : ℝ)) := by ring
              _ = ((b : ℝ) / Real.sqrt δ₁) * Real.sqrt (N : ℝ) := by rw [hN_div]
    have hlogQ_le : Real.log Q ≤ Real.log ((b : ℝ) / Real.sqrt δ₁) + (1 / 2) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hQ_pos hQ_le
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hNpos).ne', Real.log_sqrt (le_of_lt hNpos)] at h1
      linarith
    have hden_pos : 0 < θ - δ_rank - α := by linarith
    have hr_nonneg : 0 ≤ (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) := by positivity
    by_cases hQ1 : Real.log Q ≤ 0
    · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr_nonneg hQ1
      have : 0 ≤ (E₀ + ε) * Real.log (N : ℝ) := by positivity
      linarith
    · have hlogQ_pos : 0 < Real.log Q := not_le.mp hQ1
      have hlogN_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog1]
      have hmul := mul_le_mul_of_nonneg_right hE_close hlogN_nonneg
      calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
          ≤ (α / (θ - δ_rank - α)) * (Real.log ((b : ℝ) / Real.sqrt δ₁) + (1 / 2) * Real.log (N : ℝ)) :=
              mul_le_mul hratio hlogQ_le (le_of_lt hlogQ_pos) (by positivity)
        _ = (α / (θ - δ_rank - α)) * Real.log ((b : ℝ) / Real.sqrt δ₁) +
            (α / (2 * (θ - δ_rank - α))) * Real.log (N : ℝ) := by
              field_simp [hden_pos.ne']
        _ ≤ (ε / 2) * Real.log (N : ℝ) + (E₀ + ε / 2) * Real.log (N : ℝ) := by
              linarith only [hlog_c, hmul]
        _ = (E₀ + ε) * Real.log (N : ℝ) := by ring

/-- **Shared Helper for Logarithmic-Corank Exponential Spectral Incompressibility**:
Given any family of integer matrices `H N : Matrix (Fin N) (Fin (J N)) ℤ` with entries in `[-B, B]`
whose rational corank satisfies `N - rank_ℚ(H N) ≤ (c₀ + δ) log_b N` for every `δ > 0`,
then for every `γ > c₀` and `ε > 0`, eventually every real matrix `M` of rank `≤ N - γ log_b N`
has `b ^ (-(1 / (2 * (γ - c₀)) + ε) * N) ≤ ‖(H N - M) u‖₂` for some unit vector `u`. -/
lemma exp_spectral_of_corank_log {J : ℕ → Type*} [∀ N, Fintype (J N)] [∀ N, DecidableEq (J N)]
    (H : ∀ N, Matrix (Fin N) (J N) ℤ) {b : ℕ} (hb : 2 ≤ b) {B : ℝ} (hB : 1 ≤ B)
    (hH_bound : ∀ N i j, |(H N i j : ℝ)| ≤ B)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hcorank : ∀ δ > 0, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - (((H N).map (Int.castRingHom ℚ)).rank : ℝ) ≤
        (c₀ + δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)))
    {γ ε : ℝ} (hγ : c₀ < γ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ M : Matrix (Fin N) (J N) ℝ,
        (M.rank : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) →
        ∃ u : J N → ℝ,
          (∑ j, (u j) ^ 2 = 1) ∧
          (b : ℝ) ^ (-(1 / (2 * (γ - c₀)) + ε) * (N : ℝ)) ≤
            Real.sqrt (∑ i : Fin N, (((H N).map (Int.castRingHom ℝ) - M).mulVec u i) ^ 2) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hγ_sub : 0 < γ - c₀ := sub_pos.mpr hγ
  set η₀ : ℝ := 1 / (2 * (γ - c₀))
  have hη₀_pos : 0 < η₀ := by positivity
  -- Choose `δ > 0` small enough that `1 / (2 * (γ - c₀ - δ)) ≤ η₀ + ε / 2`.
  let δ : ℝ := min ((γ - c₀) / 4) ((γ - c₀) ^ 2 * ε / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ (γ - c₀) / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ (γ - c₀) ^ 2 * ε / 2 := min_le_right _ _
  have hgap_pos : 0 < γ - c₀ - δ := by linarith
  have hη_close : 1 / (2 * (γ - c₀ - δ)) ≤ η₀ + ε / 2 := by
    have hdiff : 1 / (2 * (γ - c₀ - δ)) - 1 / (2 * (γ - c₀)) =
        δ / (2 * (γ - c₀ - δ) * (γ - c₀)) := by
      field_simp [hgap_pos.ne', hγ_sub.ne']; ring
    have hden_ge : (γ - c₀) ^ 2 ≤ 2 * (γ - c₀ - δ) * (γ - c₀) := by nlinarith
    have hbound : δ / (2 * (γ - c₀ - δ) * (γ - c₀)) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hdiff, hbound]
  have hcr := hcorank δ hδ_pos
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧
      1 < Real.log (N : ℝ) ∧
      (c₀ + δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)) ≤ (N : ℝ) / 4 ∧
      4 * Real.log (B * (N : ℝ)) ≤ (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) ∧
      Real.log (Real.sqrt 2 * B) / (γ - c₀ - δ) ≤ (ε / 2) * Real.log (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 1
    have h3 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / (N : ℝ) < Real.log (b : ℝ) / (4 * (c₀ + δ + 1)) :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    have h4 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / (N : ℝ) < ((η₀ + ε) * Real.log (b : ℝ)) / 8 :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    have h5 : ∀ᶠ N : ℕ in atTop, Real.log B ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop (Real.log B)
    have h6 : ∀ᶠ N : ℕ in atTop,
        (Real.log (Real.sqrt 2 * B) / (γ - c₀ - δ)) / (ε / 2) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    filter_upwards [h1, h2, h3, h4, h5, h6] with N hN1 hN2 hN3 hN4 hN5 hN6
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine ⟨hN1, hN2, ?_, ?_, ?_⟩
    · have h3' := (div_lt_iff₀ hNpos).mp hN3
      have h3'' : (c₀ + δ) * Real.log (N : ℝ) ≤ ((N : ℝ) / 4) * Real.log (b : ℝ) := by
        have hmul : (c₀ + δ) * (Real.log (b : ℝ) / (4 * (c₀ + δ + 1))) ≤ Real.log (b : ℝ) / 4 := by
          have : (c₀ + δ) / (c₀ + δ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (c₀ + δ) * (Real.log (b : ℝ) / (4 * (c₀ + δ + 1)))
              = ((c₀ + δ) / (c₀ + δ + 1)) * (Real.log (b : ℝ) / 4) := by
                have hc1 : (0 : ℝ) < c₀ + δ + 1 := by positivity
                field_simp [hc1.ne']
            _ ≤ 1 * (Real.log (b : ℝ) / 4) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = Real.log (b : ℝ) / 4 := one_mul _
        nlinarith [mul_lt_mul_of_pos_left h3' (by positivity : (0 : ℝ) < c₀ + δ)]
      have h3''' := (div_le_iff₀ hlogb_pos).mpr h3''
      linarith [show (c₀ + δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)) =
        ((c₀ + δ) * Real.log (N : ℝ)) / Real.log (b : ℝ) by ring]
    · have h4' := (div_lt_iff₀ hNpos).mp hN4
      rw [Real.log_mul (by positivity) hNpos.ne']
      nlinarith
    · have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hN6
      linarith
  filter_upwards [hcr, hbig] with N hcrN ⟨hN2, hlog1, hcr_small, hsmall_r, hconst_r⟩
  intro M hMrank
  set r_H : ℕ := ((H N).map (Int.castRingHom ℚ)).rank
  set r : ℕ := M.rank
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrH_le_N : (r_H : ℝ) ≤ (N : ℝ) := by
    have : r_H ≤ N := by
      simpa [r_H] using Matrix.rank_le_card_height ((H N).map (Int.castRingHom ℚ))
    exact_mod_cast this
  have hrH_ge : (N : ℝ) - (c₀ + δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)) ≤ (r_H : ℝ) := by
    linarith
  have hrH_ge_34 : (3 / 4 : ℝ) * (N : ℝ) ≤ (r_H : ℝ) := by linarith
  have hrH_pos : 1 ≤ r_H := by
    have : (1 : ℝ) ≤ (r_H : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    exact_mod_cast this
  have hr_diff_ge : (γ - c₀ - δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)) ≤ (r_H : ℝ) - (r : ℝ) := by
    linarith
  have hr_diff_pos : 0 < (r_H : ℝ) - (r : ℝ) := by
    have : 0 < (γ - c₀ - δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)) := by positivity
    linarith
  have hr_lt : r < r_H := by
    have : (r : ℝ) < (r_H : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨u, hu_norm, hu_lb⟩ :=
    int_matrix_singular_value_lower_bound (H N) hB (hH_bound N) hrH_pos M hr_lt
  refine ⟨u, hu_norm, le_trans ?_ hu_lb⟩
  set Q : ℝ := (B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (r : ℝ) := le_max_left _ _
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast (by omega : 0 < r_H)
    positivity
  rw [Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos hQ_pos]
  apply Real.exp_le_exp.mpr
  suffices hlog_ineq : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤
      (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) by
    have h1 : Real.log (b : ℝ) * (-(η₀ + ε) * (N : ℝ)) = -((η₀ + ε) * (N : ℝ) * Real.log (b : ℝ)) := by ring
    have h2 : Real.log Q * (-(r : ℝ) / ((r_H : ℝ) - (r : ℝ))) =
        -(((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q) := by ring
    rw [h1, h2]
    linarith
  by_cases hr_half : (r : ℝ) ≤ (N : ℝ) / 2
  · -- Case 1: `r ≤ N / 2`
    have hden_ge : (N : ℝ) / 4 ≤ (r_H : ℝ) - (r : ℝ) := by linarith
    have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ hr_diff_pos]
      linarith
    have hQ_le : Q ≤ B * (N : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (max 1 (r : ℝ)) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max 1 (r : ℝ)) := Real.sqrt_le_sqrt hmax_ge1
      calc Q = (B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ (B * (r_H : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq1
        _ = B * (r_H : ℝ) := div_one _
        _ ≤ B * (N : ℝ) := mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
    have hlogQ_le : Real.log Q ≤ Real.log (B * (N : ℝ)) := Real.log_le_log hQ_pos hQ_le
    by_cases hQ1 : Real.log Q ≤ 0
    · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ1
      have : 0 ≤ (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) := by positivity
      linarith
    · calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
          ≤ 2 * Real.log (B * (N : ℝ)) :=
              mul_le_mul hratio hlogQ_le (le_of_lt (not_le.mp hQ1)) (by positivity)
        _ ≤ 4 * Real.log (B * (N : ℝ)) := by
              have : 0 ≤ Real.log (B * (N : ℝ)) := le_trans (le_of_lt (not_le.mp hQ1)) hlogQ_le
              linarith
        _ ≤ (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) := hsmall_r
  · -- Case 2: `N / 2 < r ≤ N - γ log_b N`
    have hr_gt : (N : ℝ) / 2 < (r : ℝ) := not_le.mp hr_half
    have hQ_le : Q ≤ (Real.sqrt 2 * B) * Real.sqrt (N : ℝ) := by
      have hsq_ge : Real.sqrt (N : ℝ) / Real.sqrt 2 ≤ Real.sqrt (max 1 (r : ℝ)) := by
        rw [← Real.sqrt_div (le_of_lt hNpos) 2]
        exact Real.sqrt_le_sqrt (le_trans (le_of_lt hr_gt) (le_max_right _ _))
      have hnum_le : B * (r_H : ℝ) ≤ B * (N : ℝ) := mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
      calc Q = (B * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ (B * (N : ℝ)) / (Real.sqrt (N : ℝ) / Real.sqrt 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
        _ = (Real.sqrt 2 * B) * Real.sqrt (N : ℝ) := by
            have hN_div : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr hNpos).ne', Real.mul_self_sqrt (le_of_lt hNpos)]
            calc (B * (N : ℝ)) / (Real.sqrt (N : ℝ) / Real.sqrt 2)
                = (Real.sqrt 2 * B) * ((N : ℝ) / Real.sqrt (N : ℝ)) := by
                  field_simp [(Real.sqrt_pos.mpr hNpos).ne',
                    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
              _ = (Real.sqrt 2 * B) * Real.sqrt (N : ℝ) := by rw [hN_div]
    have hlogQ_le : Real.log Q ≤ Real.log (Real.sqrt 2 * B) + (1 / 2) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hQ_pos hQ_le
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hNpos).ne', Real.log_sqrt (le_of_lt hNpos)] at h1
      linarith
    have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤
        (N : ℝ) / ((γ - c₀ - δ) * (Real.log (N : ℝ) / Real.log (b : ℝ))) := by
      have hr_le_N : (r : ℝ) ≤ (N : ℝ) := le_trans (le_of_lt (by exact_mod_cast hr_lt)) hrH_le_N
      exact div_le_div₀ (by positivity) hr_le_N (by positivity) hr_diff_ge
    by_cases hQ1 : Real.log Q ≤ 0
    · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ1
      have : 0 ≤ (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) := by positivity
      linarith
    · have hlogQ_pos : 0 < Real.log Q := not_le.mp hQ1
      have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
      calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
          ≤ ((N : ℝ) / ((γ - c₀ - δ) * (Real.log (N : ℝ) / Real.log (b : ℝ)))) *
              (Real.log (Real.sqrt 2 * B) + (1 / 2) * Real.log (N : ℝ)) :=
              mul_le_mul hratio hlogQ_le (le_of_lt hlogQ_pos) (by positivity)
        _ = (N : ℝ) * Real.log (b : ℝ) *
              (Real.log (Real.sqrt 2 * B) / ((γ - c₀ - δ) * Real.log (N : ℝ)) +
               1 / (2 * (γ - c₀ - δ))) := by
              field_simp [hgap_pos.ne', hlogN_pos.ne', hlogb_pos.ne']
        _ ≤ (N : ℝ) * Real.log (b : ℝ) * (ε / 2 + (η₀ + ε / 2)) := by
              have hterm1 : Real.log (Real.sqrt 2 * B) / ((γ - c₀ - δ) * Real.log (N : ℝ)) ≤ ε / 2 := by
                rw [show Real.log (Real.sqrt 2 * B) / ((γ - c₀ - δ) * Real.log (N : ℝ)) =
                    (Real.log (Real.sqrt 2 * B) / (γ - c₀ - δ)) / Real.log (N : ℝ) by
                    field_simp [hgap_pos.ne', hlogN_pos.ne']]
                exact (div_le_iff₀ hlogN_pos).mpr hconst_r
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (η₀ + ε) * (N : ℝ) * Real.log (b : ℝ) := by ring

/-- **Sharp Theorem 4 (Supercritical Exponential Spectral Incompressibility Up to Exact Corank)**:
For `d > μ ≥ 2`, base `b ≥ 2`, EVERY `γ > μ / (d - μ)` (tightening the previous `3 μ / (d - μ)`
threshold by a factor of `3` to match the exact algebraic corank!), and EVERY `ε > 0`, eventually
for all `N` and every real matrix `M` of rank `≤ N - γ * log_b N`,
  `b ^ (-(1 / (2 * (γ - μ / (d - μ))) + ε) * N) ≤ ‖(H_{N, (d - 1)(N - 1) + 1}(ξ, b) - M) u‖₂`. -/
theorem higher_order_hankel_sharp_exp_spectral_incompressibility {d b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) (hd : μ < (d : ℝ))
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ)
    {γ ε : ℝ} (hγ : μ / ((d : ℝ) - μ) < γ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Fin ((d - 1) * (N - 1) + 1)) ℝ,
        (M.rank : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) →
        ∃ u : Fin ((d - 1) * (N - 1) + 1) → ℝ,
          (∑ j, (u j) ^ 2 = 1) ∧
          (b : ℝ) ^ (-(1 / (2 * (γ - μ / ((d : ℝ) - μ))) + ε) * (N : ℝ)) ≤
            Real.sqrt (∑ i : Fin N,
              (((hankelMatrixInt a N ((d - 1) * (N - 1) + 1)).map (Int.castRingHom ℝ) - M).mulVec u i) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  refine exp_spectral_of_corank_log
    (fun N => hankelMatrixInt a N ((d - 1) * (N - 1) + 1)) hb hB1 ?_ (by positivity) ?_ hγ hε
  · intro N i j
    have hlt := hexp.1 (i.val + j.val)
    have hnn : (0 : ℝ) ≤ (a (i.val + j.val) : ℝ) := Nat.cast_nonneg _
    have hle : (a (i.val + j.val) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hlt
    simpa [hankelMatrixInt, abs_of_nonneg hnn] using hle
  · intro δ hδ
    have hcr := hankel_tensor_unfolding_corank_logarithmic hb hμ hd hexp hbound hδ
    filter_upwards [hcr, eventually_ge_atTop 1] with N hN hN1
    rw [hankel_tensor_unfolding_rank_eq d a N hN1] at hN
    rw [hankelMatrixInt_map_rat]
    exact hN

/-- **Joint-Hankel Exponential Spectral Incompressibility (Unconditional for Simultaneous Tuples)**:
For any `d`-tuple `(ξ₁, ..., ξ_d)` with simultaneous approximation bound `0 < λ < 1`
(e.g., unconditionally `(∛2, ∛4)` or `(√2, √3)` via Schmidt's Subspace Theorem), every base
`b ≥ 2`, every `γ > (1 + λ) / (1 - λ)`, and every `ε > 0`, eventually for all `N` and every
real matrix `M : Matrix (Fin N) (Fin d × Fin N) ℝ` of rank `≤ N - γ * log_b N`,
  `b ^ (-(1 / (2 * (γ - (1 + λ) / (1 - λ))) + ε) * N) ≤ ‖(H_N(ξ₁,...,ξ_d; b) - M) u‖₂`. -/
theorem joint_hankel_exp_spectral_incompressibility {d b : ℕ} (hb : 2 ≤ b)
    {ξ : Fin d → ℝ} {lam_exp : ℝ} (hlam0 : 0 < lam_exp) (hlam1 : lam_exp < 1)
    {a : Fin d → ℕ → ℕ} (hexp : ∀ t, IsBaseExpansion b (ξ t) (a t))
    (hsim : HasSimultaneousBound ξ lam_exp)
    {γ ε : ℝ} (hγ : (1 + lam_exp) / (1 - lam_exp) < γ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Fin d × Fin N) ℝ,
        (M.rank : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) →
        ∃ u : Fin d × Fin N → ℝ,
          (∑ j, (u j) ^ 2 = 1) ∧
          (b : ℝ) ^ (-(1 / (2 * (γ - (1 + lam_exp) / (1 - lam_exp))) + ε) * (N : ℝ)) ≤
            Real.sqrt (∑ i : Fin N,
              (((jointHankelMatrixInt a N).map (Int.castRingHom ℝ) - M).mulVec u i) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  refine exp_spectral_of_corank_log (fun N => jointHankelMatrixInt a N) hb hB1 ?_
    (by exact div_nonneg (by linarith) (by linarith)) ?_ hγ hε
  · intro N i j
    have hlt := (hexp j.1).1 (i.val + j.2.val)
    have hnn : (0 : ℝ) ≤ (a j.1 (i.val + j.2.val) : ℝ) := Nat.cast_nonneg _
    have hle : (a j.1 (i.val + j.2.val) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hlt
    simpa [jointHankelMatrixInt, abs_of_nonneg hnn] using hle
  · intro δ hδ
    have hcr := joint_hankel_corank_logarithmic hb hlam0 hlam1 hexp hsim hδ
    filter_upwards [hcr] with N hN
    rw [jointHankelMatrixInt_map_rat]
    exact hN

/-- **Sub-Exponential Spectral Incompressibility for Badly Approximable Numbers**:
If `ξ` is badly approximable (`HasIrrationalityBound ξ 2`, e.g. `√2, φ`), then there exists
`C > 0` such that for every `C' > C` and `ε > 0`, eventually for all `N` and every real
`N × N` matrix `M` of rank `≤ N - C' √(N log N)`, there exists a unit vector `u` with
  `exp(-(1 / (2 * (C' - C)) + ε) * √(N log N)) ≤ ‖(H_N(ξ, b) - M) u‖₂`. -/
theorem badly_approximable_subexp_spectral_incompressibility {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ}
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbad : HasIrrationalityBound ξ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C' ε : ℝ}, C < C' → 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        ∀ M : Matrix (Fin N) (Fin N) ℝ,
          (M.rank : ℝ) ≤ (N : ℝ) - C' * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
          ∃ u : Fin N → ℝ,
            (∑ j, (u j) ^ 2 = 1) ∧
            Real.exp (-(1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ≤
              Real.sqrt (∑ i : Fin N,
                (((hankelMatrixInt a N N).map (Int.castRingHom ℝ) - M).mulVec u i) ^ 2) := by
  obtain ⟨C, hC_pos, hdef⟩ := hankel_rank_badly_approximable_defect hb hexp hbad
  refine ⟨C, hC_pos, ?_⟩
  intro C' ε hCC' hε
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hgap : 0 < C' - C := sub_pos.mpr hCC'
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧
      1 < Real.log (N : ℝ) ∧
      C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) / 4 ∧
      4 * Real.log ((b : ℝ) * (N : ℝ)) ≤
        (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ∧
      Real.log (Real.sqrt 2 * (b : ℝ)) / (C' - C) ≤ ε * Real.log (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) := hlog_tend.eventually_gt_atTop 1
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < (1 / (4 * C)) ^ 2 :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    have h4 : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / (N : ℝ) < ((1 / (2 * (C' - C)) + ε) / 8) ^ 2 :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    have h5 : ∀ᶠ N : ℕ in atTop, Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop (Real.log (b : ℝ))
    have h6 : ∀ᶠ N : ℕ in atTop,
        (Real.log (Real.sqrt 2 * (b : ℝ)) / (C' - C)) / ε ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    filter_upwards [h1, h2, h3, h4, h5, h6] with N hN1 hN2 hN3 hN4 hN5 hN6
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine ⟨hN1, hN2, ?_, ?_, ?_⟩
    · have h3' := (div_lt_iff₀ hNpos).mp hN3
      have hsq : (N : ℝ) * Real.log (N : ℝ) ≤ ((N : ℝ) / (4 * C)) ^ 2 := by
        have : (N : ℝ) * Real.log (N : ℝ) < (N : ℝ) * ((1 / (4 * C)) ^ 2 * (N : ℝ)) :=
          mul_lt_mul_of_pos_left h3' hNpos
        have hrhs : (N : ℝ) * ((1 / (4 * C)) ^ 2 * (N : ℝ)) = ((N : ℝ) / (4 * C)) ^ 2 := by ring
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have := mul_le_mul_of_nonneg_left hrt (le_of_lt hC_pos)
      calc C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
          ≤ C * ((N : ℝ) / (4 * C)) := this
        _ = (N : ℝ) / 4 := by field_simp [hC_pos.ne']
    · have h4' := (div_lt_iff₀ hNpos).mp hN4
      set K : ℝ := 1 / (2 * (C' - C)) + ε
      have hK_pos : 0 < K := by positivity
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ ((K / 8) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ))]
        have : Real.log (N : ℝ) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) * ((K / 8) ^ 2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt h4') (by linarith)
        linarith [show Real.log (N : ℝ) * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 2 by ring,
                  show Real.log (N : ℝ) * ((K / 8) ^ 2 * (N : ℝ)) =
                    (K / 8) ^ 2 * ((N : ℝ) * Real.log (N : ℝ)) by ring]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by positivity)] at hrt
      rw [Real.log_mul (by positivity) hNpos.ne']
      nlinarith
    · have := (div_le_iff₀ hε).mp hN6
      linarith
  filter_upwards [hdef, hbig] with N hdefN ⟨hN2, hlog1, hC_small, hsmall_r, hconst_r⟩
  intro M hMrank
  set H := hankelMatrixInt a N N
  have hH_rank_eq : (H.map (Int.castRingHom ℚ)).rank = (squareHankel a N).rank := by
    rw [hankelMatrixInt_map_rat]; rfl
  set r_H : ℕ := (H.map (Int.castRingHom ℚ)).rank
  set r : ℕ := M.rank
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hS_pos : 0 < Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by positivity
  have hrH_le_N : (r_H : ℝ) ≤ (N : ℝ) := by
    have : r_H ≤ N := by
      simpa [r_H] using Matrix.rank_le_card_height (H.map (Int.castRingHom ℚ))
    exact_mod_cast this
  have hrH_ge : (N : ℝ) - C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (r_H : ℝ) := by
    rw [hH_rank_eq]; linarith
  have hrH_pos : 1 ≤ r_H := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have : (1 : ℝ) ≤ (r_H : ℝ) := by linarith
    exact_mod_cast this
  have hr_diff_ge : (C' - C) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (r_H : ℝ) - (r : ℝ) := by
    linarith
  have hr_diff_pos : 0 < (r_H : ℝ) - (r : ℝ) := by
    have : 0 < (C' - C) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by positivity
    linarith
  have hr_lt : r < r_H := by
    have : (r : ℝ) < (r_H : ℝ) := by linarith
    exact_mod_cast this
  have hH_bound : ∀ i j, |(H i j : ℝ)| ≤ (b : ℝ) := by
    intro i j
    have hlt := hexp.1 (i.val + j.val)
    have hnn : (0 : ℝ) ≤ (a (i.val + j.val) : ℝ) := Nat.cast_nonneg _
    have hle : (a (i.val + j.val) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hlt
    simpa [H, hankelMatrixInt, abs_of_nonneg hnn] using hle
  obtain ⟨u, hu_norm, hu_lb⟩ :=
    int_matrix_singular_value_lower_bound H hB1 hH_bound hrH_pos M hr_lt
  refine ⟨u, hu_norm, le_trans ?_ hu_lb⟩
  set Q : ℝ := ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ))
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (r : ℝ) := le_max_left _ _
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast (by omega : 0 < r_H)
    positivity
  rw [Real.rpow_def_of_pos hQ_pos]
  apply Real.exp_le_exp.mpr
  suffices hlog_ineq : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤
      (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) by
    have h2 : Real.log Q * (-(r : ℝ) / ((r_H : ℝ) - (r : ℝ))) =
        -(((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q) := by ring
    rw [h2]
    linarith
  by_cases hr_half : (r : ℝ) ≤ (N : ℝ) / 2
  · have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ hr_diff_pos]; linarith
    have hQ_le : Q ≤ (b : ℝ) * (N : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (max 1 (r : ℝ)) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max 1 (r : ℝ)) := Real.sqrt_le_sqrt hmax_ge1
      calc Q = ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ ((b : ℝ) * (r_H : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq1
        _ = (b : ℝ) * (r_H : ℝ) := div_one _
        _ ≤ (b : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
    have hlogQ_le : Real.log Q ≤ Real.log ((b : ℝ) * (N : ℝ)) := Real.log_le_log hQ_pos hQ_le
    by_cases hQ1 : Real.log Q ≤ 0
    · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ1
      have : 0 ≤ (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by positivity
      linarith
    · calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
          ≤ 2 * Real.log ((b : ℝ) * (N : ℝ)) :=
              mul_le_mul hratio hlogQ_le (le_of_lt (not_le.mp hQ1)) (by positivity)
        _ ≤ 4 * Real.log ((b : ℝ) * (N : ℝ)) := by
              have : 0 ≤ Real.log ((b : ℝ) * (N : ℝ)) := le_trans (le_of_lt (not_le.mp hQ1)) hlogQ_le
              linarith
        _ ≤ (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := hsmall_r
  · have hr_gt : (N : ℝ) / 2 < (r : ℝ) := not_le.mp hr_half
    have hQ_le : Q ≤ (Real.sqrt 2 * (b : ℝ)) * Real.sqrt (N : ℝ) := by
      have hsq_ge : Real.sqrt (N : ℝ) / Real.sqrt 2 ≤ Real.sqrt (max 1 (r : ℝ)) := by
        rw [← Real.sqrt_div (le_of_lt hNpos) 2]
        exact Real.sqrt_le_sqrt (le_trans (le_of_lt hr_gt) (le_max_right _ _))
      have hnum_le : (b : ℝ) * (r_H : ℝ) ≤ (b : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hrH_le_N (by positivity)
      calc Q = ((b : ℝ) * (r_H : ℝ)) / Real.sqrt (max 1 (r : ℝ)) := rfl
        _ ≤ ((b : ℝ) * (N : ℝ)) / (Real.sqrt (N : ℝ) / Real.sqrt 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
        _ = (Real.sqrt 2 * (b : ℝ)) * Real.sqrt (N : ℝ) := by
            have hN_div : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr hNpos).ne', Real.mul_self_sqrt (le_of_lt hNpos)]
            calc ((b : ℝ) * (N : ℝ)) / (Real.sqrt (N : ℝ) / Real.sqrt 2)
                = (Real.sqrt 2 * (b : ℝ)) * ((N : ℝ) / Real.sqrt (N : ℝ)) := by
                  field_simp [(Real.sqrt_pos.mpr hNpos).ne',
                    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
              _ = (Real.sqrt 2 * (b : ℝ)) * Real.sqrt (N : ℝ) := by rw [hN_div]
    have hlogQ_le : Real.log Q ≤ Real.log (Real.sqrt 2 * (b : ℝ)) + (1 / 2) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hQ_pos hQ_le
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hNpos).ne', Real.log_sqrt (le_of_lt hNpos)] at h1
      linarith
    have hratio : (r : ℝ) / ((r_H : ℝ) - (r : ℝ)) ≤
        (N : ℝ) / ((C' - C) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) := by
      have hr_le_N : (r : ℝ) ≤ (N : ℝ) := le_trans (le_of_lt (by exact_mod_cast hr_lt)) hrH_le_N
      exact div_le_div₀ (by positivity) hr_le_N (by positivity) hr_diff_ge
    by_cases hQ1 : Real.log Q ≤ 0
    · have : ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ1
      have : 0 ≤ (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by positivity
      linarith
    · have hlogQ_pos : 0 < Real.log Q := not_le.mp hQ1
      have hS_sq : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) =
          (N : ℝ) * Real.log (N : ℝ) := Real.mul_self_sqrt (by positivity)
      calc ((r : ℝ) / ((r_H : ℝ) - (r : ℝ))) * Real.log Q
          ≤ ((N : ℝ) / ((C' - C) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))) *
              (Real.log (Real.sqrt 2 * (b : ℝ)) + (1 / 2) * Real.log (N : ℝ)) :=
              mul_le_mul hratio hlogQ_le (le_of_lt hlogQ_pos) (by positivity)
        _ = (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ)) *
              (Real.log (Real.sqrt 2 * (b : ℝ)) / (C' - C) + (1 / (2 * (C' - C))) * Real.log (N : ℝ)) := by
              have hN_rew : (N : ℝ) / Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) =
                  Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
                rw [div_eq_div_iff hS_pos.ne' hlogN_pos.ne', hS_sq]
              calc ((N : ℝ) / ((C' - C) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))) *
                    (Real.log (Real.sqrt 2 * (b : ℝ)) + (1 / 2) * Real.log (N : ℝ))
                  = ((N : ℝ) / Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) *
                    (Real.log (Real.sqrt 2 * (b : ℝ)) / (C' - C) + (1 / (2 * (C' - C))) * Real.log (N : ℝ)) := by
                    field_simp [hgap.ne', hS_pos.ne']
                _ = (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ)) *
                    (Real.log (Real.sqrt 2 * (b : ℝ)) / (C' - C) + (1 / (2 * (C' - C))) * Real.log (N : ℝ)) := by
                    rw [hN_rew]
        _ ≤ (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ)) *
              (ε * Real.log (N : ℝ) + (1 / (2 * (C' - C))) * Real.log (N : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 / (2 * (C' - C)) + ε) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
              field_simp [hlogN_pos.ne', hgap.ne']; ring

/-! ### Section 3: Exact Function-Field Transference & Sharp Hankel-Determinant Gaps -/

/-- Formal digit power series `f_{a}(X) = ∑_{n=0}^∞ a_n X^n ∈ ℚ[[X]]`
(corresponding to the formal Laurent series `F_{ξ,b}(T⁻¹) = T⁻¹ f_a(T⁻¹) ∈ ℚ((T⁻¹))`). -/
def digitPowerSeries (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ)

/-- **Exact Archimedean-to-Function-Field Transference (`μ_{ℚ((T⁻¹))}(F_{ξ,b}) ≤ μ_ℝ(ξ)`)**:
If `ξ` has irrationality bound `μ ≥ 2` and base-`b` digits `a`, then for every `ε > 0`,
eventually for all `q` and all polynomials `P, Q ∈ ℚ[X]` with `deg Q ≤ q`, `Q(0) ≠ 0`,
`deg P < q` such that `Q(X) f_a(X) - P(X) ≡ 0 (mod X^M)` (equivalently, the formal Laurent
approximant `P_0(T) / Q_0(T)` of degree `≤ q` satisfies `F_{ξ,b}(T⁻¹) - P_0(T)/Q_0(T) = O(T^{-(M+1)})`),
we have `M ≤ (μ + ε) * q`. -/
theorem formal_rational_approx_degree_bound {b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (q : ℕ), q₀ ≤ q →
      ∀ (P Q : Polynomial ℚ),
        Q.natDegree ≤ q → Q.coeff 0 ≠ 0 → P.natDegree < q →
        ∀ M : ℕ,
          (∀ n < M, (PowerSeries.coeff n) (Q.toPowerSeries * digitPowerSeries a - P.toPowerSeries) = 0) →
          (M : ℝ) ≤ (μ + ε) * (q : ℝ) := by
  have hμ_pos : 0 < μ := by linarith
  have hμε_pos : 0 < μ + ε := by linarith
  set ε' : ℝ := 2 / μ - 2 / (μ + ε)
  have hε'_pos : 0 < ε' := by
    have hdiff : 2 / μ - 2 / (μ + ε) = 2 * ε / (μ * (μ + ε)) := by
      field_simp [hμ_pos.ne', hμε_pos.ne']; ring
    rw [show ε' = 2 / μ - 2 / (μ + ε) from rfl, hdiff]
    positivity
  have hrank := hankel_rank_sharp_lower_bound hb hμ hexp hbound hε'_pos
  rw [Filter.eventually_atTop] at hrank
  obtain ⟨N₀, hN₀⟩ := hrank
  refine ⟨N₀ + 1, ?_⟩
  intro q hq P Q hQdeg hQ0 hPdeg M happrox
  set N : ℕ := (M + 1) / 2
  have hM_le_2N : M ≤ 2 * N := by omega
  have h2N1_le_M : 2 * N - 1 ≤ M := by omega
  by_cases hN_small : N < N₀
  · have h1 : (M : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * N₀)
    have h2 : (N₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q)
    nlinarith
  · have hN_ge : N₀ ≤ N := not_lt.mp hN_small
    -- Extract the rational linear recurrence of order `q` on `0 ≤ n < 2 * N - 1` from `Q * f_a ≡ P (mod X^M)`.
    let c : Fin q → ℚ := fun i => -(Q.coeff (q - i.val)) / Q.coeff 0
    have hrec : ∀ j, q + j < 2 * N - 1 →
        (a (q + j) : ℚ) = ∑ i : Fin q, c i * (a (i.val + j) : ℚ) := by
      intro j hj
      have hqj_lt_M : q + j < M := lt_of_lt_of_le hj h2N1_le_M
      have h0 := happrox (q + j) hqj_lt_M
      rw [map_sub, PowerSeries.coeff_mul] at h0
      have hP0 : (PowerSeries.coeff (q + j)) P.toPowerSeries = 0 := by
        rw [Polynomial.coeff_coe]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hP0, sub_zero] at h0
      have hanti : ∑ p ∈ Finset.antidiagonal (q + j),
          (PowerSeries.coeff p.1) Q.toPowerSeries * (PowerSeries.coeff p.2) (digitPowerSeries a) =
          ∑ k ∈ Finset.range (q + 1), Q.coeff k * (a (q + j - k) : ℚ) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l =>
          (PowerSeries.coeff k) Q.toPowerSeries * (PowerSeries.coeff l) (digitPowerSeries a)) (q + j)]
        simp only [Polynomial.coeff_coe, digitPowerSeries, PowerSeries.coeff_mk]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : q + 1 ≤ (q + j).succ)) ?_
        intro k hk hnot
        have hk_gt : q < k := by
          rw [Finset.mem_range] at hnot; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [hanti] at h0
      -- Separate `k = 0` from `k = 1, ..., q` and reindex `k = q - i`.
      rw [Finset.sum_range_succ'] at h0
      simp only [Nat.sub_zero] at h0
      have hsum_reindex : ∑ k ∈ Finset.range q, Q.coeff (k + 1) * (a (q + j - (k + 1)) : ℚ) =
          ∑ i : Fin q, Q.coeff (q - i.val) * (a (i.val + j) : ℚ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => Q.coeff (k + 1) * (a (q + j - (k + 1)) : ℚ)) q]
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun k => ?_
        have h1 : (Fin.revPerm k).val = q - (k.val + 1) := Fin.val_rev k
        have h2 : q - (Fin.revPerm k).val = k.val + 1 := by omega
        have h3 : (Fin.revPerm k).val + j = q + j - (k.val + 1) := by omega
        rw [h2, h3]
      rw [hsum_reindex] at h0
      have hsolve : Q.coeff 0 * (a (q + j) : ℚ) =
          -(∑ i : Fin q, Q.coeff (q - i.val) * (a (i.val + j) : ℚ)) := by
        linear_combination h0
      have hdiv : (a (q + j) : ℚ) =
          (-(∑ i : Fin q, Q.coeff (q - i.val) * (a (i.val + j) : ℚ))) / Q.coeff 0 :=
        eq_div_of_mul_eq hQ0 (by rw [mul_comm]; exact hsolve)
      rw [hdiv, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]
      ring
    have hrank_le_q : (squareHankel a N).rank ≤ q :=
      linear_recurrence_order_ge_hankel_rank a N q c hrec
    have hrank_ge := hN₀ N hN_ge
    have hslope_eq : 2 / μ - ε' = 2 / (μ + ε) := by simp only [ε']; ring
    rw [hslope_eq] at hrank_ge
    have hq_ge : (2 / (μ + ε)) * (N : ℝ) ≤ (q : ℝ) :=
      le_trans hrank_ge (by exact_mod_cast hrank_le_q)
    have h2N_le : 2 * (N : ℝ) ≤ (μ + ε) * (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hq_ge (le_of_lt hμε_pos)
      have hrew : (μ + ε) * (2 / (μ + ε) * (N : ℝ)) = 2 * (N : ℝ) := by
        field_simp [hμε_pos.ne']
      linarith
    have hM_real : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hM_le_2N
    linarith

/-- **Hankel-Determinant Block-Jump Recurrence Lemma**:
If `det H_{D₁}(a) ≠ 0` and `det H_n(a) = 0` for all `D₁ < n < D₂`, then the unique order-`D₁`
rational linear recurrence matching the first `2 * D₁` entries of `a` automatically persists
throughout `0 ≤ s < D₂ - 1` (i.e. `a(D₁ + s) = ∑_{r < D₁} c_r a(r + s)` for all `s < D₂ - 1`). -/
theorem hankel_det_zero_gap_recurrence (a : ℕ → ℕ) {D₁ D₂ : ℕ} (hD1_pos : 1 ≤ D₁) (hD12 : D₁ < D₂)
    (hdet1 : (squareHankel a D₁).det ≠ 0)
    (hdet_zero : ∀ n, D₁ < n → n < D₂ → (squareHankel a n).det = 0) :
    ∃ c : Fin D₁ → ℚ, ∀ s < D₂ - 1,
      (a (D₁ + s) : ℚ) = ∑ r : Fin D₁, c r * (a (r.val + s) : ℚ) := by
  classical
  set H₁ := squareHankel a D₁
  have hunit1 : IsUnit H₁.det := isUnit_iff_ne_zero.mpr hdet1
  -- Solve `H₁.mulVec c = (a_{D₁ + j})_{j < D₁}` (using symmetry of `H₁`).
  let rhs : Fin D₁ → ℚ := fun j => (a (D₁ + j.val) : ℚ)
  let c : Fin D₁ → ℚ := H₁⁻¹.mulVec rhs
  have hc_init : ∀ j : Fin D₁, ∑ r : Fin D₁, c r * (a (r.val + j.val) : ℚ) = (a (D₁ + j.val) : ℚ) := by
    intro j
    have hmul : H₁.mulVec c = rhs := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H₁ hunit1, Matrix.one_mulVec]
    have hj := congrFun hmul j
    simp only [Matrix.mulVec, dotProduct, H₁, squareHankel, hankelMatrix, Matrix.of_apply, rhs] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.add_comm r.val j.val, mul_comm]
  refine ⟨c, ?_⟩
  let e : ℕ → ℚ := fun s => (a (D₁ + s) : ℚ) - ∑ r : Fin D₁, c r * (a (r.val + s) : ℚ)
  have he_init : ∀ s < D₁, e s = 0 := by
    intro s hs
    simp only [e, hc_init ⟨s, hs⟩, sub_self]
  by_contra hnot
  push Not at hnot
  have hex : ∃ s : ℕ, e s ≠ 0 := by
    obtain ⟨s, _, hs⟩ := hnot
    exact ⟨s, sub_ne_zero.mpr hs⟩
  let j₀ : ℕ := Nat.find hex
  have hj0_ne : e j₀ ≠ 0 := Nat.find_spec hex
  have hj0_min : ∀ s < j₀, e s = 0 := fun s hs => by
    by_contra hne
    exact Nat.find_min hex hs hne
  have hj0_lt : j₀ < D₂ - 1 := by
    obtain ⟨s, hs_lt, hs_ne⟩ := hnot
    exact lt_of_le_of_lt (Nat.find_min' hex (sub_ne_zero.mpr hs_ne)) hs_lt
  have hD1_le_j0 : D₁ ≤ j₀ := by
    by_contra hlt
    exact hj0_ne (he_init j₀ (not_le.mp hlt))
  set ℓ : ℕ := j₀ - D₁
  have hj0_eq : j₀ = D₁ + ℓ := by omega
  set n : ℕ := D₁ + ℓ + 1
  have hn_gt : D₁ < n := by omega
  have hn_lt : n < D₂ := by omega
  -- Show `(squareHankel a n).mulVec v = 0 → v = 0`, contradicting `det H_n = 0`.
  have hHn_inj : ∀ v : Fin n → ℚ, (squareHankel a n).mulVec v = 0 → v = 0 := by
    intro v hv
    have hv_eq : ∀ i : Fin n, ∑ k : Fin n, (a (i.val + k.val) : ℚ) * v k = 0 := fun i => by
      have hi := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, squareHankel, hankelMatrix] using hi
    -- Backward induction: `v (D₁ + ℓ - t) = 0` for all `t ≤ ℓ`.
    have hv_tail : ∀ t ≤ ℓ, v ⟨D₁ + ℓ - t, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        -- Form row `(D₁ + t)` minus `∑_{r < D₁} c_r * row (r + t)`.
        have hcomb : ∑ k : Fin n, e (t + k.val) * v k = 0 := by
          have h1 := hv_eq ⟨D₁ + t, by omega⟩
          have h2 : ∑ r : Fin D₁, c r * (∑ k : Fin n, (a (r.val + t + k.val) : ℚ) * v k) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hv_eq ⟨r.val + t, by omega⟩, mul_zero]
          have h3 : ∑ k : Fin n, e (t + k.val) * v k =
              (∑ k : Fin n, (a (D₁ + t + k.val) : ℚ) * v k) -
              ∑ r : Fin D₁, c r * (∑ k : Fin n, (a (r.val + t + k.val) : ℚ) * v k) := by
            simp only [e, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
              rw [Nat.add_assoc]; ring
          rw [h3, h1, h2, sub_zero]
        -- Every term except `k = ⟨D₁ + ℓ - t, _⟩` vanishes!
        let k₀ : Fin n := ⟨D₁ + ℓ - t, by omega⟩
        have hsingle : e (t + k₀.val) * v k₀ = 0 := by
          rw [← hcomb]
          symm
          refine Finset.sum_eq_single k₀ ?_ (by simp)
          intro k _ hkne
          have hkval_ne : k.val ≠ D₁ + ℓ - t := fun h => hkne (Fin.ext h)
          rcases lt_or_gt_of_ne hkval_ne with hlt | hgt
          · have htk_lt : t + k.val < j₀ := by omega
            rw [hj0_min (t + k.val) htk_lt, zero_mul]
          · have hk_lt_n : k.val < n := k.isLt
            set t' : ℕ := D₁ + ℓ - k.val
            have ht'_lt : t' < t := by omega
            have ht'_le : t' ≤ ℓ := by omega
            have hk_eq : k = ⟨D₁ + ℓ - t', by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk_eq, ih t' ht'_lt ht'_le, mul_zero]
        have htk0 : t + k₀.val = j₀ := by simp only [k₀]; omega
        rw [htk0] at hsingle
        exact (mul_eq_zero.mp hsingle).resolve_left hj0_ne
    have hv_ge : ∀ k : Fin n, D₁ ≤ k.val → v k = 0 := by
      intro k hk
      have hk_lt_n : k.val < n := k.isLt
      set t : ℕ := D₁ + ℓ - k.val
      have ht_le : t ≤ ℓ := by omega
      have hk_eq : k = ⟨D₁ + ℓ - t, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_eq]
      exact hv_tail t ht_le
    -- Now the first `D₁` coordinates satisfy `H₁.mulVec v_head = 0`, so `v_head = 0`.
    let v_head : Fin D₁ → ℚ := fun k => v ⟨k.val, by omega⟩
    have hv_head_zero : H₁.mulVec v_head = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, H₁, squareHankel, hankelMatrix, Matrix.of_apply,
        Pi.zero_apply, v_head]
      have hi := hv_eq ⟨i.val, by omega⟩
      rw [← hi]
      let emb : Fin D₁ → Fin n := fun k => ⟨k.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h =>
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      calc ∑ k : Fin D₁, (a (i.val + k.val) : ℚ) * v (emb k)
          = ∑ k ∈ Finset.univ.image emb, (a (i.val + k.val) : ℚ) * v k :=
              (Finset.sum_image (f := fun k : Fin n => (a (i.val + k.val) : ℚ) * v k)
                (fun k₁ _ k₂ _ h => hemb_inj h)).symm
        _ = ∑ k : Fin n, (a (i.val + k.val) : ℚ) * v k := by
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              have hge : D₁ ≤ k.val := by
                by_contra hlt
                exact hk (Finset.mem_image.mpr ⟨⟨k.val, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              rw [hv_ge k hge, mul_zero]
    have hv_head_eq0 : v_head = 0 := by
      have h1 := congrArg (H₁⁻¹.mulVec) hv_head_zero
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H₁ hunit1, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    ext k
    by_cases hk : k.val < D₁
    · exact congrFun hv_head_eq0 ⟨k.val, hk⟩
    · exact hv_ge k (not_lt.mp hk)
  -- Injectivity of `mulVec` implies `det H_n ≠ 0`, contradiction!
  have hinj_fun : Function.Injective (squareHankel a n).mulVec := by
    intro v₁ v₂ hEq
    have hsub : (squareHankel a n).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    exact sub_eq_zero.mp (hHn_inj (v₁ - v₂) hsub)
  have hcol_indep : LinearIndependent ℚ (squareHankel a n).col :=
    Matrix.mulVec_injective_iff.mp hinj_fun
  have hrow_t_indep : LinearIndependent ℚ (squareHankel a n).transpose.row := by
    simpa [Matrix.row_transpose] using hcol_indep
  have hdet_t_ne : (squareHankel a n).transpose.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrow_t_indep)).ne_zero
  rw [Matrix.det_transpose] at hdet_t_ne
  exact hdet_t_ne (hdet_zero n hn_gt hn_lt)

/-- **Sharp Hankel-Determinant / Padé-Block Gap Bound (Height-Free Converse to BHWY 2016)**:
For every irrational `ξ` with irrationality bound `μ ≥ 2`, base `b ≥ 2`, and `ε > 0`, eventually
for all `D₁` and every `D₂ > D₁` such that `det H_{D₁}(ξ, b) ≠ 0` and `det H_n(ξ, b) = 0` for
all `D₁ < n < D₂`, we have `D₂ ≤ (μ - 1 + ε) * D₁`. -/
theorem hankel_det_gap_bound {b : ℕ} (hb : 2 ≤ b) {ξ μ : ℝ} (hμ : 2 ≤ μ)
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbound : HasIrrationalityBound ξ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D₁ : ℕ in atTop, ∀ D₂ : ℕ, D₁ < D₂ →
      (squareHankel a D₁).det ≠ 0 →
      (∀ n, D₁ < n → n < D₂ → (squareHankel a n).det = 0) →
      (D₂ : ℝ) ≤ (μ - 1 + ε) * (D₁ : ℝ) := by
  have hμ_pos : 0 < μ := by linarith
  have hμε_pos : 0 < μ + ε / 2 := by linarith
  set ε' : ℝ := 2 / μ - 2 / (μ + ε / 2)
  have hε'_pos : 0 < ε' := by
    have hdiff : 2 / μ - 2 / (μ + ε / 2) = ε / (μ * (μ + ε / 2)) := by
      field_simp [hμ_pos.ne', hμε_pos.ne']; ring
    rw [show ε' = 2 / μ - 2 / (μ + ε / 2) from rfl, hdiff]; positivity
  have hrank := hankel_rank_sharp_lower_bound hb hμ hexp hbound hε'_pos
  rw [Filter.eventually_atTop] at hrank
  obtain ⟨N₀, hN₀⟩ := hrank
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (max (max 1 N₀) D₀)] with D₁ hD1
  intro D₂ hD12 hdet1 hdet0
  have hD1_pos : 1 ≤ D₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD1
  have hD1_ge_D0 : D₀ ≤ D₁ := le_trans (le_max_right _ _) hD1
  have h1_le_eps : (1 : ℝ) ≤ (ε / 2) * (D₁ : ℝ) := by
    have hD1_gt : 2 / ε < (D₁ : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast hD1_ge_D0)
    have h1 := (div_lt_iff₀ hε).mp hD1_gt
    linarith
  obtain ⟨c, hrec⟩ := hankel_det_zero_gap_recurrence a hD1_pos hD12 hdet1 hdet0
  set N : ℕ := (D₁ + D₂) / 2
  have hN_ge_N0 : N₀ ≤ N := by
    have : N₀ ≤ D₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD1
    omega
  have hrank_le : (squareHankel a N).rank ≤ D₁ := by
    refine linear_recurrence_order_ge_hankel_rank a N D₁ c fun j hj => ?_
    exact hrec j (by omega)
  have hrank_ge := hN₀ N hN_ge_N0
  have hslope_eq : 2 / μ - ε' = 2 / (μ + ε / 2) := by simp only [ε']; ring
  rw [hslope_eq] at hrank_ge
  have h1 : (2 / (μ + ε / 2)) * (N : ℝ) ≤ (D₁ : ℝ) :=
    le_trans hrank_ge (by exact_mod_cast hrank_le)
  have h2N_le : 2 * (N : ℝ) ≤ (μ + ε / 2) * (D₁ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hμε_pos)
    have hrew : (μ + ε / 2) * (2 / (μ + ε / 2) * (N : ℝ)) = 2 * (N : ℝ) := by field_simp [hμε_pos.ne']
    linarith
  have hsum_le : (D₁ : ℝ) + (D₂ : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    exact_mod_cast (by omega : D₁ + D₂ ≤ 2 * N + 1)
  linarith [h2N_le, hsum_le, h1_le_eps]

/-- **Sharp Hankel-Determinant Gap Bound for Badly Approximable Numbers**:
If `ξ` is badly approximable (`HasIrrationalityBound ξ 2`, e.g. `√2, φ`), then consecutive
nonzero Hankel determinants `D₁ < D₂` satisfy `D₂ - D₁ ≤ C * √(D₁ * log D₁)`. -/
theorem hankel_det_gap_badly_approximable {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ}
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbad : HasIrrationalityBound ξ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D₁ : ℕ in atTop, ∀ D₂ : ℕ, D₁ < D₂ →
      (squareHankel a D₁).det ≠ 0 →
      (∀ n, D₁ < n → n < D₂ → (squareHankel a n).det = 0) →
      (D₂ : ℝ) - (D₁ : ℝ) ≤ C * Real.sqrt ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hdef⟩ := hankel_rank_badly_approximable_defect hb hexp hbad
  have hgap := hankel_det_gap_bound hb (le_refl 2) hexp hbad (ε := 1) zero_lt_one
  rw [Filter.eventually_atTop] at hdef
  obtain ⟨N₀, hN₀⟩ := hdef
  refine ⟨4 * C₀ + 2, by positivity, ?_⟩
  filter_upwards [hgap, eventually_ge_atTop (max 4 N₀)] with D₁ hgap1 hD1
  intro D₂ hD12 hdet1 hdet0
  have hD1_ge4 : 4 ≤ D₁ := le_trans (le_max_left _ _) hD1
  have hD1_ge_N0 : N₀ ≤ D₁ := le_trans (le_max_right _ _) hD1
  have hD2_le : (D₂ : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have := hgap1 D₂ hD12 hdet1 hdet0
    linarith
  obtain ⟨c, hrec⟩ := hankel_det_zero_gap_recurrence a (by omega) hD12 hdet1 hdet0
  set N : ℕ := (D₁ + D₂) / 2
  have hN_ge_N0 : N₀ ≤ N := by omega
  have hN_le_2D1 : (N : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have h1 : (N : ℝ) ≤ ((D₁ : ℝ) + (D₂ : ℝ)) / 2 := by
      have : 2 * N ≤ D₁ + D₂ := by omega
      have : 2 * (N : ℝ) ≤ (D₁ : ℝ) + (D₂ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hrank_le : (squareHankel a N).rank ≤ D₁ := by
    refine linear_recurrence_order_ge_hankel_rank a N D₁ c fun j hj => ?_
    exact hrec j (by omega)
  have hdefN := hN₀ N hN_ge_N0
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  have hlogD1_ge1 : 1 ≤ Real.log (D₁ : ℝ) := by
    have h4 : (4 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_ge4
    have he : Real.exp 1 ≤ (D₁ : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlog2_le : Real.log 2 ≤ Real.log (D₁ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ D₁))
  have hNlog_le : (N : ℝ) * Real.log (N : ℝ) ≤ 4 * ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (D₁ : ℝ) := by
      have h1 := Real.log_le_log hNpos hN_le_2D1
      rw [Real.log_mul (by norm_num) hD1_pos.ne'] at h1
      linarith
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc (N : ℝ) * Real.log (N : ℝ)
        ≤ (2 * (D₁ : ℝ)) * (2 * Real.log (D₁ : ℝ)) :=
          mul_le_mul hN_le_2D1 hlogN_le hlogN_nn (by positivity)
      _ = 4 * ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by ring
  have hsqrtN_le : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ 2 * Real.sqrt ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by
    calc Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
        ≤ Real.sqrt (4 * ((D₁ : ℝ) * Real.log (D₁ : ℝ))) := Real.sqrt_le_sqrt hNlog_le
      _ = Real.sqrt 4 * Real.sqrt ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by
            rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  have hS_ge1 : 1 ≤ Real.sqrt ((D₁ : ℝ) * Real.log (D₁ : ℝ)) := by
    have hD1_ge1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₁)
    have : (1 : ℝ) ≤ (D₁ : ℝ) * Real.log (D₁ : ℝ) := by nlinarith
    have h := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_one] at h
  have hsum_le : (D₁ : ℝ) + (D₂ : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    exact_mod_cast (by omega : D₁ + D₂ ≤ 2 * N + 1)
  have hN_sub_D1 : (N : ℝ) - (D₁ : ℝ) ≤ C₀ * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    have : ((squareHankel a N).rank : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hrank_le
    linarith
  nlinarith

/-! ### Section 4: Linear State-Space Model / Unary WFA Incompressibility -/

/-- Output sequence `y_n = cᵀ A^n x₀` of a real linear state-space system (unary WFA)
of state dimension `r`. -/
def ldsOutput {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (x₀ c : Fin r → ℝ) (n : ℕ) : ℝ :=
  c ⬝ᵥ ((A ^ n).mulVec x₀)

/-- `N × J` Hankel matrix generated by a real linear state-space system `(A, x₀, c)`. -/
def ldsHankel {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (x₀ c : Fin r → ℝ) (N J : ℕ) :
    Matrix (Fin N) (Fin J) ℝ :=
  Matrix.of fun i j => ldsOutput A x₀ c (i.val + j.val)

/-- **Ho–Kalman Rank Bound**: Any `N × J` Hankel matrix produced by a real linear state-space
system (unary WFA) of state dimension `r` has real rank at most `r`. -/
theorem lds_hankel_rank_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (x₀ c : Fin r → ℝ)
    (N J : ℕ) :
    (ldsHankel A x₀ c N J).rank ≤ r := by
  let O : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i k => ((A ^ i.val).transpose.mulVec c) k
  let C : Matrix (Fin r) (Fin J) ℝ := Matrix.of fun k j => ((A ^ j.val).mulVec x₀) k
  have hfact : ldsHankel A x₀ c N J = O * C := by
    ext i j
    simp only [ldsHankel, ldsOutput, O, C, Matrix.of_apply, Matrix.mul_apply, pow_add]
    change c ⬝ᵥ ((A ^ i.val * A ^ j.val).mulVec x₀) =
      ((A ^ i.val).transpose.mulVec c) ⬝ᵥ ((A ^ j.val).mulVec x₀)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hfact]
  calc (O * C).rank ≤ O.rank := Matrix.rank_mul_le_left O C
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width O
    _ = r := Fintype.card_fin r

/-- **Uniform-Error Linear State-Space Model / Unary WFA Incompressibility (Subcritical)**:
For every `d ≥ 2`, base `b ≥ 2`, irrational `ξ` with `HasIrrationalityBound ξ μ` (`μ ≥ 2`),
every `0 < α < min(1, d / μ)`, and `ε > 0`, eventually for all `N`, **no** real linear
state-space system (unary WFA) `(A, x₀, c)` of state dimension `r ≤ α * N` can approximate
the first `d * N - d + 1` base-`b` digits of `ξ` within uniform error
`N ^ (-(α / (2 * (min 1 (d / μ) - α)) + 1 + ε))`. -/
theorem lds_digit_approx_incompressibility {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a)
    (hbound : HasIrrationalityBound ξ μ)
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < min 1 ((d : ℝ) / μ)) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (r : ℕ), (r : ℝ) ≤ α * (N : ℝ) →
      ∀ (A : Matrix (Fin r) (Fin r) ℝ) (x₀ c : Fin r → ℝ),
        ∃ n < d * N - d + 1,
          (N : ℝ) ^ (-(α / (2 * (min 1 ((d : ℝ) / μ) - α)) + 1 + ε)) ≤
            |(a n : ℝ) - ldsOutput A x₀ c n| := by
  have hspec := hankel_sharp_spectral_incompressibility hd hb hμ hexp hbound hα0 hα (ε := ε / 2) (by linarith)
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ Real.log (d : ℝ) ≤ ε * Real.log (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (d : ℝ) / ε ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    filter_upwards [h1, h2] with N hN1 hN2
    exact ⟨hN1, by linarith [(div_le_iff₀ hε).mp hN2]⟩
  filter_upwards [hspec, hbig] with N hspecN ⟨hN2, hlogd⟩
  intro r hr A x₀ c
  set J₀ : ℕ := (d - 1) * (N - 1) + 1
  set M := ldsHankel A x₀ c N J₀
  have hMrank : (M.rank : ℝ) ≤ α * (N : ℝ) :=
    le_trans (by exact_mod_cast lds_hankel_rank_le A x₀ c N J₀) hr
  obtain ⟨u, hu_norm, hu_lb⟩ := hspecN M hMrank
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin J₀) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, j, hij⟩ := exists_entry_ge_of_l2_lower_bound
    ((hankelMatrixInt a N J₀).map (Int.castRingHom ℝ) - M) u hu_norm hu_lb
  refine ⟨i.val + j.val, ?_, ?_⟩
  · have hi : i.val < N := i.isLt
    have hj : j.val < J₀ := j.isLt
    have hEq : (N - 1) + (d - 1) * (N - 1) + 1 = d * N - d + 1 := by
      have h1 : d * (N - 1) = d * N - d := by simpa using Nat.mul_sub_left_distrib d N 1
      have h2 : (N - 1) + (d - 1) * (N - 1) = d * (N - 1) := by
        conv_rhs => rw [show d = 1 + (d - 1) by omega]
        ring
      omega
    omega
  · have hEij : |((hankelMatrixInt a N J₀).map (Int.castRingHom ℝ) - M) i j| =
        |(a (i.val + j.val) : ℝ) - ldsOutput A x₀ c (i.val + j.val)| := by
      simp [hankelMatrixInt, M, ldsHankel]
    rw [← hEij]
    refine le_trans ?_ hij
    set E₀ : ℝ := α / (2 * (min 1 ((d : ℝ) / μ) - α))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hJ0_le : (J₀ : ℝ) ≤ (d : ℝ) * (N : ℝ) := by
      have : J₀ ≤ d * N := by
        have h1 : (d - 1) * (N - 1) ≤ (d - 1) * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
        have h2 : (d - 1) * N + N = d * N := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega]; ring
        omega
      exact_mod_cast this
    have hcard_le : Real.sqrt ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin J₀) : ℝ)) ≤
        Real.sqrt (d : ℝ) * (N : ℝ) := by
      simp only [Fintype.card_fin]
      calc Real.sqrt ((N : ℝ) * (J₀ : ℝ))
          ≤ Real.sqrt ((N : ℝ) * ((d : ℝ) * (N : ℝ))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ0_le (le_of_lt hNpos))
        _ = Real.sqrt ((d : ℝ) * (N : ℝ) ^ 2) := by congr 1; ring
        _ = Real.sqrt (d : ℝ) * (N : ℝ) := by
              rw [Real.sqrt_mul (le_of_lt hdpos), Real.sqrt_sq (le_of_lt hNpos)]
    have hden_pos : 0 < Real.sqrt ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin J₀) : ℝ)) := by
      simp only [Fintype.card_fin]; positivity
    have hdiv_ge : (N : ℝ) ^ (-(E₀ + ε / 2)) / (Real.sqrt (d : ℝ) * (N : ℝ)) ≤
        (N : ℝ) ^ (-(E₀ + ε / 2)) /
          Real.sqrt ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin J₀) : ℝ)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hNpos) _) hden_pos hcard_le
    refine le_trans ?_ hdiv_ge
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (d : ℝ) * (N : ℝ))]
    have hsqrtd : Real.sqrt (d : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdpos, Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      linarith
    calc (N : ℝ) ^ (-(E₀ + 1 + ε)) * (Real.sqrt (d : ℝ) * (N : ℝ))
        ≤ (N : ℝ) ^ (-(E₀ + 1 + ε)) * ((N : ℝ) ^ (ε / 2) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtd (le_of_lt hNpos))
              (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = (N : ℝ) ^ (-(E₀ + 1 + ε)) * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; ring
      _ = (N : ℝ) ^ (-(E₀ + ε / 2)) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; ring

/-- **Uniform-Error Linear State-Space Model / Unary WFA Incompressibility (Supercritical)**:
When `d > μ ≥ 2`, for every `γ > μ / (d - μ)` and `ε > 0`, eventually for all `N`, **no** real
linear state-space system (unary WFA) `(A, x₀, c)` of state dimension `r ≤ N - γ * log_b N`
can approximate the first `d * N - d + 1` base-`b` digits of `ξ` within uniform error
`b ^ (-(1 / (2 * (γ - μ / (d - μ))) + ε) * N)`. -/
theorem lds_digit_exp_incompressibility {d b : ℕ} (hb : 2 ≤ b)
    {ξ μ : ℝ} (hμ : 2 ≤ μ) (hd : μ < (d : ℝ))
    {a : ℕ → ℕ} (hexp : IsBaseExpansion b ξ a) (hbound : HasIrrationalityBound ξ μ)
    {γ ε : ℝ} (hγ : μ / ((d : ℝ) - μ) < γ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (r : ℕ), (r : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) →
      ∀ (A : Matrix (Fin r) (Fin r) ℝ) (x₀ c : Fin r → ℝ),
        ∃ n < d * N - d + 1,
          (b : ℝ) ^ (-(1 / (2 * (γ - μ / ((d : ℝ) - μ))) + ε) * (N : ℝ)) ≤
            |(a n : ℝ) - ldsOutput A x₀ c n| := by
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := lt_of_le_of_lt hμ hd
    have : 2 < d := by exact_mod_cast this
    omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hspec := higher_order_hankel_sharp_exp_spectral_incompressibility hb hμ hd hexp hbound hγ
    (ε := ε / 2) (by linarith)
  have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def, pow_one, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ Real.log (Real.sqrt (d : ℝ) * (N : ℝ)) ≤ (ε / 2) * (N : ℝ) * Real.log (b : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (Real.sqrt (d : ℝ)) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < ((ε / 2) * Real.log (b : ℝ)) / 2 :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine ⟨hN1, ?_⟩
    rw [Real.log_mul (by positivity) hNpos.ne']
    have h3' := (div_lt_iff₀ hNpos).mp hN3
    linarith
  filter_upwards [hspec, hbig] with N hspecN ⟨hN2, hlog_dn⟩
  intro r hr A x₀ c
  set J₀ : ℕ := (d - 1) * (N - 1) + 1
  set M := ldsHankel A x₀ c N J₀
  have hMrank : (M.rank : ℝ) ≤ (N : ℝ) - γ * (Real.log (N : ℝ) / Real.log (b : ℝ)) :=
    le_trans (by exact_mod_cast lds_hankel_rank_le A x₀ c N J₀) hr
  obtain ⟨u, hu_norm, hu_lb⟩ := hspecN M hMrank
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin J₀) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, j, hij⟩ := exists_entry_ge_of_l2_lower_bound
    ((hankelMatrixInt a N J₀).map (Int.castRingHom ℝ) - M) u hu_norm hu_lb
  refine ⟨i.val + j.val, ?_, ?_⟩
  · have hi : i.val < N := i.isLt
    have hj : j.val < J₀ := j.isLt
    have hEq : (N - 1) + (d - 1) * (N - 1) + 1 = d * N - d + 1 := by
      have h1 : d * (N - 1) = d * N - d := by simpa using Nat.mul_sub_left_distrib d N 1
      have h2 : (N - 1) + (d - 1) * (N - 1) = d * (N - 1) := by
        conv_rhs => rw [show d = 1 + (d - 1) by omega]
        ring
      omega
    omega
  · have hEij : |((hankelMatrixInt a N J₀).map (Int.castRingHom ℝ) - M) i j| =
        |(a (i.val + j.val) : ℝ) - ldsOutput A x₀ c (i.val + j.val)| := by
      simp [hankelMatrixInt, M, ldsHankel]
    rw [← hEij]
    refine le_trans ?_ hij
    set η₀ : ℝ := 1 / (2 * (γ - μ / ((d : ℝ) - μ)))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hJ0_le : (J₀ : ℝ) ≤ (d : ℝ) * (N : ℝ) := by
      have : J₀ ≤ d * N := by
        have h1 : (d - 1) * (N - 1) ≤ (d - 1) * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
        have h2 : (d - 1) * N + N = d * N := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega]; ring
        omega
      exact_mod_cast this
    have hcard_le : Real.sqrt ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin J₀) : ℝ)) ≤
        Real.sqrt (d : ℝ) * (N : ℝ) := by
      simp only [Fintype.card_fin]
      calc Real.sqrt ((N : ℝ) * (J₀ : ℝ))
          ≤ Real.sqrt ((N : ℝ) * ((d : ℝ) * (N : ℝ))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ0_le (le_of_lt hNpos))
        _ = Real.sqrt ((d : ℝ) * (N : ℝ) ^ 2) := by congr 1; ring
        _ = Real.sqrt (d : ℝ) * (N : ℝ) := by
              rw [Real.sqrt_mul (le_of_lt hdpos), Real.sqrt_sq (le_of_lt hNpos)]
    have hden_pos : 0 < Real.sqrt ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin J₀) : ℝ)) := by
      simp only [Fintype.card_fin]; positivity
    have hdiv_ge := div_le_div_of_nonneg_left
      (Real.rpow_nonneg (le_of_lt hbpos) (-(η₀ + ε / 2) * (N : ℝ))) hden_pos hcard_le
    refine le_trans ?_ hdiv_ge
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (d : ℝ) * (N : ℝ))]
    have hdn_le : Real.sqrt (d : ℝ) * (N : ℝ) ≤ (b : ℝ) ^ ((ε / 2) * (N : ℝ)) := by
      rw [Real.rpow_def_of_pos hbpos]
      have h1 := Real.exp_le_exp.mpr hlog_dn
      rwa [Real.exp_log (by positivity), mul_comm ((ε / 2) * (N : ℝ)) (Real.log (b : ℝ))] at h1
    calc (b : ℝ) ^ (-(η₀ + ε) * (N : ℝ)) * (Real.sqrt (d : ℝ) * (N : ℝ))
        ≤ (b : ℝ) ^ (-(η₀ + ε) * (N : ℝ)) * (b : ℝ) ^ ((ε / 2) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hdn_le (Real.rpow_nonneg (le_of_lt hbpos) _)
      _ = (b : ℝ) ^ (-(η₀ + ε / 2) * (N : ℝ)) := by
            rw [← Real.rpow_add hbpos]; congr 1; ring

/-! ### Section 5: Unconditional Liouville & Conditional Alpöge `EffectiveRidout` Rank Rates -/

/-- Unconditional explicit Liouville irrationality bound (`HasIrrationalityBound α d`) for every
real algebraic irrational `α` of degree `d ≥ 2`. -/
theorem liouville_hasIrrationalityBound {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d)
    (hd : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0) :
    HasIrrationalityBound α (d : ℝ) := by
  set M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
  have hM_ge1 : 1 ≤ M_L := by
    have hcn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 ≤ coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d := by positivity
    linarith
  refine ⟨1 / M_L, by positivity, ?_⟩
  intro q hq P
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases hclose : |α - (P : ℝ) / (q : ℝ)| ≤ 1
  · have hliouv := liouville_lower_bound hdeg hd hirr hroot (x := P) (y := (q : ℤ))
      (by exact_mod_cast hq) (by simpa using hclose)
    have hpow : (q : ℝ) ^ (-(d : ℝ)) = 1 / (q : ℝ) ^ d := by
      rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast, one_div]
    rw [hpow]
    calc 1 / M_L * (1 / (q : ℝ) ^ d) = 1 / (M_L * (q : ℝ) ^ d) := by ring
      _ ≤ |α - (P : ℝ) / (q : ℝ)| := by simpa [M_L] using hliouv
  · have hgt1 : 1 < |α - (P : ℝ) / (q : ℝ)| := not_le.mp hclose
    have h1 : 1 / M_L ≤ 1 := (div_le_one (by linarith)).mpr hM_ge1
    have h2 : (q : ℝ) ^ (-(d : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hq_ge1)
    have h3 : 1 / M_L * (q : ℝ) ^ (-(d : ℝ)) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt hq_pos) _) (by positivity)
    linarith

/-- **Conditional Explicit Irrationality Bound from Alpöge's `RidoutWith C`** (no axioms;
`hR : RidoutWith C` is passed explicitly as a hypothesis):
Taking `S = ∅` and combining with Liouville for small denominators yields an explicit constant
`c_eff > 0` for `|α - P / q| ≥ c_eff * q ^ (-(2 + 1 / (t + 1)))`. -/
theorem effective_irrationality_bound_of_ridout {C : ℕ → ℕ → ℕ} (hR : RidoutWith C)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d)
    (hd : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0) (t : ℕ) :
    let M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
    let H_f : ℝ := 1 + Real.log (coefficientNorm f)
    let c_eff : ℝ := min (min |α| 1) (1 / (M_L * Real.exp ((d : ℝ) * (C d t : ℝ) * max 0 H_f)))
    0 < c_eff ∧ ∀ (q : ℕ), 0 < q → ∀ (P : ℤ),
      c_eff * (q : ℝ) ^ (-(2 + 1 / ((t : ℝ) + 1))) ≤ |α - (P : ℝ) / (q : ℝ)| := by
  intro M_L H_f c_eff
  have hα_ne : α ≠ 0 := by
    intro h0
    have hev : (f.map (Int.castRingHom ℚ)).eval (0 : ℚ) = 0 := by
      have h1 : Polynomial.aeval (0 : ℝ) f = 0 := h0 ▸ hroot
      have h2 : (((f.map (Int.castRingHom ℚ)).eval (0 : ℚ) : ℚ) : ℝ) = Polynomial.aeval (0 : ℝ) f := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact_mod_cast (h2.trans h1)
    exact irreducible_no_rat_root hdeg hd hirr 0 hev
  have hM_ge1 : 1 ≤ M_L := by
    have hcn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 ≤ coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d := by positivity
    linarith
  have hc_pos : 0 < c_eff := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
    positivity
  refine ⟨hc_pos, ?_⟩
  intro q hq P
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set μ : ℝ := 2 + 1 / ((t : ℝ) + 1)
  have hμ_pos : 0 < μ := by positivity
  have hq_neg_le1 : (q : ℝ) ^ (-μ) ≤ 1 := by
    rw [Real.rpow_neg (le_of_lt hq_pos)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq_ge1 (le_of_lt hμ_pos))
  by_cases hP0 : P = 0
  · subst hP0
    simp only [Int.cast_zero, zero_div, sub_zero]
    have hc_le_α : c_eff ≤ |α| := le_trans (min_le_left _ _) (min_le_left _ _)
    calc c_eff * (q : ℝ) ^ (-μ) ≤ c_eff * 1 :=
          mul_le_mul_of_nonneg_left hq_neg_le1 (le_of_lt hc_pos)
      _ = c_eff := mul_one _
      _ ≤ |α| := hc_le_α
  · -- Reduce `P / q` to lowest terms `x' / y'` via `Rat`.
    let r : ℚ := (P : ℚ) / (q : ℚ)
    let x' : ℤ := r.num
    let y' : ℕ := r.den
    have hy'_pos : 0 < y' := r.den_pos
    have hy'_real_pos : (0 : ℝ) < (y' : ℝ) := Nat.cast_pos.mpr hy'_pos
    have hy'_le_q : y' ≤ q := by
      have hr_eq : r = Rat.divInt P (q : ℤ) := by simp [r, Rat.divInt_eq_div]
      have h1 : (y' : ℤ) ∣ (q : ℤ) := by
        simpa [y', hr_eq] using Rat.den_dvd P (q : ℤ)
      exact Nat.le_of_dvd hq (Int.ofNat_dvd.mp h1)
    have hfrac_eq : (P : ℝ) / (q : ℝ) = (x' : ℝ) / (y' : ℝ) := by
      have hq_eq : (r : ℝ) = (P : ℝ) / (q : ℝ) := by simp [r]
      rw [← hq_eq, Rat.cast_def]
    have hx'_ne : x' ≠ 0 := by
      intro h0
      have hr0 : r = 0 := Rat.num_eq_zero.mp h0
      have : (P : ℚ) = 0 := (div_eq_zero_iff.mp hr0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      exact hP0 (Int.cast_eq_zero.mp this)
    have hcop : IsCoprime x' (y' : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact r.reduced
    rw [hfrac_eq]
    by_cases hclose : |α - (x' : ℝ) / (y' : ℝ)| ≤ 1
    · by_cases hbig : (C d t : ℝ) * H_f ≤ Real.log (y' : ℝ)
      · have hrid := hR d t hd f hdeg hirr α hroot ∅ (by simp) x' (y' : ℤ) hx'_ne
          (by exact_mod_cast hy'_pos) hcop (by simpa [logSum, H_f] using hbig)
        simp only [Finset.prod_empty, mul_one, Int.cast_natCast] at hrid
        have hpow_le : (q : ℝ) ^ (-μ) ≤ (y' : ℝ) ^ (-μ) := by
          rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_neg (le_of_lt hy'_real_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hy'_real_pos μ)
            (Real.rpow_le_rpow (le_of_lt hy'_real_pos) (by exact_mod_cast hy'_le_q) (le_of_lt hμ_pos))
        have hc_le1 : c_eff ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hrew : (-2 : ℝ) - 1 / ((t : ℝ) + 1) = -μ := by simp only [μ]; ring
        rw [hrew] at hrid
        calc c_eff * (q : ℝ) ^ (-μ) ≤ 1 * (y' : ℝ) ^ (-μ) :=
              mul_le_mul hc_le1 hpow_le (Real.rpow_nonneg (le_of_lt hq_pos) _) zero_le_one
          _ = (y' : ℝ) ^ (-μ) := one_mul _
          _ ≤ |α - (x' : ℝ) / (y' : ℝ)| := le_of_lt hrid
      · have hsmall : Real.log (y' : ℝ) < (C d t : ℝ) * H_f := not_le.mp hbig
        have hy'_le_exp : (y' : ℝ) ≤ Real.exp ((C d t : ℝ) * max 0 H_f) := by
          have h1 : Real.log (y' : ℝ) ≤ (C d t : ℝ) * max 0 H_f :=
            le_trans (le_of_lt hsmall) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
          exact (Real.log_le_iff_le_exp hy'_real_pos).mp h1
        have hy'd_le : (y' : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (C d t : ℝ) * max 0 H_f) := by
          calc (y' : ℝ) ^ d ≤ (Real.exp ((C d t : ℝ) * max 0 H_f)) ^ d :=
                pow_le_pow_left₀ (le_of_lt hy'_real_pos) hy'_le_exp d
            _ = Real.exp ((d : ℝ) * ((C d t : ℝ) * max 0 H_f)) := (Real.exp_nat_mul _ d).symm
            _ = Real.exp ((d : ℝ) * (C d t : ℝ) * max 0 H_f) := by ring_nf
        have hliouv := liouville_lower_bound hdeg hd hirr hroot (x := x') (y := (y' : ℤ))
          (by exact_mod_cast hy'_pos) (by simpa using hclose)
        have hc_le : c_eff ≤ 1 / (M_L * (y' : ℝ) ^ d) := by
          calc c_eff ≤ 1 / (M_L * Real.exp ((d : ℝ) * (C d t : ℝ) * max 0 H_f)) := min_le_right _ _
            _ ≤ 1 / (M_L * (y' : ℝ) ^ d) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (mul_le_mul_of_nonneg_left hy'd_le (by linarith))
        calc c_eff * (q : ℝ) ^ (-μ) ≤ c_eff * 1 :=
              mul_le_mul_of_nonneg_left hq_neg_le1 (le_of_lt hc_pos)
          _ = c_eff := mul_one _
          _ ≤ 1 / (M_L * (y' : ℝ) ^ d) := hc_le
          _ ≤ |α - (x' : ℝ) / (y' : ℝ)| := by simpa [M_L] using hliouv
    · have hgt1 : 1 < |α - (x' : ℝ) / (y' : ℝ)| := not_le.mp hclose
      have hc_le1 : c_eff ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have h3 : c_eff * (q : ℝ) ^ (-μ) ≤ 1 * 1 :=
        mul_le_mul hc_le1 hq_neg_le1 (Real.rpow_nonneg (le_of_lt hq_pos) _) zero_le_one
      linarith

set_option maxHeartbeats 400000 in
/-- **Conditional Effective Sublinear Hankel-Rank Defect for Algebraic Irrationals**:
Under Alpöge's explicit `RidoutWith ridoutExplicit` (passed explicitly as a hypothesis — zero
axioms), every real algebraic irrational `α` of degree `d ≥ 2` and every base `b ≥ 2` satisfy
the quantitative effective rank-defect bound
  `N - rank_ℚ H_N(α, b) ≤ 12 * √(log (2 * d + 4)) * N / √(log (log (log N)))`
for eventually all `N` (improving unconditionally effective Liouville linear defect `(1 - 2/d) N`
and ineffective Roth `o(N)` simultaneously). -/
theorem effective_hankel_rank_defect_of_ridoutExplicit
    (hR : RidoutWith ridoutExplicit)
    {f : Polynomial ℤ} {d : ℕ} (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (hexp : IsBaseExpansion b α a) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) - ((squareHankel a N).rank : ℝ) ≤
        12 * Real.sqrt (Real.log (2 * (d : ℝ) + 4)) * (N : ℝ) /
          Real.sqrt (Real.log (Real.log (Real.log (N : ℝ)))) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  set B_log : ℝ := Real.log (2 * (d : ℝ) + 4)
  have hB_ge2 : 2 ≤ B_log := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have he2 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 ≤ 2.75 := by linarith only [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ ≤ 2.75 * 2.75 := by nlinarith only [he1, Real.exp_pos 1]
        _ ≤ 8 := by norm_num
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hlogB : 0 < B_log := by linarith
  set M_L : ℝ := coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d + 1
  set H_f : ℝ := 1 + Real.log (coefficientNorm f)
  have hM_ge1 : 1 ≤ M_L := by
    have hcn : 0 ≤ coefficientNorm f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 ≤ coefficientNorm f * (d : ℝ) * (|α| + 1) ^ d := by positivity
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have hev : (f.map (Int.castRingHom ℚ)).eval (0 : ℚ) = 0 := by
      have h1 : Polynomial.aeval (0 : ℝ) f = 0 := h0 ▸ hroot
      have h2 : (((f.map (Int.castRingHom ℚ)).eval (0 : ℚ) : ℚ) : ℝ) = Polynomial.aeval (0 : ℝ) f := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact_mod_cast (h2.trans h1)
    exact irreducible_no_rat_root hdeg hd hirr 0 hev
  have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
  set A_c : ℝ := ((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) / Real.log (b : ℝ) + 1
  have hAc_ge1 : 1 ≤ A_c := by
    have : 0 ≤ Real.log M_L := Real.log_nonneg hM_ge1
    have : 0 ≤ ((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) / Real.log (b : ℝ) := by
      positivity
    linarith
  -- For large `N`, `L3 = log log log N` is large enough that `t ≈ √(L3 / (35 * B_log))` makes
  -- `ridoutExplicit d t * A_c ≤ 0.05 * N / √L3` and `O(√(N log N)) ≤ 0.05 * N / √L3`.
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_tend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hlog3_tend : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog2_tend
  have hbig : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧
      max (max 4 (35 * B_log)) (35 * Real.log 2) < Real.log (Real.log (Real.log (N : ℝ))) ∧
      Real.log (b : ℝ) ≤ Real.log (N : ℝ) ∧
      2 * (Real.log (20 * A_c) + 1) ≤ Real.sqrt (Real.log (N : ℝ)) ∧
      4 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      (4 + 12 / Real.log (b : ℝ)) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤
        0.05 * Real.sqrt B_log * (N : ℝ) / Real.sqrt (Real.log (Real.log (Real.log (N : ℝ)))) ∧
      4 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) * Real.log (b : ℝ) / 4 := by
    have h1 : ∀ᶠ N : ℕ in atTop, 100 ≤ N := eventually_ge_atTop 100
    have h2 : ∀ᶠ N : ℕ in atTop,
        max (max 4 (35 * B_log)) (35 * Real.log 2) < Real.log (Real.log (Real.log (N : ℝ))) :=
      hlog3_tend.eventually_gt_atTop _
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    have h4 : ∀ᶠ N : ℕ in atTop, (2 * (Real.log (20 * A_c) + 1)) ^ 2 ≤ Real.log (N : ℝ) :=
      hlog_tend.eventually_ge_atTop _
    have h5 : ∀ᶠ N : ℕ in atTop, 16 ≤ Real.log (N : ℝ) := hlog_tend.eventually_ge_atTop 16
    have hlog2_div : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
      have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      simpa [Function.comp_def, one_mul, add_zero] using ht.comp tendsto_natCast_atTop_atTop
    have h6 : ∀ᶠ N : ℕ in atTop,
        (Real.log (N : ℝ)) ^ 2 / (N : ℝ) <
          (0.05 * Real.sqrt B_log / (4 + 12 / Real.log (b : ℝ))) ^ 2 :=
      (tendsto_order.mp hlog2_div).2 _ (by positivity)
    have h7 : ∀ᶠ N : ℕ in atTop,
        (Real.log (N : ℝ)) ^ 2 / (N : ℝ) < (Real.log (b : ℝ) / 16) ^ 2 :=
      (tendsto_order.mp hlog2_div).2 _ (by positivity)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with N hN1 hN2 hN3 hN4 hN5 hN6 hN7
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hL3_gt4 : 4 < Real.log (Real.log (Real.log (N : ℝ))) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN2
    have hL3_le_logN : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) := by
      have hlog2_pos : 0 < Real.log (Real.log (N : ℝ)) := by
        have : 1 < Real.log (N : ℝ) := by linarith
        exact Real.log_pos this
      have h1' := Real.log_le_sub_one_of_pos hlog2_pos
      have h2' := Real.log_le_sub_one_of_pos hlogN_pos
      linarith
    refine ⟨hN1, hN2, hN3, ?_, ?_, ?_, ?_⟩
    · have hrt := Real.sqrt_le_sqrt hN4
      exact le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at hrt)
    · have hrt := Real.sqrt_le_sqrt hN5
      rw [show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at hrt
      nlinarith [Real.mul_self_sqrt (le_of_lt hlogN_pos)]
    · have h6' := (div_lt_iff₀ hNpos).mp hN6
      set K : ℝ := 0.05 * Real.sqrt B_log / (4 + 12 / Real.log (b : ℝ))
      have hK_pos : 0 < K := by positivity
      have hprod_le : (N : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) ≤
          (K * (N : ℝ)) ^ 2 := by
        have h1' : (N : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) ≤
            (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have : Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) ≤ (Real.log (N : ℝ)) ^ 2 := by
            nlinarith
          nlinarith
        have h2' : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (K * (N : ℝ)) ^ 2 := by
          have : (Real.log (N : ℝ)) ^ 2 ≤ K ^ 2 * (N : ℝ) := le_of_lt h6'
          nlinarith
        linarith
      have hrt := Real.sqrt_le_sqrt hprod_le
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hrt
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hK_mul : (4 + 12 / Real.log (b : ℝ)) * K = 0.05 * Real.sqrt B_log := by
        simp only [K]; field_simp [(by positivity : (0 : ℝ) < 4 + 12 / Real.log (b : ℝ)).ne']
      calc (4 + 12 / Real.log (b : ℝ)) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
            Real.sqrt (Real.log (Real.log (Real.log (N : ℝ))))
          = (4 + 12 / Real.log (b : ℝ)) *
            (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
              Real.sqrt (Real.log (Real.log (Real.log (N : ℝ))))) := by ring
        _ ≤ (4 + 12 / Real.log (b : ℝ)) * (K * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = 0.05 * Real.sqrt B_log * (N : ℝ) := by rw [← mul_assoc, hK_mul]
    · have h7' := (div_lt_iff₀ hNpos).mp hN7
      have hsq : (N : ℝ) * Real.log (N : ℝ) ≤ ((N : ℝ) * Real.log (b : ℝ) / 16) ^ 2 := by
        have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
        have hle2 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have : (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * ((Real.log (b : ℝ) / 16) ^ 2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hle2 (le_of_lt h7')) (le_of_lt hNpos)
        linarith [show (N : ℝ) * ((Real.log (b : ℝ) / 16) ^ 2 * (N : ℝ)) =
          ((N : ℝ) * Real.log (b : ℝ) / 16) ^ 2 by ring]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      linarith
  filter_upwards [hbig] with N ⟨hN100, hL3_big, hlogb_le, hAc_small, hsqrt_logN, hS_small, hS_quarter⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set L3 : ℝ := Real.log (Real.log (Real.log (N : ℝ)))
  have hL3_gt4 : 4 < L3 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hL3_big
  have hL3_gt_35B : 35 * B_log < L3 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL3_big
  have hL3_gt_35l2 : 35 * Real.log 2 < L3 := lt_of_le_of_lt (le_max_right _ _) hL3_big
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos this
  have hlog2N_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have hsq := Real.mul_self_sqrt (le_of_lt hlogN_pos)
    have hrt_pos := Real.sqrt_pos.mpr hlogN_pos
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      nlinarith only [hsqrt_logN, hsq, hrt_pos]
    exact Real.log_pos hlogN_gt1
  -- Choose `t = ⌊√(L3 / (35 * B_log))⌋ - 1` exactly as in `EffectiveAlgebraicDigitRuns`.
  set S_val : ℝ := Real.sqrt (L3 / (35 * B_log))
  have hS_gt1 : 1 < S_val := by
    rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by positivity)]
    linarith only [hL3_gt_35B]
  set t : ℕ := Nat.floor S_val - 1
  have hfl_ge1 : 1 ≤ Nat.floor S_val :=
    (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (by exact_mod_cast hS_gt1.le)
  have ht1_eq : ((t : ℝ) + 1) = (Nat.floor S_val : ℝ) := by
    have : t + 1 = Nat.floor S_val := by omega
    exact_mod_cast this
  have ht1_le : (t : ℝ) + 1 ≤ S_val := by rw [ht1_eq]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have ht1_ge : S_val / 2 < (t : ℝ) + 1 := by
    rw [ht1_eq]
    have h1 := Nat.lt_floor_add_one S_val
    have h2 : (1 : ℝ) ≤ (Nat.floor S_val : ℝ) := by exact_mod_cast hfl_ge1
    linarith only [h1, h2]
  -- Bound `ridoutExplicit d t ≤ exp(√(log N))`.
  have hC_ub : (ridoutExplicit d t : ℝ) ≤ Real.exp (Real.sqrt (Real.log (N : ℝ))) := by
    have h1 : (ridoutExplicit d t : ℝ) ≤ Real.exp (Real.exp (Real.exp ((34 / 35) * L3))) := by
      refine le_trans (ridoutExplicit_triple_exp_bound hd t) ?_
      apply Real.exp_le_exp.mpr; apply Real.exp_le_exp.mpr; apply Real.exp_le_exp.mpr
      have hsq : ((t : ℝ) + 1) ^ 2 ≤ L3 / (35 * B_log) := by
        calc ((t : ℝ) + 1) ^ 2 ≤ S_val ^ 2 := by nlinarith only [ht1_le, Real.sqrt_nonneg (L3 / (35 * B_log))]
          _ = L3 / (35 * B_log) := Real.sq_sqrt (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 34 * B_log)
      have hrew : 34 * B_log * (L3 / (35 * B_log)) = (34 / 35) * L3 := by field_simp [hlogB.ne']
      linarith only [hmul, hrew]
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : Real.exp ((34 / 35) * L3) ≤ (1 / 2) * Real.exp L3 := by
      rw [show (34 / 35 : ℝ) * L3 = L3 - (1 / 35) * L3 by ring, Real.exp_sub]
      have hexp_ge2 : 2 ≤ Real.exp ((1 / 35) * L3) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        linarith only [hL3_gt_35l2]
      rw [div_le_iff₀ (Real.exp_pos _)]
      nlinarith only [hexp_ge2, Real.exp_pos L3]
    have h3 : Real.exp L3 = Real.log (Real.log (N : ℝ)) := Real.exp_log hlog2N_pos
    calc Real.exp (Real.exp ((34 / 35) * L3))
        ≤ Real.exp ((1 / 2) * Real.log (Real.log (N : ℝ))) := by
            rw [← h3]; exact Real.exp_le_exp.mpr h2
      _ = Real.sqrt (Real.log (N : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogN_pos, mul_comm]
  -- Bound `A_c * ridoutExplicit d t ≤ 0.05 * N / √L3`.
  have hCA_small : A_c * (ridoutExplicit d t : ℝ) ≤
      0.05 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by
    have hB1 : 1 ≤ Real.sqrt B_log := by
      rw [Real.le_sqrt (by norm_num) hlogB.le]; linarith
    have hL3_le_logN : L3 ≤ Real.log (N : ℝ) := by
      have h1' := Real.log_le_sub_one_of_pos hlog2N_pos
      have h2' := Real.log_le_sub_one_of_pos hlogN_pos
      linarith
    have hsqrtL3_le : Real.sqrt L3 ≤ Real.exp (Real.sqrt (Real.log (N : ℝ))) := by
      have h1 : Real.sqrt L3 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hL3_le_logN
      have h2 := Real.add_one_le_exp (Real.sqrt (Real.log (N : ℝ)))
      linarith only [h1, h2]
    have h20Ac_le : 20 * A_c ≤ Real.exp (Real.sqrt (Real.log (N : ℝ))) := by
      have hlog_ge0 : 0 ≤ Real.log (20 * A_c) := Real.log_nonneg (by linarith only [hAc_ge1])
      have hle : Real.log (20 * A_c) ≤ Real.sqrt (Real.log (N : ℝ)) := by
        linarith only [hAc_small, hlog_ge0]
      exact (Real.log_le_iff_le_exp (by linarith only [hAc_ge1])).mp hle
    have hprod : 20 * A_c * (ridoutExplicit d t : ℝ) * Real.sqrt L3 ≤ (N : ℝ) := by
      calc 20 * A_c * (ridoutExplicit d t : ℝ) * Real.sqrt L3
          ≤ Real.exp (Real.sqrt (Real.log (N : ℝ))) * Real.exp (Real.sqrt (Real.log (N : ℝ))) *
              Real.exp (Real.sqrt (Real.log (N : ℝ))) := by
              have h1 := mul_le_mul h20Ac_le hC_ub (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
              exact mul_le_mul h1 hsqrtL3_le (Real.sqrt_nonneg _) (by positivity)
        _ = Real.exp (3 * Real.sqrt (Real.log (N : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Real.log (N : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith only [hsqrt_logN, Real.sqrt_nonneg (Real.log (N : ℝ))])
        _ = (N : ℝ) := Real.exp_log hNpos
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hL3_gt4]))]
    have hN_le_BN : (N : ℝ) ≤ Real.sqrt B_log * (N : ℝ) := by nlinarith only [hB1, hNpos]
    linarith only [hprod, hN_le_BN]
  -- Now apply `effective_irrationality_bound_of_ridout` + `master_recurrence_diophantine_bound`!
  set μ : ℝ := 2 + 1 / ((t : ℝ) + 1)
  have hμ_ge1 : 1 ≤ μ := by
    have : 0 ≤ 1 / ((t : ℝ) + 1) := by positivity
    linarith
  have hμ_le3 : μ ≤ 3 := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have : 1 / ((t : ℝ) + 1) ≤ 1 := (div_le_one (by linarith only [ht0])).mpr (by linarith only [ht0])
    linarith only [this]
  obtain ⟨hc_pos, hdioph_rat⟩ := effective_irrationality_bound_of_ridout hR hdeg hd hirr hroot t
  set c_eff : ℝ := min (min |α| 1)
    (1 / (M_L * Real.exp ((d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f)))
  have hdioph_lin : ∀ (q : ℕ), 0 < q → ∀ (P : ℤ),
      c_eff * (q : ℝ) ^ (1 - μ) ≤ |(q : ℝ) * (α - ⌊α⌋) - (P : ℝ)| := by
    intro q hq P
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h1 := hdioph_rat q hq (P + (q : ℤ) * ⌊α⌋)
    have hrew : α - ((P + (q : ℤ) * ⌊α⌋ : ℤ) : ℝ) / (q : ℝ) =
        ((q : ℝ) * (α - ⌊α⌋) - (P : ℝ)) / (q : ℝ) := by
      push_cast; field_simp [hqpos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hqpos, le_div_iff₀ hqpos] at h1
    have hpow : (q : ℝ) ^ (-μ) * (q : ℝ) = (q : ℝ) ^ (1 - μ) := by
      have := (Real.rpow_add hqpos (-μ) 1).symm
      rw [Real.rpow_one] at this
      rw [this]; ring_nf
    calc c_eff * (q : ℝ) ^ (1 - μ) = c_eff * (q : ℝ) ^ (-μ) * (q : ℝ) := by rw [← hpow]; ring
      _ ≤ |(q : ℝ) * (α - ⌊α⌋) - (P : ℝ)| := h1
  -- Bound `log(1 / c_eff) / log b ≤ A_c * ridoutExplicit d t`.
  have hlogc_le : Real.log (1 / c_eff) / Real.log (b : ℝ) ≤ A_c * (ridoutExplicit d t : ℝ) := by
    have hC_ge1 : (1 : ℝ) ≤ (ridoutExplicit d t : ℝ) := by
      have : 1 ≤ ridoutExplicit d t := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this
    have hlog_inv : Real.log (1 / c_eff) ≤
        (d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1 := by
      rw [one_div, Real.log_inv]
      have hmin_ge : min (min |α| 1) (1 / (M_L * Real.exp ((d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f))) = c_eff := rfl
      rcases le_total (min |α| 1) (1 / (M_L * Real.exp ((d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f))) with hle | hle
      · have hc_eq : c_eff = min |α| 1 := min_eq_left hle
        rw [hc_eq]
        rcases le_total |α| 1 with hα1 | hα1
        · rw [min_eq_left hα1]
          have h1 : -Real.log (|α|) ≤ |Real.log (|α|)| := neg_le_abs _
          have h2 : 0 ≤ (d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)) (le_max_left 0 H_f)
          have h3 : 0 ≤ Real.log M_L := Real.log_nonneg hM_ge1
          linarith only [h1, h2, h3]
        · rw [min_eq_right hα1, Real.log_one, neg_zero]
          have h2 : 0 ≤ (d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)) (le_max_left 0 H_f)
          have h3 : 0 ≤ Real.log M_L := Real.log_nonneg hM_ge1
          have h4 : 0 ≤ |Real.log (|α|)| := abs_nonneg _
          linarith only [h2, h3, h4]
      · have hc_eq : c_eff = 1 / (M_L * Real.exp ((d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f)) := min_eq_right hle
        rw [hc_eq, one_div, Real.log_inv, neg_neg,
            Real.log_mul (by linarith only [hM_ge1]) (Real.exp_pos _).ne', Real.log_exp]
        linarith only [abs_nonneg (Real.log (|α|))]
    have hmul : (d : ℝ) * (ridoutExplicit d t : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1 ≤
        ((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) * (ridoutExplicit d t : ℝ) := by
      have h1 : 0 ≤ Real.log M_L + |Real.log (|α|)| + 1 := by
        have hML0 := Real.log_nonneg hM_ge1
        linarith only [hML0, abs_nonneg (Real.log (|α|))]
      nlinarith only [h1, hC_ge1]
    calc Real.log (1 / c_eff) / Real.log (b : ℝ)
        ≤ (((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) * (ridoutExplicit d t : ℝ)) / Real.log (b : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hlog_inv hmul) (le_of_lt hlogb_pos)
      _ = (((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) / Real.log (b : ℝ)) * (ridoutExplicit d t : ℝ) := by ring
      _ ≤ A_c * (ridoutExplicit d t : ℝ) := by
            have hle : ((d : ℝ) * max 0 H_f + Real.log M_L + |Real.log (|α|)| + 1) / Real.log (b : ℝ) ≤ A_c := by
              simp only [A_c]; linarith only
            exact mul_le_mul_of_nonneg_right hle (by linarith only [hC_ge1])
  -- Now run the Siegel-lemma argument with `s := ⌈√(N * log N)⌉`, `m := r + s`.
  set r := (squareHankel a N).rank
  set S_real := Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
  have hS_pos : 0 < S_real := Real.sqrt_pos.mpr (mul_pos hNpos hlogN_pos)
  have hS_ge1 : 1 ≤ S_real := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have he1 : Real.exp 1 ≤ (N : ℝ) := by linarith only [Real.exp_one_lt_d9, hN100r]
        have := Real.log_le_log (Real.exp_pos 1) he1
        rwa [Real.log_exp] at this
      nlinarith only [hN100r, hlog1]
    have hsq := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at hsq
  set s := Nat.ceil S_real
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hS_pos).ne'
  have hs_ge : S_real ≤ (s : ℝ) := Nat.le_ceil S_real
  have hs_le : (s : ℝ) ≤ S_real + 1 := (Nat.ceil_lt_add_one hS_pos.le).le
  -- Bound `N / (t + 1) ≤ 11.9 * √B_log * N / √L3`.
  have hterm_t : (N : ℝ) / ((t : ℝ) + 1) ≤ 11.9 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by
    have hinv_lt : (N : ℝ) / ((t : ℝ) + 1) < 2 * (N : ℝ) / S_val := by
      have hS_pos' : 0 < S_val := by linarith only [hS_gt1]
      have ht1_pos : 0 < (t : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) t]
      rw [div_lt_div_iff₀ ht1_pos hS_pos']
      nlinarith only [ht1_ge, hNpos]
    have hS_eq : 2 * (N : ℝ) / S_val = 2 * Real.sqrt 35 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by
      simp only [S_val]
      rw [Real.sqrt_div (by linarith only [hL3_gt4]), Real.sqrt_mul (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr (by linarith only [hL3_gt4])).ne',
        (Real.sqrt_pos.mpr hlogB).ne']
    have hsqrt35_tight : 2 * Real.sqrt 35 ≤ 11.9 := by
      have : Real.sqrt 35 ≤ 5.95 := by rw [Real.sqrt_le_iff]; norm_num
      linarith only [this]
    have h2 : 2 * Real.sqrt 35 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 ≤
        11.9 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have : 0 ≤ Real.sqrt B_log * (N : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hNpos)
      nlinarith only [hsqrt35_tight, this]
    linarith only [hinv_lt, hS_eq, h2]
  by_cases hNm : N ≤ r + s
  · have hsub : (N : ℝ) - (r : ℝ) ≤ (s : ℝ) := by
      have hcast : (N : ℝ) ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast hNm
      linarith only [hcast]
    have hs_le2 : (s : ℝ) ≤ 2 * S_real := by linarith only [hs_le, hS_ge1]
    have h2S_le : 2 * S_real ≤ (4 + 12 / Real.log (b : ℝ)) * S_real := by
      have hpos : 0 ≤ (2 + 12 / Real.log (b : ℝ)) * S_real := by positivity
      linarith only [hpos]
    have hmain_pos : 0 ≤ 11.95 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by positivity
    have hsum12 : 0.05 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 +
        11.95 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 =
        12 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by ring
    linarith only [hsub, hs_le2, h2S_le, hS_small, hmain_pos, hsum12]
  · set m := r + s
    have hm_lt_N : m < N := by omega
    have hm_pos : 1 ≤ m := by omega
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
      rw [mul_comm] at hdiv; omega
    have hK_le : (K : ℝ) ≤ (N : ℝ) / S_real := by
      have h1 : (K : ℝ) * (s : ℝ) ≤ ((r + s - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (r + s - 1) s
      have h2 : ((r + s - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r + s - 1 ≤ N)
      rw [le_div_iff₀ hS_pos]
      have h3 : (K : ℝ) * S_real ≤ (K : ℝ) * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hs_ge (Nat.cast_nonneg K)
      linarith only [h1, h2, h3]
    set L : ℕ := (m * (b - 1)) ^ K + 1
    have hL_pos : 1 ≤ L := by omega
    have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hm_lt_N
    have hL_le_2pow : (L : ℝ) ≤ 2 * ((m : ℝ) * (b : ℝ)) ^ K := by
      have h1 : (m * (b - 1)) ^ K ≤ (m * b) ^ K :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left m (by omega)) K
      have h2 : 1 ≤ (m * b) ^ K := Nat.one_le_pow K (m * b) (by positivity)
      have h3 : L ≤ 2 * (m * b) ^ K := by omega
      exact_mod_cast h3
    have hcard : (m * (b - 1) * L + 1) ^ (hankelMatrix a m N).rank < (L + 1) ^ m := by
      calc (m * (b - 1) * L + 1) ^ (hankelMatrix a m N).rank
          ≤ (m * (b - 1) * L + 1) ^ r := Nat.pow_le_pow_right (by omega) hrank_m
        _ < (L + 1) ^ m := by
            simpa [L, m] using siegel_card_bound hb hm_pos (by omega : r < m) (by simpa [m] using hKs_ge)
    obtain ⟨lam, hlam_ne, hlam_bd, hlam_zero⟩ :=
      siegel_left_kernel (b := b) (m := m) (L := L)
        (fun i (j : Fin N) => a (i.val + j.val)) (fun i j => hexp.1 (i.val + j.val))
        (hankelMatrix a m N) (fun i j => rfl) hcard
    have hlogNb : Real.log ((N : ℝ) * (b : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul hNpos.ne' hbpos.ne']; linarith only [hlogb_le]
    have hlogL : Real.log (L : ℝ) ≤ 3 * S_real := by
      have h1 := Real.log_le_log hL_real_pos hL_le_2pow
      rw [Real.log_mul (by norm_num) (pow_pos (mul_pos hm_real_pos hbpos) K).ne', Real.log_pow] at h1
      have hmb_le : (m : ℝ) * (b : ℝ) ≤ (N : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right hm_le_N (le_of_lt hbpos)
      have hlogmb : Real.log ((m : ℝ) * (b : ℝ)) ≤ 2 * Real.log (N : ℝ) :=
        le_trans (Real.log_le_log (mul_pos hm_real_pos hbpos) hmb_le) hlogNb
      have hmb_ge1 : (1 : ℝ) ≤ (m : ℝ) * (b : ℝ) := by nlinarith only [hm_ge1, hb1]
      have hS_sq : S_real * S_real = (N : ℝ) * Real.log (N : ℝ) :=
        Real.mul_self_sqrt (mul_nonneg (le_of_lt hNpos) (le_of_lt hlogN_pos))
      have h2 : (K : ℝ) * Real.log ((m : ℝ) * (b : ℝ)) ≤ 2 * S_real := by
        calc (K : ℝ) * Real.log ((m : ℝ) * (b : ℝ))
            ≤ ((N : ℝ) / S_real) * (2 * Real.log (N : ℝ)) :=
              mul_le_mul hK_le hlogmb (Real.log_nonneg hmb_ge1) (div_nonneg (le_of_lt hNpos) (le_of_lt hS_pos))
          _ = 2 * S_real := by
              rw [div_mul_eq_mul_div, div_eq_iff hS_pos.ne']
              nlinarith only [hS_sq]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2e
        rwa [Real.log_exp] at this
      linarith only [h1, h2, hlog2_le1, hS_ge1]
    have hlogN_le_S : Real.log (N : ℝ) ≤ S_real := by
      have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos hNpos
        linarith only [this]
      have h1' : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) * Real.log (N : ℝ) := by
        nlinarith only [hlog_le_N, hlogN_pos]
      have hrt := Real.sqrt_le_sqrt h1'
      rwa [Real.sqrt_sq (le_of_lt hlogN_pos)] at hrt
    have hJ_lt : (m : ℤ) * (L : ℤ) * ((b : ℤ) - 1) < (b : ℤ) ^ N := by
      have hbsub_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith only [hb1]
      have hreal_lt : ((m : ℝ) * (L : ℝ) * ((b : ℝ) - 1)) < (b : ℝ) ^ N := by
        have hlog_lhs : Real.log ((m : ℝ) * (L : ℝ) * ((b : ℝ) - 1)) < (N : ℝ) * Real.log (b : ℝ) := by
          have h1 : (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) * (L : ℝ) := by
            have hmb_le : (m : ℝ) * ((b : ℝ) - 1) ≤ (N : ℝ) * (b : ℝ) := by
              nlinarith only [hm_le_N, hb1, hm_real_pos, hNpos]
            calc (m : ℝ) * (L : ℝ) * ((b : ℝ) - 1)
                = ((m : ℝ) * ((b : ℝ) - 1)) * (L : ℝ) := by ring
              _ ≤ ((N : ℝ) * (b : ℝ)) * (L : ℝ) :=
                  mul_le_mul_of_nonneg_right hmb_le (le_of_lt hL_real_pos)
          have h2 := Real.log_le_log (mul_pos (mul_pos hm_real_pos hL_real_pos) hbsub_pos) h1
          rw [Real.log_mul (mul_pos hNpos hbpos).ne' hL_real_pos.ne'] at h2
          linarith only [h2, hlogNb, hlogL, hlogN_le_S, hS_quarter, hS_pos]
        have hexp_lt := Real.exp_lt_exp.mpr hlog_lhs
        rw [Real.exp_log (mul_pos (mul_pos hm_real_pos hL_real_pos) hbsub_pos)] at hexp_lt
        have hrhs : Real.exp ((N : ℝ) * Real.log (b : ℝ)) = (b : ℝ) ^ N := by
          rw [mul_comm, ← Real.rpow_def_of_pos hbpos, Real.rpow_natCast]
        rwa [hrhs] at hexp_lt
      exact_mod_cast hreal_lt
    have hmaster := master_recurrence_diophantine_bound hb hc_pos hμ_ge1 hexp hdioph_lin
      lam hlam_ne hlam_bd hJ_lt (fun j hj => by
        have := hlam_zero ⟨j, hj⟩
        simpa [hankelMatrix] using this)
    -- Take logs of `c_eff * b^N ≤ m * L^μ * b^((μ - 1) * m)`!
    have hlog_master := Real.log_le_log (mul_pos hc_pos (pow_pos hbpos N)) hmaster
    rw [Real.log_mul hc_pos.ne' (pow_pos hbpos N).ne', Real.log_pow,
        Real.log_mul (mul_pos hm_real_pos (Real.rpow_pos_of_pos hL_real_pos _)).ne' (Real.rpow_pos_of_pos hbpos _).ne',
        Real.log_mul hm_real_pos.ne' (Real.rpow_pos_of_pos hL_real_pos _).ne',
        Real.log_rpow hL_real_pos, Real.log_rpow hbpos] at hlog_master
    have hlogm_le : Real.log (m : ℝ) ≤ S_real := by
      have h1 : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hm_real_pos hm_le_N
      linarith only [h1, hlogN_le_S]
    have hlog_inv_eq : -Real.log c_eff = Real.log (1 / c_eff) := by rw [one_div, Real.log_inv]
    have hm_cast : (m : ℝ) = (r : ℝ) + (s : ℝ) := by simp [m]
    have hμ_sub : μ - 1 = 1 + 1 / ((t : ℝ) + 1) := by simp only [μ]; ring
    have hr_le_N : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r ≤ N)
    -- Divide `hlog_master` by `Real.log b`!
    have hdiv : (N : ℝ) ≤ (Real.log (m : ℝ) + μ * Real.log (L : ℝ) + Real.log (1 / c_eff)) / Real.log (b : ℝ) +
        (μ - 1) * (m : ℝ) := by
      rw [← hlog_inv_eq]
      have h1 : ((N : ℝ) - (μ - 1) * (m : ℝ)) * Real.log (b : ℝ) ≤
          Real.log (m : ℝ) + μ * Real.log (L : ℝ) + -Real.log c_eff := by
        linarith only [hlog_master]
      have h2 := (le_div_iff₀ hlogb_pos).mpr h1
      linarith only [h2]
    have hμL_le : μ * Real.log (L : ℝ) ≤ 9 * S_real := by
      have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL_pos)
      nlinarith only [hμ_le3, hlogL, hlogL_nn]
    have hsum_div : (Real.log (m : ℝ) + μ * Real.log (L : ℝ) + Real.log (1 / c_eff)) / Real.log (b : ℝ) ≤
        (10 / Real.log (b : ℝ)) * S_real + A_c * (ridoutExplicit d t : ℝ) := by
      have h1 : (Real.log (m : ℝ) + μ * Real.log (L : ℝ)) / Real.log (b : ℝ) ≤
          (10 * S_real) / Real.log (b : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlogm_le, hμL_le]) (le_of_lt hlogb_pos)
      have hrew : (10 * S_real) / Real.log (b : ℝ) = (10 / Real.log (b : ℝ)) * S_real := by ring
      rw [add_div]
      linarith only [h1, hlogc_le, hrew]
    have hm_term : (μ - 1) * (m : ℝ) ≤ (r : ℝ) + (N : ℝ) / ((t : ℝ) + 1) + 4 * S_real := by
      rw [hμ_sub, hm_cast]
      have hs_le2 : (s : ℝ) ≤ 2 * S_real := by linarith only [hs_le, hS_ge1]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have ht1_le1 : 1 / ((t : ℝ) + 1) ≤ 1 :=
        (div_le_one (by linarith only [ht0])).mpr (by linarith only [ht0])
      have h1 : (1 / ((t : ℝ) + 1)) * (r : ℝ) ≤ (N : ℝ) / ((t : ℝ) + 1) := by
        rw [show (N : ℝ) / ((t : ℝ) + 1) = (1 / ((t : ℝ) + 1)) * (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left hr_le_N (div_nonneg zero_le_one (by linarith only [ht0]))
      have h2 : (1 + 1 / ((t : ℝ) + 1)) * (s : ℝ) ≤ 2 * (2 * S_real) := by
        nlinarith only [ht1_le1, hs_le2, hS_pos, Nat.cast_nonneg (α := ℝ) s]
      linarith only [h1, h2]
    have hS_comb : 4 * S_real + (10 / Real.log (b : ℝ)) * S_real ≤ (4 + 12 / Real.log (b : ℝ)) * S_real := by
      have hpos : 0 ≤ (2 / Real.log (b : ℝ)) * S_real :=
        mul_nonneg (div_nonneg (by norm_num) (le_of_lt hlogb_pos)) (le_of_lt hS_pos)
      have hrew : (4 + 12 / Real.log (b : ℝ)) * S_real =
          4 * S_real + (10 / Real.log (b : ℝ)) * S_real + (2 / Real.log (b : ℝ)) * S_real := by ring
      linarith only [hpos, hrew]
    have hfinal_sum : 11.9 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 +
        0.05 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 +
        0.05 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 =
        12 * Real.sqrt B_log * (N : ℝ) / Real.sqrt L3 := by ring
    linarith only [hdiv, hsum_div, hm_term, hS_comb, hS_small, hCA_small, hterm_t, hfinal_sum]

end HankelTransference
