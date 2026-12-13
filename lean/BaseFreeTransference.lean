import Mathlib
import HankelTransference

open Filter Topology

/-!
# Base-free transference for bounded integer sequences

The Hankel matrices `H_N(a) = (a_{i+j})` of a sequence `a : ℕ → ℕ` do not involve any base.
If `a n ≤ B` for all `n`, then `a` is the base-`b` digit sequence of
`ξ_b(a) = ∑ a_n b^{-(n+1)}` for every integer `b ≥ B + 2`, and `ξ_b(a) < 1`. The digit theorems
of `HankelDigitRank` and `HankelTransference` therefore apply in every such base at once: an
irrationality bound for any single value `ξ_b(a)` controls the Hankel ranks, the Hankel-determinant
gaps and the function-field approximations of the series `∑ a_n z^n`.

Applied with the Adamczewski–Cassaigne bound for automatic numbers (Compositio Math. 142 (2006),
Thm 2.2: `μ(ξ_b(a)) ≤ d k (k^m + 1)` for a `k`-automatic `a`, uniformly in `b`), this gives a
function-field Liouville theorem for automatic series over `ℚ`. The paper states that
corollary; here its Diophantine input is the hypothesis `hbound`.

## Main results
- `isBaseExpansion_seriesValue`: `a n ≤ B`, `B + 2 ≤ b` ⇒ `IsBaseExpansion b (seriesValue b a) a`.
- `base_free_rank_lower_bound`: `(2/μ − ε) N ≤ rank_ℚ H_N(a)` eventually.
- `base_free_formal_approx_bound`: `Q f_a − P ≡ 0 mod X^M`, `deg Q ≤ q`, `Q(0) ≠ 0`,
  `deg P < q` ⇒ `M ≤ (μ + ε) q` for large `q`.
- `base_free_det_gap_bound`: consecutive nonzero Hankel determinants `D₁ < D₂` satisfy
  `D₂ ≤ (μ − 1 + ε) D₁` eventually.
- `det_gap_bound_of_exponent`: the same with `μ₀ − 1 + ε` from bounds `μ₀ + δ` for all `δ > 0`
  (that is, from an upper bound `μ₀` on the irrationality exponent).
-/

namespace BaseFreeTransference

open CurvePeriodComplexity HankelDigitRank HankelSpectralTensor HankelTransference

/-- The real number whose base-`b` digits are `a`: `∑ a_n / b^(n+1)`. -/
noncomputable def seriesValue (b : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (a n : ℝ) / (b : ℝ) ^ (n + 1)

/-- A sequence bounded by `B` is the base-`b` digit expansion of `seriesValue b a` for every
`b ≥ B + 2` (the value lies in `[0, (b-2)/(b-1)] ⊂ [0, 1)`). -/
lemma isBaseExpansion_seriesValue {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) : IsBaseExpansion b (seriesValue b a) a := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hinv_nn : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hbpos.le
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set g : ℕ → ℝ := fun n => ((b : ℝ) - 2) * ((b : ℝ)⁻¹) ^ (n + 1)
  have hterm_eq : ∀ n, (a n : ℝ) / (b : ℝ) ^ (n + 1) = (a n : ℝ) * ((b : ℝ)⁻¹) ^ (n + 1) := by
    intro n; rw [inv_pow, div_eq_mul_inv]
  have hle : ∀ n, (a n : ℝ) / (b : ℝ) ^ (n + 1) ≤ g n := by
    intro n
    rw [hterm_eq]
    have hB : (a n : ℝ) ≤ (b : ℝ) - 2 := by
      have : a n + 2 ≤ b := le_trans (Nat.add_le_add_right (ha n) 2) hbB
      have : ((a n + 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    exact mul_le_mul_of_nonneg_right hB (pow_nonneg hinv_nn _)
  have hnn : ∀ n, (0 : ℝ) ≤ (a n : ℝ) / (b : ℝ) ^ (n + 1) := fun n => by positivity
  have hg_sum : HasSum g (((b : ℝ) - 2) * (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹) := by
    have h1 := (hasSum_geometric_of_lt_one hinv_nn hinv_lt).mul_left (((b : ℝ) - 2) * (b : ℝ)⁻¹)
    have hfun : (fun n : ℕ => ((b : ℝ) - 2) * (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ n) = g := by
      ext n; simp only [g, pow_succ]; ring
    rwa [hfun] at h1
  have hsumm : Summable (fun n => (a n : ℝ) / (b : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le hnn hle hg_sum.summable
  have hval_nn : 0 ≤ seriesValue b a := tsum_nonneg hnn
  have hval_lt : seriesValue b a < 1 := by
    have h1 : seriesValue b a ≤ ∑' n, g n := hsumm.tsum_le_tsum hle hg_sum.summable
    have h2 : ∑' n, g n = ((b : ℝ) - 2) / ((b : ℝ) - 1) := by
      rw [hg_sum.tsum_eq]
      have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have h3 : ((b : ℝ) - 2) / ((b : ℝ) - 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hfloor : ⌊seriesValue b a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hval_nn, hval_lt⟩
  refine ⟨fun n => by have := ha n; omega, ?_⟩
  rw [hfloor, Int.cast_zero, sub_zero]
  exact hsumm.hasSum

/-- Base-free sharp Hankel-rank bound: if `a n ≤ B` and some value `seriesValue b a`
(`b ≥ B + 2`) has irrationality bound `μ`, then `rank_ℚ H_N(a) ≥ (2/μ − ε) N` eventually. -/
theorem base_free_rank_lower_bound {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) {μ : ℝ} (hμ : 2 ≤ μ) (hbound : HasIrrationalityBound (seriesValue b a) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (2 / μ - ε) * (N : ℝ) ≤ ((squareHankel a N).rank : ℝ) :=
  hankel_rank_sharp_lower_bound (by omega) hμ (isBaseExpansion_seriesValue ha hbB) hbound hε

/-- Base-free function-field transference: the series `f_a = ∑ a_n X^n` satisfies
`μ_{ℚ((X⁻¹))}(f_a) ≤ μ` whenever some value `seriesValue b a` (`b ≥ B + 2`) has irrationality
bound `μ`. -/
theorem base_free_formal_approx_bound {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) {μ : ℝ} (hμ : 2 ≤ μ) (hbound : HasIrrationalityBound (seriesValue b a) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (q : ℕ), q₀ ≤ q →
      ∀ (P Q : Polynomial ℚ),
        Q.natDegree ≤ q → Q.coeff 0 ≠ 0 → P.natDegree < q →
        ∀ M : ℕ,
          (∀ n < M, (PowerSeries.coeff n)
            (Q.toPowerSeries * digitPowerSeries a - P.toPowerSeries) = 0) →
          (M : ℝ) ≤ (μ + ε) * (q : ℝ) :=
  formal_rational_approx_degree_bound (by omega) hμ (isBaseExpansion_seriesValue ha hbB) hbound hε

/-- Base-free Hankel-determinant gap bound. -/
theorem base_free_det_gap_bound {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) {μ : ℝ} (hμ : 2 ≤ μ) (hbound : HasIrrationalityBound (seriesValue b a) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D₁ : ℕ in atTop, ∀ D₂ : ℕ, D₁ < D₂ →
      (squareHankel a D₁).det ≠ 0 →
      (∀ n, D₁ < n → n < D₂ → (squareHankel a n).det = 0) →
      (D₂ : ℝ) ≤ (μ - 1 + ε) * (D₁ : ℝ) :=
  hankel_det_gap_bound (by omega) hμ (isBaseExpansion_seriesValue ha hbB) hbound hε

/-- Gap bound from an upper bound `μ₀` on the irrationality exponent of one value:
if `seriesValue b a` has irrationality bound `μ₀ + δ` for every `δ > 0`, then consecutive
nonzero Hankel determinants of `a` satisfy `D₂ ≤ (μ₀ − 1 + ε) D₁` eventually. With
`μ₀ = d k (k^m + 1)` (Adamczewski–Cassaigne) this bounds the Hankel-determinant gaps of every
non-periodic `k`-automatic sequence; with `μ₀ = 2` it gives `D_{k+1}/D_k → 1`. -/
theorem det_gap_bound_of_exponent {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) {μ₀ : ℝ} (hμ₀ : 2 ≤ μ₀)
    (hbound : ∀ δ : ℝ, 0 < δ → HasIrrationalityBound (seriesValue b a) (μ₀ + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D₁ : ℕ in atTop, ∀ D₂ : ℕ, D₁ < D₂ →
      (squareHankel a D₁).det ≠ 0 →
      (∀ n, D₁ < n → n < D₂ → (squareHankel a n).det = 0) →
      (D₂ : ℝ) ≤ (μ₀ - 1 + ε) * (D₁ : ℝ) := by
  have h := base_free_det_gap_bound ha hbB (by linarith : 2 ≤ μ₀ + ε / 2)
    (hbound (ε / 2) (by linarith)) (ε := ε / 2) (by linarith)
  filter_upwards [h] with D₁ hD₁ D₂ hlt hdet hzero
  have := hD₁ D₂ hlt hdet hzero
  have hrew : μ₀ + ε / 2 - 1 + ε / 2 = μ₀ - 1 + ε := by ring
  rwa [hrew] at this

/-- Function-field exponent from an upper bound `μ₀` on the irrationality exponent of one value. -/
theorem formal_approx_bound_of_exponent {b B : ℕ} {a : ℕ → ℕ} (ha : ∀ n, a n ≤ B)
    (hbB : B + 2 ≤ b) {μ₀ : ℝ} (hμ₀ : 2 ≤ μ₀)
    (hbound : ∀ δ : ℝ, 0 < δ → HasIrrationalityBound (seriesValue b a) (μ₀ + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (q : ℕ), q₀ ≤ q →
      ∀ (P Q : Polynomial ℚ),
        Q.natDegree ≤ q → Q.coeff 0 ≠ 0 → P.natDegree < q →
        ∀ M : ℕ,
          (∀ n < M, (PowerSeries.coeff n)
            (Q.toPowerSeries * digitPowerSeries a - P.toPowerSeries) = 0) →
          (M : ℝ) ≤ (μ₀ + ε) * (q : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := base_free_formal_approx_bound ha hbB (by linarith : 2 ≤ μ₀ + ε / 2)
    (hbound (ε / 2) (by linarith)) (ε := ε / 2) (by linarith)
  refine ⟨q₀, fun q hq P Q h1 h2 h3 M hM => ?_⟩
  have := hq₀ q hq P Q h1 h2 h3 M hM
  have hrew : μ₀ + ε / 2 + ε / 2 = μ₀ + ε := by ring
  rwa [hrew] at this

end BaseFreeTransference
