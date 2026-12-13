import AurifeuilleanFamily

/-! # Rational approximation of the digit series for the whole family -/

namespace AurifeuilleanFormal

open AurifeuilleanFamily BaseFreeTransference HankelTransference

/-- The order of agreement is eventually at most (6 + ε)q, uniformly in P and Q
for each fixed w. The base 3w + 1 lies strictly below the exceptional base. -/
theorem family_formal_approx_bound (w : ℕ) (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      ∀ P Q : Polynomial ℚ, Q.natDegree ≤ q → Q.coeff 0 ≠ 0 → P.natDegree < q →
        ∀ M : ℕ, (∀ n < M, PowerSeries.coeff n
          (Q.toPowerSeries * digitPowerSeries (seqW w) - P.toPowerSeries) = 0) →
          (M : ℝ) ≤ (6 + ε) * (q : ℝ) := by
  have hlt : 3 * w + 1 < 2 * w ^ 2 := by nlinarith
  have h := (family_exact w hw (3 * w + 1) le_rfl).1
  rw [if_neg hlt.ne] at h
  exact base_free_formal_approx_bound (seqW_le (w := w) (by omega)) (by omega)
    (by norm_num) h hε

end AurifeuilleanFormal
