import Mathlib

/-!
# Specialization of polynomial gcds

If two integer polynomials are coprime over `ℚ`, the gcd of their values at integers is
bounded. So for integer polynomials `N = H N'`, `D = H D'` with `N'`, `D'` coprime over `ℚ`,
`gcd(N(t), D(t))` is `|H(t)|` up to a bounded factor. Applied with `t = b^s`, this means that
for a fixed base `b` the arithmetic gcd excess of a period fraction `N(b^s)/D(b^s)` has the size of
a polynomial gcd over `ℚ[T]` of the specialized polynomials: it is either bounded or grows
like `b^{s·deg H}`.

* `gcd_eval_dvd_of_coprime`: coprime over `ℚ` ⇒ `gcd(f(t), g(t)) ∣ R` for one `R ≠ 0` and every
  integer `t`.
* `gcd_eval_dvd_mul`: `gcd(H(t) f(t), H(t) g(t)) ∣ H(t) R`.
-/

namespace AurifeuilleanSpecialization

open Polynomial

/-- **Bounded gcd of values.** If `f, g ∈ ℤ[X]` are coprime in `ℚ[X]`, there is a nonzero
integer `R` with `gcd(f(t), g(t)) ∣ R` for every integer `t`. -/
theorem gcd_eval_dvd_of_coprime {f g : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ R : ℤ, R ≠ 0 ∧ ∀ t : ℤ, (Int.gcd (f.eval t) (g.eval t) : ℤ) ∣ R := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨b1, hb1m, hb1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨b2, hb2m, hb2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors ℤ) v
  have hb1' : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1m
  have hb2' : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2m
  have halg : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
  rw [halg, Algebra.smul_def] at hb1 hb2
  simp only [eq_intCast] at hb1 hb2
  -- the integer identity `b₂ U f + b₁ V g = b₁ b₂`
  have hid : C b2 * U * f + C b1 * V * g = C (b1 * b2) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    simp only [Polynomial.map_add, Polynomial.map_mul, hb1, hb2, eq_intCast, map_mul,
      Polynomial.map_intCast]
    linear_combination ((b1 : ℚ[X]) * (b2 : ℚ[X])) * huv
  refine ⟨b1 * b2, mul_ne_zero hb1' hb2', fun t => ?_⟩
  have he := congrArg (Polynomial.eval t) hid
  simp only [eval_add, eval_mul, eval_C] at he
  rw [← he]
  exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _)
    (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)

/-- **Specialization of the gcd.** With a common factor `H`: `gcd(H(t) f(t), H(t) g(t))` divides
`H(t) R`, where `R ≠ 0` does not depend on `t`. -/
theorem gcd_eval_dvd_mul {f g H : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ R : ℤ, R ≠ 0 ∧ ∀ t : ℤ,
      (Int.gcd ((H * f).eval t) ((H * g).eval t) : ℤ) ∣ H.eval t * R := by
  obtain ⟨R, hR, hdiv⟩ := gcd_eval_dvd_of_coprime h
  refine ⟨R, hR, fun t => ?_⟩
  simp only [eval_mul]
  rw [Int.gcd_mul_left]
  push_cast
  exact mul_dvd_mul ((abs_dvd _ _).mpr dvd_rfl) (hdiv t)

end AurifeuilleanSpecialization
