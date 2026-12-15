import Sun

/-!
The final statement over integer polynomials, without predicates about
truncated sums. The `R` of the proof is recovered by casting coefficients.
-/
namespace SunCubic
open Finset Polynomial

noncomputable def RZ (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C ((Nat.choose (n+k) k : ℤ)^3) * X^k

theorem row_int (n j : ℕ) : ((RZ n).coeff j : ℚ) = (R n).coeff j := by
  unfold RZ R
  rw [finsetSum_coeff,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : j = k <;> simp [h,row]

theorem mul_int (a b j : ℕ) :
    ((RZ a * RZ b).coeff j : ℚ) = (R a * R b).coeff j := by
  rw [coeff_mul,coeff_mul,Int.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul,row_int,row_int]

theorem diff_int (n j : ℕ) :
    ((RZ (n-1)*RZ (n+1) - RZ n ^ 2).coeff j : ℚ) =
    (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  rw [pow_two,pow_two,coeff_sub,coeff_sub,Int.cast_sub,mul_int,mul_int]

/-- The rising-binomial assertion of Sun's Conjecture 1.1(i), exponent three. -/
theorem sun_cubic (n j : ℕ) (hn : 0 < n) :
    0 ≤ (RZ (n-1)*RZ (n+1) - RZ n ^ 2).coeff j := by
  have h := cubic_q_log_convex n j hn
  rw [← diff_int] at h
  exact_mod_cast h

/-- Strict positivity throughout the support, with no equality there. -/
theorem sun_cubic_strict (n j : ℕ) (hn : 0 < n) :
    0 < (RZ (n-1)*RZ (n+1) - RZ n ^ 2).coeff j ↔ 0 < j ∧ j ≤ 2*n := by
  have h := cubic_strict n j hn
  rw [← diff_int] at h
  exact_mod_cast h

/-- Exact classification of zeros. -/
theorem sun_cubic_zero (n j : ℕ) (hn : 0 < n) :
    (RZ (n-1)*RZ (n+1) - RZ n ^ 2).coeff j = 0 ↔ j = 0 ∨ 2*n < j := by
  have h := sun_cubic_strict n j hn
  have q := sun_cubic n j hn
  omega

end SunCubic

#print SunCubic.RZ
#check SunCubic.sun_cubic
#check SunCubic.sun_cubic_strict
#check SunCubic.sun_cubic_zero
#print axioms SunCubic.sun_cubic
#print axioms SunCubic.sun_cubic_strict
#print axioms SunCubic.sun_cubic_zero

