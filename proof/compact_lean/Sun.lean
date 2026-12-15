import SunPositive
import SunSum

/-!
Sun's rising-binomial q-log-convexity conjecture, exponent three.
Formal statement over ℚ, with the original finite polynomials.
No finite bound on n. The coefficient is strictly positive on 1..2n.
-/
namespace SunCubic
open Finset Polynomial

theorem part_positive {n j k : ℕ} (hn : 0 < n) (hj : 0 < j) (hkj : k ≤ j)
    (hkn : k ≤ n) (hln : j-k ≤ n) :
    0 < part n j k := by
  have hs := inside_pos hn hkn hln (show 0 < k+(j-k) by omega)
  rw [← Nat.cast_add,show k+(j-k)=j by omega] at hs
  exact mul_pos (wt_pos n k (j-k)) hs

theorem low_positive {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    (R n ^ 2).coeff j < (R (n-1) * R (n+1)).coeff j := by
  have hn : 0 < n := by omega
  have hs := summed (j:=j) (a:=0) (b:=j+1) hn (by omega) (by omega)
  have hpos : 0 < ∑ k ∈ Ico 0 (j+1), part n j k := by
    apply sum_pos
    · intro k hk
      rw [mem_Ico] at hk
      exact part_positive hn hj (by omega) (by omega) (by omega)
    · exact ⟨0,mem_Ico.mpr (by omega)⟩
  have hnorm := norm_pos hn hj
  rw [hs, show flux n j 0 = 0 by simp [flux],
      show flux n j (j+1) = 0 by simp [flux], sub_zero, add_zero] at hpos
  rw [← low_coeff hjn] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (by positivity))

theorem high_positive {n x : ℕ} (hn : 1 < n) (hx : x < n) :
    (R n ^ 2).coeff (n+x) < (R (n-1) * R (n+1)).coeff (n+x) := by
  have hn' : 0 < n := by omega
  have hj : 0 < n+x := by omega
  have hs := summed (j:=n+x) (a:=x+1) (b:=n) hn' hx (by omega)
  have hnonneg : 0 ≤ ∑ k ∈ Ico (x+1) n, part n (n+x) k := by
    apply sum_nonneg
    intro k hk
    rw [mem_Ico] at hk
    exact (part_positive hn' hj (by omega) (by omega) (by omega)).le
  have hnorm := norm_pos hn' hj
  have hlt : (1:ℚ) < n := by exact_mod_cast hn
  have hx' : (0:ℚ) ≤ x := by positivity
  have he : 0 < (n:ℚ)+x-1 := by linarith
  have T := mul_pos (wt_pos n n x) (truncated_pos hn hx)
  rw [← boundary_eq hn' x] at T
  have B := pos_of_mul_pos_right T (by positivity)
  rw [hs,flux_begin hn' x] at hnonneg
  apply sub_pos.mp
  rw [high_coeff hx]
  apply pos_of_mul_pos_right (a:=norm n (n+x)) _ hnorm.le
  linarith only [hnonneg,B]

theorem positive {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ 2*n) :
    (R n ^ 2).coeff j < (R (n-1)*R (n+1)).coeff j := by
  rcases lt_or_eq_of_le hjn with h | h
  · by_cases h' : j < n
    · exact low_positive hj h'
    by_cases h1 : n = 1
    · subst n
      have hj1 : j = 1 := by omega
      subst j
      rw [cross_coeff,self_coeff]
      norm_num [leftProd,selfProd,base,row,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,
        Nat.choose]
    · have H := high_positive (n:=n) (x:=j-n) (by omega) (by omega)
      rwa [show n+(j-n)=j by omega] at H
  · subst j
    exact last_coeff hn

theorem constant_eq (n : ℕ) :
    (R (n-1)*R (n+1)).coeff 0 = (R n ^ 2).coeff 0 := by
  simp [pow_two,row_coeff,row]

theorem outside_eq {n j : ℕ} (hn : 0 < n) (hj : 2*n < j) :
    (R (n-1)*R (n+1)).coeff j = (R n ^ 2).coeff j := by
  rw [cross_coeff,self_coeff,
      Ico_eq_empty_of_le (by omega : min (n-1) j + 1 ≤ j-(n+1)),
      Ico_eq_empty_of_le (by omega : min n j + 1 ≤ j-n),sum_empty,sum_empty]

theorem nonnegative (n j : ℕ) (hn : 0 < n) :
    (R n ^ 2).coeff j ≤ (R (n-1)*R (n+1)).coeff j := by
  by_cases h0 : j = 0
  · subst j; exact (constant_eq n).symm.le
  rcases le_or_gt j (2*n) with h | h
  · exact (positive hn (by omega) h).le
  · exact (outside_eq hn h).symm.le

theorem cubic_q_log_convex (n j : ℕ) (hn : 0 < n) :
    0 ≤ (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  rw [coeff_sub]
  exact sub_nonneg.mpr (nonnegative n j hn)

theorem cubic_strict (n j : ℕ) (hn : 0 < n) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff j ↔ 0 < j ∧ j ≤ 2*n := by
  rw [coeff_sub, sub_pos]
  constructor
  · intro h
    by_cases h0 : j = 0
    · subst j; exact False.elim ((ne_of_lt h) (constant_eq n).symm)
    by_cases he : 2*n < j
    · exact False.elim ((ne_of_lt h) (outside_eq hn he).symm)
    omega
  · rintro ⟨hj,hjn⟩
    exact positive hn hj hjn

end SunCubic

#print axioms SunCubic.cubic_q_log_convex
#print axioms SunCubic.cubic_strict

