import SunEndpoint

/-! Coefficient formulas, valid even for empty sums, and reflection of the interval. -/
namespace SunCubic
open Finset Polynomial

noncomputable def R (n : ℕ) : ℚ[X] := ∑ k ∈ range (n+1), C (row n k ^ 3) * X^k

theorem row_coeff (n j : ℕ) : (R n).coeff j = if j ≤ n then row n j ^ 3 else 0 := by
  unfold R
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp

theorem convolution (a b j : ℕ) :
    (R a * R b).coeff j =
      ∑ k ∈ Ico (j-b) (min a j + 1), (row a k * row b (j-k))^3 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (k : ℕ) := (R a).coeff k * (R b).coeff (j-k)
  have sub : Ico (j-b) (min a j + 1) ⊆ range (j+1) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]
    omega
  change ∑ k ∈ range (j+1), f k = _
  rw [← sum_subset (f := f) sub]
  · apply sum_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    simp only [f, row_coeff, show k ≤ a by omega, show j-k ≤ b by omega, ite_true, mul_pow]
  · intro k hk hnot
    rw [mem_range] at hk
    rw [mem_Ico] at hnot
    by_cases h : k ≤ a
    · have h' : ¬ j-k ≤ b := by omega
      simp only [f, row_coeff,h', ite_false, mul_zero]
    · simp [f,row_coeff,h]

theorem self_coeff (n j : ℕ) :
    (R n ^ 2).coeff j =
      ∑ k ∈ Ico (j-n) (min n j + 1), selfProd n k (j-k) := by
  rw [pow_two,convolution]
  rfl

theorem cross_coeff (n j : ℕ) :
    (R (n-1) * R (n+1)).coeff j =
      ∑ k ∈ Ico (j-(n+1)) (min (n-1) j + 1), leftProd n k (j-k) :=
  convolution _ _ _

theorem low_coeff {n j : ℕ} (hj : j < n) :
    (R (n-1) * R (n+1)).coeff j - (R n ^ 2).coeff j =
      ∑ k ∈ Ico 0 (j+1), (leftProd n k (j-k) - selfProd n k (j-k)) := by
  rw [cross_coeff,self_coeff,show j-(n+1) = 0 by omega,show j-n = 0 by omega,
    min_eq_right (by omega : j ≤ n-1),min_eq_right (by omega : j ≤ n),sum_sub_distrib]

theorem split_bot (f : ℕ → ℚ) {a b : ℕ} (ha : a < b) :
    ∑ k ∈ Ico a b, f k = f a + ∑ k ∈ Ico (a+1) b, f k := by
  rw [sum_Ico_eq_sub _ ha.le, sum_Ico_eq_sub _ ha, sum_range_succ]
  ring

theorem high_coeff {n x : ℕ} (hx : x < n) :
    (R (n-1) * R (n+1)).coeff (n+x) - (R n ^ 2).coeff (n+x) =
      (∑ k ∈ Ico (x+1) n, (leftProd n k (n+x-k) - selfProd n k (n+x-k))) +
      (leftProd n x n + extra n x - 2*selfProd n n x) := by
  rw [cross_coeff,self_coeff,show n+x-(n+1)=x-1 by omega,show n+x-n=x by omega,
      min_eq_left (by omega : n-1 ≤ n+x),min_eq_left (by omega : n ≤ n+x),
      show n-1+1=n by omega, sum_sub_distrib]
  have hl :
      (∑ k ∈ Ico (x-1) n, leftProd n k (n+x-k)) =
        extra n x + ∑ k ∈ Ico x n, leftProd n k (n+x-k) := by
    by_cases he : x = 0
    · subst x; simp [extra]
    rw [split_bot _ (show x-1 < n by omega), show x-1+1=x by omega,
      show n+x-(x-1)=n+1 by omega]
    simp [extra, he]
  rw [hl, split_bot (fun k => leftProd n k (n+x-k)) hx,
      sum_Ico_succ_top hx.le, split_bot (fun k => selfProd n k (n+x-k)) hx,
      show n+x-x=n by omega,show n+x-n=x by omega, self_symm n x n]
  ring

theorem last_coeff {n : ℕ} (hn : 0 < n) :
    (R n ^ 2).coeff (2*n) < (R (n-1)*R (n+1)).coeff (2*n) := by
  rw [cross_coeff,self_coeff,show 2*n-(n+1)=n-1 by omega,show 2*n-n=n by omega,
      min_eq_left (by omega : n-1 ≤ 2*n),min_eq_left (by omega : n ≤ 2*n),
      Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, sum_singleton, sum_singleton,
      show 2*n-(n-1)=n+1 by omega, show 2*n-n=n by omega]
  exact top_pos hn

theorem summed {n j a b : ℕ} (hn : 0 < n) (hab : a ≤ b) (hs : a+b = j+1) :
    (∑ k ∈ Ico a b, part n j k) =
      2 * norm n j * (∑ k ∈ Ico a b, (leftProd n k (j-k) - selfProd n k (j-k))) +
      (flux n j b - flux n j a) := by
  have eqpoint : ∀ k ∈ Ico a b, part n j k =
      norm n j * (leftProd n k (j-k) + leftProd n (j-k) k - 2*selfProd n k (j-k)) +
      (flux n j (k+1) - flux n j k) := by
    intro k hk
    rw [mem_Ico] at hk
    have H := pair_eq hn k (j-k)
    rwa [show k+(j-k)=j by omega] at H
  have rev : (∑ k ∈ Ico a b, leftProd n (j-k) k) =
      ∑ k ∈ Ico a b, leftProd n k (j-k) := by
    have T := sum_Ico_reflect (fun k => leftProd n k (j-k)) a (show b ≤ j+1 by omega)
    rw [show j+1-b=a by omega,show j+1-a=b by omega] at T
    refine Eq.trans ?_ T
    apply sum_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    rw [show j-(j-k)=k by omega]
  rw [sum_congr rfl eqpoint,sum_add_distrib,sum_Ico_sub _ hab,← mul_sum,
      sum_sub_distrib, sum_add_distrib, rev, ← mul_sum, sum_sub_distrib]
  ring

end SunCubic
