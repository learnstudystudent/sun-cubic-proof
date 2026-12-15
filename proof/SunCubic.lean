import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strict coefficient positivity for cubic rising-binomial polynomials

Zhi-Wei Sun, A family of polynomials and related congruences and series,
Conjecture 1.1(i), second assertion restricted to exponent 3.
https://arxiv.org/html/2505.02767v4

Lean v4.36.0 and Mathlib v4.36.0.
Main statements at the end: SunCubic.sun_cubic, SunCubic.sun_cubic_strict
and SunCubic.sun_cubic_zero, all over Polynomial ℤ.
The certificate tables are polynomial expressions. Each identity is proved by
ring normalization and each sign is proved symbolically, without data files.
-/

/-! ## 01. Positive normalization, cubic correction, central and symmetric terms. -/

/-!
Exact rational arithmetic for a cubic rising-binomial Turán difference.
The variables in this file are rational. No division by a symbolic
quantity is built into the polynomial certificate.
-/
namespace SunCubic

def tri (h n : ℚ) : ℚ :=
  let a := h + n
  let u := (n+1)*a
  let v := n*(a+1)
  u^2 + u*v + v^2

def scale (h n : ℚ) := 24*h^4*n^2*(h+n)^2

def flow (h n y : ℚ) : ℚ :=
  let a := h+n
  let J := -3*h^3 + 7*h^2*n + 3*h*n^2 - 5*n^3
  tri h n*y*(24*h^2*n^2*a^2 + 2*h*a^4 + n*J*(y^2-1))

def symmTerm (h n d : ℚ) : ℚ :=
  let a := h+n
  n^3 * (((a+d)*(a+d+1))^3 + ((a-d)*(a-d+1))^3)
    - 2*(n+1)^3*((a+d)*(a-d))^3

def remTerm (h n d : ℚ) : ℚ :=
  let a := h+n
  scale h n * symmTerm h n d
    + ((a+d)*(h-d))^3 * flow h n (2*d+1)
    - ((a-d)*(h+d))^3 * flow h n (2*d-1)

def sqTerm (h n d : ℚ) : ℚ :=
  4*h^2*(h+n)^7*tri h n*(h-3*d^2)^2

def endTerm (h n : ℚ) : ℚ :=
  let a := n^3*(2*n*(2*n+1))^3 - 2*(n+1)^3*(4*n*h)^3
  let b := (2*n*h)^3 * flow h n (2*(n-h)-1)
  (2*h-1)^3 * (scale h n*a - b) + scale h n*n^6*(4*(2*n+1)*(2*h-n))^3

theorem flow_odd (h n y : ℚ) : flow h n (-y) = -flow h n y := by
  unfold flow
  simp only [neg_sq, mul_neg, neg_mul]

theorem rem_even (h n d : ℚ) : remTerm h n (-d) = remTerm h n d := by
  unfold remTerm symmTerm
  rw [show 2*(-d)+1 = -(2*d-1) by ring, show 2*(-d)-1 = -(2*d+1) by ring,
    flow_odd, flow_odd]
  ring

theorem scale_pos {h n : ℚ} (hh : 0 < h) (hn : 0 < n) : 0 < scale h n := by
  unfold scale
  positivity

theorem tri_pos {h n : ℚ} (hh : 0 < h) (hn : 0 < n) : 0 < tri h n := by
  unfold tri
  dsimp
  positivity

theorem sq_nonneg {h n : ℚ} (hh : 0 < h) (hn : 0 < n) (d : ℚ) :
    0 ≤ sqTerm h n d := by
  have ht := tri_pos hh hn
  unfold sqTerm
  positivity

theorem center_pos {h n : ℚ} (hh : 0 < h) (hn : 0 < n) :
    0 < remTerm h n 0 := by
  have he : remTerm h n 0 = sqTerm h n 0 := by
    unfold remTerm symmTerm scale flow sqTerm tri
    ring
  rw [he]
  have ht := tri_pos hh hn
  unfold sqTerm
  norm_num
  positivity

end SunCubic

/-! ## 02. Binomial identities, two convolution summands and the telescoping step. -/

/-! The two convolution summands and the exact integer binomial recurrences. -/
namespace SunCubic
open Finset Polynomial

def row (n k : ℕ) : ℚ := (Nat.choose (n+k) k : ℚ)
def base (n k : ℕ) : ℚ := row (n-1) k
def wt (n k l : ℕ) := (base n k * base n l)^3
def leftProd (n k l : ℕ) := (base n k * row (n+1) l)^3
def selfProd (n k l : ℕ) := (row n k * row n l)^3

def norm (n j : ℕ) : ℚ :=
  (n:ℚ)^6*((n:ℚ)+1)^3 * scale ((j:ℚ)/2) n

def flux (n j k : ℕ) : ℚ :=
  if k ≤ j then
    wt n k (j-k) * (((n:ℚ) + (j-k:ℕ)) * k)^3 *
      flow ((j:ℚ)/2) n ((k:ℚ) - (j-k:ℕ) - 1)
  else 0

def part (n j k : ℕ) : ℚ :=
  wt n k (j-k) * remTerm ((j:ℚ)/2) n (((k:ℚ)-(j-k:ℕ))/2)

theorem row_pos (n k : ℕ) : 0 < row n k := by
  unfold row
  exact_mod_cast (Nat.choose_pos (show k ≤ n+k by omega))

theorem wt_pos (n k l : ℕ) : 0 < wt n k l :=
  pow_pos (mul_pos (row_pos _ _) (row_pos _ _)) _

theorem norm_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) : 0 < norm n j := by
  have hs := scale_pos (show 0 < (j:ℚ)/2 by positivity) (show 0 < (n:ℚ) by positivity)
  unfold norm
  positivity

theorem self_symm (n k l : ℕ) : selfProd n k l = selfProd n l k := by
  unfold selfProd
  rw [mul_comm]

theorem wt_symm (n k l : ℕ) : wt n k l = wt n l k := by
  unfold wt
  rw [mul_comm]

theorem row_incN (n k : ℕ) :
    row (n+1) k * ((n:ℚ)+1) = row n k * ((n:ℚ)+k+1) := by
  have ht := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k = n+1 by omega] at ht
  unfold row
  rw [show n+1+k = n+k+1 by omega]
  exact_mod_cast ht.symm

theorem row_incK (n k : ℕ) :
    row n (k+1) * ((k:ℚ)+1) = row n k * ((n:ℚ)+k+1) := by
  have ht := Nat.add_one_mul_choose_eq (n+k) k
  unfold row
  rw [show n+(k+1) = n+k+1 by omega, mul_comm ((Nat.choose (n+k) k):ℚ)]
  exact_mod_cast ht.symm

theorem base_n {n : ℕ} (hn : 0 < n) (k : ℕ) :
    row n k * (n:ℚ) = base n k * ((n:ℚ)+k) := by
  have e : n-1+1 = n := by omega
  have he := row_incN (n-1) k
  rw [e, Nat.cast_sub hn, Nat.cast_one] at he
  simpa only [sub_add_cancel, show (n:ℚ)-1+k+1 = (n:ℚ)+k by ring, base] using he

theorem base_nn {n : ℕ} (hn : 0 < n) (k : ℕ) :
    row (n+1) k * ((n:ℚ)*((n:ℚ)+1)) =
      base n k * (((n:ℚ)+k)*((n:ℚ)+k+1)) := by
  linear_combination (n:ℚ) * row_incN n k + ((n:ℚ)+k+1) * base_n hn k

theorem base_k {n : ℕ} (hn : 0 < n) (k : ℕ) :
    base n (k+1) * ((k:ℚ)+1) = base n k * ((n:ℚ)+k) := by
  have he := row_incK (n-1) k
  rw [Nat.cast_sub hn, Nat.cast_one, show (n:ℚ)-1+k+1 = (n:ℚ)+k by ring] at he
  exact he

theorem prod_left {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    (n:ℚ)^6 * ((n:ℚ)+1)^3 * leftProd n k l =
      wt n k l * (n:ℚ)^3 * (((n:ℚ)+l)*((n:ℚ)+l+1))^3 := by
  unfold leftProd wt
  calc
    _ = (n:ℚ)^3 * (base n k * (row (n+1) l * ((n:ℚ)*((n:ℚ)+1))))^3 := by ring
    _ = _ := by rw [base_nn hn l]; ring

theorem prod_self {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    (n:ℚ)^6 * ((n:ℚ)+1)^3 * selfProd n k l =
      wt n k l * ((n:ℚ)+1)^3 * (((n:ℚ)+k)*((n:ℚ)+l))^3 := by
  unfold selfProd wt
  calc
    _ = ((n:ℚ)+1)^3 * ((row n k * (n:ℚ)) * (row n l * (n:ℚ)))^3 := by ring
    _ = _ := by rw [base_n hn k, base_n hn l]; ring

theorem prod_pair {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    (n:ℚ)^6 * ((n:ℚ)+1)^3 *
      (leftProd n k l + leftProd n l k - 2*selfProd n k l) =
    wt n k l * symmTerm (((k:ℚ)+l)/2) n (((k:ℚ)-l)/2) := by
  rw [mul_sub, mul_add, mul_left_comm _ (2:ℚ), prod_left hn, prod_left hn, prod_self hn,
      wt_symm n l k]
  unfold symmTerm
  dsimp only
  rw [show ((k:ℚ)+l)/2+n+(((k:ℚ)-l)/2) = (n:ℚ)+k by ring,
      show ((k:ℚ)+l)/2+n-(((k:ℚ)-l)/2) = (n:ℚ)+l by ring]
  ring

theorem transfer {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    wt n (k+1) l * (((n:ℚ)+l)*((k:ℚ)+1))^3 =
    wt n k (l+1) * (((n:ℚ)+k)*((l:ℚ)+1))^3 := by
  unfold wt
  rw [← mul_pow, ← mul_pow]
  congr 1
  linear_combination base n l * ((n:ℚ)+l) * base_k hn k -
    base n k * ((n:ℚ)+k) * base_k hn l

theorem next_flux {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    flux n (k+l) (k+1) = wt n k l * (((n:ℚ)+k)*l)^3 *
      flow (((k:ℚ)+l)/2) n ((k:ℚ)-l+1) := by
  cases l with
  | zero => simp [flux]
  | succ l =>
    unfold flux
    rw [ite_eq_left (by omega), show k+l.succ-(k+1) = l by omega]
    push_cast
    rw [transfer hn]
    rw [show (k:ℚ)+1-l-1 = (k:ℚ)-(l+1)+1 by ring]

theorem pair_eq {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    part n (k+l) k =
    norm n (k+l) * (leftProd n k l + leftProd n l k - 2*selfProd n k l)
      + (flux n (k+l) (k+1) - flux n (k+l) k) := by
  rw [next_flux hn]
  unfold part norm flux
  rw [ite_eq_left (by omega), show k+l-k = l by omega, Nat.cast_add]
  unfold remTerm
  dsimp only
  rw [show ((k:ℚ)+l)/2+n+(((k:ℚ)-l)/2) = (n:ℚ)+k by ring,
      show ((k:ℚ)+l)/2+n-(((k:ℚ)-l)/2) = (n:ℚ)+l by ring,
      show ((k:ℚ)+l)/2-(((k:ℚ)-l)/2) = (l:ℚ) by ring,
      show ((k:ℚ)+l)/2+(((k:ℚ)-l)/2) = (k:ℚ) by ring,
      show 2*(((k:ℚ)-l)/2) = (k:ℚ)-l by ring]
  linear_combination -scale (((k:ℚ)+l)/2) n * prod_pair hn k l

end SunCubic

/-! ## 03. Exact change of the convolution endpoints, including the leading coefficient. -/

/-! Bookkeeping for the two exceptional products at a truncated endpoint. -/
namespace SunCubic

def extra (n x : ℕ) : ℚ := if x = 0 then 0 else leftProd n (x-1) (n+1)

theorem row_double (n : ℕ) : row (n+1) (n+1) = 2 * row (n+1) n := by
  apply mul_right_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  have h := row_incK (n+1) n
  rw [Nat.cast_add,Nat.cast_one] at h
  linear_combination h

theorem extra_scaled {n : ℕ} (hn : 0 < n) (x : ℕ) :
    ((n:ℚ)+x-1)^3 * ((n:ℚ)^6 * ((n:ℚ)+1)^3 * extra n x) =
    wt n n x * (n:ℚ)^6 * (4*(2*(n:ℚ)+1)*x)^3 := by
  cases x with
  | zero => simp [extra]
  | succ x =>
    simp only [extra,Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, leftProd, row_double]
    rw [Nat.cast_succ, show (n:ℚ)+((x:ℚ)+1)-1 = n+(x:ℚ) by ring]
    unfold wt
    calc
      _ = (n:ℚ)^3 * (2 * (base n x * ((n:ℚ)+x)) *
                  (row (n+1) n * ((n:ℚ)*((n:ℚ)+1))))^3 := by ring
      _ = _ := by rw [← base_k hn, base_nn hn]; ring

theorem flux_end {n : ℕ} (_hn : 0 < n) (x : ℕ) :
    flux n (n+x) n = wt n n x * (((n:ℚ)+x)*n)^3 *
        flow (((n:ℚ)+x)/2) n ((n:ℚ)-x-1) := by
  simp only [flux, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, Nat.cast_add]

theorem flux_begin {n : ℕ} (hn : 0 < n) (x : ℕ) :
    flux n (n+x) (x+1) = -flux n (n+x) n := by
  rw [flux_end hn, Nat.add_comm n x, next_flux hn, wt_symm n x n, add_comm (x:ℚ) n,
      show (x:ℚ)-n+1 = -((n:ℚ)-x-1) by ring, flow_odd]
  ring

theorem boundary_eq {n : ℕ} (hn : 0 < n) (x : ℕ) :
    ((n:ℚ)+x-1)^3 *
      (norm n (n+x) * (leftProd n x n + extra n x - 2*selfProd n n x) - flux n (n+x) n) =
      wt n n x * endTerm (((n:ℚ)+x)/2) n := by
  rw [flux_end hn]
  unfold norm endTerm
  dsimp only
  rw [Nat.cast_add, show 2*(((n:ℚ)+x)/2) = n+(x:ℚ) by ring,
      show 2*((n:ℚ)-(((n:ℚ)+x)/2))-1 = (n:ℚ)-x-1 by ring,
      show 4*(n:ℚ)*(((n:ℚ)+x)/2) = 2*(n:ℚ)*((n:ℚ)+x) by ring,
      show 2*(n:ℚ)*(((n:ℚ)+x)/2) = ((n:ℚ)+x)*n by ring,
      show (n:ℚ)+x-n = (x:ℚ) by ring]
  have L := prod_left hn x n
  rw [wt_symm n x n] at L
  have S := prod_self hn n x
  have T := extra_scaled hn x
  linear_combination
    scale (((n:ℚ)+x)/2) n * (((n:ℚ)+x-1)^3 * (L - 2*S) + T)

theorem top_pos {n : ℕ} (hn : 0 < n) :
    selfProd n n n < leftProd n (n-1) (n+1) := by
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n:ℚ) := by linarith
  have hs := prod_self hn n n
  have hx := extra_scaled hn n
  simp only [extra, ne_of_gt hn, ite_false] at hx
  let a := ((n:ℚ)+1)*(2*(n:ℚ)-1)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  have hval :
      ((n:ℚ)+n-1)^3 * ((n:ℚ)^6*((n:ℚ)+1)^3 *
        (leftProd n (n-1) (n+1) - selfProd n n n)) =
      wt n n n * (4*(n:ℚ)^2)^3 * (3*a^2+3*a+1) := by
    dsimp [a]
    linear_combination hx - ((n:ℚ)+n-1)^3 * hs
  have hwt := wt_pos n n n
  have hpos := show 0 < wt n n n * (4*(n:ℚ)^2)^3 * (3*a^2+3*a+1) by positivity
  rw [← hval] at hpos
  have hp' : 0 < (n:ℚ)+n-1 := by linarith
  apply sub_pos.mp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos (by positivity)) (by positivity)

end SunCubic

/-! ## 04. Actual polynomial coefficients and reflection of an integer interval. -/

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

/-! ## 05. Truncation certificate, a polynomial in two nonnegative variables. -/

namespace SunCubic

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def edgeTable (x y : ℚ) : ℚ :=
  268959744*x^3 + 77856768*y^3 + ((y * (y * (y * (y * (1579343872 + (y * (14778712064 + (y * (84591804416 + (y * (330778148864 + (y * (933060411392 + (y * (1949795090432 + (y * (3042301706240 + (y * (3514440876032 + (y * (2925063569408 + (y * (1659992276992 + (y * (574762254336 + (y * 91502936064)))))))))))))))))))))))))) + (x * ((y * (y * (233570304 + (y * (5441101824 + (y * (57162268672 + (y * (361099296768 + (y * (1538521726976 + (y * (4685973618688 + (y * (10511537799168 + (y * (17550679998464 + (y * (21668396793856 + (y * (19271575928832 + (y * (11688633958400 + (y * (4324935598080 + (y * 735345377280)))))))))))))))))))))))))) + (x * ((y * (233570304 + (y * (6847242240 + (y * (85017329664 + (y * (610566373376 + (y * (2883072966656 + (y * (9574846660608 + (y * (23209327001600 + (y * (41738595860480 + (y * (55541870886912 + (y * (53379286433792 + (y * (35073142292480 + (y * (14076220538880 + (y * 2594747449344))))))))))))))))))))))))) + (x * ((y * (7892819968 + (y * (102162956288 + (y * (768928612352 + (y * (3779319586816 + (y * (12953572491264 + (y * (32271047294976 + (y * (59875061989376 + (y * (83210311696384 + (y * (84953384353792 + (y * (60276672561152 + (y * (26422998466560 + (y * 5347234283520))))))))))))))))))))))) + (x * ((3123707904 + (y * (68102078464 + (y * (657315987456 + (y * (3706640310272 + (y * (13639473577984 + (y * (34810890616832 + (y * (64224396902400 + (y * (88179593445376 + (y * (90769357275136 + (y * (67410454380544 + (y * (32052442300416 + (y * 7187441123328)))))))))))))))))))))) + (x * ((16110845952 + (y * (290057388032 + (y * (2275682066432 + (y * (10230041100288 + (y * (29251308093440 + (y * (56199920287744 + (y * (75546269319168 + (y * (73918643437568 + (y * (53633932591104 + (y * (26685490593792 + (y * 6640348692480)))))))))))))))))))) + (x * ((48571613184 + (y * (735829336064 + (y * (4761526681600 + (y * (17188688232448 + (y * (38047477202944 + (y * (53904775315456 + (y * (50586667712512 + (y * (33291059068928 + (y * (15923288211456 + (y * 4314271580160)))))))))))))))))) + (x * ((94730452992 + (y * (1201439932416 + (y * (6344125349888 + (y * (18032116498432 + (y * (29848939659264 + (y * (29395343900672 + (y * (17619983269888 + (y * (7169170735104 + (y * 1975145988096)))))))))))))))) + (x * ((124780019712 + (y * (1300563099648 + (y * (5450176397312 + (y * (11677198712832 + (y * (13448999075840 + (y * (8135888601088 + (y * (2634886938624 + (y * 625421058048)))))))))))))) + (x * ((112305635328 + (y * (931665805312 + (y * (2951898202112 + (y * (4403250593792 + (y * (3050724917248 + (y * (854455222272 + (y * 130610626560)))))))))))) + (x * ((68117594112 + (y * (426968088576 + (y * (939793580032 + (y * (833129283584 + (y * (240044212224 + (y * 16206790656)))))))))) + (x * ((26612858880 + (y * (115085410304 + (y * (148302200832 + (y * (50960793600 + (y * 905969664)))))))) + (x * ((6039797760 + (y * (14847836160 + (y * 6744440832)))) + (x * (603979776 + (y * 402653184))))))))))))))))))))))))))))

theorem edgeTable_pos {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x ∨ 0 < y) :
    0 < edgeTable x y := by
  unfold edgeTable
  rcases hp with h | h <;> positivity

theorem edge_identity (x y : ℚ) :
    4096 * endTerm (x+y+1/2) (x+2*y+1) =
      (x+y+1/2)^3 * (x+2*y+1)^2 * edgeTable x y := by
  unfold endTerm scale flow tri edgeTable
  ring

end SunCubic

/-! ## 06. Remove the central square and divide out four times d squared. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def residual (h n d : ℚ) : ℚ :=
  ((h * (h * ((n * (n * (n * (n * (n * (n * (n * (n * (n * (99 + (n * (198 + (n * 99))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (n * (261 + (n * (639 + (n * (396 + (n * 18)))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (87 + (n * (477 + (n * (513 + (n * 90))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (-351 + (n * (-390 + (n * (189 + (n * 144)))))))))))) + (h * ((n * (n * (n * (n * (n * (-486 + (n * (-507 + (n * 153))))))))) + (h * ((n * (n * (n * (n * (-324 + (n * (186 + (n * (693 + (n * -252)))))))))) + (h * ((n * (n * (n * (-177 + (n * (429 + (n * (945 + (n * -252))))))))) + (h * ((n * (n * (-87 + (n * (210 + (n * 639)))))) + (h * ((n * (-27 + (n * (69 + (n * (288 + (n * 144))))))) + (h * ((-3 + (n * (27 + (n * (99 + (n * 90)))))) + (h * (6 + (n * (18 + (n * 18)))))))))))))))))))))))))) + (d * (d * (((n * (n * (n * (n * (n * (n * (n * (n * (n * (30 + (n * (60 + (n * 30))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (n * (-177 + (n * (-600 + (n * (-699 + (n * -276)))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (-338 + (n * (-1083 + (n * (-1140 + (n * (-324 + (n * 81))))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (159 + (n * (1036 + (n * (2142 + (n * (1755 + (n * 513)))))))))))))) + (h * ((n * (n * (n * (n * (n * (520 + (n * (2638 + (n * (5070 + (n * (4254 + (n * 1296))))))))))))) + (h * ((n * (n * (n * (n * (294 + (n * (1179 + (n * (2193 + (n * (2646 + (n * 1512)))))))))))) + (h * ((n * (n * (n * (84 + (n * (97 + (n * (-918 + (n * (-1206 + (n * 378))))))))))) + (h * ((n * (n * (45 + (n * (334 + (n * (-561 + (n * (-2544 + (n * -1134)))))))))) + (h * ((n * (24 + (n * (312 + (n * (-48 + (n * (-1782 + (n * -1512))))))))) + (h * ((3 + (n * (75 + (n * (-162 + (n * (-882 + (n * -864)))))))) + (h * ((n * (-90 + (n * (-270 + (n * -243))))) + (h * (-9 + (n * (-27 + (n * -27)))))))))))))))))))))))))) + (d * (d * (((n * (n * (n * (n * (n * (n * (n * (90 + (n * (450 + (n * (690 + (n * (390 + (n * 60))))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (33 + (n * (-24 + (n * (-303 + (n * (-522 + (n * -276)))))))))))))) + (h * ((n * (n * (n * (n * (n * (-165 + (n * (-1311 + (n * (-3250 + (n * (-3240 + (n * -1176))))))))))))) + (h * ((n * (n * (n * (n * (-121 + (n * (-621 + (n * (-1737 + (n * (-2196 + (n * -960)))))))))))) + (h * ((n * (n * (n * (-22 + (n * (390 + (n * (1394 + (n * (1266 + (n * 300))))))))))) + (h * ((n * (n * (-3 + (n * (120 + (n * (531 + (n * (738 + (n * 300)))))))))) + (h * ((n * (-7 + (n * (-153 + (n * (-606 + (n * (-792 + (n * -336))))))))) + (h * (-1 + (n * (-63 + (n * (-255 + (n * (-396 + (n * -216)))))))))))))))))))))) + (d * (d * ((n * (n * (n * (n * (n * (n * (90 + (n * (360 + (n * (450 + (n * 180)))))))))))) + (h * ((n * (n * (n * (n * (n * (36 + (n * (234 + (n * (450 + (n * 252))))))))))) + (h * ((n * (n * (n * (n * (-150 + (n * (-624 + (n * (-792 + (n * -288)))))))))) + (h * ((n * (n * (n * (-90 + (n * (-504 + (n * (-900 + (n * -504))))))))) + (h * ((n * (n * (12 + (n * (60 + (n * (54 + (n * -36)))))))) + (h * (n * (18 + (n * (90 + (n * (162 + (n * 108))))))))))))))))))))))))))

theorem residual_eq (h n d : ℚ) :
    remTerm h n d = sqTerm h n d + 4*d^2*residual h n d := by
  unfold remTerm symmTerm scale flow sqTerm tri residual
  ring

end SunCubic

/-! ## 07. Split the residual polynomial into five homogeneous parts. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def degree11 (h n : ℚ) : ℚ :=
  ((n * (n * (n * (n * (n * (n * (n * (90 + (n * (n * 30)))))))))) + (h * ((n * (n * (n * (n * (n * (n * (33 + (n * (n * -177))))))))) + (h * ((n * (n * (n * (n * (n * (-165 + (n * (n * (-338 + (n * (n * 99))))))))))) + (h * ((n * (n * (n * (n * (-121 + (n * (n * (159 + (n * (n * 261)))))))))) + (h * ((n * (n * (n * (-22 + (n * (n * (520 + (n * (n * 87))))))))) + (h * ((n * (n * (-3 + (n * (n * (294 + (n * (n * -351)))))))) + (h * ((n * (-7 + (n * (n * (84 + (n * (n * -486))))))) + (h * ((-1 + (n * (n * (45 + (n * (n * -324)))))) + (h * ((n * (24 + (n * (n * -177)))) + (h * ((3 + (n * (n * -87))) + (h * ((n * -27) + (h * -3))))))))))))))))))))))

def degree12 (h n : ℚ) : ℚ :=
  ((n * (n * (n * (n * (n * (n * (90 + (n * (n * (450 + (n * (n * 60)))))))))))) + (h * ((n * (n * (n * (n * (n * (36 + (n * (n * (-24 + (n * (n * -600))))))))))) + (h * ((n * (n * (n * (n * (-150 + (n * (n * (-1311 + (n * (n * (-1083 + (n * (n * 198))))))))))))) + (h * ((n * (n * (n * (-90 + (n * (n * (-621 + (n * (n * (1036 + (n * (n * 639)))))))))))) + (h * ((n * (n * (12 + (n * (n * (390 + (n * (n * (2638 + (n * (n * 477))))))))))) + (h * ((n * (18 + (n * (n * (120 + (n * (n * (1179 + (n * (n * -390)))))))))) + (h * ((n * (n * (-153 + (n * (n * (97 + (n * (n * -507)))))))) + (h * ((n * (-63 + (n * (n * (334 + (n * (n * 186))))))) + (h * ((n * (n * (312 + (n * (n * 429))))) + (h * ((n * (75 + (n * (n * 210)))) + (h * ((n * (n * 69)) + (h * ((n * 27) + (h * 6))))))))))))))))))))))))

def degree13 (h n : ℚ) : ℚ :=
  ((n * (n * (n * (n * (n * (n * (n * (360 + (n * (n * (690 + (n * (n * 30))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (234 + (n * (n * (-303 + (n * (n * -699)))))))))))) + (h * ((n * (n * (n * (n * (n * (-624 + (n * (n * (-3250 + (n * (n * (-1140 + (n * (n * 99)))))))))))))) + (h * ((n * (n * (n * (n * (-504 + (n * (n * (-1737 + (n * (n * (2142 + (n * (n * 396))))))))))))) + (h * ((n * (n * (n * (60 + (n * (n * (1394 + (n * (n * (5070 + (n * (n * 513)))))))))))) + (h * ((n * (n * (90 + (n * (n * (531 + (n * (n * (2193 + (n * (n * 189))))))))))) + (h * ((n * (n * (n * (-606 + (n * (n * (-918 + (n * (n * 153))))))))) + (h * ((n * (n * (-255 + (n * (n * (-561 + (n * (n * 693)))))))) + (h * ((n * (n * (n * (-48 + (n * (n * 945)))))) + (h * ((n * (n * (-162 + (n * (n * 639))))) + (h * ((n * (-90 + (n * (n * 288)))) + (h * ((-9 + (n * (n * 99))) + (h * (n * 18)))))))))))))))))))))))))

def degree14 (h n : ℚ) : ℚ :=
  ((n * (n * (n * (n * (n * (n * (n * (n * (450 + (n * (n * 390))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (450 + (n * (n * (-522 + (n * (n * -276))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (-792 + (n * (n * (-3240 + (n * (n * -324)))))))))))) + (h * ((n * (n * (n * (n * (n * (-900 + (n * (n * (-2196 + (n * (n * (1755 + (n * (n * 18)))))))))))))) + (h * ((n * (n * (n * (n * (54 + (n * (n * (1266 + (n * (n * (4254 + (n * (n * 90))))))))))))) + (h * ((n * (n * (n * (162 + (n * (n * (738 + (n * (n * (2646 + (n * (n * 144)))))))))))) + (h * ((n * (n * (n * (n * (-792 + (n * (n * -1206))))))) + (h * ((n * (n * (n * (-396 + (n * (n * (-2544 + (n * (n * -252))))))))) + (h * ((n * (n * (n * (n * (-1782 + (n * (n * -252))))))) + (h * ((n * (n * (n * -882))) + (h * ((n * (n * (-270 + (n * (n * 144))))) + (h * ((n * (-27 + (n * (n * 90)))) + (h * (n * (n * 18))))))))))))))))))))))))))

def degree15 (h n : ℚ) : ℚ :=
  ((n * (n * (n * (n * (n * (n * (n * (n * (n * (180 + (n * (n * 60)))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (n * (252 + (n * (n * -276))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (n * (-288 + (n * (n * (-1176 + (n * (n * 81))))))))))))) + (h * ((n * (n * (n * (n * (n * (n * (-504 + (n * (n * (-960 + (n * (n * 513)))))))))))) + (h * ((n * (n * (n * (n * (n * (-36 + (n * (n * (300 + (n * (n * 1296))))))))))) + (h * ((n * (n * (n * (n * (108 + (n * (n * (300 + (n * (n * 1512)))))))))) + (h * ((n * (n * (n * (n * (n * (-336 + (n * (n * 378)))))))) + (h * ((n * (n * (n * (n * (-216 + (n * (n * -1134))))))) + (h * ((n * (n * (n * (n * (n * -1512))))) + (h * ((n * (n * (n * (n * -864)))) + (h * ((n * (n * (n * -243))) + (h * (n * (n * -27))))))))))))))))))))))))


theorem homog (h n d : ℚ) :
    residual (d*h) (d*n) d = d^11 * (
      degree11 h n + d * degree12 h n + d^2 * (
        degree13 h n + d * degree14 h n + d^2 * degree15 h n)) := by
  unfold residual degree11 degree12 degree13 degree14 degree15
  ring

end SunCubic

/-! ## 08. Positive table for the constant contribution in the new basis. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tabL (x y : ℚ) : ℚ :=
  ((523046 + (y * (2326653 + (y * (4760710 + (y * (5868552 + (y * (4803628 + (y * (2717462 + (y * (1072600 + (y * (290940 + (y * (51798 + (y * (5457 + (y * 258)))))))))))))))))))) + (x * ((4239213 + (y * (17521129 + (y * (32997970 + (y * (37014782 + (y * (27195898 + (y * (13581710 + (y * (4634214 + (y * (1056958 + (y * (152181 + (y * (12213 + (y * 396)))))))))))))))))))) + (x * ((15269959 + (y * (58434958 + (y * (100799994 + (y * (102184644 + (y * (66745623 + (y * (29034315 + (y * (8404472 + (y * (1568732 + (y * (175362 + (y * (10035 + (y * 198)))))))))))))))))))) + (x * ((31984540 + (y * (112294244 + (y * (175423242 + (y * (158380352 + (y * (90189345 + (y * (33253073 + (y * (7843370 + (y * (1122916 + (y * (86427 + (y * 2619)))))))))))))))))) + (x * ((43425826 + (y * (138117949 + (y * (192336609 + (y * (151487640 + (y * (73095080 + (y * (21913055 + (y * (3942071 + (y * (383532 + (y * 15138)))))))))))))))) + (x * ((40468607 + (y * (114701687 + (y * (139426764 + (y * (93106334 + (y * (36525533 + (y * (8339205 + (y * (1015344 + (y * 50190)))))))))))))) + (x * ((26746325 + (y * (66083988 + (y * (68114909 + (y * (37000008 + (y * (11056791 + (y * (1707432 + (y * 105375)))))))))))) + (x * ((12769848 + (y * (26656852 + (y * (22322252 + (y * (9234588 + (y * (1866624 + (y * 146076)))))))))) + (x * ((4441044 + (y * (7471080 + (y * (4744524 + (y * (1324896 + (y * 135588)))))))) + (x * ((1121776 + (y * (1409600 + (y * (598536 + (y * 84144)))))) + (x * ((200608 + (y * (164640 + (y * 34608)))) + (x * ((23328 + (y * 9216)) + (x * 1344))))))))))))))))))))))))

theorem tabL_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < tabL x y := by
  unfold tabL
  positivity

theorem tabL_id (x y : ℚ) :
    tabL x y = 2*degree11 (x+1) (x+y+2) + degree12 (x+1) (x+y+2) := by
  unfold tabL degree11 degree12
  ring

end SunCubic

/-! ## 09. Nonnegative table multiplied by twice d minus one. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tabM (x y : ℚ) : ℚ :=
  ((424968 + (y * (1799265 + (y * (3593172 + (y * (4424814 + (y * (3687374 + (y * (2153196 + (y * (885234 + (y * (251422 + (y * (46986 + (y * (5199 + (y * 258)))))))))))))))))))) + (x * ((3574275 + (y * (14093517 + (y * (25963770 + (y * (29128582 + (y * (21779178 + (y * (11203518 + (y * (3967406 + (y * (942702 + (y * (141519 + (y * (11817 + (y * 396)))))))))))))))))))) + (x * ((13343169 + (y * (48712836 + (y * (82275672 + (y * (83476272 + (y * (55468971 + (y * (24813159 + (y * (7431882 + (y * (1438788 + (y * (166668 + (y * (9837 + (y * 198)))))))))))))))))))) + (x * ((29008644 + (y * (96897232 + (y * (148103904 + (y * (133819656 + (y * (77494997 + (y * (29350821 + (y * (7149120 + (y * (1058572 + (y * (84123 + (y * 2619)))))))))))))))))) + (x * ((41006000 + (y * (123420741 + (y * (167778063 + (y * (132154762 + (y * (64827570 + (y * (19952859 + (y * (3702905 + (y * (372054 + (y * 15138)))))))))))))))) + (x * ((39929445 + (y * (106261779 + (y * (125635356 + (y * (83805078 + (y * (33417555 + (y * (7832721 + (y * (983580 + (y * 50190)))))))))))))) + (x * ((27649971 + (y * (63509766 + (y * (63376965 + (y * (34342608 + (y * (10432761 + (y * (1654782 + (y * 105375)))))))))))) + (x * ((13826316 + (y * (26537220 + (y * (21408852 + (y * (8826444 + (y * (1815084 + (y * 146076)))))))))) + (x * ((5001300 + (y * (7659576 + (y * (4668564 + (y * (1299648 + (y * 135588)))))))) + (x * ((1290864 + (y * (1469072 + (y * (598512 + (y * 84144)))))) + (x * ((228736 + (y * (170592 + (y * 34608)))) + (x * ((25344 + (y * 9216)) + (x * 1344))))))))))))))))))))))))

theorem tabM_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabM x y := by
  unfold tabM
  positivity

theorem tabM_id (x y : ℚ) :
    tabM x y = degree12 (x+1) (x+y+2) := by
  unfold tabM degree12
  ring

end SunCubic

/-! ## 10. Three bivariate tables encoding the two completed squares. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tabA (x y : ℚ) : ℚ :=
  ((53136758 + (y * (202808832 + (y * (349767376 + (y * (367019244 + (y * (225505450 + (y * (67884824 + (y * (5580586 + (y * (1414514 + (y * (26796 + (y * (43902 + (y * 14550)))))))))))))))))))) + (x * ((516594690 + (y * (1900083016 + (y * (3181930228 + (y * (3256299104 + (y * (2312116408 + (y * (1047317426 + (y * (309351352 + (y * (67981684 + (y * (11634945 + (y * (1525023 + (y * (131022 + (y * 5046)))))))))))))))))))))) + (x * ((2200202218 + (y * (7670408824 + (y * (12189901296 + (y * (11800268664 + (y * (7823569656 + (y * (3751338210 + (y * (1239528266 + (y * (276029018 + (y * (44141103 + (y * (4728189 + (y * (291450 + (y * 5742)))))))))))))))))))))) + (x * ((5455797550 + (y * (17692186136 + (y * (26055048840 + (y * (23174177936 + (y * (13884011058 + (y * (5854081868 + (y * (1740675758 + (y * (352726536 + (y * (45173880 + (y * (3162276 + (y * 86130)))))))))))))))))))) + (x * ((8884402126 + (y * (26307476266 + (y * (35109163896 + (y * (27940875282 + (y * (14669118140 + (y * (5248918394 + (y * (1263432792 + (y * (192996102 + (y * (16475886 + (y * 575244)))))))))))))))))) + (x * ((10150760960 + (y * (26926455224 + (y * (31826198886 + (y * (22041600452 + (y * (9797163206 + (y * (2843179488 + (y * (518137722 + (y * (52990308 + (y * 2259738)))))))))))))))) + (x * ((8464943342 + (y * (19694823070 + (y * (20084673434 + (y * (11707823682 + (y * (4211424138 + (y * (926454474 + (y * (113423814 + (y * 5818734)))))))))))))) + (x * ((5270780276 + (y * (10490950216 + (y * (8934646772 + (y * (4191271632 + (y * (1140062268 + (y * (168595560 + (y * 10384668)))))))))))) + (x * ((2473104456 + (y * (4080882552 + (y * (2776588992 + (y * (979377096 + (y * (178561584 + (y * 13285944)))))))))) + (x * ((870099760 + (y * (1140408528 + (y * (579658728 + (y * (136279584 + (y * 12459096)))))))) + (x * ((224223360 + (y * (218697120 + (y * (73706400 + (y * 8644320)))))) + (x * ((40159200 + (y * (25924608 + (y * 4343040)))) + (x * ((4476672 + (y * 1436544)) + (x * 233856))))))))))))))))))))))))))

theorem tabA_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabA x y := by
  unfold tabA
  positivity

def tabU (x y : ℚ) : ℚ :=
  ((y * (y * (y * (y * (1516572 + (y * (2898738 + (y * (2192712 + (y * (y * (y * (y * (y * 258)))))))))))))) + (x * ((y * (y * (y * (y * (y * (5947794 + (y * (6260580 + (y * (2777904 + (y * (706377 + (y * (104337 + (y * (8010 + (y * 222))))))))))))))))) + (x * (y * (y * (y * (y * (y * (y * (2719446 + (y * (1940424 + (y * (437499 + (y * (43005 + (y * 1038))))))))))))))))))

theorem tabU_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabU x y := by
  unfold tabU
  positivity

def tabV (_x y : ℚ) : ℚ :=
  (y * (y * (y * (y * (y * (y * (y * (990120 + (y * (286230 + (y * (52263 + (y * 5520)))))))))))))

theorem tabV_sign {x y : ℚ} (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabV x y := by
  unfold tabV
  positivity

theorem tabA_id (x y : ℚ) :
    tabA x y = 58*degree13 (x+1) (x+y+2) - 29*tabU x y - 24*tabV x y := by
  unfold tabA tabU tabV degree13
  ring

end SunCubic

/-! ## 11. Remaining middle coefficient. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tabB (x y : ℚ) : ℚ :=
  ((597258 + (y * (2359869 + (y * (3419928 + (y * 1601646)))))) + (x * ((6519531 + (y * (25501167 + (y * (39666978 + (y * (29622066 + (y * 7045434)))))))) + (x * ((29488869 + (y * (111414573 + (y * (172769040 + (y * (141553890 + (y * (62767818 + (y * (11023920 + (y * (y * (y * (y * (y * (y * 54))))))))))))))))) + (x * ((74694171 + (y * (267266763 + (y * (396271674 + (y * (319836678 + (y * (153323484 + (y * (44306700 + (y * (7517088 + (y * (782160 + (y * (93921 + (y * (16185 + (y * (1350 + (y * 18)))))))))))))))))))))) + (x * ((120147717 + (y * (400827186 + (y * (552991248 + (y * (417969894 + (y * (192218904 + (y * (56834052 + (y * (11409948 + (y * (1686042 + (y * (189159 + (y * (13050 + (y * 288)))))))))))))))))))) + (x * ((130894218 + (y * (401614830 + (y * (504713034 + (y * (345762966 + (y * (144324084 + (y * (39048984 + (y * (7161366 + (y * (897402 + (y * (68202 + (y * 2034)))))))))))))))))) + (x * ((99818316 + (y * (278006424 + (y * (312177192 + (y * (188824452 + (y * (68920800 + (y * (16075068 + (y * (2427360 + (y * (218232 + (y * 8316)))))))))))))))) + (x * ((53929896 + (y * (134528832 + (y * (132444276 + (y * (69074988 + (y * (21356244 + (y * (4065396 + (y * (450072 + (y * 21672)))))))))))))) + (x * ((20522640 + (y * (45213600 + (y * (38298888 + (y * (16847688 + (y * (4258128 + (y * (604800 + (y * 37296)))))))))))) + (x * ((5358000 + (y * (10277952 + (y * (7371192 + (y * (2677704 + (y * (516960 + (y * 42336)))))))))) + (x * ((906432 + (y * (1495872 + (y * (904368 + (y * (261504 + (y * 30528)))))))) + (x * ((88224 + (y * (125088 + (y * (65664 + (y * 12672)))))) + (x * (3648 + (y * (4608 + (y * 2304))))))))))))))))))))))))))))

theorem tabB_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabB x y := by
  unfold tabB
  positivity

theorem tabB_id (x y : ℚ) :
    tabB x y = degree14 (x+1) (x+y+2) + tabU x y + tabV x y := by
  unfold tabB tabU tabV degree14
  ring

end SunCubic

/-! ## 12. Remaining leading coefficient. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tabC (x y : ℚ) : ℚ :=
  ((37309248 + (y * (194358528 + (y * (445890960 + (y * (603392112 + (y * (504097056 + (y * (269313552 + (y * (99853344 + (y * (20652312 + (y * (2978562 + (y * (215253 + (y * (192 + (y * 576)))))))))))))))))))))) + (x * ((366306624 + (y * (1764665568 + (y * (3714326496 + (y * (4562478432 + (y * (3659609088 + (y * (1877418000 + (y * (633388896 + (y * (146321856 + (y * (22485096 + (y * (2157768 + (y * (113904 + (y * 2448)))))))))))))))))))))) + (x * ((1586402064 + (y * (7078287600 + (y * (13666288464 + (y * (15220875312 + (y * (10913801760 + (y * (5291530848 + (y * (1697992272 + (y * (353433312 + (y * (48963528 + (y * (4306680 + (y * (220032 + (y * 3888)))))))))))))))))))))) + (x * ((4020162624 + (y * (16557512256 + (y * (29144981952 + (y * (29179369728 + (y * (18489177216 + (y * (7752580992 + (y * (2171327616 + (y * (397880064 + (y * (44980416 + (y * (2763072 + (y * 67392)))))))))))))))))))) + (x * ((6676643088 + (y * (25227674928 + (y * (40084787520 + (y * (35578431936 + (y * (19547874144 + (y * (6903068832 + (y * (1562746176 + (y * (217200960 + (y * (16610832 + (y * 522288)))))))))))))))))) + (x * ((7697050848 + (y * (26462536704 + (y * (37448282880 + (y * (28905346944 + (y * (13399971264 + (y * (3827900160 + (y * (656774784 + (y * (61513344 + (y * 2382048)))))))))))))))) + (x * ((6344506368 + (y * (19642144896 + (y * (24318967104 + (y * (15895136448 + (y * (5973581952 + (y * (1294568064 + (y * (149615424 + (y * 7076160)))))))))))))) + (x * ((3781345536 + (y * (10405817856 + (y * (11000054016 + (y * (5856680448 + (y * (1674679680 + (y * (244871424 + (y * 14297472)))))))))))) + (x * ((1622009088 + (y * (3902204160 + (y * (3399349248 + (y * (1386150912 + (y * (268510464 + (y * 19885824)))))))))) + (x * ((489470976 + (y * (1007142912 + (y * (683228160 + (y * (190439424 + (y * 18786816)))))))) + (x * ((98813952 + (y * (168708096 + (y * (80206848 + (y * 11529216)))))) + (x * ((11999232 + (y * (16257024 + (y * 4147200)))) + (x * (663552 + (y * 663552))))))))))))))))))))))))))

theorem tabC_sign {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tabC x y := by
  unfold tabC
  positivity

theorem tabC_id (x y : ℚ) :
    tabC x y = 48*degree15 (x+1) (x+y+2) - 24*tabU x y - 29*tabV x y := by
  unfold tabC tabU tabV degree15
  ring

end SunCubic

/-! ## 13. Recombine the seven tables. Any positive half-integer d is allowed. -/

namespace SunCubic
set_option maxHeartbeats 0
set_option maxRecDepth 20000


def joined (x y d : ℚ) : ℚ :=
    696*tabL x y + 696*(2*d-1)*tabM x y + d^2*(
      24*tabA x y + 1392*d*tabB x y + 29*d^2*tabC x y +
      696*tabU x y*(d-1)^2 + tabV x y*(29*d-24)^2)

theorem joined_identity (x y d : ℚ) :
    1392*residual (d*(x+1)) (d*(x+y+2)) d = d^11 * joined x y d := by
  rw [homog]
  unfold joined
  rw [tabL_id,tabM_id,tabA_id,tabB_id,tabC_id]
  ring

theorem joined_positive {x y d : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 1/2 ≤ d) :
    0 < residual (d*(x+1)) (d*(x+y+2)) d := by
  have hD : 0 < d := by linarith
  have h1 : 0 ≤ 2*d-1 := by linarith
  have pL := tabL_sign hx hy
  have pM := tabM_sign hx hy
  have pA := tabA_sign hx hy
  have pB := tabB_sign hx hy
  have pC := tabC_sign hx hy
  have pU := tabU_sign hx hy
  have pV := tabV_sign hx hy
  have pos : 0 < joined x y d := by
    unfold joined
    positivity
  have ht := mul_pos (show 0 < d^11 by positivity) pos
  rw [← joined_identity] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

theorem all_distinct {h n d : ℚ} (hd : 1/2 ≤ d) (hk : d ≤ h) (hl : h+d ≤ n) :
    0 < remTerm h n d := by
  have hp : 0 < d := by linarith
  have hr := joined_positive (div_nonneg (sub_nonneg.mpr hk) hp.le)
    (div_nonneg (sub_nonneg.mpr hl) hp.le) hd
  rw [show d*((h-d)/d+1) = h by field_simp; ring,
      show d*((h-d)/d+(n-(h+d))/d+2) = n by field_simp; ring] at hr
  rw [residual_eq]
  exact add_pos_of_nonneg_of_pos
    (sq_nonneg (by linarith) (by linarith) _) (by positivity)

end SunCubic

/-! ## 14. Apply signs at integer indices and at a truncated endpoint. -/

namespace SunCubic

theorem edge_pos {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x ∨ 0 < y) :
    0 < endTerm (x+y+1/2) (x+2*y+1) := by
  have h1 := edge_identity x y
  have h2 := mul_pos (show 0 < (x+y+1/2)^3 * (x+2*y+1)^2 by positivity) (edgeTable_pos hx hy hp)
  rw [← h1] at h2
  linarith only [h2]

theorem inside_pos_right {n k l : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hlk : l ≤ k) (hj : 0 < k+l) :
    0 < remTerm (((k:ℚ)+l)/2) n (((k:ℚ)-l)/2) := by
  have hk : (k:ℚ) ≤ n := by exact_mod_cast hkn
  have hl : (0:ℚ) ≤ l := by positivity
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hj' : (0:ℚ) < (k:ℚ) + l := by exact_mod_cast hj
  rcases Nat.eq_or_lt_of_le hlk with h | h
  · subst k
    rw [sub_self,zero_div]
    exact center_pos (by linarith) hn'
  have hv : (l:ℚ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
  exact all_distinct (by linarith) (by linarith) (by linarith)

theorem inside_pos {n k l : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hln : l ≤ n) (hj : 0 < k+l) :
    0 < remTerm (((k:ℚ)+l)/2) n (((k:ℚ)-l)/2) := by
  rcases le_total l k with h | h
  · exact inside_pos_right hn hkn h hj
  · rw [add_comm (k:ℚ), show ((k:ℚ)-l)/2 = -(((l:ℚ)-k)/2) by ring, rem_even]
    exact inside_pos_right hn hln h (by omega)

theorem truncated_pos {n x : ℕ} (hn : 1 < n) (hx : x < n) :
    0 < endTerm (((n:ℚ)+x)/2) n := by
  have hx' : (x:ℚ) + 1 ≤ n := by exact_mod_cast (show x+1 ≤ n by omega)
  have hn' : (1:ℚ) < n := by exact_mod_cast hn
  let y := ((n:ℚ) - x - 1)/2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hp : 0 < (x:ℚ) ∨ 0 < y := by
    by_cases h : 0 < (x:ℚ)
    · exact Or.inl h
    · right; dsimp [y]; linarith
  have h := edge_pos (show 0 ≤ (x:ℚ) by positivity) hy hp
  rw [show (x:ℚ)+y+1/2 = ((n:ℚ)+x)/2 by dsimp [y]; ring,
      show (x:ℚ)+2*y+1 = n by dsimp [y]; ring] at h
  exact h

end SunCubic

/-! ## 15. Sum the identities and cover every coefficient of the rational polynomial. -/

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

/-! ## 16. The final statement in the integer polynomial ring. -/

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

/-- The same strict statement with the rising-binomial sum written out. -/
theorem sun_cubic_explicit (n j : ℕ) (hn : 0 < n) :
    let P : ℕ → Polynomial ℤ :=
      fun r => ∑ k ∈ Finset.range (r+1),
        Polynomial.C ((Nat.choose (r+k) k : ℤ)^3) * Polynomial.X^k
    0 < (P (n-1)*P (n+1) - P n^2).coeff j ↔ 1 ≤ j ∧ j ≤ 2*n :=
  SunCubic.sun_cubic_strict n j hn

#print axioms sun_cubic_explicit
