import SunCore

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
