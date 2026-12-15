import SunBinom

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
