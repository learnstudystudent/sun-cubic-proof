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

