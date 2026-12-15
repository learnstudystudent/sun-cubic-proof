import SunNear
import SunFar
import SunEdge

/-! Transfer the three polynomial identities to all integer index choices. -/
namespace SunCubic

theorem near_pos {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < remTerm (x+1/2) (x+y+1) (1/2) := by
  have h1 := near_identity x y
  have h2 := nearTable_pos hx hy
  have h3 := sq_nonneg (show 0 < x+1/2 by linarith) (show 0 < x+y+1 by linarith) (1/2)
  linarith

theorem far_pos {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < remTerm (x+z+1) (x+y+2*z+2) (z+1) := by
  have h1 := far_identity x y z
  have h2 := mul_pos (show 0 < (z+1)^2 by positivity) (farTable_pos hx hy hz)
  rw [← h1] at h2
  have h3 := sq_nonneg (show 0 < x+z+1 by linarith) (show 0 < x+y+2*z+2 by linarith) (z+1)
  linarith only [h2,h3]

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
  by_cases e : k = l+1
  · have e' : (k:ℚ) = l+1 := by exact_mod_cast e
    have t := near_pos hl (sub_nonneg.mpr hk)
    rw [show (l:ℚ)+1/2 = ((k:ℚ)+l)/2 by linarith,
        show (l:ℚ) + ((n:ℚ)-k) + 1 = n by linarith,
        show (1:ℚ)/2 = ((k:ℚ)-l)/2 by linarith] at t
    exact t
  · have e' : (l:ℚ)+2 ≤ k := by exact_mod_cast (show l+2 ≤ k by omega)
    let z := ((k:ℚ)-l)/2-1
    have hz : 0 ≤ z := by dsimp [z]; linarith
    have t := far_pos hl (sub_nonneg.mpr hk) hz
    rw [show (l:ℚ)+z+1 = ((k:ℚ)+l)/2 by dsimp [z]; ring,
        show (l:ℚ)+((n:ℚ)-k)+2*z+2 = n by dsimp [z]; ring,
        show z+1 = ((k:ℚ)-l)/2 by dsimp [z]; ring] at t
    exact t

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

