import CompactAlt
import SunEdge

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

