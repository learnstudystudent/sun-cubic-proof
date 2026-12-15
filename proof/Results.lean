import Bridge
import Sharpness

/-! Compare all exponents using exactly one polynomial family. -/
namespace Paper

def Good (m : ℕ) : Prop :=
  ∀ n j : ℕ, 0 < n →
    0 ≤ (Sharpness.R m (n-1) * Sharpness.R m (n+1) - Sharpness.R m n ^ 2).coeff j

theorem cubic_row (n : ℕ) : Sharpness.R 3 n = R n :=
  (row_agrees n).symm

/-- Largest admissible integer exponent in the rising-binomial question. -/
theorem greatest : IsGreatest {m : ℕ | 2 ≤ m ∧ Good m} 3 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro n j hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [cubic_row, cubic_row, cubic_row]
    exact (main a j).1
  · intro m h
    have good : Good m := h.2
    by_contra hlarge
    have hbad := Sharpness.above_cubic m 23 (by omega) le_rfl
    exact (not_lt_of_ge (good 23 2 (by decide))) hbad

end Paper
#print Paper.Good
#check Paper.greatest
#print axioms Paper.greatest
