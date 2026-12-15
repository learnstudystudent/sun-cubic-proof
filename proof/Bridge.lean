import Statement
import SunCubic

/-! The independent choice of indexing in Statement.lean is equivalent to the development. -/
namespace Paper
open Finset Polynomial

theorem row_agrees (r : ℕ) : R r = SunCubic.RZ r := by
  unfold R SunCubic.RZ
  rw [Nat.range_succ_eq_Icc_zero]
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_symm_add, C_mul_X_pow_eq_monomial]

theorem main : Statement := by
  intro a j
  dsimp only
  rw [row_agrees, row_agrees, row_agrees]
  have hn : 0 < a+1 := Nat.succ_pos a
  exact ⟨SunCubic.sun_cubic (a+1) j hn, SunCubic.sun_cubic_strict (a+1) j hn,
    SunCubic.sun_cubic_zero (a+1) j hn⟩

end Paper
#print Paper.R
#print Paper.Statement
#check Paper.main
#print axioms Paper.main
