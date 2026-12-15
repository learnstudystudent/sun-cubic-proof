import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff

/-!
The manuscript's statement, using only Mathlib.
This file defines a proposition and imports no part of the proof.
The successor index avoids truncated subtraction in the row number.
-/
namespace Paper
open Finset Polynomial

noncomputable def R (r : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 0 r, monomial k ((Nat.choose (r+k) r : ℤ)^3)

def Statement : Prop :=
  ∀ a j : ℕ,
    let coefficient := (R a * R (a+2) - R (a+1)^2).coeff j
    0 ≤ coefficient ∧
    (0 < coefficient ↔ 1 ≤ j ∧ j ≤ 2*(a+1)) ∧
    (coefficient = 0 ↔ j = 0 ∨ 2*(a+1) < j)

end Paper
