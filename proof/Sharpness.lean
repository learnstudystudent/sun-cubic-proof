import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The first obstruction above the cubic, from the truncated integer polynomial.
The fourth-power factorization is recorded in S. Patel's MathDB post,
equations (6)--(9) on problem lbc3ab2b3f1d. The simultaneous induction here
gives a common cutoff for every integer exponent at least four.
-/
namespace Sharpness
open Finset Polynomial

noncomputable def R (m r : ℕ) : ℤ[X] :=
  ∑ k ∈ range (r+1), C ((Nat.choose (r+k) k : ℤ)^m) * X^k

theorem coefficient (m r j : ℕ) (hj : j ≤ r) :
    (R m r).coeff j = (Nat.choose (r+j) j : ℤ)^m := by
  unfold R
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp [Nat.lt_succ_of_le hj]

private theorem choose_pair (n : ℕ) :
    (2:ℤ) * (Nat.choose (n+2) 2 : ℤ) = (n+1:ℤ)*(n+2:ℤ) := by
  have q := Nat.add_one_mul_choose_eq (n+1) 1
  rw [Nat.choose_one_right, mul_comm (Nat.choose _ _), mul_comm (n+1+1)] at q
  exact_mod_cast q.symm

theorem product (m a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (2:ℤ)^m * (R m a * R m b).coeff 2 =
      ((a+1:ℤ)*(a+2:ℤ))^m + ((b+1:ℤ)*(b+2:ℤ))^m +
         (2*(a+1:ℤ)*(b+1:ℤ))^m := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [coefficient m a 0 (by omega), coefficient m b 0 (by omega),
            coefficient m a 1 (by omega), coefficient m b 1 (by omega),
            coefficient m a 2 ha, coefficient m b 2 hb, Nat.choose_one_right]
  rw [← choose_pair a, ← choose_pair b]
  simp only [mul_pow]
  ring

private def F (m : ℕ) (a b c s : ℤ) :=
  (s-a)*a^m + (s-b)*b^m - 2*(s-c)*c^m

private def T (m : ℕ) (b c s : ℤ) := (s-b)*b^m - (s-c)*c^m

private def U (m : ℕ) (a b c d s : ℤ) := a^m + b^m - 2*c^m + d^m - s^m

private theorem step (m : ℕ) (a b c d s : ℤ)
    (ha : 0 ≤ a) (hc : a ≤ c) (hb : c ≤ b)
    (hbs : b ≤ s) (hd : 0 ≤ d) (hds : d ≤ s)
    (he : a+b = 2*c+2) (hs : 0 < s)
    (prev : 0 ≤ T m b c s ∧ 0 ≤ F m a b c s ∧ U m a b c d s < 0) :
    0 ≤ T (m+1) b c s ∧ 0 ≤ F (m+1) a b c s ∧ U (m+1) a b c d s < 0 := by
  obtain ⟨ht, hf, hu⟩ := prev
  have hc0 := le_trans ha hc
  have hb0 := le_trans hc0 hb
  have p := mul_nonneg (sub_nonneg.mpr hbs) (pow_nonneg hb0 m)
  have tstep : T (m+1) b c s = c*T m b c s + (b-c)*((s-b)*b^m) := by
    unfold T
    simp only [pow_succ]
    ring
  have fstep : F (m+1) a b c s = a*F m a b c s +
      2*(c-a)*T m b c s + (a+b-2*c)*((s-b)*b^m) := by
    unfold F T
    simp only [pow_succ]
    ring
  have ustep : U (m+1) a b c d s = s*U m a b c d s -
      F m a b c s - (s-d)*d^m := by
    unfold F U
    simp only [pow_succ]
    ring
  rw [tstep, fstep, ustep]
  refine ⟨add_nonneg (mul_nonneg hc0 ht) (mul_nonneg (sub_nonneg.mpr hb) p), ?_, ?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg ha hf)
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) ht))
      (mul_nonneg (by omega) p)
  · exact sub_neg_of_lt (lt_of_lt_of_le (sub_neg_of_lt
      (lt_of_lt_of_le (mul_neg_of_pos_of_neg hs hu) hf))
      (mul_nonneg (sub_nonneg.mpr hds) (pow_nonneg hd m)))

private theorem sign (t : ℤ) (ht : 0 ≤ t) (m : ℕ) (hm : 4 ≤ m) :
    let x := t+24
    let a := x*(x-1)
    let b := (x+1)*(x+2)
    let c := x*(x+1)
    let d := 2*(x^2-1)
    let s := 2*x^2
    U m a b c d s < 0 := by
  let x := t+24
  let a := x*(x-1)
  let b := (x+1)*(x+2)
  let c := x*(x+1)
  let d := 2*(x^2-1)
  let s := 2*x^2
  have ha : 0 ≤ a := by dsimp [a,x]; nlinarith [sq_nonneg t]
  have hc : a ≤ c := by dsimp [a,c,x]; nlinarith
  have hb : c ≤ b := by dsimp [c,b,x]; nlinarith
  have hbs : b ≤ s := by dsimp [b,s,x]; nlinarith [sq_nonneg t]
  have hd : 0 ≤ d := by dsimp [d,x]; nlinarith [sq_nonneg t]
  have hds : d ≤ s := by dsimp [d,s]; linarith
  have he : a+b = 2*c+2 := by dsimp [a,b,c]; ring
  have hs : 0 < s := by dsimp [s,x]; positivity
  have initT : T 4 b c s =
      2*(t+25)^5*(3*t^4 + 284*t^3 + 10056*t^2 + 157784*t + 925232) := by
    dsimp [T,b,c,s,x]
    ring
  have initF : F 4 a b c s =
      2*(t+25)*(11*t^7 + 1825*t^6 + 129597*t^5 + 5105547*t^4 + 120495628*t^3 +
        1703401928*t^2 + 13353106456*t + 44769081392) := by
    dsimp [F,a,b,c,s,x]
    ring
  have initU : -U 4 a b c d s =
      8*(t+25)*(t^5 + 98*t^4 + 3618*t^3 + 60033*t^2 + 389800*t + 239996) := by
    dsimp [U,a,b,c,d,s,x]
    ring
  have claim : 0 ≤ T m b c s ∧ 0 ≤ F m a b c s ∧ U m a b c d s < 0 := by
    induction m,hm using Nat.le_induction with
    | base =>
      refine ⟨?_, ?_, ?_⟩
      · rw [initT]; positivity
      · rw [initF]; positivity
      · rw [← neg_pos, initU]; positivity
    | succ m _ ih => exact step m a b c d s ha hc hb hbs hd hds he hs ih
  exact claim.2.2

/-- A single coefficient rules out all larger integer powers, uniformly in n. -/
theorem above_cubic (m n : ℕ) (hm : 4 ≤ m) (hn : 23 ≤ n) :
    (R m (n-1) * R m (n+1) - R m n ^ 2).coeff 2 < 0 := by
  let t : ℤ := (n:ℤ)-23
  have q := sign t (by dsimp [t]; omega) m hm
  have hc : (2:ℤ)^m * (R m (n-1) * R m (n+1) - R m n ^ 2).coeff 2 < 0 := by
    rw [pow_two, coeff_sub, mul_sub,
        product m (n-1) (n+1) (by omega) (by omega),
        product m n n (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_add, Nat.cast_one]
    dsimp [U,t] at q
    convert q using 1
    ring_nf
  exact neg_of_mul_neg_right hc (by positivity)

end Sharpness

#check Sharpness.above_cubic
#print axioms Sharpness.above_cubic
