import CompactL
import CompactM
import CompactB
import CompactC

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
