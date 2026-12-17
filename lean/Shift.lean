import Stationary

/-! Bounds on the shift use rational inequalities for logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


private theorem logCostLower {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    2*z/(2-z) ≤ -log (1-z) := by
  let F := fun t : ℝ ↦ -log (1-t) - 2*t/(2-t)
  let H := fun t : ℝ ↦ t^2/((1-t)*(2-t)^2)
  have hd : ∀ t ∈ Set.Icc 0 z, HasDerivAt F (H t) t := by
    intro t ht
    have h1 : 0 < 1-t := by linarith [ht.2]
    have h2 : 0 < 2-t := by linarith
    have hi := hasDerivAt_id' t
    have hp := ((hi.const_sub 1).log h1.ne').neg
    have hs := (hi.const_mul 2).div (hi.const_sub 2) h2.ne'
    convert hp.sub hs using 1
    all_goals try rfl
    unfold H
    field_simp
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F H hz
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Set.Ioo_subset_Icc_self hx))
  have hp : 0 < 1-t := by linarith [ht.2]
  have hn : 0 ≤ H t := by unfold H; positivity
  rw [he, show F 0 = 0 by simp [F], sub_zero, sub_zero, le_div_iff₀ hz,
    zero_mul] at hn
  exact sub_nonneg.mp hn

theorem narrow (d p y : ℝ) (hd : 5 ≤ d) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hp : 0 < p) (hb : p ≤ 1)
    (fixed : log ((1-y)/y) = -d * log (1-p*y))
    (crit : d * (p*y) * (1-y) = 1-p*y) :
    215/1000 < y ∧ y < 24/100 := by
  let s := log ((1-y)/y)
  have hs : 0 ≤ s := log_nonneg ((le_div_iff₀ hy).mpr (by linarith))
  have hd0 : 0 < d := by linarith
  have hr : 0 < 1-y := by linarith
  have ht : 0 < 1-p*y := by nlinarith
  have hh : 0 < (1-y)/y := div_pos hr hy
  have h1 : s * (1-y) ≤ 1 := by
    have hl := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
    rw [log_div (by norm_num) ht.ne', log_one] at hl
    have hm : s ≤ d*(p*y)/(1-p*y) := by
      have hn := mul_le_mul_of_nonneg_left hl hd0.le
      rw [show d*(1/(1-p*y)-1) = d*(p*y)/(1-p*y) by field_simp; ring] at hn
      dsimp [s]
      linarith
    have hc := mul_le_mul_of_nonneg_right hm hr.le
    rwa [div_mul_eq_mul_div, crit, div_self ht.ne'] at hc
  have h2 : 1 ≤ s * (1-y+1/10) := by
    have he := mul_le_mul_of_nonneg_left
      (logCostLower (mul_pos hp hy) (show p*y < 1 by linarith)) hd0.le
    have hq : 2*d*(p*y) ≤ s*(2-p*y) := by
      rw [← div_le_iff₀ (by linarith : 0 < 2-p*y)]
      dsimp [s]
      rw [fixed]
      rw [← mul_div_assoc, show d * (2 * (p*y)) = 2*d*(p*y) by ring] at he
      linarith
    have hc := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ 1-y+1/10 by linarith)
    have hk : 2-p*y ≤ 2*d*(p*y)*(1-y+1/10) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_pos hp hy).le]
    apply le_of_mul_le_mul_right _ (show 0 < 2-p*y by linarith)
    linarith
  constructor
  · by_contra! hu
    have hi := tangent (div_pos hy hr) (show (0:ℝ) < 1/4 by norm_num)
    rw [show y/(1-y) = ((1-y)/y)⁻¹ by rw [inv_div],
        log_inv, show (4:ℝ) = 2^2 by norm_num,
        log_div (show (1:ℝ) ≠ 0 by norm_num) (show (2:ℝ)^2 ≠ 0 by norm_num),
        log_pow, log_one] at hi
    have hz : 1 + 2*log 2 - 4*y/(1-y) ≤ s := by
      dsimp [s]
      rw [inv_div] at hi
      push_cast at hi
      rw [show (4:ℝ)*y/(1-y) = 4*(y/(1-y)) by ring]
      linarith
    have ht' := mul_le_mul_of_nonneg_right hz hr.le
    rw [sub_mul, div_mul_cancel₀ _ hr.ne'] at ht'
    nlinarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le hr.le]
  · by_contra! hl
    have hg : (1-y)/y ≤ 19/6 := by rw [div_le_iff₀ hy]; linarith
    have hv : s ≤ 1155/1000 := by
      have hh' := tangent hh (show (0:ℝ) < 3 by norm_num)
      dsimp [s]
      linarith [log_three_lt_d9]
    nlinarith

theorem shiftRange (d p y : ℝ) (hd : 5 ≤ d) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hp : 0 < p) (hb : p ≤ 1)
    (fixed : log ((1-y)/y) = -d * log (1-p*y))
    (crit : d * (p*y) * (1-y) = 1-p*y) :
    5/4 ≤ 2/(1-2*y+1/d) - log ((1-y)/y) ∧
    2/(1-2*y+1/d) - log ((1-y)/y) ≤ 27/10 := by
  obtain ⟨hlo,hhi⟩ := narrow d p y hd hy hy' hp hb fixed crit
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < 1/d := by positivity
  have hd2 : 1/d ≤ 1/5 := by rw [div_le_iff₀ hd0]; linarith
  have hr : 0 < 1-y := by linarith
  have ht : 0 < 1-2*y+1/d := by linarith
  have ha : (19:ℝ)/6 ≤ (1-y)/y := by rw [le_div_iff₀ hy]; linarith
  have hq : (1-y)/y ≤ (37:ℝ)/10 := by rw [div_le_iff₀ hy]; linarith
  have hs : 115/100 ≤ log ((1-y)/y) := by
    apply le_trans _ (log_le_log (by norm_num) ha)
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 3/(19/6) by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith [log_three_gt_d9]
  have hu : log ((1-y)/y) ≤ 132/100 := by
    apply le_trans (log_le_log (div_pos hr hy) hq)
    have h := tangent (show (0:ℝ) < 37/10 by norm_num) (show (0:ℝ) < 4 by norm_num)
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  constructor
  · have : 257/100 ≤ 2/(1-2*y+1/d) := by rw [le_div_iff₀ ht]; linarith
    linarith
  · have : 2/(1-2*y+1/d) ≤ 385/100 := by rw [div_le_iff₀ ht]; linarith
    linarith

end PrivateCNF
