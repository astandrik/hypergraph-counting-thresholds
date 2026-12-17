import Envelope
import Arity

/-! The arity-collapse calculation, with rational logarithm certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


theorem log19 : log ((19:ℝ)/4) < 156/100 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem line_small : lineSlope (5/4) ≤ 1648/1000 ∧ intercept (5/4) ≤ -514/1000 := by
  unfold lineSlope intercept
  unfold lineSlope
  constructor
  · linarith [log_two_lt_d9]
  · have h := mul_le_mul_of_nonneg_left log_three_gt_d9.le
      (show (0:ℝ) ≤ 1 + (log 2 + 5/4)/3 by linarith [log_two_gt_d9])
    linarith [log_two_lt_d9]

private theorem line_large :
    lineSlope (27/10) ≤ 2132/1000 ∧ intercept (27/10) ≤ -79/1000 := by
  unfold lineSlope intercept
  unfold lineSlope
  constructor
  · linarith [log_two_lt_d9]
  · have h := mul_le_mul_of_nonneg_left log_three_gt_d9.le
      (show (0:ℝ) ≤ 1 + (log 2 + 27/10)/3 by linarith [log_two_gt_d9])
    linarith [log_two_lt_d9]

theorem quarter (c : ℝ) : weight c (1/4) = 3/4*(c + log 3) := by
  unfold weight
  rw [show ((1:ℝ)-1/4)/(1/4) = 3 by norm_num]
  ring

private theorem test_small (P W : ℝ) (hp : 0 < P) (hP : P ≤ 1/4)
    (hw : W ≤ 1648/1000 * log (1/P) + 2 * (-514/1000)) :
    P*(W-1) < (1/4) * (weight (5/4) (1/4) - 1) := by
  have ht := tangent (show 0 < 1/P by positivity) (show (0:ℝ) < 9 by norm_num)
  rw [show (9:ℝ) = 3^2 by norm_num, log_pow] at ht
  push_cast at ht
  rw [quarter]
  have h1 := mul_le_mul_of_nonneg_left ht hp.le
  have h2 := mul_le_mul_of_nonneg_left hw hp.le
  have h3 := mul_le_mul_of_nonneg_left log_three_lt_d9.le hp.le
  have h4 : P * (1/P) = 1 := by field_simp
  linarith [log_three_gt_d9]

private theorem test_large (P W : ℝ) (hp : 0 < P) (hP : P ≤ 1/4)
    (hw : W ≤ 2132/1000 * log (1/P) + 2 * (-79/1000)) :
    P*(W-1) < (1/4) * (weight (27/10) (1/4) - 1) := by
  have ht := tangent (show 0 < 1/P by positivity) (show (0:ℝ) < 19/4 by norm_num)
  rw [quarter]
  have h1 := mul_le_mul_of_nonneg_left ht hp.le
  have h2 := mul_le_mul_of_nonneg_left hw hp.le
  have h3 := mul_le_mul_of_nonneg_left log19.le hp.le
  have h4 : P * (1/P) = 1 := by field_simp
  linarith [log_three_gt_d9]

variable {α : Type*}

private theorem line_sum (S : Finset α) (x : α → ℝ) (c A B : ℝ)
    (hk : 2 ≤ S.card) (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2)
    (hc : 5/4 ≤ c) (ha : intercept c ≤ A) (hb : lineSlope c ≤ B) (hz : A ≤ 0) :
    (∑ i ∈ S, weight c (x i)) ≤ B * log (1/(∏ i ∈ S, x i)) + 2*A := by
  have ht := Finset.sum_le_sum (s := S) (f := fun i ↦ weight c (x i))
    (g := fun i ↦ A + B * log (1/x i)) (by
      intro i hi
      refine (envelope c _ hc (hx i hi) (hu i hi)).trans
        (add_le_add ha (mul_le_mul_of_nonneg_right hb (log_nonneg ?_)))
      exact (one_le_div (hx i hi)).mpr (by linarith [hu i hi]))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← log_prod (fun i hi ↦ (one_div_pos.mpr (hx i hi)).ne')] at ht
  simp only [one_div, Finset.prod_inv_distrib] at *
  have hh : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  nlinarith

theorem arityComparison (S : Finset α) (x : α → ℝ) (c : ℝ)
    (hk : 2 ≤ S.card) (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2)
    (hc : 5/4 ≤ c) (hd : c ≤ 27/10) :
    (∏ i ∈ S, x i) * ((∑ i ∈ S, weight c (x i)) - 1) <
      1/4 * (weight c (1/4) - 1) := by
  let P := ∏ i ∈ S, x i
  have hp : 0 < P := Finset.prod_pos hx
  have hP : P ≤ 1/4 := by
    apply (prodBound _ _ hx hu).trans
    rw [← one_div_pow]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hk).trans (by norm_num)
  have h1 := test_small _ _ hp hP (line_sum S x _ _ _ hk hx hu le_rfl
    line_small.2 line_small.1 (by norm_num))
  have h2 := test_large _ _ hp hP (line_sum S x _ _ _ hk hx hu (by norm_num)
    line_large.2 line_large.1 (by norm_num))
  let f (r : ℝ) := 1/4*(weight r (1/4)-1) - P*((∑ i ∈ S,weight r (x i))-1)
  have hf : (0:ℝ) < f (5/4) := sub_pos.mpr h1
  have hg : (0:ℝ) < f (27/10) := sub_pos.mpr h2
  have hid : (27/10-5/4)*f c = (27/10-c)*f (5/4) + (c-5/4)*f (27/10) := by
    dsimp [f, weight]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  change P * _ < _
  apply sub_pos.mp
  change 0 < f c
  rcases eq_or_lt_of_le hc with hm | hm
  · rwa [← hm]
  have h3 := mul_nonneg (sub_nonneg.mpr hd) hf.le
  have h4 := mul_pos (sub_pos.mpr hm) hg
  linarith only [hid, h3, h4]

end PrivateCNF
