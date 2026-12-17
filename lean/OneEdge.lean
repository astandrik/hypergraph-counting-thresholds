import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Numerical inequalities for a factor with penalty 1/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF

/-- Unnormalized logarithmic sensitivity of one child. -/
noncomputable def h (x : ℝ) : ℝ := (1 - x) * (2 + log ((1 - x) / x))

/-- Tangent upper bound for a logarithm. -/
theorem tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x / a - 1 := by
  have ht := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at ht
  linarith

theorem log13 : log ((13 : ℝ) / 4) < 1179 / 1000 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log20 : log ((20 : ℝ) / 3) < 19 / 10 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log78 : log ((7 : ℝ) / 8) < -(1333 / 10000) := by
  have hl : log 7 < 1946 / 1000 := by
    apply (log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  push_cast
  linarith [log_two_gt_d9]

/-- Exact positive gap from a quadratic with negative discriminant. -/
theorem oneQuadratic (r : ℝ) :
    0 ≤ 4106 / 56875 * r ^ 2 - 16321 / 35000 * r + 3331 / 4375 := by
  nlinarith only [sq_nonneg (r - (16321 / 35000) / (2 * (4106 / 56875)))]

/-- One other variable in this edge, in inverse odds coordinates. -/
theorem oneRatio (r : ℝ) (hr : 1 ≤ r) :
    r * (2 + log r) / ((r + 1) * (2 * r + 1)) +
    log (1 - 1 / (2 * (r + 1))) ≤ 399 / 2000 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r + 1 := by linarith
  have hu : 0 < 1 - 1 / (2 * (r + 1)) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hA := tangent hr0 (show (0 : ℝ) < 13 / 4 by norm_num)
  have hB := tangent hu (show (0 : ℝ) < 7 / 8 by norm_num)
  have hC : log r ≤ (1179 : ℝ) / 1000 + r / (13 / 4) - 1 := by linarith [log13]
  have hD : log (1 - 1 / (2 * (r + 1))) ≤
      -(1333 / 10000) + (1 - 1 / (2 * (r + 1))) / (7 / 8) - 1 := by
    linarith [log78]
  refine le_trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hC 2) hr0.le) (by positivity)) hD) ?_
  field_simp
  linarith [oneQuadratic r]

/-- Local certificate for one recursive input. -/
theorem oneBound (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
    x / (2 - x) * h x + log (1 - x/2) ≤ 399 / 2000 := by
  have h1 : 1 ≤ (1 - x)/x := by rw [le_div_iff₀ hx]; linarith
  have hp : 0 < 2 - x := by linarith
  have h2 : (1 - x)/x + 1 = 1/x := by field_simp; ring
  have h3 : 2 * ((1 - x)/x) + 1 = (2 - x)/x := by field_simp; ring
  have hm := oneRatio _ h1
  rw [h2, h3, show (1 : ℝ)/(2*(1/x)) = x/2 by field_simp] at hm
  refine le_trans (le_of_eq ?_) hm
  unfold h
  congr 1
  field_simp

end PrivateCNF
