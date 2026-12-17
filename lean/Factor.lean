import OneEdge

/-! Sensitivity bound for an edge with an arbitrary finite list of children. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


private noncomputable def g (x : ℝ) : ℝ := h x + 2 * log x

private theorem derivG (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt g ((1 - x)/x - 1 - log ((1-x)/x)) x := by
  have ht : 0 < 1 - x := by linarith
  have hi := hasDerivAt_id' x
  have ha := hi.const_sub 1
  have hb := (ha.div hi hx.ne').log (div_pos ht hx).ne'
  have hc := (ha.mul (hb.const_add 2)).add ((hasDerivAt_log hx.ne').const_mul 2)
  convert hc using 1
  all_goals try rfl
  simp only [Pi.div_apply]
  field_simp
  ring

/-- One-variable envelope. Its slope is controlled by log r ≤ r - 1. -/
theorem hBound (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
    h x ≤ 2 * log (1/x) + (1 - 2 * log 2) := by
  have hg : ∀ y ∈ Set.Icc x (1/2), HasDerivAt g
      ((1 - y)/y - 1 - log ((1-y)/y)) y := by
    intro y hy
    exact derivG y (hx.trans_le hy.1) (by linarith [hy.2])
  have hm : MonotoneOn g (Set.Icc x (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x (1/2))
    · exact fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hg y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hl : y ∈ Set.Icc x (1/2) := interior_subset hy
      rw [(hg y hl).deriv, sub_nonneg]
      exact log_le_sub_one_of_pos (div_pos (by linarith [hl.2]) (hx.trans_le hl.1))
  have ht := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hc : h (1/2) = 1 := by norm_num [h]
  unfold g at ht
  rw [hc, log_div (by norm_num) (by norm_num), log_one] at ht
  rw [log_div (by norm_num) hx.ne', log_one]
  linarith

theorem multiArithmetic (P L : ℝ) (hp : 0 < P) (pu : P ≤ 1/4)
    (hl : L ≤ 2 * log (1/P) + 2 * (1 - 2 * log 2)) :
    P / (2-P) * L + log (1-P/2) ≤ 195 / 1000 := by
  have hp2 : 0 < 2 - P := by linarith
  have ht := tangent (show 0 < 1/P by positivity) (show (0 : ℝ) < 20/3 by norm_num)
  have h1 : L ≤ 3/10/P + 104/100 := by
    rw [show (3 : ℝ)/10/P = 2 * (1/P/(20/3)) by ring]
    linarith [log20, log_two_gt_d9]
  have h2 : P*L ≤ 31/100 + P := by
    have h3 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne'] at h3
    linarith
  have hlog := log_le_sub_one_of_pos (show 0 < 1-P/2 by linarith)
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, div_le_iff₀ hp2]
  nlinarith [mul_le_mul_of_nonneg_right hlog hp2.le]

variable {α : Type*}

/-- Total sensitivity minus the contribution to the outgoing log odds. -/
noncomputable def excess (S : Finset α) (x : α → ℝ) : ℝ :=
  (∏ i ∈ S, x i) / (2 - ∏ i ∈ S, x i) * (∑ i ∈ S, h (x i)) +
  log (1 - (∏ i ∈ S, x i)/2)

/-- No bound on the number of child variables is required. -/
theorem factorBound (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    excess S x ≤ 399 / 2000 := by
  rcases lt_trichotomy S.card 1 with hl | he | hg
  · have ht : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    norm_num [excess]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
    simpa [excess] using oneBound (x i) (hx i (by simp)) (hu i (by simp))
  have hp := Finset.prod_pos hx
  have hsize : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  have hprod : (∏ i ∈ S, x i) ≤ 1/4 := by
    calc
      _ ≤ ∏ _i ∈ S, (1/2 : ℝ) :=
        Finset.prod_le_prod (fun i hh ↦ (hx i hh).le) hu
      _ = (1/2 : ℝ) ^ S.card := Finset.prod_const _
      _ ≤ (1/2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/4 := by norm_num
  have hs := Finset.sum_le_sum (s := S) (fun i hi ↦ hBound _ (hx i hi) (hu i hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Real.log_prod
    (fun i hi ↦ (one_div_pos.mpr (hx i hi)).ne'), Finset.sum_const,
    nsmul_eq_mul] at hs
  simp only [one_div, Finset.prod_inv_distrib] at hs
  unfold excess
  refine le_trans (multiArithmetic _ _ hp hprod ?_) (by norm_num)
  rw [one_div]
  nlinarith [log_two_gt_d9]

end PrivateCNF
