import Compare

/-! Exact reduction from a factor with at least two children to one synthetic child.
The second theorem gives a quantitative margin when the edge penalty is reduced. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def cost (z W : ℝ) := z / (1-z) * W + log (1-z)
noncomputable def costSlope (z W : ℝ) := (W - 1 + z) / (1-z)^2

theorem costDeriv (z W : ℝ) (hz : z < 1) :
    HasDerivAt (fun t ↦ cost t W) (costSlope z W) z := by
  have he : 0 < 1-z := by linarith
  have hi := hasDerivAt_id' z
  have hj := hi.const_sub 1
  have ha := ((hi.div hj he.ne').mul_const W).add (hj.log he.ne')
  convert ha using 1
  all_goals try rfl
  unfold costSlope
  field_simp
  ring

private theorem costIncreasing {x y : ℝ} (hx : 0 ≤ x) (hy : y < 1) (hxy : x ≤ y) :
    cost x 1 ≤ cost y 1 := by
  rcases eq_or_lt_of_le hxy with e | e
  · exact le_of_eq (by rw [e])
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope (fun z ↦ cost z 1) (fun z ↦ costSlope z 1)
    e (fun z hz ↦ (costDeriv z _ (hz.2.trans_lt hy)).continuousAt.continuousWithinAt)
    (fun z hz ↦ costDeriv z _ (hz.2.trans hy))
  have ht : 0 ≤ costSlope w 1 := by
    unfold costSlope
    exact div_nonneg (by linarith [hw.1]) (sq_nonneg _)
  rw [he, le_div_iff₀ (by linarith), zero_mul] at ht
  linarith

theorem manyToOne {α : Type*} (S : Finset α) (x : α → ℝ) (c p : ℝ)
    (hk : 2 ≤ S.card) (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2)
    (hc : 5/4 ≤ c) (hd : c ≤ 27/10) (hp : 0 ≤ p) (hb : p ≤ 1) :
    cost (p * ∏ i ∈ S, x i) (∑ i ∈ S, weight c (x i)) ≤ cost (p * (1/4)) (weight c (1/4)) := by
  let P := ∏ i ∈ S, x i
  let W := ∑ i ∈ S, weight c (x i)
  have ht : P ≤ 1/4 := by
    apply (prodBound _ _ hx hu).trans
    rw [← one_div_pow]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hk).trans (by norm_num)
  have h0 : 0 < P := Finset.prod_pos hx
  have hq := mul_le_mul_of_nonneg_left ht hp
  have h1 : p*(1/4) < 1 := by linarith
  have hh := costIncreasing (mul_nonneg hp h0.le) h1 hq
  have hr : 0 < weight c (1/4)-1 := by rw [quarter]; linarith [log_three_gt_d9]
  have hl := arityComparison S x c hk hx hu hc hd
  have h2 : p*P*(W-1)/(1-p*P) ≤ p*(1/4)*(weight c (1/4)-1)/(1-p*(1/4)) := by
    rw [mul_assoc, mul_assoc p (1/4)]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl.le hp) (by linarith)) ?_
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  change cost (p * P) W ≤ _
  unfold cost at *
  rw [← div_mul_eq_mul_div (p*P), ← div_mul_eq_mul_div (p*(1/4))] at h2
  linarith only [hh, h2]

private theorem increasingSlope {x y W : ℝ} (hx : 0 ≤ x) (hy : y < 1) (hxy : x ≤ y)
    (hw : 1/2 ≤ W) : costSlope x W ≤ costSlope y W := by
  unfold costSlope
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))]
  have h0 : 0 ≤ (2*W-1)*(2-x-y) + x*(1-y)+y*(1-x) := by
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg hx (by linarith))) (mul_nonneg (by linarith) (by linarith))
  have h := mul_nonneg h0 (sub_nonneg.mpr hxy)
  linarith

theorem scaleCost (u v W : ℝ) (hu : 0 ≤ u) (hv : v < 1)
    (huv : u ≤ v) (hw : 1/2 ≤ W) :
    v * cost u W ≤ u * cost v W := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]; simp [cost]
  rcases eq_or_lt_of_le huv with hi | hi
  · exact le_of_eq (by rw [hi])
  have hd := fun x hx ↦ costDeriv x W (show x < 1 from lt_trans hx hv)
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope
    (fun z ↦ cost z W) (fun z ↦ costSlope z W) h
    (fun z hz ↦ (hd z (hz.2.trans_lt hi)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hd z (hz.2.trans hi))
  obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope
    (fun z ↦ cost z W) (fun z ↦ costSlope z W) hi
    (fun z hz ↦ (costDeriv z W (hz.2.trans_lt hv)).continuousAt.continuousWithinAt)
    (fun z hz ↦ costDeriv z W (hz.2.trans hv))
  have hc := increasingSlope hr.1.le (ht.2.trans hv) (hr.2.trans ht.1).le hw
  rw [er, et, show cost 0 W = 0 by simp [cost], sub_zero, sub_zero,
    div_le_div_iff₀ h (sub_pos.mpr hi)] at hc
  linarith

end PrivateCNF
