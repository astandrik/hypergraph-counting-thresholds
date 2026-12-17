import OneEdge

/-! Shape of the single-child envelope at a continuum of potential shifts.
A mean-value argument replaces optimization over an unbounded interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def weight (c x : ℝ) := (1-x)*(c + log ((1-x)/x))
noncomputable def lineSlope (c : ℝ) := 1 + (log 2 + c)/3
noncomputable def intercept (c : ℝ) := 2*(log 2 + c)/3 - lineSlope c * log 3
noncomputable def graph (c x : ℝ) := weight c x + lineSlope c * log x
noncomputable def dGraph (c x : ℝ) :=
  (lineSlope c - 1)/x - c - log ((1-x)/x)
noncomputable def ddGraph (c x : ℝ) :=
  (lineSlope c * x - (lineSlope c - 1))/(x^2*(1-x))

theorem graph_deriv (c x : ℝ) (hx : 0 < x) (ht : x ≤ 1/2) :
    HasDerivAt (graph c) (dGraph c x) x := by
  have hp : 0 < 1 - x := by linarith
  have hi := hasDerivAt_id' x
  have ha := hi.const_sub 1
  have hb := (ha.div hi hx.ne').log (div_pos hp hx).ne'
  have hc := (ha.mul (hb.const_add c)).add ((hasDerivAt_log hx.ne').const_mul (lineSlope c))
  convert hc using 1
  all_goals try rfl
  simp only [dGraph, Pi.div_apply]
  field_simp
  ring

theorem graph_deriv2 (c x : ℝ) (hx : 0 < x) (ht : x ≤ 1/2) :
    HasDerivAt (dGraph c) (ddGraph c x) x := by
  have hp : 0 < 1 - x := by linarith
  have hi := hasDerivAt_id' x
  have ha := hi.const_sub 1
  have hb := (ha.div hi hx.ne').log (div_pos hp hx).ne'
  have hc := (((hasDerivAt_const x (lineSlope c - 1)).div hi hx.ne').sub_const c).sub hb
  convert hc using 1
  all_goals try rfl
  simp only [ddGraph, Pi.div_apply]
  field_simp
  ring

private theorem mvt {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1/2) (hab : a < b)
    (f g : ℝ → ℝ) (h : ∀ t, 0 < t → t ≤ 1/2 → HasDerivAt f (g t) t) :
    ∃ z, a < z ∧ z < b ∧ g z = (f b - f a)/(b-a) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun y hy ↦ (h y (ha.trans_le hy.1) (hy.2.trans hb)).continuousAt.continuousWithinAt)
    (fun y hy ↦ h y (ha.trans hy.1) (hy.2.le.trans hb))
  exact ⟨z,hz.1,hz.2,he⟩

private theorem curve_sign {c x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    0 < ddGraph c x ↔ 0 < lineSlope c * x - (lineSlope c - 1) := by
  unfold ddGraph
  have hp : 0 < 1-x := by linarith
  rw [lt_div_iff₀ (by positivity)]
  simp

theorem thirdValues (c : ℝ) :
    graph c (1/3) = intercept c ∧ dGraph c (1/3) = 0 := by
  have hr : ((1 : ℝ)-1/3)/(1/3) = 2 := by norm_num
  unfold graph dGraph weight intercept lineSlope
  rw [hr, log_div (by norm_num) (by norm_num), log_one]
  constructor <;> ring

theorem endValue (c : ℝ) (hc : 5/4 ≤ c) :
    graph c (1/2) ≤ intercept c := by
  have hr : ((1:ℝ)-1/2)/(1/2) = 1 := by norm_num
  unfold graph weight intercept lineSlope
  rw [hr, log_one, log_div (by norm_num) (by norm_num), log_one]
  have ha : (4055:ℝ)/10000 ≥ log 3 - log 2 := by
    linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hd : 0 ≤ 1 + (log 2 + c)/3 := by linarith [log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right ha hd, hc, log_two_gt_d9]

/-- Global comparison with the tangent at log 3 in the variable minus log x. -/
theorem envelope (c x : ℝ) (hc : 5/4 ≤ c) (hx : 0 < x) (ht : x ≤ 1/2) :
    weight c x ≤ intercept c + lineSlope c * log (1/x) := by
  suffices graph c x ≤ intercept c by
    unfold graph at this
    rw [log_div (by norm_num) hx.ne', log_one]
    linarith
  have hb : 3/2 < lineSlope c := by unfold lineSlope; linarith [log_two_gt_d9]
  obtain ⟨h1,h2⟩ := thirdValues c
  have hc2 := endValue c hc
  have ha : (0:ℝ) < 1/3 := by norm_num
  have hq : (1:ℝ)/3 ≤ 1/2 := by norm_num
  by_contra! hi
  rcases lt_trichotomy x (1/3) with hl | he | hr
  · obtain ⟨u,hxu,hu3,hdu⟩ := mvt hx hq hl _ _ (graph_deriv c)
    have hn : dGraph c u < 0 := by
      rw [hdu]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨v,huv,hv3,hdv⟩ := mvt (hx.trans hxu) hq hu3 _ _ (graph_deriv2 c)
    have hp : 0 < ddGraph c v := by
      rw [hdv]
      exact div_pos (by linarith) (by linarith)
    have hm := (curve_sign (hx.trans (hxu.trans huv)) (hv3.le.trans hq)).mp hp
    nlinarith
  · rw [he] at hi
    exact hi.ne h1.symm
  · have hlt : x < 1/2 := lt_of_le_of_ne ht (fun h ↦ by rw [h] at hi; linarith)
    obtain ⟨u,h3u,hux,hdu⟩ := mvt ha ht hr _ _ (graph_deriv c)
    obtain ⟨v,hxv,hv2,hdv⟩ := mvt hx le_rfl hlt _ _ (graph_deriv c)
    have hp : 0 < dGraph c u := by
      rw [hdu]
      exact div_pos (by linarith) (by linarith)
    have hn : dGraph c v < 0 := by
      rw [hdv]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨p,h3p,hpu,hp'⟩ :=
      mvt ha (hux.le.trans ht) h3u _ _ (graph_deriv2 c)
    obtain ⟨q,huq,hqv,hq'⟩ :=
      mvt (ha.trans h3u) hv2.le (hux.trans hxv) _ _ (graph_deriv2 c)
    have hw := (curve_sign (c := c) (ha.trans h3p)
      (hpu.le.trans (hux.le.trans ht))).mp (by
        rw [hp']; exact div_pos (by linarith) (by linarith))
    have hnq : 0 < ddGraph c q :=
      (curve_sign (ha.trans (h3u.trans huq)) (hqv.le.trans hv2.le)).mpr (by nlinarith)
    rw [hq'] at hnq
    exact (div_neg_of_neg_of_pos (by linarith : dGraph c v - dGraph c u < 0)
      (by linarith : 0 < v-u)).not_ge hnq.le

end PrivateCNF
