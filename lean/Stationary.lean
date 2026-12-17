import Reduction

/-! A one-child maximum from the tree fixed point. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


/-- Signed stationary factor in the derivative of the one-child comparison. -/
noncomputable def test (c p x : ℝ) :=
  (c + log ((1-x)/x))*((1-x)/(1-p*x)-x)-2

theorem edgeDeriv (c p x : ℝ) (hp : 0 ≤ p) (hb : p ≤ 1)
    (hx : 0 < x) (hu : x ≤ 1/2) :
    HasDerivAt (fun y ↦ cost (p*y) (weight c y)) (p / (1-p*x) * test c p x) x := by
  have ht : 0 < 1-x := by linarith
  have hr : 0 < 1-p*x := by nlinarith
  have hi := hasDerivAt_id' x
  have h1 := hi.const_sub 1
  have h2 := (h1.div hi hx.ne').log (div_pos ht hx).ne'
  have hw := h1.mul (h2.const_add c)
  have h3 := hi.const_mul p
  have h4 := h3.const_sub 1
  have hc := ((h3.div h4 hr.ne').mul hw).add (h4.log hr.ne')
  convert hc using 1
  all_goals try rfl
  simp only [test, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

theorem testAnti (c p x y : ℝ) (hc : 0 < c) (hp : 0 ≤ p) (hb : p ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2) : test c p y ≤ test c p x := by
  have hy0 : 0 < y := by linarith
  have ht : 0 < 1-x := by linarith
  have hx' : 0 < 1-p*x := by nlinarith
  have hy' : 0 < 1-p*y := by nlinarith
  have h1 : (1-y)/y ≤ (1-x)/x := by
    rw [div_le_div_iff₀ hy0 hx]
    linarith
  have h2 : (1-y)/(1-p*y) ≤ (1-x)/(1-p*x) := by
    rw [div_le_div_iff₀ hy' hx']
    nlinarith
  have h3 : 0 ≤ (1-y)/(1-p*y)-y := by
    rw [sub_nonneg, le_div_iff₀ hy']
    nlinarith [mul_nonneg hp (sq_nonneg y)]
  have h4 : 1 ≤ (1-x)/x := by rw [le_div_iff₀ hx]; linarith
  have h5 := log_le_log (div_pos (show 0 < 1-y by linarith) hy0) h1
  unfold test
  suffices (c + log ((1-y)/y))*((1-y)/(1-p*y)-y) ≤
      (c + log ((1-x)/x))*((1-x)/(1-p*x)-x) by linarith
  exact mul_le_mul (by linarith) (by linarith) h3 (by linarith [log_nonneg h4])

theorem oneMaximum (c p y x : ℝ) (hc : 0 < c) (hp : 0 ≤ p) (hb : p ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1/2) (he : test c p y = 0)
    (hx : 0 < x) (hu : x ≤ 1/2) :
    cost (p*x) (weight c x) ≤ cost (p*y) (weight c y) := by
  have hd := edgeDeriv c p
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨w,hw,eq⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ cost (p*t) (weight c t)) (fun t ↦ p/(1-p*t)*test c p t) h
      (fun t ht ↦ (hd t hp hb (hx.trans_le ht.1)
        (ht.2.trans hy')).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t hp hb (hx.trans ht.1) (ht.2.le.trans hy'))
    have h1 := testAnti c p w y hc hp hb (hx.trans hw.1) hw.2.le hy'
    rw [he] at h1
    have h2 : 0 ≤ p/(1-p*w) := div_nonneg hp (by nlinarith [hw.1, hw.2])
    have ht := mul_nonneg h2 h1
    rw [eq, le_div_iff₀ (by linarith), zero_mul] at ht
    linarith
  · rw [h]
  · obtain ⟨w,hw,eq⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ cost (p*t) (weight c t)) (fun t ↦ p/(1-p*t)*test c p t) h
      (fun t ht ↦ (hd t hp hb (hy.trans_le ht.1)
        (ht.2.trans hu)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t hp hb (hy.trans ht.1) (ht.2.le.trans hu))
    have h1 := testAnti c p y w hc hp hb hy hw.1.le (hw.2.le.trans hu)
    rw [he] at h1
    have h2 : 0 ≤ p/(1-p*w) := div_nonneg hp (by nlinarith [hw.1, hw.2])
    have ht := mul_nonpos_of_nonneg_of_nonpos h2 h1
    rw [eq, div_le_iff₀ (by linarith), zero_mul] at ht
    linarith

theorem atBoundary (d c p y : ℝ) (hd : 0 < d) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hb : p ≤ 1)
    (fixed : log ((1-y)/y) = -d * log (1-p*y))
    (crit : d * (p*y) * (1-y) = 1-p*y)
    (shift : c = 2/(1-2*y+1/d) - log ((1-y)/y)) :
    test c p y = 0 ∧ cost (p*y) (weight c y) = c/d := by
  have hp : 0 < 1-p*y := by nlinarith
  have ht : (1-y)/(1-p*y)-y = 1-2*y+1/d := by
    rw [sub_eq_iff_eq_add, div_eq_iff hp.ne']
    field_simp
    linarith [crit]
  have hk : 0 < 1-2*y+1/d := by
    have hh : 0 < 1/d := by positivity
    linarith
  constructor
  · unfold test
    rw [ht, shift, sub_add_cancel, div_mul_cancel₀ _ hk.ne', sub_self]
  · unfold cost weight
    rw [fixed]
    field_simp
    linarith [congrArg (fun z ↦ z * c) crit,
      congrArg (fun z ↦ z * (d * log (1-p*y))) crit]

theorem scaledPointBound (d c p y b x : ℝ) (hb : 0 < p)
    (hp : p ≤ 1) (hc : 5/4 ≤ c)
    (he : test c p y = 0) (hh : cost (p*y) (weight c y) = c/d)
    (hy : 0 < y) (hy' : y ≤ 1/2) (h0 : 0 ≤ b) (h1 : b ≤ p)
    (hx : 0 < x) (hx' : x ≤ 1/2) :
    cost (b*x) (weight c x) ≤ b / p * (c/d) := by
  have hw : 1/2 ≤ weight c x := by
    have hl : 1 ≤ (1-x)/x := by rw [le_div_iff₀ hx]; linarith
    unfold weight
    nlinarith [log_nonneg hl]
  have ht := oneMaximum c p y x (by linarith) hb.le hp hy hy' he hx hx'
  rw [hh] at ht
  have hs := scaleCost (b*x) (p*x) (weight c x) (by positivity)
    (by nlinarith) (by nlinarith) hw
  apply le_of_mul_le_mul_left _ (mul_pos hb hx)
  calc
    _ ≤ b*x*(c/d) := hs.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = _ := by field_simp

end PrivateCNF
