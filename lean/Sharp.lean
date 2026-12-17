import Shift

/-! From the calibrated graph fixed point to every one-sided hyperedge. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def criticalShift (d y : ℝ) :=
  2/(1-2*y+1/d) - log ((1-y)/y)

variable {α : Type*}

/-- Any penalty up to the critical graph penalty. The explicit factor b/p gives
the distance to the boundary and is uniform in the number of children. -/
theorem sharpEdge (d p y b : ℝ) (S : Finset α) (x : α → ℝ)
    (hd : 5 ≤ d) (hp : 0 < p) (hp1 : p ≤ 1) (hy : 0 < y) (hy' : y ≤ 1/2)
    (fixed : log ((1-y)/y) = -d * log (1-p*y))
    (crit : d * (p*y) * (1-y) = 1-p*y)
    (h0 : 0 ≤ b) (h1 : b ≤ p)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    cost (b * ∏ i ∈ S, x i) (∑ i ∈ S, weight (criticalShift d y) (x i)) ≤
      b / p * (criticalShift d y / d) := by
  have hd0 : 0 < d := by linarith
  let c := criticalShift d y
  have hh : 5/4 ≤ c ∧ c ≤ 27/10 := shiftRange d p y hd hy hy' hp hp1 fixed crit
  obtain ⟨he, hm⟩ := atBoundary d c p y hd0 hy hy' hp1 fixed crit rfl
  have hpt := fun w hwu hwv ↦ scaledPointBound d c p y b w hp hp1 hh.1 he hm hy hy'
    h0 h1 hwu hwv
  rcases lt_trichotomy S.card 1 with hl | heq | hg
  · have hs : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hs, Finset.prod_empty, Finset.sum_empty]
    unfold cost
    rw [mul_one, mul_zero, zero_add]
    have hc : 0 ≤ criticalShift d y := by change 0 ≤ c; linarith [hh.1]
    exact (log_nonpos (by linarith) (by linarith)).trans (by positivity)
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp heq
    rw [Finset.prod_singleton, Finset.sum_singleton]
    exact hpt (x i) (hx _ (by simp)) (hu _ (by simp))
  · exact (manyToOne S x c b (by omega) hx hu hh.1 hh.2 h0 (h1.trans hp1)).trans
      (hpt (1/4) (by norm_num) (by norm_num))

noncomputable def treePenalty (d : ℕ) (t : ℝ) :=
  (1-t)*(1+1/t^d)

noncomputable def treeOccupancy (d : ℕ) (t : ℝ) :=
  t^d/(1+t^d)

def IsRoot (d : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ t^(d+1) + ((d:ℝ)+1)*t = d

theorem rootExists (d : ℕ) (hd : 5 ≤ d) : ∃! t, IsRoot d t := by
  let f : ℝ → ℝ := fun x ↦ x^(d+1) + ((d:ℝ)+1)*x
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hL : f 0 < d := by simp [f]; omega
  have hU : (d:ℝ) < f 1 := by unfold f; rw [one_pow]; linarith
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_id.pow _).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf
    (show (d:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hL.le,hU.le⟩)
  have hpos := lt_of_le_of_ne ht.1 (fun e ↦ hL.ne (e.symm ▸ he))
  have hlt := lt_of_le_of_ne ht.2 (fun e ↦ hU.ne (e ▸ he.symm))
  refine ⟨t, ⟨hpos, hlt, he⟩, ?_⟩
  rintro y ⟨hy,_,hey⟩
  unfold f at he
  rcases lt_trichotomy y t with l | l | l
  · nlinarith [pow_le_pow_left₀ hy.le l.le (d+1)]
  · exact l
  · nlinarith [pow_le_pow_left₀ hpos.le l.le (d+1)]

theorem comparisonPoint (d : ℕ) (hd : 5 ≤ d) :
    (1 - 1/(d:ℝ))^(d+1) > 1/(d:ℝ) := by
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  let v : ℝ := 1-1/(d:ℝ)
  have hv : 4/5 ≤ v := by
    unfold v
    have h : 1/(d:ℝ) ≤ 1/5 := by rw [div_le_iff₀ hd0]; linarith
    linarith
  have hv0 : 0 < v := by linarith
  have hk : 1/v = 1 + 1/((d:ℝ)-1) := by
    have hn : 0 < (d:ℝ) - 1 := by linarith
    unfold v
    rw [show 1 - 1/(d:ℝ) = ((d:ℝ)-1)/d by field_simp]
    field_simp
    ring
  have hl := log_le_sub_one_of_pos (one_div_pos.mpr hv0)
  rw [log_div (by norm_num) hv0.ne', log_one,hk] at hl
  have hh : -5/4 ≤ (d:ℝ)*log v := by
    have hc : (d:ℝ) / (d-1:ℝ) ≤ 5/4 := by
      rw [div_le_iff₀ (by linarith : 0 < (d:ℝ)-1)]; linarith
    rw [show (d:ℝ)/(d-1:ℝ) = (d:ℝ)*(1/(d-1:ℝ)) by ring] at hc
    linarith [mul_le_mul_of_nonneg_left hl hd0.le]
  have hm : (1:ℝ)/4 < v^d := by
    apply (Real.log_lt_log_iff (by norm_num) (by positivity)).mp
    rw [log_pow, show (4:ℝ) = 2^2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_one]
    push_cast
    linarith [log_two_gt_d9]
  have hr : 1/(d:ℝ) ≤ 1/5 := by rw [div_le_iff₀ hd0]; linarith
  change 1/(d:ℝ) < v^(d+1)
  rw [pow_succ]
  nlinarith

theorem treePoint {d : ℕ} (hd : 5 ≤ d) {t : ℝ} (h : IsRoot d t) :
    let y := treeOccupancy d t
    let p := treePenalty d t
    0 < p ∧ p < 1 ∧ 0 < y ∧ y ≤ 1/2 ∧
    log ((1-y)/y) = -(d:ℝ) * log (1-p*y) ∧
    (d:ℝ) * (p*y) * (1-y) = 1-p*y := by
  rcases h with ⟨ht0,ht1,ht⟩
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hpow : 0 < t^d := by positivity
  have hv : t < 1-1/(d:ℝ) := by
    by_contra! he
    have hu : (0:ℝ) ≤ 1-1/(d:ℝ) := by
      have hs : 1/(d:ℝ) ≤ 1 := by rw [div_le_iff₀ hd0]; linarith
      linarith
    have hn := pow_le_pow_left₀ hu he (d+1)
    have he' := mul_le_mul_of_nonneg_left he hd0.le
    rw [mul_sub, mul_div_cancel₀ _ hd0.ne'] at he'
    linarith [comparisonPoint d hd]
  have hl : t*(d:ℝ) < d-1 := by
    have hm := mul_lt_mul_of_pos_right hv hd0
    rw [sub_mul, div_mul_cancel₀ _ hd0.ne'] at hm
    linarith
  have ht' : 1-t < t^(d+1) := by linarith
  have hpy : treePenalty d t * treeOccupancy d t = 1-t := by
    unfold treePenalty treeOccupancy
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold treePenalty
    exact mul_pos (by linarith) (by positivity)
  · unfold treePenalty
    rw [pow_succ] at ht'
    field_simp
    nlinarith
  · unfold treeOccupancy
    positivity
  · unfold treeOccupancy
    rw [div_le_iff₀ (by positivity)]
    linarith [show t^d ≤ 1 from pow_le_one₀ ht0.le ht1.le]
  · rw [hpy, sub_sub_cancel, show (1 - treeOccupancy d t)/treeOccupancy d t =
        1/t^d by unfold treeOccupancy; field_simp; ring]
    rw [log_div (by norm_num) hpow.ne', log_pow, log_one]
    ring
  · rw [hpy, sub_sub_cancel]
    unfold treeOccupancy
    rw [pow_succ] at ht
    field_simp
    linarith

/-- A graph polynomial root implies the calibrated bound for every individual edge
of the hypergraph. This result includes empty and singleton residual supports. -/
theorem sharpThreshold {d : ℕ} (hd : 5 ≤ d) {t : ℝ} (ht : IsRoot d t)
    (b : ℝ) (hb : 0 ≤ b) (hl : b ≤ treePenalty d t)
    (S : Finset α) (x : α → ℝ) (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    let c := criticalShift d (treeOccupancy d t)
    cost (b * ∏ i ∈ S, x i) (∑ i ∈ S, weight c (x i)) ≤
      b / treePenalty d t * (c / d) := by
  obtain ⟨hp,hp1,hy,hy',fixed,crit⟩ := treePoint hd ht
  exact sharpEdge d _ _ b S x (by exact_mod_cast hd) hp hp1.le hy hy' fixed crit hb hl hx hu

end PrivateCNF
