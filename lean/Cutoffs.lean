import Uniform

/-! Irrational critical values need not be evaluated in floating point.
Substitute a rational on the correct side of the defining root. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


theorem treePenaltyOrder (d : ℕ) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hu : u < 1) : treePenalty d u ≤ treePenalty d t := by
  unfold treePenalty
  have hu0 : 0 < u := ht.trans_le htu
  have hv := pow_le_pow_left₀ ht.le htu d
  exact mul_le_mul (by linarith) (by
    exact add_le_add_right (one_div_le_one_div_of_le (pow_pos ht d) hv) _)
    (by positivity) (by linarith)

theorem certifyEasy {d : ℕ} (u b : ℝ) (hu : 0 < u) (h1 : u < 1)
    (lo : (d:ℝ) < u^(d+1)+((d:ℝ)+1)*u)
    (hn : b * u^d < (1-u)*(u^d+1))
    (t : ℝ) (ht : IsRoot d t) : b < treePenalty d t := by
  obtain ⟨ht0,_,he⟩ := ht
  have hl : t ≤ u := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ hu.le h.le (d+1)]
  apply lt_of_lt_of_le _ (treePenaltyOrder d ht0 hl h1)
  unfold treePenalty
  rw [show (1:ℝ) + 1/u^d = (u^d+1)/u^d by field_simp,
    ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  exact hn

theorem certifyHard {d : ℕ} (u b : ℝ) (hu : 0 < u)
    (lo : u^(d+1)+((d:ℝ)+1)*u < (d:ℝ))
    (hn : (1-u)*(u^d+1) < b*u^d)
    (t : ℝ) (ht : IsRoot d t) : treePenalty d t < b := by
  obtain ⟨ht0,ht1,he⟩ := ht
  have hl : u ≤ t := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ ht0.le h.le (d+1)]
  apply lt_of_le_of_lt (treePenaltyOrder d hu hl ht1)
  unfold treePenalty
  rw [show (1:ℝ) + 1/u^d = (u^d+1)/u^d by field_simp,
    ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  exact hn

theorem unitThreshold {t u : ℝ} (hl : IsRoot 10 t) (hr : IsRoot 11 u) :
    treePenalty 11 u < 1/2 ∧ (1:ℝ)/2 < 201/400 ∧ 201/400 < treePenalty 10 t := by
  exact ⟨certifyHard (8947/10000) _ (by norm_num) (by norm_num) (by norm_num) u hr,
    by norm_num, certifyEasy (8853/10000) _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t hl⟩

theorem sixThreshold {t u : ℝ} (hl : IsRoot 374 t) (hr : IsRoot 375 u) :
    treePenalty 375 u < 1/64 ∧ 1/64 < treePenalty 374 t := by
  exact ⟨certifyHard (4983/5000) _ (by norm_num) (by
        rw [show 375+1 = 200+176 by decide, pow_add]
        norm_num) (by
        rw [show 375 = 200+175 by decide, pow_add]
        norm_num) u hr,
    certifyEasy (99659203/100000000) _ (by norm_num) (by norm_num)
      (by
        rw [show 374+1 = 200+175 by decide, pow_add]
        norm_num) (by
        rw [show 374 = 200+174 by decide, pow_add]
        norm_num) t hl⟩

end PrivateCNF
