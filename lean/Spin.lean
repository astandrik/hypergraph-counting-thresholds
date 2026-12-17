import OneEdge

/-! Two distinct positive solutions of the alternating boundary recursion at
degree 12. This lemma supplies a hypothesis of an external hardness theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def treeMap (z : ℝ) : ℝ := ((1 + z / 2)/(1 + z)) ^ 11

theorem treePos {z : ℝ} (hz : 0 ≤ z) : 0 < treeMap z := by
  unfold treeMap
  positivity

theorem treeAnti {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : treeMap y ≤ treeMap x := by
  have h0 := hx.trans hy
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem treeCycle :
    ∃ x y : ℝ, 0 < x ∧ x ≤ 1/4 ∧ 5/16 < y ∧
    x = ((1+y/2)/(1+y))^11 ∧ y = ((1+x/2)/(1+x))^11 := by
  have ha : (5:ℝ)/16 < treeMap (1/4) := by norm_num [treeMap]
  have hb : treeMap (5/16) < 1/4 := by norm_num [treeMap]
  have hc : ContinuousOn treeMap (Set.Ici 0) := by
    apply ContinuousOn.pow
    exact (continuousOn_const.add (continuousOn_id.div_const 2)).div
      (continuousOn_const.add continuousOn_id)
      (fun x hx ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hx))
  have hh : ContinuousOn (fun x ↦ treeMap (treeMap x) - x) (Set.Icc 0 (1/4)) :=
    (hc.comp (hc.mono Set.Icc_subset_Ici_self)
      (fun x hx ↦ (treePos hx.1).le)).sub continuousOn_id
  have h0 : 0 ≤ treeMap (treeMap 0) - 0 := by linarith [treePos (treePos le_rfl).le]
  have h1 : treeMap (treeMap (1/4)) - 1/4 ≤ 0 :=
    sub_nonpos.mpr ((treeAnti (by norm_num) ha.le).trans hb.le)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc'
    (show (0:ℝ) ≤ 1/4 by norm_num) hh (show (0:ℝ) ∈
      Set.Icc (treeMap (treeMap (1/4)) - 1/4) (treeMap (treeMap 0) - 0) from ⟨h1,h0⟩)
  have hm : x = treeMap (treeMap x) := (sub_eq_zero.mp he).symm
  exact ⟨x,treeMap x,hm.symm ▸ treePos (treePos hx.1).le,hx.2,
    ha.trans_le (treeAnti hx.1 hx.2),hm,rfl⟩

theorem fixedPointGap (R : ℝ) (hR : 0 < R) (hf : treeMap R = R) :
    279/1000 < R ∧ R < 28/100 ∧ 21/20 < 11*R/((2+R)*(1+R)) := by
  have hlo : 279/1000 < R := by
    by_contra! h
    have ht : 279/1000 < treeMap (279/1000) := by norm_num [treeMap]
    linarith [treeAnti hR.le h]
  have hhi : R < 28/100 := by
    by_contra! h
    have ht : treeMap (28/100) < 28/100 := by norm_num [treeMap]
    linarith [treeAnti (by norm_num : (0:ℝ) ≤ 28/100) h]
  refine ⟨hlo,hhi,?_⟩
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end PrivateCNF
