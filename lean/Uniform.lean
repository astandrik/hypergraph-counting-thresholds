import Sharp

/-! A uniform bound on the row sum for heterogeneous penalties, including the
dependence on the distance from the threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def loss (c p b : ℝ) (d : ℕ) :=
  (c - b/p*c) / (c + d*(-log (1-b)))

theorem lossPositive (c p b : ℝ) (d : ℕ) (hc : 0 < c)
    (hb : 0 ≤ b) (hp : b < p) (hp1 : p ≤ 1) : 0 < loss c p b d := by
  have h0 : 0 < p := by linarith
  have hl : 0 ≤ -log (1-b) := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have ht := (div_lt_one h0).mpr hp
  have hq : 0 < c - b/p*c := by nlinarith
  unfold loss
  positivity

private theorem distBound (s c p b a w : ℝ) (d : ℕ) (hc : 0 < c)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hh : 0 ≤ b/p*c) (h : 0 < loss c p b d)
    (hu : s ≤ d*(-log (1-b))) (hw : w ≤ s + b/p*c) :
    w / (c + (a+s)) ≤ 1 - loss c p b d := by
  have hp : 0 < c + d*(-log (1-b)) := by linarith
  have ht : loss c p b d * (c + d*(-log (1-b))) = c - b/p*c :=
    div_mul_cancel₀ _ hp.ne'
  have hl := mul_le_mul_of_nonneg_left (add_le_add_right hu c) h.le
  have hle : loss c p b d ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)]

variable {ι α : Type*}

noncomputable def loadFactor (b : ℝ) (S : Finset α) (x : α → ℝ) :=
  b * ∏ i ∈ S, x i

noncomputable def rowSum (E : Finset ι) (S : ι → Finset α)
    (x : ι → α → ℝ) (b : ι → ℝ) (a c : ℝ) :=
  (∑ e ∈ E, (loadFactor (b e) (S e) (x e) / (1 - loadFactor (b e) (S e) (x e))) *
    ∑ i ∈ S e, weight c (x e i)) /
  (c + (a + ∑ e ∈ E, -log (1 - loadFactor (b e) (S e) (x e))))

theorem uniformGap {d : ℕ} (hd : 5 ≤ d) {t : ℝ} (ht : IsRoot d t)
    (B : ℝ) (h0 : 0 ≤ B) (h1 : B < treePenalty d t)
    (E : Finset ι) (S : ι → Finset α) (x : ι → α → ℝ) (b : ι → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hc : E.card ≤ d)
    (hb : ∀ e ∈ E, 0 ≤ b e ∧ b e ≤ B)
    (hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) :
    let c := criticalShift d (treeOccupancy d t)
    let δ := loss c (treePenalty d t) B d
    0 < δ ∧ rowSum E S x b a c ≤ 1 - δ := by
  let p := treePenalty d t
  let c := criticalShift d (treeOccupancy d t)
  let z := fun e ↦ loadFactor (b e) (S e) (x e)
  let u := fun e ↦ -log (1 - z e)
  let w := fun e ↦ z e / (1-z e) * ∑ i ∈ S e, weight c (x e i)
  obtain ⟨hp,hp1,hy,hy',fixed,crit⟩ := treePoint hd ht
  have hd5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hpp : 0 < p := hp
  have hcl := (shiftRange _ _ _ hd5 hy hy' hp hp1.le fixed crit).1
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hcl
  have hδ := lossPositive c p B d hc0 h0 h1 hp1.le
  have hm : (E.card:ℝ) ≤ d := by exact_mod_cast hc
  have hB : 0 ≤ -log (1-B) := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have ht' : ∀ e ∈ E, 0 ≤ z e ∧ z e ≤ B := by
    intro e he
    have hu' := prodOne _ _ (hx e he) (hu e he)
    have hb' := hb e he
    exact ⟨mul_nonneg hb'.1 (Finset.prod_pos (hx e he)).le,
      (mul_le_of_le_one_right hb'.1 hu').trans hb'.2⟩
  have hz : ∀ e ∈ E, 0 ≤ u e ∧ u e ≤ -log (1-B) := by
    intro e he
    obtain ⟨h,h'⟩ := ht' e he
    exact ⟨neg_nonneg.mpr (log_nonpos (by linarith) (by linarith)),
      neg_le_neg (log_le_log (by linarith) (by linarith))⟩
  have hs : 0 ≤ ∑ e ∈ E, u e := Finset.sum_nonneg fun e he ↦ (hz e he).1
  have hsum : (∑ e ∈ E, u e) ≤ d*(-log (1-B)) := by
    have h := E.sum_le_card_nsmul u _ (fun e he ↦ (hz e he).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm hB)
  have he : ∀ e ∈ E, w e ≤ u e + (B/p)*(c/d) := by
    intro e h
    have hh := hb e h
    have h3 := sharpThreshold hd ht _ hh.1 (hh.2.trans h1.le)
      (S e) (x e) (hx e h) (hu e h)
    change w e + log (1 - z e) ≤ b e / p * (c/d) at h3
    have h4 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh.2 hpp.le) (div_nonneg hc0.le hd0.le)
    dsimp [u]
    linarith
  have hsum' := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum'
  have h5 : (E.card:ℝ)*((B/p)*(c/d)) ≤ B/p*c := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (B/p)*(c/d))).trans
    apply le_of_eq
    field_simp
  exact ⟨hδ, distBound _ _ _ _ _ _ d hc0 hs ha (by positivity) hδ hsum
    (hsum'.trans (add_le_add_right h5 _))⟩

end PrivateCNF
