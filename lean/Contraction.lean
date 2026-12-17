import Arity

/-! Contraction of the child Jacobian with a depth charge equal to the arity.
The outer finite set indexes clause positions. Distinct positions can have equal supports. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


variable {ι α : Type*} (E : Finset ι) (S : ι → Finset α) (x : ι → α → ℝ)
  (a : ℝ)

/-- Negative log odds, including an arbitrary nonnegative field a. -/
noncomputable def outgoing : ℝ := a + ∑ e ∈ E, penalty (S e) (x e)

/-- Absolute row sum in log-shifted coordinates, with the arity discount reversed. -/
noncomputable def weightedRow : ℝ :=
  ∑ e ∈ E, mass (S e) (x e) / (2 + outgoing E S x a) / rho ^ (S e).card

theorem normalizer (hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) (ha : 0 ≤ a) :
    0 ≤ outgoing E S x a ∧
    outgoing E S x a ≤ a + (E.card : ℝ) * (7/10) := by
  unfold outgoing
  constructor
  · exact add_nonneg ha (Finset.sum_nonneg (fun e he ↦
      (penaltyBounds _ _ (hx e he) (hu e he)).1))
  · have t := E.sum_le_card_nsmul (fun e ↦ penalty (S e) (x e))
      (7/10:ℝ) (fun e he ↦ (penaltyBounds _ _ (hx e he) (hu e he)).2)
    rw [nsmul_eq_mul] at t
    exact add_le_add_right t a

theorem rowBound (hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) (ha : 0 ≤ a) :
    weightedRow E S x a ≤
    ((∑ e ∈ E, penalty (S e) (x e)) + E.card * (399/2000))/(2 + outgoing E S x a) +
      E.card * (3/100000) := by
  have hs := (normalizer _ _ _ _ hx hu ha).1
  have hd : 0 < 2 + outgoing E S x a := by linarith
  have ht : ∀ e ∈ E, mass (S e) (x e) ≤ penalty (S e) (x e) + 399/2000 := by
    intro e he
    have h := factorBound _ _ (hx e he) (hu e he)
    unfold mass penalty
    unfold excess at h
    linarith
  have hm := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hm
  have hv := Finset.sum_le_sum (s := E) (fun e he ↦
    budgetCost _ _ (massDecay _ _ _ (hx e he) (hu e he) hs))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hv
  refine hv.trans (add_le_add_left ?_ _)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hd.le)

/-- The explicit error budget at non-root queries after the cost of long clauses. -/
theorem contraction (hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) (ha : 0 ≤ a)
    (hd : E.card ≤ 10) : weightedRow E S x a ≤ 1 - 23/90000 := by
  apply (rowBound _ _ _ _ hx hu ha).trans
  have ht : (E.card:ℝ) ≤ 10 := by exact_mod_cast hd
  obtain ⟨hs,hr⟩ := normalizer _ _ _ _ hx hu ha
  have hc : (∑ e ∈ E, penalty (S e) (x e)) + E.card * (399/2000) ≤
      (1 - 1/1800) * (2 + outgoing E S x a) := by
    unfold outgoing at *
    linarith
  have hb := (div_le_iff₀ (show 0 < 2 + outgoing E S x a by linarith)).mpr hc
  linarith

/-- No contraction is needed at the separately bounded topmost query. -/
theorem rootBound (hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) (ha : 0 ≤ a)
    (hd : E.card ≤ 11) : weightedRow E S x a ≤ 6 := by
  apply (rowBound _ _ _ _ hx hu ha).trans
  have ht : (E.card:ℝ) ≤ 11 := by exact_mod_cast hd
  have hs := (normalizer _ _ _ _ hx hu ha).1
  have hc : (∑ e ∈ E, penalty (S e) (x e)) + E.card * (399/2000) ≤
      2 * (2 + outgoing E S x a) := by
    unfold outgoing at *
    linarith
  have hb := (div_le_iff₀ (show 0 < 2 + outgoing E S x a by linarith)).mpr hc
  linarith

end PrivateCNF
