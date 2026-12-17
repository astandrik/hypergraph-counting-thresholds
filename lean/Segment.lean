import Messages

/-! Compare any two assignments of incoming messages by a segment inside the domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF

variable {ι α : Type*}

theorem termBound (S : Finset α) (x v : α → ℝ) (w : ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2)
    (hv : ∀ i ∈ S, |v i| ≤ w) :
    |slopeTerm S x v| ≤ mass S x * w := by
  have ha : 0 < 2 - ∏ i ∈ S, x i := by linarith [prodOne _ _ hx hu]
  have hh := div_pos (Finset.prod_pos hx) ha
  unfold slopeTerm mass
  rw [abs_mul, abs_neg, abs_of_pos hh, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hc := hNonneg _ (hx _ hi) (hu _ hi)
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hv i hi) hc

variable (E : Finset ι) (S : ι → Finset α) (a : ℝ)

/-- A single computation node in message coordinates. -/
noncomputable def step (u : ι → α → ℝ) :=
  log (2 + outgoing E S (fun e i ↦ prob (u e i)) a)

noncomputable def speed (u v : ι → α → ℝ) :=
  (∑ e ∈ E, slopeTerm (S e) (fun i ↦ prob (u e i)) (v e)) /
    (2 + outgoing E S (fun e i ↦ prob (u e i)) a)

theorem stepDeriv (u : ℝ → ι → α → ℝ) (v : ι → α → ℝ) (t : ℝ)
    (du : ∀ e ∈ E, ∀ i ∈ S e, HasDerivAt (fun z ↦ u z e i) (v e i) t)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u t e i) (ha : 0 ≤ a) :
    HasDerivAt (fun z ↦ step E S a (u z)) (speed E S a (u t) v) t := by
  have ht := HasDerivAt.fun_sum
    (A := fun e z ↦ penalty (S e) (fun i ↦ prob (u z e i)))
    (A' := fun e ↦ slopeTerm (S e) (fun i ↦ prob (u t e i)) (v e))
    (u := E) (fun e he ↦ termDeriv (S e) (fun i z ↦ u z e i) (v e) t (du e he) (hu e he))
  have hs := (normalizer E S (fun e i ↦ prob (u t e i)) a
    (fun e _ i _ ↦ pp _) (fun e he i hi ↦ probHalf (hu e he i hi)) ha).1
  have h2 : 0 < 2 + outgoing E S (fun e i ↦ prob (u t e i)) a := by linarith
  exact ((ht.const_add a).const_add 2).log h2.ne'

theorem speedBound (u v : ι → α → ℝ) (M : ℝ)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u e i)
    (hv : ∀ e ∈ E, ∀ i ∈ S e, |v e i| ≤ M / rho ^ (S e).card)
    (ha : 0 ≤ a) :
    |speed E S a u v| ≤ weightedRow E S (fun e i ↦ prob (u e i)) a * M := by
  let x : ι → α → ℝ := fun e i ↦ prob (u e i)
  have hx : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i := fun e _ i _ ↦ pp _
  have hy : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2 :=
    fun e he i hi ↦ probHalf (hu e he i hi)
  have hs := (normalizer E S x a hx hy ha).1
  have hd : 0 < 2 + outgoing E S x a := by linarith
  unfold speed weightedRow
  rw [abs_div, abs_of_pos hd, Finset.sum_mul]
  calc
    _ ≤ (∑ e ∈ E, mass (S e) (x e) * (M / rho ^ (S e).card)) /
        (2 + outgoing E S x a) := by
      apply div_le_div_of_nonneg_right _ hd.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      exact fun e he ↦ termBound _ _ _ _ (hx e he) (hy e he) (hv e he)
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro e _
      dsimp [x]
      ring

theorem segment (u v : ι → α → ℝ) (M C : ℝ)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u e i)
    (hv : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ v e i)
    (hδ : ∀ e ∈ E, ∀ i ∈ S e, |v e i - u e i| ≤ M / rho ^ (S e).card)
    (ha : 0 ≤ a) (hm : 0 ≤ M)
    (hb : ∀ x : ι → α → ℝ, (∀ e ∈ E, ∀ i ∈ S e, 0 < x e i) →
      (∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) → weightedRow E S x a ≤ C) :
    |step E S a v - step E S a u| ≤ C * M := by
  let V : ι → α → ℝ := fun e i ↦ v e i - u e i
  let p : ℝ → ι → α → ℝ := fun t e i ↦ u e i + t * V e i
  have hl : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ p t e i := by
    intro t ht e he i hi
    dsimp [p, V]
    nlinarith [ht.1, ht.2, hu e he i hi, hv e he i hi]
  have hD : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun z ↦ step E S a (p z))
      (speed E S a (p t) V) t := by
    intro t ht
    apply stepDeriv E S a p V t _ (hl t ht) ha
    intro e _ i _
    simpa [p] using (((hasDerivAt_id' t).mul_const (V e i)).const_add (u e i))
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ step E S a (p t))
    (fun t ↦ speed E S a (p t) V) zero_lt_one
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hD t (Set.Ioo_subset_Icc_self ht))
  have hp0 : p 0 = u := by funext e i; simp [p]
  have hp1 : p 1 = v := by funext e i; simp [p, V]
  simp only [hp1, hp0, sub_zero, div_one] at heq
  rw [← heq]
  have hw := hl t (Set.Ioo_subset_Icc_self ht)
  exact (speedBound E S a _ V M hw hδ ha).trans (mul_le_mul_of_nonneg_right
    (hb _ (fun e _ i _ ↦ pp _) (fun e hh i hi ↦ probHalf (hw _ hh _ hi))) hm)

theorem stableStep (u v : ι → α → ℝ) (M : ℝ)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u e i)
    (hv : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ v e i)
    (hδ : ∀ e ∈ E, ∀ i ∈ S e, |v e i - u e i| ≤ M / rho ^ (S e).card)
    (ha : 0 ≤ a) (hm : 0 ≤ M) (hd : E.card ≤ 10) :
    |step E S a v - step E S a u| ≤ (1 - 23/90000) * M :=
  segment E S a u v M _ hu hv hδ ha hm
    (fun x hx hy ↦ contraction E S x a hx hy ha hd)

theorem stableRoot (u v : ι → α → ℝ) (M : ℝ)
    (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u e i)
    (hv : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ v e i)
    (hδ : ∀ e ∈ E, ∀ i ∈ S e, |v e i - u e i| ≤ M / rho ^ (S e).card)
    (ha : 0 ≤ a) (hm : 0 ≤ M) (hd : E.card ≤ 11) :
    |step E S a v - step E S a u| ≤ 6 * M :=
  segment E S a u v M _ hu hv hδ ha hm (fun x hx hy ↦ rootBound E S x a hx hy ha hd)

end PrivateCNF
