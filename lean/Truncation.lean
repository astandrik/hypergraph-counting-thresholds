import Segment

/-! Truncation error for the abstract finite message recursion. Budgets are natural
numbers with saturating subtraction. Node data allow repeated edges and zero arity. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


theorem stepLower (E : Finset ℕ) (S : ℕ → Finset ℕ) (u : ℕ → ℕ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hu : ∀ e ∈ E, ∀ i ∈ S e, log 2 ≤ u e i) :
    log 2 ≤ step E S a u := by
  apply log_le_log (by norm_num)
  exact le_add_of_nonneg_right
    (normalizer E S (fun e i ↦ prob (u e i)) a
      (fun _ _ _ _ ↦ pp _) (fun e he i hi ↦ probHalf (hu e he i hi)) ha).1

theorem truncRange (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ 23 * log 2) :
    log 2 ≤ log (2+t) ∧ |log 2 - log (2+t)| ≤ 3 := by
  have hl := log_le_log (show (0:ℝ) < 2 by norm_num) (le_add_of_nonneg_right ht)
  refine ⟨hl, abs_sub_le_iff.mpr ⟨by linarith, ?_⟩⟩
  rw [sub_le_iff_le_add, log_le_iff_le_exp (by linarith), exp_add, exp_log (by norm_num)]
  have he := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith [log_two_lt_d9]

/-- The true tree may continue past the cutoff. At zero budget we assume only that
the true negative log odds belong to the range of valid calls. The estimate uses x = 1/2. -/
inductive Visit : ℕ → ℕ → ℝ → ℝ → Prop where
  | stop (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 23 * log 2) :
      Visit d 0 (log (2+t)) (log 2)
  | node (d L : ℕ) (E : Finset ℕ) (S : ℕ → Finset ℕ) (a : ℝ)
      (u v : ℕ → ℕ → ℝ) (ha : 0 ≤ a) (he : E.card ≤ d)
      (children : ∀ e ∈ E, ∀ i ∈ S e, Visit 10 (L+1-(S e).card) (u e i) (v e i)) :
      Visit d (L+1) (step E S a u) (step E S a v)

theorem childBudget (n k : ℕ) :
    3 * rho ^ (n - k) ≤ 3 * rho ^ n / rho ^ k := by
  rw [le_div_iff₀ (pow_pos rhoPos k), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one rhoPos.le rhoLe (by omega)) (by norm_num)

/-- Every legal evaluation tree satisfies the simultaneous root and non-root bounds. -/
theorem visitError {d L : ℕ} {u v : ℝ} (h : Visit d L u v) (hd : d ≤ 11) :
    log 2 ≤ u ∧ log 2 ≤ v ∧ |v-u| ≤ 18*rho^L ∧ (d ≤ 10 → |v-u| ≤ 3*rho^L) := by
  induction h with
  | stop d t ht hu =>
    obtain ⟨hl, hb⟩ := truncRange t ht hu
    exact ⟨hl, le_rfl, by simpa using (hb.trans (show (3:ℝ) ≤ 18 by norm_num)),
      fun _ ↦ by simpa using hb⟩
  | node d L E S a u v ha he children ih =>
    have hw := fun e he i hi ↦ ih e he i hi (by decide)
    have hu := fun e he i hi ↦ (hw e he i hi).1
    have hv := fun e he i hi ↦ (hw e he i hi).2.1
    have hb : ∀ e ∈ E, ∀ i ∈ S e,
        |v e i - u e i| ≤ 3*rho^(L+1)/rho^(S e).card := by
      intro e hh i hi
      exact ((hw e hh i hi).2.2.2 le_rfl).trans (childBudget (L+1) (S e).card)
    have hp : 0 ≤ 3*rho^(L+1) := mul_nonneg (by norm_num) (pow_pos rhoPos _).le
    refine ⟨stepLower _ _ _ _ ha hu, stepLower _ _ _ _ ha hv, ?_, ?_⟩
    · linarith [stableRoot E S a u v _ hu hv hb ha hp (he.trans hd)]
    · intro hd'
      linarith [stableStep E S a u v _ hu hv hb ha hp (he.trans hd')]

theorem estimateLog {u v : ℝ} (hu : log 2 ≤ u) (hv : log 2 ≤ v) :
    |log (1 - prob v) - log (1 - prob u)| ≤ |v-u| := by
  have hd := fun t (_ : t ∈ Set.Ici (log 2)) ↦ (logCostDeriv t).hasDerivWithinAt
    (s := Set.Ici (log 2))
  have hb : ∀ t ∈ Set.Ici (log 2), ‖prob t * (2 + log ((1 - prob t) / prob t))‖ ≤ 1 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hOne _ (pp _) (probHalf ht)
    · rw [probLog, add_sub_cancel]
      exact mul_nonneg (pp t).le (exp_pos _).le
  have h := (convex_Ici (log 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv)
  simpa only [one_mul, Real.norm_eq_abs] using h

/-- Recover a partition function by zero pinning in a fixed variable order. -/
noncomputable def recover (W : Finset ℕ) (u : ℕ → ℝ) := ∏ i ∈ W, (1 - prob (u i))⁻¹

theorem totalLog (W : Finset ℕ) (u v : ℕ → ℝ) (L : ℕ)
    (h : ∀ i ∈ W, Visit 11 L (u i) (v i)) :
    0 < recover W u ∧ 0 < recover W v ∧
    |log (recover W v) - log (recover W u)| ≤ W.card * (18*rho^L) := by
  have hl := fun i hi ↦ visitError (h i hi) le_rfl
  have hp : ∀ i ∈ W, 0 < (1 - prob (u i))⁻¹ :=
    fun i hi ↦ inv_pos.mpr (by linarith [probHalf (hl i hi).1])
  have hq : ∀ i ∈ W, 0 < (1 - prob (v i))⁻¹ :=
    fun i hi ↦ inv_pos.mpr (by linarith [probHalf (hl i hi).2.1])
  refine ⟨Finset.prod_pos hp, Finset.prod_pos hq, ?_⟩
  unfold recover
  rw [Real.log_prod (fun i hi ↦ (hq i hi).ne'), Real.log_prod (fun i hi ↦ (hp i hi).ne'),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  have hw := hl i hi
  rw [log_inv, log_inv, neg_sub_neg, abs_sub_comm]
  exact (estimateLog hw.1 hw.2.1).trans hw.2.2.1

theorem ratioBound (A B ε : ℝ) (ha : 0 < A) (hb : 0 < B) (hε : 0 < ε)
    (hu : ε ≤ 1) (he : |log B - log A| ≤ ε/2) :
    (1-ε)*A ≤ B ∧ B ≤ (1+ε)*A := by
  have ht : 1-ε/2 > 0 := by linarith
  have hh := abs_le.mp he
  have hv : -(ε/2) ≤ log (B/A) ∧ log (B/A) ≤ ε/2 := by
    rw [log_div hb.ne' ha.ne']; exact hh
  have h1 := (Real.add_one_le_exp (-(ε/2))).trans (exp_le_exp.mpr hv.1)
  have h2 := (exp_le_exp.mpr hv.2).trans
    (exp_bound_div_one_sub_of_interval (by linarith) (by linarith))
  rw [exp_log (div_pos hb ha)] at h1 h2
  have h3 : B/A ≤ 1+ε := by
    apply h2.trans
    rw [div_le_iff₀ ht]
    nlinarith
  exact ⟨(le_div_iff₀ ha).mp (by linarith), (div_le_iff₀ ha).mp h3⟩

theorem relativeError (W : Finset ℕ) (u v : ℕ → ℝ) (L : ℕ) (ε : ℝ)
    (h : ∀ i ∈ W, Visit 11 L (u i) (v i)) (he : 0 < ε) (hu : ε ≤ 1)
    (hL : 36 * (W.card : ℝ) * rho^L ≤ ε) :
    (1-ε)*recover W u ≤ recover W v ∧ recover W v ≤ (1+ε)*recover W u := by
  obtain ⟨ha,hb,hc⟩ := totalLog W u v L h
  exact ratioBound _ _ _ ha hb he hu (by linarith)

end PrivateCNF
