import Factor

/-! Weighted cost of expanding long edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def rho : ℝ := 99999 / 100000

theorem rhoPos : 0 < rho := by norm_num [rho]
theorem rhoLe : rho ≤ 1 := by norm_num [rho]

theorem growth (k : ℕ) : (k : ℝ)^2 ≤ 3 * (2 * rho)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k ≤ 2
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [rho]
    have hl : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    push_cast
    calc
      _ ≤ (4 / 3 * (k : ℝ)) ^ 2 := by gcongr; linarith
      _ = (k : ℝ)^2 * (16/9) := by ring
      _ ≤ 3 * (2 * rho)^k * (2 * rho) := by
        have hu : (16:ℝ)/9 ≤ 2*rho := by norm_num [rho]
        have := rhoPos
        exact mul_le_mul ih hu (by norm_num) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem budgetCost (k : ℕ) (d : ℝ) (hd : d ≤ (k : ℝ) / 2^k) :
    d / rho^k ≤ d + 3/100000 := by
  have hr := rhoPos
  have ho := rhoLe
  have hb : 1 - rho^k ≤ (k:ℝ)/100000 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/100000) by norm_num) k
    rw [show (1 : ℝ) + -(1/100000) = rho by norm_num [rho]] at h
    linarith
  have hn : 0 ≤ 1 - rho^k :=
    sub_nonneg.mpr (pow_le_one₀ hr.le ho)
  have hp : (0:ℝ) < 2^k := by positivity
  have hg := growth k
  rw [mul_pow] at hg
  have hh : d * (1-rho^k) ≤ 3/100000 * rho^k := by
    calc
      _ ≤ ((k:ℝ) / 2^k) * (1-rho^k) := mul_le_mul_of_nonneg_right hd hn
      _ ≤ ((k:ℝ) / 2^k) * ((k:ℝ) / 100000) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

variable {α : Type*}

noncomputable def penalty (S : Finset α) (x : α → ℝ) : ℝ :=
  -log (1 - (∏ i ∈ S, x i)/2)

noncomputable def mass (S : Finset α) (x : α → ℝ) : ℝ :=
  (∏ i ∈ S, x i) / (2 - ∏ i ∈ S, x i) * ∑ i ∈ S, h (x i)

theorem hNonneg (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) : 0 ≤ h x := by
  have hl : 1 ≤ (1-x)/x := by rw [le_div_iff₀ hx]; linarith
  exact mul_nonneg (by linarith) (add_nonneg (by norm_num) (log_nonneg hl))

theorem hOne (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
    x * (2 + log ((1-x)/x)) ≤ 1 := by
  have ha := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1-x by linarith) hx)
  have hb := mul_le_mul_of_nonneg_left ha hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hb
  linarith

theorem prodBound (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    (∏ i ∈ S, x i) ≤ 1 / (2:ℝ)^S.card := by
  have hh : (∏ i ∈ S, x i) ≤ ∏ _i ∈ S, (1/2:ℝ) :=
    Finset.prod_le_prod (fun i hi ↦ (hx i hi).le) hu
  rwa [Finset.prod_const, one_div_pow] at hh

theorem prodOne (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    (∏ i ∈ S, x i) ≤ 1 := by
  refine (prodBound _ _ hx hu).trans ?_
  rw [← one_div_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem penaltyBounds (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) :
    0 ≤ penalty S x ∧ penalty S x ≤ 7/10 := by
  have ha := Finset.prod_pos hx
  have hb := prodOne _ _ hx hu
  have hc := Real.log_le_log (show (0:ℝ) < 1/2 by norm_num)
    (show 1/2 ≤ 1 - (∏ i ∈ S, x i)/2 by linarith)
  rw [log_div (by norm_num) (by norm_num), log_one] at hc
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  · unfold penalty
    linarith [log_two_lt_d9]

theorem massDecay (S : Finset α) (x : α → ℝ) (s : ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, x i ≤ 1/2) (hs : 0 ≤ s) :
    mass S x / (2+s) ≤ (S.card:ℝ) / 2^S.card := by
  by_cases he : S.card = 0
  · simp [Finset.card_eq_zero.mp he, mass]
  let P := ∏ i ∈ S, x i
  let L := ∑ i ∈ S, h (x i)
  have hp : 0 < P := Finset.prod_pos hx
  have hq : P ≤ 1 := prodOne _ _ hx hu
  have hsize : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have ht := tangent (show 0 < 1/P by positivity)
    (show (0:ℝ) < 2^S.card by positivity)
  rw [log_pow] at ht
  have hz := Finset.sum_le_sum (s := S) (fun i hi ↦ hBound _ (hx i hi) (hu i hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Real.log_prod
    (fun i hi ↦ (one_div_pos.mpr (hx i hi)).ne'), Finset.sum_const,
    nsmul_eq_mul] at hz
  simp only [one_div, Finset.prod_inv_distrib] at hz
  have hL : L ≤ 2 * log (1/P) + S.card * (1 - 2 * log 2) := by
    rw [one_div]; exact hz
  have m : P*L ≤ ((S.card:ℝ)-2)*P + 2 / 2^S.card := by
    have v : L ≤ ((S.card:ℝ)-2)+2*(1/P/2^S.card) := by linarith
    have a := mul_le_mul_of_nonneg_left v hp.le
    rw [mul_add, show P * (2 * (1/P/2^S.card)) = 2/2^S.card by field_simp] at a
    linarith
  have a1 : P*L ≤ 2 * ((S.card:ℝ) / 2^S.card) := by
    have hR : P ≤ 1/(2:ℝ)^S.card := prodBound _ _ hx hu
    have v := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*((S.card:ℝ)-1) by linarith)
    rw [show 2*((S.card:ℝ)-1)*(1/2^S.card) =
      2*((S.card:ℝ)/2^S.card)-2/2^S.card by ring] at v
    nlinarith
  change P/(2-P)*L/(2+s) ≤ _
  rw [div_le_iff₀ (by linarith : 0 < 2+s), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  refine a1.trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end PrivateCNF
