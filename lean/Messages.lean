import Contraction

/-! The coordinate map and derivative formulas. The finite products are conditional
marginals, not assumed to be independent event probabilities. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real
namespace PrivateCNF


noncomputable def prob (u : ℝ) := (1 + exp (exp u - 2))⁻¹
noncomputable def encode (x : ℝ) := log (2 + log ((1-x)/x))

theorem pp (u : ℝ) : 0 < prob u := by unfold prob; positivity

theorem probHalf {u : ℝ} (hu : log 2 ≤ u) : prob u ≤ 1/2 := by
  have h := exp_le_exp.mpr hu
  rw [exp_log (by norm_num)] at h
  have hr : 1 ≤ exp (exp u - 2) := one_le_exp (by linarith)
  unfold prob
  rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem probLog (u : ℝ) : log ((1 - prob u) / prob u) = exp u - 2 := by
  rw [show (1 - prob u) / prob u = exp (exp u - 2) by
    unfold prob
    field_simp
    ring]
  exact log_exp _

theorem probEncode {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    prob (encode x) = x := by
  have hs : 1 ≤ (1-x)/x := by rw [le_div_iff₀ hx]; linarith
  have ha : 0 < 2 + log ((1-x)/x) := by linarith [log_nonneg hs]
  unfold prob encode
  rw [exp_log ha, add_sub_cancel_left, exp_log (div_pos (by linarith) hx)]
  rw [show 1 + (1-x)/x = 1/x by field_simp; ring]
  simp

theorem probDeriv {u : ℝ → ℝ} {v t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun z ↦ prob (u z)) (-(prob (u t)) * h (prob (u t)) * v) t := by
  have he := (((hu.exp.sub_const 2).exp).const_add 1)
  have hk := he.inv (by positivity)
  convert hk using 1
  all_goals try rfl
  unfold h
  rw [probLog]
  unfold prob
  field_simp
  ring

theorem logCostDeriv (t : ℝ) :
    HasDerivAt (fun u ↦ log (1 - prob u))
      (prob t * (2 + log ((1 - prob t) / prob t))) t := by
  have hP : 0 < 1 - prob t := by
    unfold prob
    rw [sub_pos, inv_lt_one₀ (by positivity)]
    linarith [exp_pos (exp t - 2)]
  have he := ((probDeriv (hasDerivAt_id' t)).const_sub 1).log hP.ne'
  convert he using 1
  unfold h
  field_simp

variable {α : Type*}

theorem childProduct (S : Finset α) (u : α → ℝ → ℝ) (v : α → ℝ) (t : ℝ)
    (du : ∀ i ∈ S, HasDerivAt (u i) (v i) t) :
    HasDerivAt (fun z ↦ ∏ i ∈ S, prob (u i z))
      (-(∏ i ∈ S, prob (u i t)) * ∑ i ∈ S, h (prob (u i t)) * v i) t := by
  classical
  have da := HasDerivAt.fun_finsetProd (u := S) (f := fun i z ↦ prob (u i z))
    (f' := fun i ↦ -prob (u i t) * h (prob (u i t)) * v i)
    (fun i hi ↦ probDeriv (du i hi))
  convert da using 1
  all_goals try rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← S.mul_prod_erase (fun j ↦ prob (u j t)) hi, smul_eq_mul]
  ring

noncomputable def slopeTerm (S : Finset α) (x v : α → ℝ) : ℝ :=
  -((∏ i ∈ S, x i) / (2 - ∏ i ∈ S, x i)) * ∑ i ∈ S, h (x i) * v i

theorem termDeriv (S : Finset α) (u : α → ℝ → ℝ) (v : α → ℝ) (t : ℝ)
    (du : ∀ i ∈ S, HasDerivAt (u i) (v i) t)
    (hu : ∀ i ∈ S, log 2 ≤ u i t) :
    HasDerivAt (fun z ↦ penalty S (fun i ↦ prob (u i z)))
      (slopeTerm S (fun i ↦ prob (u i t)) v) t := by
  have hp := prodOne S (fun i ↦ prob (u i t)) (fun i _ ↦ pp _)
    (fun i hi ↦ probHalf (hu i hi))
  have ht : 0 < 1 - (∏ i ∈ S, prob (u i t))/2 := by linarith
  have hd : 0 < 2 - ∏ i ∈ S, prob (u i t) := by linarith
  have he := ((((childProduct S u v t du).div_const 2).const_sub 1).log ht.ne').neg
  convert he using 1
  all_goals try rfl
  unfold slopeTerm
  field_simp

end PrivateCNF
