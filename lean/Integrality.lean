import Optimum

/-! An integrality constraint for optimal realizations, independent of the
classification of tight erasure maps. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

def exponent (d k : ℕ) := (d-1)*(k/2) + d*(k%2)
def oddPart (d k : ℕ) := (2^(d-1)+1)^(k/2) * (2^d+1)^(k%2)

theorem oddSucc (n : ℕ) (h : 1 ≤ n) : Nat.Coprime 2 (2^n+1) := by
  have hh : 2 ∣ 2^n := by simpa using Nat.pow_dvd_pow 2 h
  have hs : (2^n+1)%2 = 1 := by omega
  change Nat.gcd _ _ = 1
  rw [Nat.gcd_rec,hs]
  decide

theorem inLowestTerms (d k : ℕ) (hd : 2 ≤ d) :
    Nat.Coprime (2^exponent d k) (oddPart d k) := by
  unfold oddPart
  exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
    ((oddSucc _ (show 1 ≤ d-1 by omega)).pow_right _) ((oddSucc _ (by omega : 1 ≤ d)).pow_right _))

theorem lowestTermsValue (d k : ℕ) (hd : 2 ≤ d) :
    minimum (1/(2:ℝ)^d) k = oddPart d k / (2:ℝ)^exponent d k := by
  have ha : (1:ℝ)+2*(1/2^d) = (2^(d-1)+1)/2^(d-1) := by
    rw [show (2:ℝ)^d = 2^(d-1)*2 by rw [←pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  have hb : (1:ℝ)+1/2^d = (2^d+1)/2^d := by field_simp
  unfold minimum oddPart exponent
  rw [ha,hb,div_pow,div_pow,div_mul_div_comm,pow_add,←pow_mul,←pow_mul]
  push_cast
  rfl

theorem divisor (d k a b : ℕ) (hd : 2 ≤ d)
    (he : minimum (1/(2:ℝ)^d) k * a = b) : 2^exponent d k ∣ a := by
  rw [lowestTermsValue d k hd,div_mul_eq_mul_div] at he
  have h := (div_eq_iff (by positivity)).mp he
  have hm : oddPart d k * a = b * 2^exponent d k := by exact_mod_cast h
  exact (inLowestTerms d k hd).dvd_of_dvd_mul_left (by rw [hm]; exact dvd_mul_left _ _)

theorem strictGroup {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/4) (n : ℕ) (hn : 3 ≤ n) :
    minimum x n < 1 + 2^n*x/2 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have hb : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by omega)
  have hs : 0 < 3/2*(2:ℝ)^m - 2^m*x - 2 := by nlinarith
  rw [show n=m+2 by omega,minTwo]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (minGroup hx.le hu m)
    (by positivity : 0 ≤ 1+2*x)) ?_
  rw [pow_add]
  linarith only [mul_pos hx hs]

theorem pairLimit {I : Type*} (L : Finset I) (r : I → ℕ)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/4)
    (h : (∏ a ∈ L, (1+2^(r a)*x/2)) ≤ minimum x (∑ a ∈ L, r a)) :
    (∑ a ∈ L, r a) ≤ 2 * L.card := by
  rw [mul_comm,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  by_contra! big
  rw [← L.sum_erase_add r ha,← L.prod_erase_mul (fun a ↦ 1+2^(r a)*x/2) ha] at h
  have hlt := mul_lt_mul_of_pos_left (strictGroup hx hu (r a) big)
    (show 0 < minimum x (∑ a ∈ L.erase a, r a) by unfold minimum; positivity)
  have hle := mul_le_mul_of_nonneg_right (minGroups (L.erase a) r hx.le hu)
    (by positivity : 0 ≤ 1+2^(r a)*x/2)
  exact (not_lt_of_ge (h.trans (minAdd hx.le _ _))) (hlt.trans_le hle)

end Rigidity
