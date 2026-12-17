import Hidden

/-! Optimal product over all group sizes. Independent of graph labeling. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

def minimum (x : ℝ) (n : ℕ) : ℝ := (1+2*x)^(n/2) * (1+x)^(n%2)

theorem minNonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ minimum x n := by
  unfold minimum
  positivity

theorem minTwo (x : ℝ) (n : ℕ) : minimum x (n+2) = (1+2*x)*minimum x n := by
  unfold minimum
  rw [Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 2), pow_succ]
  ring

theorem minOne {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    minimum x (n+1) ≤ (1+x)*minimum x n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [minimum]
  | one => norm_num [minimum]; nlinarith [sq_nonneg x]
  | more n ih _ =>
    rw [show n+2+1 = n+1+2 by omega, minTwo, minTwo x n]
    exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+2*x)).trans (by
      apply le_of_eq; ring)

theorem minAdd {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    minimum x (n+m) ≤ minimum x n * minimum x m := by
  induction n using Nat.twoStepInduction with
  | zero => simp [minimum]
  | one =>
    rw [Nat.add_comm, show minimum x 1 = 1+x by norm_num [minimum]]
    exact minOne hx m
  | more n ih _ =>
    rw [show n+2+m = n+m+2 by omega, minTwo, minTwo x n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem minGroup {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) (n : ℕ) :
    minimum x n ≤ 1 + 2^n*x/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [minimum]; linarith
  | one => norm_num [minimum]
  | more n ih _ =>
    by_cases h : n = 0
    · subst n
      norm_num [minimum]
      linarith
    have hb : (2:ℝ) ≤ 2^n :=
      by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega)
    have hs : 0 ≤ 3/2*(2:ℝ)^n - 2^n*x - 2 := by nlinarith
    rw [minTwo]
    refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+2*x)).trans ?_
    rw [pow_add]
    linarith only [mul_nonneg hx hs]

theorem minGroups {α : Type*} (G : Finset α) (r : α → ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    minimum x (∑ a ∈ G, r a) ≤ ∏ a ∈ G, (1+2^(r a)*x/2) := by
  induction G using Finset.induction_on with
  | empty => simp [minimum]
  | @insert a G ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (minAdd hx _ _).trans (mul_le_mul (minGroup hx hu _) ih
      (minNonneg hx _) (by positivity))

theorem compareDegree (r d w : ℕ) (h : r+w ≤ d+1) :
    1 + 2^r * (1/(2:ℝ)^d) / 2 ≤ 1 + 1/(2:ℝ)^w := by
  apply add_le_add_right
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  rw [pow_add,pow_succ] at ht
  field_simp
  linarith

theorem groupedBound {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
    (G : SimpleGraph (Site V E A)) (S : Finset (V ⊕ E)) (L : Finset A)
    (r : A → ℕ) (d : ℕ)
    (contact : ∀ a ∈ L, ∃ v, G.Adj (.inr a) (old v))
    (size : ∀ a ∈ L, r a + (nn G a).card ≤ d+1)
    (forced : ∀ B ∈ extensions G S, L ⊆ B) :
    (∏ a ∈ L, (1+2^(r a)*(1/(2:ℝ)^d)/2)) * (extensions G S).card ≤
      (extensions G univ).card := by
  have hm : (∏ a ∈ L, (1+2^(r a)*(1/(2:ℝ)^d)/2)) ≤
      (∏ a ∈ L, (1+1/(2:ℝ)^(nn G a).card)) := Finset.prod_le_prod
    (fun _ _ ↦ by positivity) (fun a h ↦ compareDegree _ _ _ (size a h))
  have hb : extensions G S ⊆ constrained G L := by
    intro B h
    exact mem_filter.mpr ⟨monotone G (subset_univ _) h,forced _ h⟩
  exact (mul_le_mul hm (Nat.cast_le.mpr (card_le_card hb)) (by positivity)
    (Finset.prod_nonneg (fun _ _ ↦ by positivity))).trans (ratioProduct G L contact)

theorem multiplicityBound {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
    (G : SimpleGraph (Site V E A)) (S : Finset (V ⊕ E)) (L : Finset A)
    (r : A → ℕ) (d : ℕ) (hd : 2 ≤ d)
    (contact : ∀ a ∈ L, ∃ v, G.Adj (.inr a) (old v))
    (size : ∀ a ∈ L, r a + (nn G a).card ≤ d+1)
    (forced : ∀ B ∈ extensions G S, L ⊆ B) :
    minimum (1/(2:ℝ)^d) (∑ a ∈ L, r a) * (extensions G S).card ≤
      (extensions G univ).card := by
  have ht : 1/(2:ℝ)^d ≤ 1/4 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) hd)).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right (minGroups L r (by positivity) ht)
    (by positivity : 0 ≤ ((extensions G S).card:ℝ))).trans
      (groupedBound G S L r d contact size forced)

end Rigidity
