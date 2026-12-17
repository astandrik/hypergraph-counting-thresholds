import Necessary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Dropping an auxiliary vertex with a visible neighbor while retaining
arbitrary prior positive constraints. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*}
variable [Fintype V] [Fintype E] [Fintype A]
variable (G : SimpleGraph (Site V E A))

def nn (a : A) := univ.filter fun b : A ↦ G.Adj (.inr a) (.inr b)

def constrained (L : Finset A) :=
  (extensions G univ).filter fun B ↦ L ⊆ B

def drop (a : A) (B : Finset A) := B.erase a ∪ nn G a

theorem remove (a : A) (v : V) (hv : G.Adj (.inr a) (old v))
    (L B : Finset A) (ha : a ∉ L) (hb : B ∈ constrained G L) :
    drop G a B ∈ constrained G L ∧ a ∉ drop G a B := by
  obtain ⟨hg,hl⟩ := mem_filter.mp hb
  have ht := (mem_filter.mp hg).2
  have hm : ∀ x ∈ (univ : Finset (V ⊕ E)).disjSum B, x ≠ Sum.inr a →
      x ∈ (univ : Finset (V ⊕ E)).disjSum (drop G a B) := by
    rintro (x | x) hx hne
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (mem_union_left _
        (mem_erase.mpr ⟨fun e ↦ hne (by rw [e]), inr_mem_disjSum.mp hx⟩))
  have hz : ∀ x, G.Adj x (.inr a) →
      x ∈ (univ : Finset (V ⊕ E)).disjSum (drop G a B) := by
    rintro (x|b) he
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
  · intro x
    by_cases h : x = .inr a
    · subst x
      exact .inr ⟨old v,inl_mem_disjSum.mpr (mem_univ _),hv⟩
    rcases ht x with h1|⟨w,hw,had⟩
    · exact .inl (hm x h1 h)
    · by_cases he : w = .inr a
      · subst w
        exact .inl (hz x had)
      · exact .inr ⟨w,hm w hw he,had⟩
  · intro b h
    exact mem_union_left _ (mem_erase.mpr ⟨fun e ↦ ha (e ▸ h), hl h⟩)
  · simp [drop,nn]

theorem injection (a : A) (v : V) (hv : G.Adj (.inr a) (old v))
    (L : Finset A) (ha : a ∉ L) :
    ((constrained G L).filter fun B ↦ a ∈ B).card ≤
      ((constrained G L).filter fun B ↦ a ∉ B).card * 2 ^ (nn G a).card := by
  let off := (constrained G L).filter fun B ↦ a ∉ B
  let code := fun B ↦ (drop G a B,B ∩ nn G a)
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn code
  · intro B h
    obtain ⟨hb,_⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr (remove G a v hv L B ha hb),
      mem_powerset.mpr inter_subset_right⟩
  · intro B hb C hc h
    have he := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    change drop G a B = drop G a C at he
    change B ∩ nn G a = C ∩ nn G a at hi
    ext u
    by_cases hu : u = a
    · subst u
      exact iff_of_true (mem_filter.mp hb).2 (mem_filter.mp hc).2
    by_cases hn : u ∈ nn G a
    · have := Finset.ext_iff.mp hi u
      simpa [hn] using this
    · have := Finset.ext_iff.mp he u
      simpa [drop,hn,hu] using this

theorem ratioStep (a : A) (v : V) (hv : G.Adj (.inr a) (old v))
    (L : Finset A) (ha : a ∉ L) :
    (1 + 1/(2:ℝ) ^ (nn G a).card) * (constrained G (insert a L)).card ≤
      (constrained G L).card := by
  let off := (constrained G L).filter fun B ↦ a ∉ B
  have he : (constrained G (insert a L)) =
      ((constrained G L).filter fun B ↦ a ∈ B) := by
    ext B
    simp only [constrained,mem_filter,insert_subset_iff]
    tauto
  have hc : (constrained G (insert a L)).card + off.card = (constrained G L).card := by
    rw [he]
    exact card_filter_add_card_filter_not (fun B : Finset A ↦ a ∈ B)
  have hi : (constrained G (insert a L)).card ≤ off.card * 2 ^ (nn G a).card := by
    rw [he]
    exact injection G _ _ hv L ha
  have hi' : ((constrained G (insert a L)).card:ℝ) ≤
      (off.card:ℝ) * 2 ^ (nn G a).card := by exact_mod_cast hi
  rw [← hc, Nat.cast_add, add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_add_right ((div_le_iff₀ (by positivity)).mpr hi') _

theorem ratioProduct (L : Finset A) (hv : ∀ a ∈ L, ∃ v, G.Adj (.inr a) (old v)) :
    (∏ a ∈ L, (1 + 1/(2:ℝ) ^ (nn G a).card)) *
      (constrained G L).card ≤ (extensions G univ).card := by
  induction L using Finset.induction_on with
  | empty => simp [constrained]
  | @insert a L ha ih =>
    obtain ⟨v,hh⟩ := hv a (mem_insert_self _ _)
    have h := ih fun b hb ↦ hv b (mem_insert_of_mem hb)
    rw [prod_insert ha, mul_comm, ← mul_assoc, mul_comm _ (1 + _)]
    have hp : 0 ≤ (∏ b ∈ L, (1 + 1/(2:ℝ) ^ (nn G b).card)) :=
      Finset.prod_nonneg (fun _ _ ↦ by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right (ratioStep G a v hh L ha) hp) (by
      rw [mul_comm]; exact h)

end Rigidity
