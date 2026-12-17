import AllCounts

/-! Lower bounds for events in a family of feasible bit vectors. A set
of coordinates can be blocked by earlier zero assignments. The other
coordinates can still be switched on. No association hypothesis is used. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Upward

variable {A : Type*}

abbrev Family (A : Type*) := Finset (Finset A)
abbrev Event (A : Type*) := Finset A → Prop

def allows (F : Family A) (L : Finset A) : Prop :=
  ∀ B ∈ F, ∀ a ∉ L, insert a B ∈ F

def rises (P : Event A) : Prop :=
  ∀ B C, P B → B ⊆ C → P C

def size (F : Family A) : ℝ := F.card
def given (F : Family A) (P : Event A) := F.filter P

def lower (F : Family A) (P : Event A) (p : ℝ) : Prop := p * size F ≤ size (given F P)

theorem nonneg (F : Family A) : 0 ≤ size F := by unfold size; positivity

theorem size_le {F T : Family A} (h : F ⊆ T) : size F ≤ size T :=
  Nat.cast_le.mpr (card_le_card h)

theorem free {F : Family A} (h : Terminal.upward F) : allows F ∅ :=
  fun B hb a _ ↦ h _ _ hb (subset_insert a B)

theorem restrict {F : Family A} {L : Finset A} {P : Event A} (h : allows F L)
    (hp : rises P) : allows (given F P) L := by
  intro B hb a ha
  obtain ⟨hm,hh⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨h _ hm a ha,hp _ _ hh (subset_insert a B)⟩

theorem mem {F : Family A} {B : Finset A} {P : Event A} :
    B ∈ given F P ↔ B ∈ F ∧ P B := mem_filter

theorem weaker {F : Family A} {P Q : Event A} {p q : ℝ} (h : lower F P p)
    (hp : q ≤ p) (himp : ∀ B ∈ F, P B → Q B) : lower F Q q := by
  refine (mul_le_mul_of_nonneg_right hp (nonneg F)).trans (h.trans (size_le ?_))
  intro B hb
  obtain ⟨hm,hb⟩ := mem.mp hb
  exact mem.mpr ⟨hm,himp _ hm hb⟩

theorem certainty {F : Family A} {P : Event A} (h : ∀ B ∈ F, P B) : lower F P 1 := by
  unfold lower
  rw [one_mul]
  exact size_le (fun B hb ↦ mem.mpr ⟨hb,h B hb⟩)

theorem trivialBound (F : Family A) (P : Event A) : lower F P 0 := by
  unfold lower
  rw [zero_mul]
  exact nonneg _

theorem chain {F : Family A} {P Q : Event A} {p q : ℝ} (h : lower F P p)
    (hh : lower (given F P) Q q) (hq : 0 ≤ q) : lower F (fun B ↦ P B ∧ Q B) (p*q) := by
  have he : given (given F P) Q = given F (fun B ↦ P B ∧ Q B) := by
    ext B; simp only [given,mem_filter,and_assoc]
  unfold lower
  rw [←he,mul_comm p q,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h hq).trans hh

def hit (L : Finset A) : Event A := fun B ↦ ∃ a ∈ L, a ∈ B

theorem moves (L : Finset A) : rises (hit L) := by
  rintro B C ⟨a,ha,hb⟩ hs
  exact ⟨a,ha,hs hb⟩

theorem addGroup {F : Family A} {L : Finset A} (h : allows F L) (T : Finset A)
    (ht : ∀ a ∈ T, a ∉ L) (B : Finset A) (hb : B ∈ F) : T ∪ B ∈ F := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert a T ha ih =>
    rw [insert_union]
    exact h _ (ih (fun b hm ↦ ht _ (mem_insert_of_mem hm))) a (ht _ (mem_insert_self _ _))

theorem hitCost {F : Family A} {L : Finset A} (h : allows F L) (T : Finset A)
    (ht : ∀ a ∈ T, a ∉ L) : lower F (hit T) (1-1/(2:ℝ)^T.card) := by
  let M := F.filter (fun B ↦ ¬hit T B)
  let code : Finset A × Finset A → Finset A := fun x ↦ x.1 ∪ x.2
  have split : ∀ x ∈ T.powerset ×ˢ M, code x ∩ T = x.1 ∧ code x \ T = x.2 := by
    rintro ⟨C,B⟩ hx
    obtain ⟨hc,hb⟩ := mem_product.mp hx
    have hs := mem_powerset.mp hc
    have hn := (mem_filter.mp hb).2
    constructor
    · ext a
      change a ∈ (C ∪ B) ∩ T ↔ a ∈ C
      rw [mem_inter,mem_union]
      exact ⟨fun h ↦ h.1.resolve_right (fun he ↦ hn ⟨a,h.2,he⟩),
        fun ha ↦ ⟨Or.inl ha,hs ha⟩⟩
    · ext a
      change a ∈ (C ∪ B) \ T ↔ a ∈ B
      rw [mem_sdiff,mem_union]
      exact ⟨fun h ↦ h.1.resolve_left (fun he ↦ h.2 (hs he)),
        fun ha ↦ ⟨Or.inr ha,fun he ↦ hn ⟨a,he,ha⟩⟩⟩
  have hc : (T.powerset ×ˢ M).card ≤ F.card := by
    apply card_le_card_of_injOn code
    · rintro ⟨C,B⟩ hx
      obtain ⟨hc,hb⟩ := mem_product.mp hx
      exact addGroup h C (fun a ha ↦ ht a (mem_powerset.mp hc ha)) B (mem_filter.mp hb).1
    · intro x hx y hy he
      exact Prod.ext (by rw [←(split _ hx).1,←(split _ hy).1,he])
        (by rw [←(split _ hx).2,←(split _ hy).2,he])
  rw [card_product,card_powerset] at hc
  have hh : (2:ℝ)^T.card * size M ≤ size F := by unfold size; exact_mod_cast hc
  have heq : size (given F (hit T)) + size M = size F := by
    unfold size given M
    exact_mod_cast card_filter_add_card_filter_not (s := F) (hit T)
  have hle : size M ≤ size F / (2:ℝ)^T.card :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  unfold lower
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

end Upward
