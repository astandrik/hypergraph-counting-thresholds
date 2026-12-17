import Survive

/-! Every input edge has a witness as soon as each terminal lies in at
least three distinct rows. No degree assumption on the output is used yet. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Terminal

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

omit [Fintype V] [Fintype E] in
theorem pairAt (R : E → Finset V) (two : ∀ i, (R i).card = 2)
    {v : V} {i : E} (hv : v ∈ R i) : ∃ w, v ≠ w ∧ R i = {v,w} := by
  obtain ⟨x,y,hne,he⟩ := card_eq_two.mp (two i)
  rw [he] at hv ⊢
  rcases mem_insert.mp hv with h|h
  · subst v; exact ⟨y,hne,rfl⟩
  · have := mem_singleton.mp h
    subst v; exact ⟨x,hne.symm,pair_comm _ _⟩

omit [Fintype V] [Fintype E] [Fintype A] in
theorem separate (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    {i j : E} {a : A} (hi : witness R G i a) (hj : witness R G j a) :
    i = j := different R two hl (fun v hv ↦ (hj v).mp ((hi v).mpr hv))

theorem absentEdge (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (tests : twoTests R G) (i : E)
    (absent : ∀ v ∈ R i, ∀ w ∈ R i, ¬ G.Adj (.inl v) (.inl w)) :
    ∃ a, witness R G i a := by
  by_contra! hn
  have hs : fiber G ∅ ⊆ fiber G (R i) := by
    intro B h
    refine survive R G two tests i h ?_ (fun a ha ↦ False.elim (hn a ha))
    intro v hv
    obtain ⟨w,hw⟩ := anchor R G two tests v
    exact .inl ⟨w,fun h ↦ absent v hv w h hw,hw⟩
  have := card_le_card hs
  have := removePair R G two hl tests i
  have := fullPos G
  omega

def missingCovered (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) :=
  ∀ i, (∀ v ∈ R i, ∀ w ∈ R i, ¬ G.Adj (.inl v) (.inl w)) → ∃ a, witness R G i a

omit [Fintype V] [Fintype E] [Fintype A] in
theorem reserve (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (ready : missingCovered R G) (i : E) (v : V) (hv : v ∈ R i)
    (none : ¬∃ w ∉ R i, G.Adj (.inl v) (.inl w))
    (j : E) (hne : j ≠ i) (hj : v ∈ R j) :
    ∃ a, witness R G j a ∧ incidence G a v := by
  have h : ∀ x ∈ R j, ∀ y ∈ R j, ¬G.Adj (.inl x) (.inl y) := by
    obtain ⟨w,hn,hw⟩ := pairAt R two hj
    have ho : w ∉ R i := fun hm ↦ hn (hl i j hne v w hv hj hm (by simp [hw]))
    have he : ¬G.Adj (.inl v) (.inl w) := fun ha ↦ none ⟨w,ho,ha⟩
    rw [hw]
    intro x hx y hy ha
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact ha.ne rfl
    · exact he ha
    · exact he ha.symm
    · exact ha.ne rfl
  obtain ⟨a,ha⟩ := ready j h
  exact ⟨a,ha,(ha _).mpr hj⟩

omit [Fintype V] [Fintype A] in
theorem threeQuarters (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R) (ready : missingCovered R G)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (i : E) (v : V) (hv : v ∈ R i) (F : Finset (Finset A)) (up : upward F) :
    3 * F.card ≤ 4 * (F.filter (cover G (R i) v)).card := by
  by_cases ho : ∃ w ∉ R i, G.Adj (.inl v) (.inl w)
  · have h : F.filter (cover G (R i) v) = F := filter_true_of_mem (fun _ _ ↦ .inl ho)
    rw [h]; omega
  let L := univ.filter fun i ↦ v ∈ R i
  have hm : i ∈ L := mem_filter.mpr ⟨mem_univ _,hv⟩
  have hn : 1 < (L.erase i).card := by
    rw [card_erase_of_mem hm]
    have hh : 3 ≤ L.card := deg v
    omega
  obtain ⟨j,hj,l,hl',hne⟩ := one_lt_card.mp hn
  obtain ⟨jNe,hj'⟩ := mem_erase.mp hj
  obtain ⟨lNe,hll⟩ := mem_erase.mp hl'
  obtain ⟨a,ha,hav⟩ := reserve R G two hl ready i v hv ho j jNe (mem_filter.mp hj').2
  obtain ⟨b,hb,hbv⟩ := reserve R G two hl ready i v hv ho l lNe (mem_filter.mp hll).2
  have hab : a ≠ b := fun e ↦ hne (separate R G two hl ha (e.symm ▸ hb))
  apply atLeastOne F up hab
  rintro B _ (hh|hh)
  · exact .inr ⟨a,hh,hav⟩
  · exact .inr ⟨b,hh,hbv⟩

theorem witnesses (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R) (tests : twoTests R G)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card) (i : E) :
    ∃ a, witness R G i a := by
  by_contra! hn
  obtain ⟨x,y,_,hxy⟩ := card_eq_two.mp (two i)
  let F := fiber G ∅
  let F1 := F.filter (cover G (R i) x)
  let F2 := F1.filter (cover G (R i) y)
  have h1 : 3 * F.card ≤ 4 * F1.card :=
    threeQuarters R G two hl (absentEdge R G two hl tests) deg i x (by simp [hxy]) F (fiberUp _ _)
  have h2 : 3 * F1.card ≤ 4 * F2.card :=
    threeQuarters R G two hl (absentEdge R G two hl tests) deg i y (by simp [hxy]) F1 (filterUp _ _ _ _ (fiberUp _ _))
  have hs : F2 ⊆ fiber G (R i) := by
    intro B h
    obtain ⟨hh,hy⟩ := mem_filter.mp h
    obtain ⟨hb,hx⟩ := mem_filter.mp hh
    refine survive R G two tests i hb ?_ (fun a ha ↦ False.elim (hn a ha))
    intro v hv
    rw [hxy,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hx
    · exact hy
  have hp : 0 < F.card := fullPos G
  have := card_le_card hs
  have hh : (fiber G (R i)).card * 2 = F.card := removePair R G two hl tests i
  omega

end Terminal
