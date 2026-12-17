import Witnesses

/-! Saturation of the original vertices forces the chosen witnesses to
exhaust all terminal-auxiliary incidences, and leaves a perfect matching. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Terminal

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def base (G : SimpleGraph (V ⊕ A)) := G.comap Sum.inl

omit [Fintype V] [Fintype E] [Fintype A] in
theorem distinct (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (hf : ∀ i, witness R G i (f i)) : Function.Injective f := by
  intro i j e
  exact separate R G two hl (hf i) (e.symm ▸ hf j)

theorem separateDegree (G : SimpleGraph (V ⊕ A)) (v : V) :
    G.degree (.inl v) = (base G).degree v + (link G v).card := by
  have he : G.neighborFinset (.inl v) = ((base G).neighborFinset v).disjSum (link G v) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    rcases z with w|a
    · rw [inl_mem_disjSum,SimpleGraph.mem_neighborFinset]
      rfl
    · simp only [inr_mem_disjSum,link,mem_filter,mem_univ,true_and]
      exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  rw [←SimpleGraph.card_neighborFinset_eq_degree,he,card_disjSum,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem saturated (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (anchorAll : ∀ v, ∃ w : V, G.Adj (.inl v) (.inl w)) (hf : ∀ i, witness R G i (f i))
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1)
    (v : V) :
    (base G).degree v = 1 ∧ link G v = (univ.filter fun i ↦ v ∈ R i).image f := by
  obtain ⟨w,hw⟩ := anchorAll v
  have hpos := ((base G).degree_pos_iff_exists_adj v).mpr ⟨w,hw⟩
  let L := univ.filter fun i ↦ v ∈ R i
  have hs : L.image f ⊆ link G v := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(hf i v).mpr (mem_filter.mp hi).2⟩
  have hc := card_le_card hs
  have he : (L.image f).card = L.card := card_image_of_injective _ (distinct R G f two hl hf)
  have hb : G.degree (.inl v) ≤ L.card + 1 := cap v
  rw [separateDegree] at hb
  exact ⟨by omega,(eq_of_subset_of_card_le hs (by omega)).symm⟩

omit [Fintype V] in
theorem onlyWitness (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (hf : ∀ i, witness R G i (f i))
    (exhaust : ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f)
    (i : E) (a : A) (ha : witness R G i a) : a = f i := by
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [two]; decide : 0 < (R i).card)
  have h : a ∈ link G v := mem_filter.mpr ⟨mem_univ _,(ha v).mpr hv⟩
  rw [exhaust] at h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact congrArg f (separate R G two hl (hf j) ha)

theorem genuine (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (tests : twoTests R G)
    (degree : ∀ v, (base G).degree v = 1)
    (v w : V) (edge : (base G).Adj v w) : ∃ i, R i = {v,w} := by
  by_contra! hn
  have ha : ∀ i, ¬ R i ⊆ {v,w} := by
    intro i hs
    exact hn i (eq_of_subset_of_card_le hs (by rw [two]; exact card_le_two))
  have hb : bare G ∈ fiber G {v,w} := by
    rw [noEdge R G tests card_le_two ha]
    exact bareOk G
  rcases (mem_filter.mp hb).2 (.inl v) with h|⟨x|a,hx,h⟩
  · simp at h
  · have hu := degree v
    rw [←SimpleGraph.card_neighborFinset_eq_degree] at hu
    have he := card_le_one.mp hu.le x (((base G).mem_neighborFinset _ _).mpr h)
        w (((base G).mem_neighborFinset _ _).mpr edge)
    subst x
    simp at hx
  · exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hx)).2 _ h.symm)

end Terminal
