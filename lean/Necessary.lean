import Forced

/-! A fixed positive number of extensions forces a matching on the original
vertices under the sharp cap. All hidden adjacencies are allowed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def retained (G : SimpleGraph (Site V E A)) := G.comap old

def equalCounts (R : E → Finset V) (G : SimpleGraph (Site V E A)) : Prop :=
  ∀ S, Satisfies R S → (extensions G S).card = (extensions G univ).card

omit [Fintype V] [Fintype E] in
theorem monotone (G : SimpleGraph (Site V E A)) {S T : Finset (V ⊕ E)} (h : S ⊆ T) :
    extensions G S ⊆ extensions G T := by
  intro B hb
  have hs := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro v
  have hh := disjSum_mono h (Subset.refl B)
  rcases hs.2 v with h|⟨u,hu,hw⟩
  · exact .inl (hh h)
  · exact .inr ⟨u,hh hu,hw⟩

/-- If all valid visible sets have as many extensions as the full visible
set, then every visible vertex must be dominated from the visible part alone. -/
theorem visibleDomination (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (same : equalCounts R G) (S : Finset (V ⊕ E)) (ok : Satisfies R S) :
    Dominates (G.comap Sum.inl) S := by
  intro v
  let Y := univ.filter fun a : A ↦ ¬ G.Adj (.inl v) (.inr a)
  have hy : Y ∈ extensions G univ := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro (u|a)
    · exact .inl (inl_mem_disjSum.mpr (mem_univ _))
    by_cases ha : G.Adj (.inl v) (.inr a)
    · exact .inr ⟨.inl v,inl_mem_disjSum.mpr (mem_univ _),ha.symm⟩
    · exact .inl (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,ha⟩))
  have he := eq_of_subset_of_card_le (monotone G (subset_univ S)) (same S ok).ge
  rw [← he] at hy
  rcases (mem_filter.mp hy).2 (.inl v) with h|⟨u|a,hm,ha⟩
  · exact .inl (inl_mem_disjSum.mp h)
  · exact .inr ⟨u,inl_mem_disjSum.mp hm,ha⟩
  · exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hm)).2 ha)

theorem rowInside (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (same : equalCounts R G) (v : V) :
    ∃ i, R i ⊆ insert v ((retained G).neighborFinset v) := by
  let X := insert v ((retained G).neighborFinset v)
  let S := Xᶜ.disjSum (∅ : Finset E)
  by_contra! bad
  have good : Satisfies R S := by
    intro i
    obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp (bad i)
    exact .inr ⟨w,hw,inl_mem_disjSum.mpr (mem_compl.mpr hn)⟩
  rcases visibleDomination R G same S good (.inl v) with h|⟨w|i,hm,ha⟩
  · exact mem_compl.mp (inl_mem_disjSum.mp h) (mem_insert_self _ _)
  · have hv : w ∈ (retained G).neighborFinset v :=
      ((retained G).mem_neighborFinset _ _).mpr ha
    exact mem_compl.mp (inl_mem_disjSum.mp hm) (mem_insert_of_mem hv)
  · exact notMem_empty i (inr_mem_disjSum.mp hm)

theorem visibleDegree (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (project : models R G) (hs : shared R) (hl : linear R) (v : V) :
    (retained G).degree v + (univ.filter fun i ↦ v ∈ R i).card ≤ G.degree (old v) := by
  let S := (retained G).neighborFinset v
  let W := univ.filter fun i ↦ v ∈ R i
  have hsub : (S.disjSum W).disjSum (∅ : Finset A) ⊆ G.neighborFinset (old v) := by
    rintro ((w|i)|a) h
    · apply (G.mem_neighborFinset _ _).mpr
      exact ((retained G).mem_neighborFinset _ _).mp
        (inl_mem_disjSum.mp (inl_mem_disjSum.mp h))
    · have hm := (mem_filter.mp (inr_mem_disjSum.mp (inl_mem_disjSum.mp h))).2
      have ht := (forcedCenter R G project hs hl i (old v)).mpr ((outside R i v).mpr hm)
      rcases ht with he|ha
      · simp [old,label] at he
      · exact (G.mem_neighborFinset _ _).mpr ha.symm
    · exact False.elim (notMem_empty a (inr_mem_disjSum.mp h))
  have ht := card_le_card hsub
  unfold S W at ht
  simpa only [card_disjSum,card_empty,add_zero,SimpleGraph.card_neighborFinset_eq_degree]
    using ht

/-- Equal numbers of projected preimages, maximum degree d+1 and a simple
d-regular incidence input force a retained perfect matching of actual edges. -/
theorem necessary (R : E → Finset V) (G : SimpleGraph (Site V E A)) (d : ℕ)
    (two : ∀ i, (R i).card = 2) (hl : linear R)
    (sharedInput : shared R) (regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (project : models R G) (same : equalCounts R G)
    (cap : ∀ v : V, G.degree (old v) ≤ d+1) :
    (∀ v, (retained G).degree v = 1) ∧
    ∀ v w, (retained G).Adj v w → ∃ i, R i = {v,w} := by
  have hh : ∀ v, (retained G).degree v = 1 ∧
      ∃ i, R i = insert v ((retained G).neighborFinset v) := by
    intro v
    have hbound := (visibleDegree R G project sharedInput hl v).trans (cap v)
    rw [regular] at hbound
    obtain ⟨i,hi⟩ := rowInside R G same v
    have hcount := card_le_card hi
    rw [two, card_insert_of_notMem ((retained G).notMem_neighborFinset_self _),
        SimpleGraph.card_neighborFinset_eq_degree] at hcount
    refine ⟨by omega, i, eq_of_subset_of_card_le hi ?_⟩
    rw [two, card_insert_of_notMem ((retained G).notMem_neighborFinset_self _),
        SimpleGraph.card_neighborFinset_eq_degree]
    omega
  refine ⟨fun v ↦ (hh v).1, ?_⟩
  intro v w hvw
  obtain ⟨i,hi⟩ := (hh v).2
  have hw : (retained G).neighborFinset v = {w} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (((retained G).mem_neighborFinset _ _).mpr hvw)
    · rw [card_singleton, SimpleGraph.card_neighborFinset_eq_degree, (hh v).1]
  exact ⟨i, hi.trans (by rw [hw])⟩

end Rigidity
