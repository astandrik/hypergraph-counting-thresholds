import Cost

/-! Extract the retained matching and guards from exact projection. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def links (G : SimpleGraph (Site V E A)) (v : V) :=
  univ.filter fun a ↦ G.Adj (old v) (.inr a)

def omitOld (E : Type*) (S : Finset V) := Sᶜ.disjSum (∅ : Finset E)

omit [Fintype E] in
theorem admissible (R : E → Finset V) (S : Finset V)
    (ind : ∀ i, ¬ R i ⊆ S) : Satisfies R (omitOld E S) := by
  intro i
  obtain ⟨w,hw,ho⟩ := Finset.not_subset.mp (ind i)
  exact .inr ⟨w,hw,inl_mem_disjSum.mpr (mem_compl.mpr ho)⟩

theorem combinedDegree (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (project : models R G) (hs : shared R) (hl : linear R) (v : V) :
    (retained G).degree v + (univ.filter fun i ↦ v ∈ R i).card +
      (links G v).card ≤ G.degree (old v) := by
  let S := (retained G).neighborFinset v
  let W := univ.filter fun i ↦ v ∈ R i
  have hsub : (S.disjSum W).disjSum (links G v) ⊆ G.neighborFinset (old v) := by
    rintro ((w|i)|a) h
    · apply (G.mem_neighborFinset _ _).mpr
      exact ((retained G).mem_neighborFinset _ _).mp
        (inl_mem_disjSum.mp (inl_mem_disjSum.mp h))
    · have hm := (mem_filter.mp (inr_mem_disjSum.mp (inl_mem_disjSum.mp h))).2
      have ht := (forcedCenter R G project hs hl i (old v)).mpr ((outside R i v).mpr hm)
      rcases ht with he|ha
      · simp [old,label] at he
      · exact (G.mem_neighborFinset _ _).mpr ha.symm
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (inr_mem_disjSum.mp h)).2
  have ht := card_le_card hsub
  unfold S W at ht
  simpa only [card_disjSum,SimpleGraph.card_neighborFinset_eq_degree]
    using ht

omit [Fintype E] in
theorem guardNeeded (G : SimpleGraph (Site V E A)) (S : Finset V)
    (v : V) (hv : v ∈ S) (ho : (retained G).neighborFinset v ⊆ S)
    {B : Finset A} (hb : B ∈ extensions G (omitOld E S)) :
    ∃ a ∈ links G v, a ∈ B := by
  rcases (mem_filter.mp hb).2 (old v) with hi|⟨(w|i)|a,hm,ha⟩
  · exact False.elim (mem_compl.mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp hi)) hv)
  · have hw := ((retained G).mem_neighborFinset v w).mpr ha
    exact False.elim (mem_compl.mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp hm)) (ho hw))
  · exact False.elim (notMem_empty i (inr_mem_disjSum.mp (inl_mem_disjSum.mp hm)))
  · exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,inr_mem_disjSum.mp hm⟩

omit [Fintype E] in
theorem extra (R : E → Finset V) (G : SimpleGraph (Site V E A)) (v : V)
    (project : models R G) (two : ∀ i, (R i).card = 2) :
    1 ≤ (retained G).degree v + (links G v).card := by
  by_cases h : (retained G).degree v = 0
  · have hi : ∀ i, ¬ R i ⊆ {v} := by
      intro i hs
      have he := card_le_card hs
      rw [two,card_singleton] at he
      omega
    obtain ⟨B,hb⟩ := (project _).mpr (admissible R _ hi)
    have he : (retained G).neighborFinset v = ∅ :=
      card_eq_zero.mp (by rwa [SimpleGraph.card_neighborFinset_eq_degree])
    obtain ⟨a,ha,_⟩ := guardNeeded G {v} v (mem_singleton_self v)
      (by rw [he]; exact empty_subset _) hb
    have hp := card_pos.mpr (show (links G v).Nonempty from ⟨a,ha⟩)
    omega
  · omega

theorem degreeLower (R : E → Finset V) (G : SimpleGraph (Site V E A)) (d : ℕ)
    (two : ∀ i, (R i).card = 2) (hl : linear R) (hs : shared R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (project : models R G)
    (v : V) : d+1 ≤ G.degree (old v) := by
  have hb := combinedDegree R G project hs hl v
  rw [reg] at hb
  have := extra R G v project two
  omega

theorem structureAtCap (R : E → Finset V) (G : SimpleGraph (Site V E A)) (d : ℕ)
    (two : ∀ i, (R i).card = 2) (hl : linear R) (hs : shared R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (project : models R G)
    (cap : ∀ v : V, G.degree (old v) ≤ d+1) :
    (∀ v, (retained G).degree v + (links G v).card = 1) ∧
    ∀ v w, (retained G).Adj v w → ∃ i, R i = {v,w} := by
  have hb : ∀ v, (retained G).degree v + (links G v).card = 1 := by
    intro v
    have h := (combinedDegree R G project hs hl v).trans (cap v)
    rw [reg] at h
    have := extra R G v project two
    omega
  refine ⟨hb, ?_⟩
  intro v w hvw
  have hm := ((retained G).mem_neighborFinset v w).mpr hvw
  have hh := hb v
  rw [←SimpleGraph.card_neighborFinset_eq_degree] at hh
  have hp := card_pos.mpr (show ((retained G).neighborFinset v).Nonempty from ⟨w,hm⟩)
  have hn : (retained G).neighborFinset v = {w} := Eq.symm
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega))
  by_contra! bad
  have hi : ∀ i, ¬ R i ⊆ {v,w} := by
    intro i hi
    exact bad i (eq_of_subset_of_card_le hi (by
      rw [two]; exact card_le_two))
  obtain ⟨B,hB⟩ := (project _).mpr (admissible R _ hi)
  obtain ⟨a,ha,_⟩ := guardNeeded G {v,w} v (mem_insert_self _ _)
    (by rw [hn]; exact subset_insert _ _) hB
  have := card_pos.mpr (show (links G v).Nonempty from ⟨a,ha⟩)
  omega


def block (G : SimpleGraph (Site V E A)) (S : Finset V) (a : A) :=
  S.filter fun v ↦ a ∈ links G v

def need (G : SimpleGraph (Site V E A)) (S : Finset V) :=
  univ.filter fun a ↦ (block G S a).Nonempty

omit [Fintype V] [Fintype E] in
theorem blockSum (G : SimpleGraph (Site V E A)) (S : Finset V)
    (single : ∀ v ∈ S, (links G v).card = 1) :
    (∑ a ∈ need G S, (block G S a).card) = S.card := by
  calc
    _ = ∑ a, (block G S a).card := by
      apply sum_subset (subset_univ _)
      intro a ha h
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
        (fun hh ↦ h (mem_filter.mpr ⟨ha,hh⟩)))
    _ = ∑ v ∈ S, (links G v).card := by
      simp only [block,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← card_filter]
      simp
    _ = _ := by rw [sum_congr rfl single]; simp

theorem groupDegree (G : SimpleGraph (Site V E A)) (S : Finset V) (a : A) :
    (block G S a).card + (nn G a).card ≤ G.degree (.inr a) := by
  have h : ((block G S a).disjSum (∅ : Finset E)).disjSum (nn G a) ⊆
      G.neighborFinset (.inr a) := by
    rintro ((v|e)|b) hm
    · have hh := (mem_filter.mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp hm))).2
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hh).2.symm
    · exact False.elim (notMem_empty e (inr_mem_disjSum.mp (inl_mem_disjSum.mp hm)))
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (inr_mem_disjSum.mp hm)).2
  simpa only [card_disjSum,card_empty,add_zero,SimpleGraph.card_neighborFinset_eq_degree]
    using card_le_card h

theorem guardData (G : SimpleGraph (Site V E A)) (d : ℕ)
    (cap : ∀ z, G.degree z ≤ d+1)
    (structureG : ∀ v, (retained G).degree v + (links G v).card = 1)
    (S : Finset V) (free : ∀ v ∈ S, (retained G).degree v = 0) :
    (∑ a ∈ need G S, (block G S a).card) = S.card ∧
      (∀ a ∈ need G S, ∃ v, G.Adj (.inr a) (old v)) ∧
      (∀ a ∈ need G S, (block G S a).card + (nn G a).card ≤ d+1) ∧
      ∀ B ∈ extensions G (omitOld E S), need G S ⊆ B := by
  have single : ∀ v ∈ S, (links G v).card = 1 := by
    intro v hv
    simpa [free v hv] using structureG v
  refine ⟨blockSum G S single,?_,?_,?_⟩
  · intro a ha
    obtain ⟨v,hv⟩ := (mem_filter.mp ha).2
    exact ⟨v,(mem_filter.mp (mem_filter.mp hv).2).2.symm⟩
  · intro a _
    exact (groupDegree G S a).trans (cap _)
  · intro B hB a ha
    obtain ⟨v,hv⟩ := (mem_filter.mp ha).2
    obtain ⟨hs,hlink⟩ := mem_filter.mp hv
    have he : (retained G).neighborFinset v = ∅ := card_eq_zero.mp (by
      rw [SimpleGraph.card_neighborFinset_eq_degree,free v hs])
    obtain ⟨b,hb,hmem⟩ := guardNeeded G S v hs (by rw [he]; exact empty_subset _) hB
    have same := card_le_one.mp (single v hs).le a hlink b hb
    exact same.symm ▸ hmem

theorem loss (G : SimpleGraph (Site V E A)) (d : ℕ) (hd : 2 ≤ d)
    (cap : ∀ z, G.degree z ≤ d+1)
    (structureG : ∀ v, (retained G).degree v + (links G v).card = 1)
    (S : Finset V) (free : ∀ v ∈ S, (retained G).degree v = 0) :
    minimum (1/(2:ℝ)^d) S.card * (extensions G (omitOld E S)).card ≤
      (extensions G univ).card := by
  obtain ⟨cnt,contact,size,forced⟩ := guardData G d cap structureG S free
  rw [←cnt]
  exact multiplicityBound G _ _ _ d hd contact size forced

end Rigidity
