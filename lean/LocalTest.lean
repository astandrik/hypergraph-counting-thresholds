import JointThreshold

/-! A local test on a single terminal. Each candidate neighborhood needs
at most one domination check, irrespective of the number of assignments. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Terminal Stability Distortion

namespace Diagnosis

variable {V A : Type*} [Fintype V] [Fintype A]

def avoid (G : SimpleGraph (V ⊕ A)) (a : A) :=
  (insert a (adjAux G a))ᶜ

def passes (G : SimpleGraph (V ⊕ A)) (v : V) :=
  oldNeighbor G v ∧ ∀ a, (∀ w, incidence G a w ↔ w = v) →
    ¬ Dominates G ((univ : Finset V).disjSum (avoid G a))

theorem localTest (G : SimpleGraph (V ⊕ A)) (v : V) :
    passes G v ↔ fiber G {v} = fiber G ∅ := by
  constructor
  · rintro ⟨⟨u,hu⟩,probe⟩
    apply Subset.antisymm (inside G _)
    intro B hb
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (w|a)
    · by_cases h : w=v
      · subst w
        have hn : u ≠ v := fun he ↦ hu.ne (by rw [he])
        exact .inr ⟨.inl u,inl_mem_disjSum.mpr (by simp [hn]),hu⟩
      · exact .inl (inl_mem_disjSum.mpr (by simp [h]))
    · by_contra! bad
      have h1 : a ∉ B := fun ha ↦ bad.1 (inr_mem_disjSum.mpr ha)
      have h2 : ∀ b ∈ B, ¬G.Adj (.inr a) (.inr b) :=
        fun b hm ↦ bad.2 _ (inr_mem_disjSum.mpr hm)
      have hs : B ⊆ avoid G a := by
        intro b hm
        apply mem_compl.mpr
        intro he
        rcases mem_insert.mp he with h|h
        · exact h1 (h ▸ hm)
        · exact h2 _ hm (mem_filter.mp h).2
      have only : ∀ w, incidence G a w → w = v := by
        intro w hw
        by_contra hh
        exact bad.2 (.inl w) (inl_mem_disjSum.mpr (by simp [hh])) hw
      have haveV : incidence G a v := by
        rcases (mem_filter.mp hb).2 (.inr a) with hi|⟨w|b,hm,ha⟩
        · exact False.elim (h1 (inr_mem_disjSum.mp hi))
        · exact (only w ha) ▸ ha
        · exact False.elim (h2 _ (inr_mem_disjSum.mp hm) ha)
      apply probe a (fun w ↦ ⟨only w,fun h ↦ h.symm ▸ haveV⟩)
      have hh := (mem_filter.mp (fiberUp G ∅ _ _ hb hs)).2
      simpa using hh
  · intro he
    constructor
    · have hh : bare G ∈ fiber G {v} := by rw [he]; exact bareOk G
      rcases (mem_filter.mp hh).2 (.inl v) with hi|⟨w|a,hm,ha⟩
      · simp at hi
      · exact ⟨w,ha⟩
      · exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hm)).2 v ha.symm)
    · intro a h ha
      have hh : avoid G a ∈ fiber G {v} := by
        rw [he]
        exact mem_filter.mpr ⟨mem_univ _,by simpa using ha⟩
      rcases (mem_filter.mp hh).2 (.inr a) with hi|⟨w|b,hm,had⟩
      · exact mem_compl.mp (inr_mem_disjSum.mp hi) (mem_insert_self _ _)
      · exact mem_compl.mp (inl_mem_disjSum.mp hm) (mem_singleton.mpr ((h w).mp had))
      · exact mem_compl.mp (inr_mem_disjSum.mp hm) (mem_insert_of_mem
          (mem_filter.mpr ⟨mem_univ _,had⟩))

theorem singletonLoss (G : SimpleGraph (V ⊕ A)) (v : V) (bad : ¬passes G v) :
    (fiber G {v}).card < (fiber G ∅).card := by
  by_contra! hn
  exact bad ((localTest _ _).mpr (eq_of_subset_of_card_le (inside G _) hn))

theorem merged (G : SimpleGraph (V ⊕ A)) (x y : V) (hx : passes G x) (hy : passes G y) :
    both G x y = fiber G ∅ := by
  unfold both
  rw [(localTest _ _).mp hx,(localTest _ _).mp hy,inter_self]

end Diagnosis
