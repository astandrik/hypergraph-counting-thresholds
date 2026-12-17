import Canonical

/-! All visible edge rows force precisely the internal labels.
The family 'pool' also tests chosen terminals in Z. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Canonical
variable {V E : Type*} [Fintype V] [Fintype E]

def auxOK {S : Finset V} {d : ℕ} (B : Finset (Aux E S d)) :=
  ∀ (v : S) (j : Fin d), guard E d v ∈ B ∨ leaf E v j ∈ B

def pool (R : E → Finset V) (S : Finset V) (d : ℕ) (X Z : Finset V) :=
  univ.filter fun B : Finset (Aux E S d) ↦
    auxOK B ∧ (∀ i ∈ active R X, label S d i ∈ B) ∧
    ∀ v ∈ Z, ∀ z : S, z.val = v →
      hit (Distortion.main R (label S d) v) B ∨ guard E d z ∈ B

variable {R : E → Finset V} {M : Finset E} {S : Finset V} {d : ℕ} {X Z : Finset V}

omit [Fintype V] in
theorem poolMem {B : Finset (Aux E S d)} :
    B ∈ pool R S d X Z ↔ auxOK B ∧ (∀ i ∈ active R X, label S d i ∈ B) ∧
      ∀ v ∈ Z, ∀ z : S, z.val = v →
        hit (Distortion.main R (label S d) v) B ∨ guard E d z ∈ B := by
  unfold pool
  rw [mem_filter]
  simp only [mem_univ,true_and]

theorem mainIff {W T U : Type*} [Fintype T] {Q : T → Finset W} {f : T → U}
    {a : U} {v : W} : a ∈ Distortion.main Q f v ↔ ∃ i, v ∈ Q i ∧ f i = a := by
  simp [Distortion.main]

theorem fixedIff {W U : Type*} [Fintype W] [Fintype U] {G : SimpleGraph (W ⊕ U)}
    {L B : Finset U} : B ∈ fixed G L ↔ B ∈ fiber G ∅ ∧ L ⊆ B := mem_filter

theorem leavesForced {B : Finset (Aux E S d)}
    (h : B ∈ fiber (graph R M S d) X) : auxOK B := by
  intro v j
  rcases (mem_filter.mp h).2 (.inr (leaf E v j)) with hi|⟨x|((i|w)|b),hm,ha⟩
  · exact .inr (inr_mem_disjSum.mp hi)
  · exact False.elim (notMem_empty x ha)
  · have he : (Sum.inl i : E ⊕ ↥S) = .inr v := mem_singleton.mp ha
    contradiction
  · have he : (Sum.inr w : E ⊕ ↥S) = .inr v := mem_singleton.mp ha
    have hw := Sum.inr.inj he
    subst w
    exact .inl (inr_mem_disjSum.mp hm)
  · exact False.elim ha

theorem necessary {B : Finset (Aux E S d)}
    (h : B ∈ fiber (graph R M S d) X) : B ∈ pool R S d X ∅ := by
  refine poolMem.mpr ⟨leavesForced h,?_,by simp⟩
  intro i hi
  rcases (mem_filter.mp h).2 (.inr (label S d i)) with hw|⟨v|a,hm,ha⟩
  · exact inr_mem_disjSum.mp hw
  · exact False.elim (mem_compl.mp (inl_mem_disjSum.mp hm) ((mem_filter.mp hi).2 ha))
  · exact False.elim ((pristine R M S d i).2 a ha)

theorem sufficient (he : S = Rigidity.freeSet R M)
    (hd : 3 ≤ d) {B : Finset (Aux E S d)}
    (h : B ∈ pool R S d X (S ∩ X)) : B ∈ fiber (graph R M S d) X := by
  obtain ⟨hok,hl,hv⟩ := poolMem.mp h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (v|((i|v)|⟨v,j⟩))
  · by_cases hx : v ∈ X
    · by_cases hs : v ∈ S
      · rcases hv v (mem_inter.mpr ⟨hs,hx⟩) ⟨v,hs⟩ rfl with ⟨a,ha,hm⟩|hm
        · obtain ⟨i,hi,rfl⟩ := mainIff.mp ha
          exact .inr ⟨.inr (label S d i),inr_mem_disjSum.mpr hm,hi⟩
        · exact .inr ⟨.inr (guard E d ⟨v,hs⟩),inr_mem_disjSum.mpr hm,mem_singleton_self v⟩
      · have hi : v ∈ M.biUnion R := by simpa [he,Rigidity.freeSet] using hs
        obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hi
        by_cases hsub : R i ⊆ X
        · exact .inr ⟨.inr (label S d i),inr_mem_disjSum.mpr
            (hl i (mem_filter.mpr ⟨mem_univ _,hsub⟩)),hvi⟩
        · obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp hsub
          exact .inr ⟨.inl w,inl_mem_disjSum.mpr (mem_compl.mpr hn),
            fun e ↦ hn (e ▸ hx),i,hi,hvi,hw⟩
    · exact .inl (inl_mem_disjSum.mpr (mem_compl.mpr hx))
  · by_cases hsub : R i ⊆ X
    · exact .inl (inr_mem_disjSum.mpr (hl i (mem_filter.mpr ⟨mem_univ _,hsub⟩)))
    · obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp hsub
      exact .inr ⟨.inl w,inl_mem_disjSum.mpr (mem_compl.mpr hn),hw⟩
  · rcases hok v ⟨0,by omega⟩ with h|h
    · exact .inl (inr_mem_disjSum.mpr h)
    · exact .inr ⟨.inr (leaf E v ⟨0,by omega⟩),inr_mem_disjSum.mpr h,
        mem_singleton_self _⟩
  · rcases hok v j with h|h
    · exact .inr ⟨.inr (guard E d v),inr_mem_disjSum.mpr h,mem_singleton_self _⟩
    · exact .inl (inr_mem_disjSum.mpr h)

theorem initial (R : E → Finset V) (M : Finset E) (S : Finset V) (d : ℕ)
    (two : ∀ i, (R i).card = 2) (he : S = Rigidity.freeSet R M)
    (hd : 3 ≤ d) (X : Finset V) :
    (pool R S d X ∅).card * 2^(active R X).card = (fiber (graph R M S d) ∅).card := by
  have hh : pool R S d X ∅ = fixed (graph R M S d) ((active R X).image (label S d)) := by
    ext B
    rw [poolMem,fixedIff]
    constructor
    · rintro ⟨h1,h2,_⟩
      refine ⟨sufficient he hd (poolMem.mpr ⟨h1,?_,by simp⟩),?_⟩
      · intro i hi
        exact h2 i (mem_filter.mpr ⟨mem_univ _,Subset.trans (mem_filter.mp hi).2 (empty_subset _)⟩)
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        exact h2 i hi
    · rintro ⟨hm,hs⟩
      exact ⟨leavesForced hm,fun i hi ↦ hs (mem_image_of_mem _ hi),by simp⟩
  rw [hh,←card_image_of_injective (active R X) (labelInj S d)]
  apply fixedCount
  intro a ha B hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact neutral R _ two (pristine R M S d i) hb

end Canonical
