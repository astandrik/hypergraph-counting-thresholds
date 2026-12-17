import Recover

/-! Correctness at every assignment from observations of radius two. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Terminal

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def fixed (G : SimpleGraph (V ⊕ A)) (L : Finset A) :=
  (fiber G ∅).filter (fun B ↦ L ⊆ B)

omit [Fintype E] in
theorem neutral (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) {i : E} {a : A} (hc : clean R G i a)
    {B : Finset A} (hb : B ∈ fiber G ∅) : B.erase a ∈ fiber G ∅ := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (v|b)
  · exact .inl (inl_mem_disjSum.mpr (by simp))
  · by_cases he : b=a
    · subst b
      obtain ⟨v,hv⟩ := card_pos.mp (by rw [two]; decide : 0 < (R i).card)
      exact .inr ⟨.inl v,inl_mem_disjSum.mpr (by simp),(hc.1 v).mpr hv⟩
    rcases (mem_filter.mp hb).2 (.inr b) with h|⟨v|c,hm,ha⟩
    · exact .inl (inr_mem_disjSum.mpr (mem_erase.mpr ⟨he,inr_mem_disjSum.mp h⟩))
    · exact .inr ⟨.inl v,inl_mem_disjSum.mpr (by simp),ha⟩
    · have hne : c ≠ a := by
        intro h
        subst c
        exact hc.2 b ha.symm
      exact .inr ⟨.inr c,inr_mem_disjSum.mpr
        (mem_erase.mpr ⟨hne,inr_mem_disjSum.mp hm⟩),ha⟩

theorem exactBit (G : SimpleGraph (V ⊕ A)) (L : Finset A) {a : A} (ha : a ∉ L)
    (neutralBit : ∀ B ∈ fiber G ∅, B.erase a ∈ fiber G ∅) :
    (fixed G (insert a L)).card * 2 = (fixed G L).card := by
  have eq : fixed G (insert a L) = (fixed G L).filter (fun B ↦ a ∈ B) := by
    ext B
    simp only [fixed,mem_filter,insert_subset_iff]
    tauto
  have h := twoChoices (fixed G L) a (by
    intro B hb
    obtain ⟨hf,hl⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨fiberUp G _ _ _ hf (subset_insert _ _),
      Subset.trans hl (subset_insert _ _)⟩)
  have h' : ((fixed G L).filter (fun B ↦ a ∈ B)).card ≤
      ((fixed G L).filter (fun B ↦ a ∉ B)).card := by
    apply card_le_card_of_injOn (fun B ↦ B.erase a)
    · intro B hb
      obtain ⟨hB,_⟩ := mem_filter.mp hb
      obtain ⟨hf,hl⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨neutralBit _ hf,
        fun b hm ↦ mem_erase.mpr ⟨fun e ↦ ha (e ▸ hm),hl hm⟩⟩,notMem_erase _ _⟩
    · intro B hb C hc he
      simpa only [insert_erase (mem_filter.mp hb).2,insert_erase (mem_filter.mp hc).2]
        using congrArg (insert a) he
  have := card_filter_add_card_filter_not (s := fixed G L) (fun B ↦ a ∈ B)
  rw [eq]
  omega

theorem fixedCount (G : SimpleGraph (V ⊕ A)) (L : Finset A)
    (free : ∀ a ∈ L, ∀ B ∈ fiber G ∅, B.erase a ∈ fiber G ∅) :
    (fixed G L).card * 2^L.card = (fiber G ∅).card := by
  induction L using Finset.induction_on with
  | empty => simp [fixed]
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha,pow_succ',←mul_assoc,
      exactBit G L ha (free a (mem_insert_self _ _))]
    exact ih fun b hb ↦ free b (mem_insert_of_mem hb)

theorem decompose (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (degree : ∀ v, (base G).degree v = 1)
    (genuineEdges : ∀ v w, (base G).Adj v w → ∃ i, R i = {v,w})
    (cleanRows : ∀ i, clean R G i (f i))
    (exhaust : ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f)
    (X : Finset V) : fiber G X = fixed G ((active R X).image f) := by
  ext B
  constructor
  · intro hb
    refine mem_filter.mpr ⟨inside G X hb,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rcases (mem_filter.mp hb).2 (.inr (f i)) with h|⟨v|b,hm,ht⟩
    · exact inr_mem_disjSum.mp h
    · have hv := (cleanRows i).1 v |>.mp ht
      exact False.elim (mem_compl.mp (inl_mem_disjSum.mp hm) ((mem_filter.mp hi).2 hv))
    · exact False.elim ((cleanRows i).2 b ht)
  · intro hb
    obtain ⟨hf,hp⟩ := mem_filter.mp hb
    have keep : ∀ i, R i ⊆ X → f i ∈ B :=
      fun i h ↦ hp (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (v|a)
    · by_cases hv : v ∈ X
      · obtain ⟨w,hw⟩ := ((base G).degree_pos_iff_exists_adj v).mp (by rw [degree]; decide)
        by_cases h : w ∈ X
        · obtain ⟨i,hi⟩ := genuineEdges v w hw
          have he : R i ⊆ X := by
            rw [hi]
            exact insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr h⟩
          exact .inr ⟨.inr (f i),inr_mem_disjSum.mpr (keep i he),
            ((cleanRows i).1 v |>.mpr (by simp [hi])).symm⟩
        · exact .inr ⟨.inl w,inl_mem_disjSum.mpr (mem_compl.mpr h),hw⟩
      · exact .inl (inl_mem_disjSum.mpr (mem_compl.mpr hv))
    · rcases (mem_filter.mp hf).2 (.inr a) with ha|⟨v|b,hm,ht⟩
      · exact .inl (inr_mem_disjSum.mpr (inr_mem_disjSum.mp ha))
      · have hv : a ∈ link G v := mem_filter.mpr ⟨mem_univ _,ht⟩
        rw [exhaust] at hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        by_cases h : R i ⊆ X
        · exact .inl (inr_mem_disjSum.mpr (keep _ h))
        · obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp h
          exact .inr ⟨.inl w,inl_mem_disjSum.mpr (mem_compl.mpr hn),
            ((cleanRows i).1 w).mpr hw⟩
      · exact .inr ⟨.inr b,inr_mem_disjSum.mpr (inr_mem_disjSum.mp hm),ht⟩

/-- The hypotheses here allow irregular input degrees, and there is no
degree bound whatsoever on auxiliary vertices. -/
theorem allFromTwo (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1)
    (tests : twoTests R G) : ∀ X, correct R G X := by
  obtain ⟨h1,h2,f,hf,hclean,he⟩ := reconstruct R G two hl tests deg cap
  intro X
  unfold correct
  rw [decompose R G f h1 h2 hclean he,←card_image_of_injective (active R X) hf]
  apply fixedCount
  intro a ha B hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact neutral R G two (hclean i) hb

end Terminal
