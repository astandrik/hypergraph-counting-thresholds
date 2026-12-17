import Missing

/-! Correctness of the final two branches of the signed diagnostic.
The assumptions concern only adjacency, sizes, and selected terminal labels. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Terminal Stability
namespace Diagnosis

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

theorem dirtyExcess (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1)
    (anchors : ∀ v, oldNeighbor G v) (hf : ∀ i, witness R G i (f i))
    (i : E) (a : A) (ha : G.Adj (.inr (f i)) (.inr a)) :
    (fiber G ∅).card < 2*(fiber G (R i)).card := by
  have exhaust := fun v ↦ (saturated R G f two hl anchors hf cap v).2
  have hp := noPrivate R G f two hf exhaust
  let T := (fiber G ∅).filter (fun B ↦ f i ∈ B)
  have hs : T ⊆ fiber G (R i) := by
    intro B hB
    obtain ⟨hb,h⟩ := mem_filter.mp hB
    refine remains R G two i hb (fun v _ ↦ .inr (hp v)) ?_ ?_
    · intro v hv
      exact .inr ⟨_,h,(hf _ v).mpr hv⟩
    · intro b h'
      rw [onlyWitness R G f two hl hf exhaust i b h']
      exact .inl h
  let B := univ.erase (f i)
  have h0 : B ∈ fiber G ∅ := by
    apply fiberUp G ∅ (bare G) _ (bareOk G)
    intro b hb
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [two]; decide : 0 < (R i).card)
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    subst b
    exact (mem_filter.mp hb).2 v ((hf i v).mpr hv)
  have h1 : B ∈ fiber G (R i) := by
    refine remains R G two i h0 (fun v _ ↦ .inr (hp v)) ?_ ?_
    · intro v hv
      let L := univ.filter fun j ↦ v ∈ R j
      have hm : i ∈ L := mem_filter.mpr ⟨mem_univ _,hv⟩
      have hp : 0 < (L.erase i).card := by
        rw [card_erase_of_mem hm]
        have : 3 ≤ L.card := deg _
        omega
      obtain ⟨j,hj⟩ := card_pos.mp hp
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hn := mt (@distinct _ _ _ R G f two hl hf j i) hne
      exact .inr ⟨f j,mem_erase.mpr ⟨hn,mem_univ _⟩,(hf j v).mpr (mem_filter.mp hj).2⟩
    · intro b hb
      rw [onlyWitness R G f two hl hf exhaust _ b hb]
      exact .inr ⟨a,mem_erase.mpr ⟨fun h ↦ ha.ne (by rw [h]),mem_univ _⟩,ha⟩
  have hlt : T.card < (fiber G (R i)).card := by
    apply card_lt_card
    exact ⟨hs,fun hsub ↦ notMem_erase _ _ (mem_filter.mp (hsub h1)).2⟩
  have ht : (fiber G ∅).card ≤ T.card * 2 := by
    have := twoChoices (fiber G ∅) (f i)
      (fun B hb ↦ fiberUp G _ _ _ hb (subset_insert _ _))
    have := card_filter_add_card_filter_not (s := fiber G ∅) (fun B ↦ f i ∈ B)
    unfold T
    omega
  omega

def pattern (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) :=
  (∀ v, oldNeighbor G v) ∧
  (∀ v w, (base G).Adj v w → ∃ i, R i = {v,w}) ∧
  (∀ i, ∃ a, clean R G i a)

theorem patternIff (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1) :
    pattern R G ↔ ∀ X, correct R G X := by
  constructor
  · rintro ⟨anchors,edges,cleanRows⟩
    choose f hf using cleanRows
    have hw := fun i ↦ (hf i).1
    have hs := saturated R G f two hl anchors hw cap
    have inj := distinct R G f two hl hw
    intro X
    unfold correct
    rw [decompose R G f (fun v ↦ (hs v).1) edges hf (fun v ↦ (hs v).2),
      ←card_image_of_injective (active R X) inj]
    apply fixedCount
    intro a ha B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact neutral R G two (hf i) hb
  · intro correctAll
    have tests : twoTests R G := fun X _ ↦ correctAll X
    obtain ⟨_,edges,f,_,hf,_⟩ := Terminal.reconstruct R G two hl tests deg cap
    exact ⟨anchor R G two tests, edges,fun i ↦ ⟨f i,hf i⟩⟩

end Diagnosis
