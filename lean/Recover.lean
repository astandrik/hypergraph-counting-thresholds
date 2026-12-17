import Saturate

/-! A pair loses exactly half of the full fiber. Equality precludes
every auxiliary neighbor of its witness. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Terminal

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

theorem precise (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (tests : twoTests R G) (hf : ∀ i, witness R G i (f i))
    (exhaust : ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f)
    (i : E) :
    fiber G (R i) = (fiber G ∅).filter fun B ↦ f i ∈ B := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro B hB
    obtain ⟨hb,h⟩ := mem_filter.mp hB
    refine survive R G two tests i hb ?_ ?_
    · intro v hv
      exact .inr ⟨_,h,(hf _ v).mpr hv⟩
    · intro a ha
      rw [onlyWitness R G f two hl hf exhaust i a ha]
      exact .inl h
  · have h := twoChoices (fiber G ∅) (f i)
      (fun B hB ↦ fiberUp G _ _ _ hB (subset_insert _ _))
    have := card_filter_add_card_filter_not (s := fiber G ∅) (fun B ↦ f i ∈ B)
    have := removePair R G two hl tests i
    omega

theorem isolated (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (tests : twoTests R G) (hf : ∀ i, witness R G i (f i))
    (exhaust : ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (i : E) : clean R G i (f i) := by
  refine ⟨hf i,?_⟩
  intro a ha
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
    refine survive R G two tests i h0 ?_ ?_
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
  rw [precise R G f two hl tests hf exhaust i] at h1
  exact notMem_erase _ _ (mem_filter.mp h1).2

/-- All witnesses, the retained perfect matching, and the absence of any
additional terminal-auxiliary or witness-auxiliary incidence. -/
theorem reconstruct (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R) (tests : twoTests R G)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1) :
    (∀ v, (base G).degree v = 1) ∧
    (∀ v w, (base G).Adj v w → ∃ i, R i = {v,w}) ∧
    ∃ f : E → A, Function.Injective f ∧ (∀ i, clean R G i (f i)) ∧
      ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f := by
  choose f hf using witnesses R G two hl tests deg
  have hs := saturated R G f two hl (anchor R G two tests) hf cap
  have h1 := fun v ↦ (hs v).1
  have h2 := fun v ↦ (hs v).2
  exact ⟨h1,genuine R G two tests h1,f,distinct R G f two hl hf,
    isolated R G f two hl tests hf h2 deg,h2⟩

end Terminal
