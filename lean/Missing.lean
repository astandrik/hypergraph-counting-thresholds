import LocalTest
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Terminal Stability
namespace Diagnosis

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

/-- Give missing pairs not joined by a terminal edge priority.
After that, absent-edge witnesses are available for all other input rows. -/
theorem missingExcess (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (deg : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (i : E) (x y : V) (hxy : R i = {x,y}) (hn : ∀ a, ¬witness R G i a)
    (tx : passes G x) (ty : passes G y)
    (priority : ¬G.Adj (.inl x) (.inl y) ∨ missingCovered R G) :
    (fiber G ∅).card < 2*(fiber G (R i)).card := by
  rcases priority with no|ready
  · have hs : fiber G ∅ ⊆ fiber G (R i) := by
      intro B hb
      rw [←merged G x y tx ty] at hb
      refine fromBoth two hxy hb ?_ ?_ (fun a ha ↦ False.elim (hn a ha))
      · rw [hxy]; exact noPairEdge no (mem_inter.mp hb).1
      · rw [hxy,pair_comm]
        exact noPairEdge (fun ha ↦ no ha.symm) (mem_inter.mp hb).2
    have := card_le_card hs
    have := fullPos G
    omega
  let F := fiber G ∅
  let F1 := F.filter (cover G (R i) x)
  let F2 := F1.filter (cover G (R i) y)
  have h1 : 3 * F.card ≤ 4 * F1.card :=
    threeQuarters R G two hl ready deg i x (by simp [hxy]) F (fiberUp _ _)
  have h2 : 3 * F1.card ≤ 4 * F2.card :=
    threeQuarters R G two hl ready deg i y (by simp [hxy]) F1 (filterUp _ _ _ _ (fiberUp _ _))
  have hs : F2 ⊆ fiber G (R i) := by
    intro B h
    obtain ⟨hh,hy⟩ := mem_filter.mp h
    obtain ⟨hb,hx⟩ := mem_filter.mp hh
    have hboth : B ∈ both G x y := by rw [merged G x y tx ty]; exact hb
    exact fromBoth two hxy hboth hx hy (fun a ha ↦ False.elim (hn a ha))
  have := card_le_card hs
  have hp : 0 < F.card := fullPos G
  change F.card < _
  omega

theorem spuriousLoss (G : SimpleGraph (V ⊕ A)) (v w : V)
    (degree : (base G).degree v = 1) (edge : (base G).Adj v w) :
    (fiber G {v,w}).card < (fiber G ∅).card := by
  by_contra! hn
  have he := eq_of_subset_of_card_le (inside G {v,w}) hn
  have hb : bare G ∈ fiber G {v,w} := by rw [he]; exact bareOk G
  rcases (mem_filter.mp hb).2 (.inl v) with h|⟨x|a,hx,h⟩
  · simp at h
  · rw [←SimpleGraph.card_neighborFinset_eq_degree] at degree
    have hh := card_le_one.mp degree.le x (((base G).mem_neighborFinset _ _).mpr h)
      w (((base G).mem_neighborFinset _ _).mpr edge)
    subst x
    simp at hx
  · exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hx)).2 v h.symm)

omit [Fintype V] in
theorem noPrivate (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (two : ∀ i, (R i).card = 2) (hf : ∀ i, witness R G i (f i))
    (exhaust : ∀ v, link G v = (univ.filter fun i ↦ v ∈ R i).image f) :
    ∀ v, withoutPrivate G v := by
  intro v a ha
  rw [exhaust] at ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hn,hw⟩ := pairAt R two (mem_filter.mp hi).2
  exact ⟨w,hn.symm,(hf i w).mpr (by simp [hw])⟩

end Diagnosis
