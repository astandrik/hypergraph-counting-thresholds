import Account

/-! Force a clean witness under a strict radius-two error bound.
The degree cap applies only to terminals. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Stability

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {δ : ℝ}

theorem Setup.sole (h : Setup R G d δ) (hc : terminalCap G d)
    {i : E} {a : A} (ha : witness R G i a) (only : ∀ b, witness R G i b → b=a) :
    clean R G i a := by
  refine ⟨ha,?_⟩
  intro z hz
  have haz : a ≠ z := fun e ↦ hz.ne (by rw [e])
  obtain ⟨u,v,_,hi⟩ := card_eq_two.mp (h.two i)
  have aux : ∀ B : Finset A, a ∈ B ∨ z ∈ B →
      ∀ b, witness R G i b → b ∈ B ∨ ∃ c ∈ B, G.Adj (.inr b) (.inr c) := by
    intro B hb b h'
    rw [only b h']
    exact hb.imp_right (fun hm ↦ ⟨z,hm,hz⟩)
  by_cases edge : G.Adj (.inl u) (.inl v)
  · have hx : u ∈ R i := by simp [hi]
    have hy : v ∈ R i := by simp [hi]
    have hom : ∀ B ∈ fiber G ∅, B ∈ both G u v := by
      intro B hb
      exact mem_inter.mpr ⟨by rw [h.accounted hc (show oldNeighbor G u from ⟨v,edge⟩)]; exact hb,
        by rw [h.accounted hc (show oldNeighbor G v from ⟨u,edge.symm⟩)]; exact hb⟩
    have hm := h.many i u hx (fun j _ _ ↦ h.required j)
    have hn := h.many i v hy (fun j _ _ ↦ h.required j)
    have hs := oneExtra (fiber G ∅) (during G (R i)) (free (fiberUp G ∅)) h.hd a z haz
      _ _ hm hn (h.disjoint i ha u) (h.disjoint i ha v) (by
        intro B hb hk
        rcases hk with hh|⟨hz',ht,hu⟩
        · exact fromBoth h.two hi (hom _ hb) (.inr ⟨a,hh,(ha u).mpr hx⟩)
            (.inr ⟨a,hh,(ha v).mpr hy⟩) (aux B (.inl hh))
        · exact fromBoth h.two hi (hom _ hb) (enough (smaller _ _ _ _) ht)
            (enough (smaller _ _ _ _) hu) (aux B (.inr hz')))
    have hδ := h.small
    unfold cutoff at hδ
    exact h.compare (show 1*size (fiber G ∅) ≤ size (fiber G ∅) by simp) hs
      (by positivity) (by nlinarith [h.nonneg])
  · have hs : lower (both G u v) (during G (R i)) (3/4) := by
      apply weaker (oneOf (bothUp G u v) (notMem_empty a) (notMem_empty z) haz) le_rfl
      intro B hb hk
      refine fromBoth h.two hi hb ?_ ?_ (aux B hk)
      · rw [hi]; exact noPairEdge edge (mem_inter.mp hb).1
      · rw [hi,pair_comm]
        exact noPairEdge (fun e ↦ edge e.symm) (mem_inter.mp hb).2
    exact h.compare (bothMass (h.single u) (h.single v)) hs (by norm_num) (by linarith [h.tiny])

theorem Setup.twins (h : Setup R G d δ) (hc : terminalCap G d)
    {i : E} {a b : A} (ha : witness R G i a) (hb : witness R G i b) (hab : a ≠ b)
    {x y : A} (hx : G.Adj (.inr a) (.inr x)) (hy : G.Adj (.inr b) (.inr y)) : False := by
  obtain ⟨u,v,_,hi⟩ := card_eq_two.mp (h.two i)
  have hu : u ∈ R i := by simp [hi]
  have hv : v ∈ R i := by simp [hi]
  obtain ⟨pu,exhaust⟩ := h.double hc hu ha hb hab
  have pv := (h.double hc hv ha hb hab).1
  have hax : a ≠ x := fun e ↦ hx.ne (by rw [e])
  have hby : b ≠ y := fun e ↦ hy.ne (by rw [e])
  have hm := h.many i u hu (fun j _ _ ↦ h.required j)
  have hn := h.many i v hv (fun j _ _ ↦ h.required j)
  have hs := twoExtra (fiber G ∅) (during G (R i)) (free (fiberUp G ∅)) h.hd
    a b x y hab hax hby _ _ hm hn ⟨h.disjoint _ ha u,h.disjoint _ hb u⟩
    ⟨h.disjoint _ ha v,h.disjoint _ hb v⟩ (by
      intro B hB h1 h2 h3
      refine remains R G h.two i hB ?_ ?_ ?_
      · intro w hw
        rw [hi,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl
        · exact .inr pu
        · exact .inr pv
      · intro w hw
        rcases h3 with h3|h3|⟨ht,hs⟩
        · exact .inr ⟨a,h3,(ha w).mpr hw⟩
        · exact .inr ⟨b,h3,(hb w).mpr hw⟩
        · rw [hi,mem_insert,mem_singleton] at hw
          rcases hw with rfl|rfl
          · exact enough (smaller _ _ _ _) ht
          · exact enough (smaller _ _ _ _) hs
      · intro c h'
        rcases exhaust c h' with e|e
        · subst c; exact h1.imp_right (fun hm ↦ ⟨x,hm,hx⟩)
        · subst c; exact h2.imp_right (fun hm ↦ ⟨y,hm,hy⟩))
  exact h.compare (show 1*size (fiber G ∅) ≤ size (fiber G ∅) by simp) hs
    (by linarith [(cutoffRange h.hd).1]) (by linarith [h.small])

theorem recognized (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (d : ℕ) (δ : ℝ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (nonneg : 0 ≤ δ) (small : δ < cutoff d) (close : near R G δ)
    (hc : ∀ v : V, G.degree (.inl v) ≤ d+1) :
    ∃ f : E → A, Function.Injective f ∧ ∀ i, clean R G i (f i) := by
  have h : Setup R G d δ := ⟨hd,two,hl,reg,nonneg,small,close⟩
  have ex : ∀ i, ∃ a, clean R G i a := by
    intro i
    obtain ⟨a,ha⟩ := h.required i
    by_cases only : ∀ b, witness R G i b → b=a
    · exact ⟨a,h.sole hc ha only⟩
    push Not at only
    obtain ⟨b,hb,hne⟩ := only
    by_contra! bad
    have dirty : ∀ c, witness R G i c → ∃ z, G.Adj (.inr c) (.inr z) := by
      intro c hw
      by_contra! hn
      exact bad c ⟨hw,hn⟩
    obtain ⟨x,hx⟩ := dirty a ha
    obtain ⟨y,hy⟩ := dirty b hb
    exact h.twins hc ha hb hne.symm hx hy
  choose f hf using ex
  exact ⟨f,distinct R G f two hl (fun i ↦ (hf i).1),hf⟩

end Stability
