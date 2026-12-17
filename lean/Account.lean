import Reserves
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Stability

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {δ : ℝ}

theorem Setup.required (h : Setup R G d δ) (i : E) : ∃ a, witness R G i a := by
  obtain ⟨x,y,_,hi⟩ := card_eq_two.mp (h.two i)
  by_cases he : G.Adj (.inl x) (.inl y)
  · by_contra! hn
    obtain ⟨p,a,ha,hx,hy⟩ := h.alternative i x (by simp [hi]) ⟨_,he⟩
    obtain ⟨q,b,hb,hu,hv⟩ := h.alternative i y (by simp [hi]) ⟨_,he.symm⟩
    have hF := bothUp G x y
    have hU : allows (given (both G x y) (cover G (R i) x)) ∅ :=
      free (filterUp _ _ _ _ (by
        intro B C hm hs
        obtain ⟨hm1,hm2⟩ := mem_inter.mp hm
        exact mem_inter.mpr ⟨fiberUp G _ _ _ hm1 hs,fiberUp G _ _ _ hm2 hs⟩))
    have hb0 : 0 ≤ b := by rcases hb with h|h <;> linarith [h.2]
    have hh := chain (hy _ hF) (hv _ hU) hb0
    have hpair : lower (both G x y) (during G (R i)) (a*b) :=
      weaker hh le_rfl fun _ hm e ↦ fromBoth h.two hi hm e.1 e.2
        (fun a ha ↦ False.elim (hn a ha))
    have ht := h.tiny
    apply h.compare (bothMass hx hu) hpair
    · have ha0 : 0 ≤ a := by rcases ha with h|h <;> linarith [h.2]
      exact mul_nonneg ha0 hb0
    · rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hb with
        ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> linarith
  · exact h.absence hi he

def terminalCap (G : SimpleGraph (V ⊕ A)) (d : ℕ) := ∀ v : V, G.degree (.inl v) ≤ d+1

omit [Fintype E] in
theorem linkBudget (hc : terminalCap G d) (v : V) : (link G v).card ≤ d+1 := by
  have hb := hc v
  rw [separateDegree] at hb
  omega

omit [Fintype E] in
theorem linkedBudget (hc : terminalCap G d) {v : V} (ho : oldNeighbor G v) :
    (link G v).card ≤ d := by
  have hb := hc v
  rw [separateDegree] at hb
  have hh := ((base G).degree_pos_iff_exists_adj v).mpr ho
  omega

theorem Setup.occupied (h : Setup R G d δ)
    {i : E} {v : V} (hv : v ∈ R i) {a : A} (hw : witness R G i a) :
    d ≤ (insert a (others R G i v)).card ∧
    insert a (others R G i v) ⊆ link G v ∧
    (∀ b ∈ insert a (others R G i v), ∃ w, w ≠ v ∧ incidence G b w) := by
  have ht := h.many i v hv (fun j _ _ ↦ h.required j)
  have ha : a ∈ link G v := mem_filter.mpr ⟨mem_univ _,(hw v).mpr hv⟩
  refine ⟨?_,insert_subset_iff.mpr ⟨ha,smaller _ _ _ _⟩,?_⟩
  · rw [card_insert_of_notMem (h.disjoint i hw v)]
    omega
  · intro b hb
    rcases mem_insert.mp hb with e|hb
    · subst b; exact h.notSole hw ha
    · exact h.guaranteed i v b hb

theorem Setup.accounted (h : Setup R G d δ) (hc : terminalCap G d)
    {v : V} (hv : oldNeighbor G v) : fiber G {v} = fiber G ∅ := by
  have hm : 0 < (univ.filter fun j ↦ v ∈ R j).card := by
    rw [h.regular]; have := h.hd; omega
  obtain ⟨i,hi⟩ := card_pos.mp hm
  obtain ⟨a,ha⟩ := h.required i
  obtain ⟨ht,hsub,hs⟩ := h.occupied (mem_filter.mp hi).2 ha
  have he := eq_of_subset_of_card_le hsub ((linkedBudget hc hv).trans ht)
  exact singleFree v hv (fun b hb ↦ hs b (by rw [he]; exact hb))

theorem Setup.double (h : Setup R G d δ) (hc : terminalCap G d)
    {i : E} {v : V} (hv : v ∈ R i) {a b : A}
    (ha : witness R G i a) (hb : witness R G i b) (hne : a ≠ b) :
    withoutPrivate G v ∧ ∀ c, witness R G i c → c = a ∨ c = b := by
  obtain ⟨ht,hsub,hs⟩ := h.occupied hv hb
  have hm : a ∈ link G v := mem_filter.mpr ⟨mem_univ _,(ha v).mpr hv⟩
  have hn : a ∉ insert b (others R G i v) := by simp [hne,h.disjoint i ha v]
  have he : insert a (insert b (others R G i v)) = link G v :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hm,hsub⟩) (by
      rw [card_insert_of_notMem hn]
      exact (linkBudget hc _).trans (by omega))
  constructor
  · intro c h'
    rw [←he] at h'
    rcases mem_insert.mp h' with e|h'
    · subst c; exact h.notSole ha hm
    · exact hs c h'
  · intro c hw
    have h' : c ∈ link G v := mem_filter.mpr ⟨mem_univ _,(hw v).mpr hv⟩
    rw [←he,mem_insert,mem_insert] at h'
    exact h'.imp_right (fun he ↦ he.resolve_right (h.disjoint i hw v))

end Stability
