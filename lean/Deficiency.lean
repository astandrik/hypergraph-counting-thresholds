import Exposure

/-! A matching is a set of pairwise disjoint input rows. The retained
matching can be extended greedily, without assuming it is maximum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def matching (R : E → Finset V) (M : Finset E) := (M : Set E).PairwiseDisjoint R

def freeSet (R : E → Finset V) (M : Finset E) := (M.biUnion R)ᶜ

def matchedRows (R : E → Finset V) (G : SimpleGraph (Site V E A)) :=
  univ.filter fun i ↦ ∃ v w, R i = {v,w} ∧ (retained G).Adj v w

omit [Fintype V] [Fintype E] in
theorem orient (R : E → Finset V) (K : SimpleGraph V) {v : V} {i : E}
    (h : ∃ x y, R i = {x,y} ∧ K.Adj x y) (hi : v ∈ R i) :
    ∃ w, R i = {v,w} ∧ K.Adj v w := by
  obtain ⟨x,y,hr,ha⟩ := h
  rw [hr] at hi ⊢
  rcases mem_insert.mp hi with h|h
  · subst v; exact ⟨y,rfl,ha⟩
  · have := mem_singleton.mp h
    subst v; exact ⟨x,pair_comm _ _,ha.symm⟩

omit [Fintype A] in
theorem retainedMatching (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (linearR : linear R) (hd : ∀ v, (retained G).degree v ≤ 1) :
    matching R (matchedRows R G) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨w,hiw,hw⟩ := orient R (retained G) (mem_filter.mp hi).2 hvi
  obtain ⟨u,hju,hu⟩ := orient R (retained G) (mem_filter.mp hj).2 hvj
  have hh := hd v
  rw [←SimpleGraph.card_neighborFinset_eq_degree] at hh
  have he := card_le_one.mp hh w (((retained G).mem_neighborFinset _ _).mpr hw)
    u (((retained G).mem_neighborFinset _ _).mpr hu)
  subst u
  exact hw.ne (linearR i j hne.symm v w hvi hvj (by simp [hiw]) (by simp [hju]))

omit [Fintype V] [Fintype E] in
theorem insertFree (R : E → Finset V) (M : Finset E) (i : E) (hm : matching R M)
    (fresh : ∀ j ∈ M, Disjoint (R i) (R j)) : matching R (insert i M) := by
  intro a ha b hb hn
  rcases mem_insert.mp ha with rfl|hain
  · rcases mem_insert.mp hb with rfl|hb
    · exact False.elim (hn rfl)
    · exact fresh _ hb
  · rcases mem_insert.mp hb with rfl|hb
    · exact (fresh _ hain).symm
    · exact hm hain hb hn

theorem exposedSubset (R : E → Finset V) (M : Finset E) (ν : ℕ)
    (two : ∀ i, (R i).card = 2) (hm : matching R M)
    (upper : ∀ N, matching R N → N.card ≤ ν) :
    ∃ S ⊆ freeSet R M, S.card = Fintype.card V - 2*ν ∧ ∀ i, ¬ R i ⊆ S := by
  let C := univ.filter fun N ↦ M ⊆ N ∧ matching R N
  obtain ⟨N,hN,ht⟩ := exists_max_image C card
    ⟨M,mem_filter.mpr ⟨mem_univ _, Subset.refl _,hm⟩⟩
  obtain ⟨hsub,hn⟩ := (mem_filter.mp hN).2
  have no : ∀ i, ¬ R i ⊆ freeSet R N := by
    intro i hi
    have hf : ∀ j ∈ N, Disjoint (R i) (R j) := by
      intro j hj
      exact disjoint_left.mpr fun _ hv hw ↦
        mem_compl.mp (hi hv) (mem_biUnion.mpr ⟨j,hj,hw⟩)
    have hne : i ∉ N := by
      intro hin
      have h0 := disjoint_self.mp (hf _ hin)
      have hh := two i
      simp [h0] at hh
    have bad := ht (insert i N) (mem_filter.mpr
      ⟨mem_univ _,Subset.trans hsub (subset_insert _ _),insertFree R N i hn hf⟩)
    rw [card_insert_of_notMem hne] at bad
    omega
  have ne : Fintype.card V - 2*ν ≤ (freeSet R N).card := by
    unfold freeSet
    rw [card_compl,card_biUnion hn,sum_congr rfl (fun i _ ↦ two i),sum_const,smul_eq_mul]
    have := upper N hn
    omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq ne
  refine ⟨S,?_,hc,fun i hi ↦ no i (Subset.trans hi hS)⟩
  intro v hv
  apply mem_compl.mpr
  intro hw
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hw
  exact mem_compl.mp (hS hv) (mem_biUnion.mpr ⟨i,hsub hi,hi'⟩)

omit [Fintype V] in
theorem otherRow (R : E → Finset V) (d : ℕ) (hd : 2 ≤ d)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) : shared R := by
  intro e v h
  by_contra! hh
  have hs : (univ.filter fun i ↦ v ∈ R i) ⊆ {e} := by
    intro i hi
    exact mem_singleton.mpr (by
      by_contra he
      exact hh _ he (mem_filter.mp hi).2)
  have := card_le_card hs
  rw [reg,card_singleton] at this
  omega

theorem independentMissing (R : E → Finset V) (G : SimpleGraph (Site V E A)) (d ν : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2) (hl : linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (project : models R G) (cap : ∀ z, G.degree z ≤ d+1)
    (upper : ∀ N, matching R N → N.card ≤ ν) :
    (∀ v, (retained G).degree v + (links G v).card = 1) ∧
    ∃ S, S.card = Fintype.card V - 2*ν ∧ Satisfies R (omitOld E S) ∧
      ∀ v ∈ S, (retained G).degree v = 0 := by
  obtain ⟨hg,hr⟩ := structureAtCap R G d two hl (otherRow R d hd reg) reg project
    (fun v ↦ cap (old v))
  have hm := retainedMatching R G hl (fun v ↦ by have := hg v; omega)
  obtain ⟨S,hs,hk,hi⟩ := exposedSubset R _ ν two hm upper
  refine ⟨hg,S,hk,admissible R S hi,?_⟩
  intro v hv
  by_contra! hf
  obtain ⟨w,hw⟩ := ((retained G).degree_pos_iff_exists_adj v).mp (by omega)
  obtain ⟨i,hir⟩ := hr v w hw
  have him : i ∈ matchedRows R G := mem_filter.mpr ⟨mem_univ _,v,w,hir,hw⟩
  exact mem_compl.mp (hs hv) (mem_biUnion.mpr ⟨i,him,by rw [hir]; exact mem_insert_self _ _⟩)

/-- A matching upper bound is enough. Taking ν equal to the matching number
gives the sharp universal loss. A concrete positive fiber witnesses it. -/
theorem lower (R : E → Finset V) (G : SimpleGraph (Site V E A)) (d ν : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2) (hl : linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (project : models R G) (cap : ∀ z, G.degree z ≤ d+1)
    (upper : ∀ N, matching R N → N.card ≤ ν) :
    ∃ T, Satisfies R T ∧ 0 < (extensions G T).card ∧
      minimum (1/(2:ℝ)^d) (Fintype.card V - 2*ν) * (extensions G T).card ≤
        (extensions G univ).card := by
  obtain ⟨hg,S,hk,ok,hmiss⟩ := independentMissing R G d ν hd two hl reg project cap upper
  refine ⟨omitOld E S,ok,card_pos.mpr ((project _).mpr ok),?_⟩
  rw [←hk]
  exact loss G d hd cap hg S hmiss

end Rigidity
