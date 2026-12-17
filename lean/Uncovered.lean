import TwoContacts

/-! At errors smaller than the cost of missing all the incident edge
labels, every terminal-to-terminal edge is genuine. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal Stability
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A} {δ : ℝ}

omit [Fintype E] in
theorem forcedHit {X : Finset V} {v : V} (hv : v ∈ X)
    (hn : ∀ w, (base G).Adj v w → w ∈ X)
    {B : Finset A} (hb : B ∈ fiber G X) : hit (link G v) B := by
  rcases (mem_filter.mp hb).2 (.inl v) with h|⟨w|a,hm,ha⟩
  · exact False.elim (mem_compl.mp (inl_mem_disjSum.mp h) hv)
  · exact False.elim (mem_compl.mp (inl_mem_disjSum.mp hm) (hn w ha))
  · exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm⟩,inr_mem_disjSum.mp hm⟩

theorem limit {X : Finset V} {r : ℝ} (hc : near R G δ) (hs : X.card ≤ 2)
    (hi : ∀ i, ¬ R i ⊆ X) (hb : size (fiber G X) ≤ (1-r)*size (fiber G ∅)) :
    r ≤ δ := by
  have ht : active R X = ∅ := by ext i; simp [active, hi]
  have hh := (abs_le.mp (hc X hs)).1
  rw [ht,card_empty,pow_zero,one_mul] at hh
  have hp : 0 < size (fiber G ∅) := by unfold size; exact_mod_cast fullPos G
  exact le_of_mul_le_mul_right (by linarith) hp

theorem Skeleton.insideInput (h : Skeleton R G d f)
    (hc : near R G δ) (low : δ < q d) (v w : V) (he : (base G).Adj v w) :
    ∃ i, R i = {v,w} := by
  by_contra! bad
  have hi : ∀ i, ¬ R i ⊆ {v,w} := by
    intro i hs
    exact bad i (eq_of_subset_of_card_le hs (by rw [h.two]; exact card_le_two))
  have hs : fiber G {v,w} ⊆ given (fiber G ∅) (hit (link G v)) := by
    intro B hb
    refine Upward.mem.mpr ⟨inside G _ hb,forcedHit (mem_insert_self v {w}) ?_ hb⟩
    intro u hu
    have hd := h.degree v
    rw [←SimpleGraph.card_neighborFinset_eq_degree] at hd
    have hi := card_le_one.mp hd u (((base G).mem_neighborFinset _ _).mpr hu)
      w (((base G).mem_neighborFinset _ _).mpr he)
    simp [hi]
  have ht := hitUpper (h.erase (fullFlex G v))
  rw [h.card,h.terminal he] at ht
  exact (not_le.mpr low) (limit hc card_le_two hi ((size_le hs).trans ht))

def used (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) :=
  univ.filter fun i ↦ ∃ v w, R i = {v,w} ∧ (base G).Adj v w

theorem Skeleton.usedMatching (h : Skeleton R G d f) : Rigidity.matching R (used R G) := by
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨w,hiw,hw⟩ := Rigidity.orient R (base G) (mem_filter.mp hi).2 hvi
  obtain ⟨u,hju,hu⟩ := Rigidity.orient R (base G) (mem_filter.mp hj).2 hvj
  have hh := h.degree v
  rw [←SimpleGraph.card_neighborFinset_eq_degree] at hh
  have he := card_le_one.mp hh w (((base G).mem_neighborFinset _ _).mpr hw)
    u (((base G).mem_neighborFinset _ _).mpr hu)
  subst u
  exact hw.ne (h.linear i j hn.symm v w hvi hvj (by simp [hiw]) (by simp [hju]))

theorem Skeleton.freeSet (h : Skeleton R G d f) (hc : near R G δ) (low : δ < q d) :
    ∃ S, S.card = min 2 (Rigidity.defect R) ∧ (∀ i, ¬ R i ⊆ S) ∧
      ∀ v ∈ S, ∀ w, ¬ (base G).Adj v w := by
  obtain ⟨T,ht,hk,hi⟩ := Rigidity.exposedSubset R (used R G) (Rigidity.matchNumber R)
    h.two h.usedMatching (Rigidity.matchUpper R)
  change T.card = Rigidity.defect R at hk
  obtain ⟨S,hs,hS⟩ := exists_subset_card_eq ((min_le_right 2 (Rigidity.defect R)).trans hk.ge)
  refine ⟨S,hS,fun i he ↦ hi i (Subset.trans he hs),?_⟩
  intro v hv w he
  obtain ⟨i,heq⟩ := h.insideInput hc low v w he
  have hm : i ∈ used R G := mem_filter.mpr ⟨mem_univ _,v,w,heq,he⟩
  exact mem_compl.mp (ht (hs hv)) (mem_biUnion.mpr ⟨i,hm,by simp [heq]⟩)

end Distortion
