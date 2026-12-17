import Pairs

/-! The actual simple graph used in the upper bound. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E W : Type*} {I : Type}

def unite (J : SimpleGraph V) (K : SimpleGraph W) (P : W → Finset V) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl v, .inl w => J.Adj v w
    | .inl v, .inr i => v ∈ P i
    | .inr i, .inl v => v ∈ P i
    | .inr i, .inr j => K.Adj i j
  symm := by
    constructor
    rintro (v|i) (w|j) h
    · exact (show J.Adj v w from h).symm
    · exact h
    · exact h
    · exact (show K.Adj i j from h).symm
  loopless := by
    constructor
    rintro (v|i)
    · exact J.loopless.irrefl v
    · exact K.loopless.irrefl i

theorem left [Fintype V] [Fintype W] [DecidableEq V]
    (J : SimpleGraph V) (K : SimpleGraph W) (P : W → Finset V) (v : V) :
    (unite J K P).degree (.inl v) = J.degree v + (univ.filter fun i ↦ v ∈ P i).card := by
  have hc : (unite J K P).neighborFinset (.inl v) =
      (J.neighborFinset v).disjSum (univ.filter fun i ↦ v ∈ P i) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [unite]
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hc,card_disjSum,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem right [Fintype V] [Fintype W]
    (J : SimpleGraph V) (K : SimpleGraph W) (P : W → Finset V) (i : W) :
    (unite J K P).degree (.inr i) = (P i).card + K.degree i := by
  have hc : (unite J K P).neighborFinset (.inr i) =
      (P i).disjSum (K.neighborFinset i) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [unite]
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hc,card_disjSum,
    SimpleGraph.card_neighborFinset_eq_degree]

def chosen (R : E → Finset V) (M : Finset E) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ i ∈ M, v ∈ R i ∧ w ∈ R i
  symm := by
    constructor
    rintro v w ⟨h,i,hi,hv,hw⟩
    exact ⟨h.symm,i,hi,hw,hv⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem degreeChosen [Fintype V] (R : E → Finset V) (M : Finset E)
    (hm : matching R M) (two : ∀ i, (R i).card = 2) (v : V) :
    (chosen R M).degree v ≤ if v ∈ freeSet R M then 0 else 1 := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  split
  next h =>
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,i,hi,hv,_⟩ := ((chosen R M).mem_neighborFinset _ _).mp hw
    exact mem_compl.mp h (mem_biUnion.mpr ⟨i,hi,hv⟩)
  next h =>
    have hv : v ∈ M.biUnion R := by simpa [freeSet] using h
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    have hs : (chosen R M).neighborFinset v ⊆ (R i).erase v := by
      intro w hw
      obtain ⟨hne,j,hj,hv',hw'⟩ := ((chosen R M).mem_neighborFinset _ _).mp hw
      have e : i = j := by
        by_contra hij
        exact disjoint_left.mp (hm hi hj hij) hv hv'
      exact mem_erase.mpr ⟨hne.symm,e.symm ▸ hw'⟩
    exact (card_le_card hs).trans (by rw [card_erase_of_mem hv,two])

abbrev Leaf (d : ℕ) (P : I → Finset V) := Σ i, Fin (leaves d P i)
abbrev Aux (d : ℕ) (P : I → Finset V) := I ⊕ Leaf d P

def parent (d : ℕ) (P : I → Finset V) (y : Leaf d P) : Finset I := {y.1}

def attach (E : Type*) (d : ℕ) (P : I → Finset V) : Aux d P → Finset (V ⊕ E)
  | .inl i => (P i).disjSum ∅
  | .inr _ => ∅

def stars (R : E → Finset V) (M : Finset E) (d : ℕ) (P : I → Finset V) :
    SimpleGraph (Site V E (Aux d P)) :=
  unite (liftGraph R (chosen R M)) (liftGraph (parent d P) ⊥) (attach E d P)

theorem leafCount [Fintype I] (d : ℕ) (P : I → Finset V) (i : I)
    [DecidablePred fun y ↦ i ∈ parent d P y] :
    (univ.filter fun y ↦ i ∈ parent d P y).card ≤ leaves d P i := by
  let f : Fin (leaves d P i) → Leaf d P := fun a ↦ ⟨i,a⟩
  have hs : (univ.filter fun y ↦ i ∈ parent d P y) ⊆ univ.image f := by
    rintro ⟨j,a⟩ h
    have hj : i=j := mem_singleton.mp (mem_filter.mp h).2
    subst j
    exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem contactCount [Fintype I] (E : Type*) (d : ℕ) (P : I → Finset V)
    (S : Finset V) (hp : partitions P S) (v : V) :
    (univ.filter fun a ↦ Sum.inl v ∈ attach E d P a).card ≤ if v ∈ S then 1 else 0 := by
  split
  · apply card_le_one.mpr
    rintro (i|i) hi (j|j) hj
    · exact congrArg Sum.inl (hp.2.1 i j v
        (inl_mem_disjSum.mp (mem_filter.mp hi).2) (inl_mem_disjSum.mp (mem_filter.mp hj).2))
    · simp [attach] at hj
    · simp [attach] at hi
    · simp [attach] at hi
  next hv =>
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro (i|i) hi
    · exact hv ((hp.1 v).mpr ⟨i,inl_mem_disjSum.mp (mem_filter.mp hi).2⟩)
    · simp [attach] at hi

theorem zeroEdges (i : I) [Fintype ((⊥ : SimpleGraph I).neighborSet i)] :
    (⊥ : SimpleGraph I).degree i = 0 := by
  apply (SimpleGraph.degree_eq_zero_iff_notMem_support _ _).mpr
  rintro ⟨j,h⟩
  exact h

theorem starCap [Fintype I] [Fintype V] [Fintype E]
    (R : E → Finset V) (M : Finset E) (d : ℕ) (P : I → Finset V)
    (hm : matching R M) (two : ∀ i, (R i).card = 2) (hd : 2 ≤ d)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (hp : partitions P (freeSet R M))
    (z : Site V E (Aux d P)) : (stars R M d P).degree z ≤ d+1 := by
  unfold stars
  rcases z with (v|e)|(i|a)
  · rw [left,degreeLeft,reg]
    have hs := degreeChosen R M hm two v
    have ht := contactCount E d P _ hp v
    by_cases hc : v ∈ freeSet R M <;> simp only [hc, if_true, if_false] at hs ht <;> omega
  · rw [left,degreeRight,two]
    have he : (univ.filter fun a ↦ Sum.inr e ∈ attach E d P a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro (i|i) h <;> simp [attach] at h
    rw [he,card_empty]
    omega
  · rw [right,degreeLeft]
    change ((P i).disjSum (∅ : Finset E)).card + _ ≤ _
    rw [card_disjSum,card_empty]
    rw [zeroEdges]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (leafCount d P i) _) _) ?_
    have := (hp.2.2 i).2
    unfold leaves
    omega
  · rw [right,degreeRight]
    simp [attach,parent]

theorem necessaryRow [Fintype I] (R : E → Finset V)
    (M : Finset E) (d : ℕ) (P : I → Finset V)
    {T : Finset (V ⊕ E)} {B : Finset (Aux d P)}
    (hb : B ∈ extensions (stars R M d P) T) : Satisfies R T := by
  intro e
  rcases (mem_filter.mp hb).2 (label e) with h|⟨(v|i)|(j|a),h,h'⟩
  · exact .inl (inl_mem_disjSum.mp h)
  · exact .inr ⟨v,h',inl_mem_disjSum.mp h⟩
  · exact False.elim h'
  · exact False.elim (notMem_empty e (inr_mem_disjSum.mp h'))
  · exact False.elim (notMem_empty _ h')

/-- Every group center selected. The entire set of leaves is free. -/
theorem allCenters [Fintype I] [Fintype V] (R : E → Finset V)
    (M : Finset E) (d : ℕ) (P : I → Finset V) (hp : partitions P (freeSet R M))
    {T : Finset (V ⊕ E)} (ok : Satisfies R T) (B : Finset (Leaf d P)) :
    univ.disjSum B ∈ extensions (stars R M d P) T := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ((v|e)|(i|a))
  · by_cases hv : v ∈ freeSet R M
    · obtain ⟨i,hi⟩ := (hp.1 v).mp hv
      exact .inr ⟨.inr (.inl i),inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
        (mem_univ _)),inl_mem_disjSum.mpr hi⟩
    · have hm : v ∈ M.biUnion R := by simpa [freeSet] using hv
      obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hm
      rcases ok i with h|⟨w,hw,hs⟩
      · exact .inr ⟨label i,inl_mem_disjSum.mpr h,hh⟩
      · by_cases h : v=w
        · subst w; exact .inl (inl_mem_disjSum.mpr hs)
        · exact .inr ⟨old w,inl_mem_disjSum.mpr hs,h,i,hi,hh,hw⟩
  · rcases ok e with h|⟨v,hv,h⟩
    · exact .inl (inl_mem_disjSum.mpr h)
    · exact .inr ⟨old v,inl_mem_disjSum.mpr h,hv⟩
  · exact .inl (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr (mem_univ _)))
  · exact .inr ⟨.inr (.inl a.1),inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
      (mem_univ _)),mem_singleton_self a.1⟩

end Rigidity
