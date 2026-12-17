import Radius

/-! The graph attaining the terminal upper bound. A fresh guard with
d private leaves is attached to each exposed vertex. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Canonical

variable {V E : Type*}

abbrev Aux (E : Type*) (S : Finset V) (d : ℕ) := (E ⊕ ↥S) ⊕ (↥S × Fin d)

def label (S : Finset V) (d : ℕ) (i : E) : Aux E S d := .inl (.inl i)
def guard (E : Type*) (d : ℕ) {S : Finset V} (v : S) : Aux E S d := .inl (.inr v)
def leaf (E : Type*) {d : ℕ} {S : Finset V} (v : S) (j : Fin d) : Aux E S d := .inr (v,j)
def parent (E : Type*) (S : Finset V) (d : ℕ) (x : ↥S × Fin d) : Finset (E ⊕ ↥S) :=
  {.inr x.1}
def incidenceRows (R : E → Finset V) (S : Finset V) (d : ℕ) : Aux E S d → Finset V
  | .inl (.inl i) => R i
  | .inl (.inr v) => {v.val}
  | .inr _ => ∅

def graph (R : E → Finset V) (M : Finset E) (S : Finset V) (d : ℕ) :=
  Rigidity.unite (Rigidity.chosen R M)
    (liftGraph (parent E S d) ⊥) (incidenceRows R S d)

theorem labelInj (S : Finset V) (d : ℕ) : Function.Injective (label (E:=E) S d) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)

theorem pristine (R : E → Finset V) (M : Finset E) (S : Finset V) (d : ℕ) (i : E) :
    clean R (graph R M S d) i (label S d i) := by
  refine ⟨fun _ ↦ Iff.rfl,?_⟩
  rintro (x|y) h
  · exact h
  · have he : (Sum.inl i : E ⊕ ↥S) = .inr y.1 := mem_singleton.mp h
    contradiction

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem auxCount (E : Type*) [Fintype E] (S : Finset V) (d : ℕ) :
    Fintype.card (Aux E S d) = Fintype.card E + (d+1)*S.card := by
  simp only [Aux,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  ring

omit [Fintype V] in
theorem terminalSlots (R : E → Finset V) (S : Finset V) (d : ℕ) (v : V)
    [DecidablePred fun a ↦ v ∈ incidenceRows R S d a] :
    (univ.filter fun a ↦ v ∈ incidenceRows R S d a).card ≤
      (univ.filter fun i ↦ v ∈ R i).card + if v ∈ S then 1 else 0 := by
  let K := univ.filter fun z : S ↦ v = z.val
  have he : (univ.filter fun a ↦ v ∈ incidenceRows R S d a) =
      ((univ.filter fun i ↦ v ∈ R i).disjSum K).disjSum (∅ : Finset (↥S × Fin d)) := by
    ext a
    rw [mem_filter]
    rcases a with (i|z)|j <;> simp [K,incidenceRows]
  rw [he,card_disjSum,card_disjSum,card_empty,add_zero]
  apply Nat.add_le_add_left
  split
  · exact card_le_one.mpr (fun _ h _ k ↦ Subtype.ext
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  next h =>
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact h ((mem_filter.mp hz).2.symm ▸ z.property)

theorem zeroAux {W : Type*} (i : W) [Fintype ((⊥ : SimpleGraph W).neighborSet i)] :
    (⊥ : SimpleGraph W).degree i = 0 := by
  apply (SimpleGraph.degree_eq_zero_iff_notMem_support _ _).mpr
  rintro ⟨j,h⟩
  exact h

omit [Fintype V] in
theorem guardCount (E : Type*) [Fintype E] (S : Finset V) (d : ℕ) (v : S)
    [DecidablePred fun a ↦ (Sum.inr v : E ⊕ ↥S) ∈ parent E S d a] :
    (univ.filter fun a ↦ (Sum.inr v : E ⊕ ↥S) ∈ parent E S d a).card ≤ d := by
  apply le_trans _ (show (univ : Finset (Fin d)).card ≤ d by simp)
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ _ ↦ mem_univ _
  · intro x hx y hy he
    have hv : (Sum.inr v : E ⊕ ↥S) = .inr x.1 := mem_singleton.mp (mem_filter.mp hx).2
    have hw : (Sum.inr v : E ⊕ ↥S) = .inr y.1 := mem_singleton.mp (mem_filter.mp hy).2
    exact Prod.ext (Sum.inr.inj (hv.symm.trans hw)) he

omit [Fintype V] in
theorem degreeGuard (E : Type*) [Fintype E] (S : Finset V) (d : ℕ) (v : S) :
    (liftGraph (parent E S d) ⊥).degree (.inl (.inr v)) ≤ d := by
  rw [degreeLeft,zeroAux,zero_add]
  refine @guardCount _ E _ S d v ?_

omit [Fintype V] in
theorem emptyCount (E : Type*) [Fintype E] (S : Finset V) (d : ℕ) (i : E)
    [DecidablePred fun a ↦ (Sum.inl i : E ⊕ ↥S) ∈ parent E S d a] :
    (univ.filter fun a ↦ (Sum.inl i : E ⊕ ↥S) ∈ parent E S d a).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hv : (Sum.inl i : E ⊕ ↥S) = .inr x.1 := mem_singleton.mp (mem_filter.mp hx).2
  contradiction

omit [Fintype V] in
theorem degreeLabel (E : Type*) [Fintype E] (S : Finset V) (d : ℕ) (i : E) :
    (liftGraph (parent E S d) ⊥).degree (.inl (.inl i)) = 0 := by
  rw [degreeLeft,zeroAux,zero_add]
  refine @emptyCount _ E _ S d i ?_

theorem cap (R : E → Finset V) (M : Finset E) (S : Finset V) (d : ℕ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (hm : Rigidity.matching R M) (he : S = Rigidity.freeSet R M)
    (z : V ⊕ Aux E S d) : (graph R M S d).degree z ≤ d+1 := by
  unfold graph
  rcases z with v|((i|v)|a)
  · rw [Rigidity.left]
    refine le_trans (Nat.add_le_add_left (terminalSlots R S d v) _) ?_
    rw [reg]
    have ht := Rigidity.degreeChosen R M hm two v
    rw [←he] at ht
    by_cases hy : v ∈ S <;> simp only [hy,if_true,if_false] at ht ⊢ <;> omega
  · rw [Rigidity.right,degreeLabel]
    simp only [incidenceRows,two]
    omega
  · rw [Rigidity.right]
    simp only [incidenceRows,card_singleton]
    have := degreeGuard E S d v
    omega
  · rw [Rigidity.right,degreeRight]
    simp [parent,incidenceRows]

end Canonical
