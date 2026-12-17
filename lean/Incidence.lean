import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite model of the incidence construction and exact counts. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination

variable {V E : Type*}

/-- Clause i has private literal inr i, and one positive literal inl v per v in R i.
Here D is the set of TRUE variables. -/
def Satisfies (R : E → Finset V) (D : Finset (V ⊕ E)) : Prop :=
  ∀ i, Sum.inr i ∈ D ∨ ∃ v ∈ R i, Sum.inl v ∈ D

/-- Every vertex is in D or has a neighbor in D. -/
def Dominates {W : Type*} (G : SimpleGraph W) (D : Finset W) : Prop :=
  ∀ x, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

/-- Add one new vertex per row and keep a chosen graph K between the old vertices. -/
def liftGraph (R : E → Finset V) (K : SimpleGraph V) : SimpleGraph (V ⊕ E) where
  Adj
    | .inl v, .inl w => K.Adj v w
    | .inr i, .inl v => v ∈ R i
    | .inl v, .inr i => v ∈ R i
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (a | a) (b | b) h
    · exact (show K.Adj a b from h).symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (a | a)
    · exact K.loopless.irrefl a
    · exact id

/-- For each old vertex at least one incident row is contained in its retained
closed neighborhood. For two-element rows this means that K keeps an edge cover. -/
def Guards (R : E → Finset V) (K : SimpleGraph V) : Prop :=
  ∀ v, ∃ i, v ∈ R i ∧ ∀ w ∈ R i, w = v ∨ K.Adj v w

theorem dominationIff (R : E → Finset V) (K : SimpleGraph V) (hg : Guards R K)
    (D : Finset (V ⊕ E)) :
    Dominates (liftGraph R K) D ↔ Satisfies R D := by
  constructor
  · intro hd i
    rcases hd (.inr i) with h | ⟨w | j, hw, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, ha, hw⟩
    · exact False.elim ha
  · intro h x
    cases x with
    | inr i =>
      rcases h i with hi | ⟨v, hv, hd⟩
      · exact Or.inl hi
      · exact Or.inr ⟨.inl v, hd, hv⟩
    | inl v =>
      obtain ⟨i, hi, hrow⟩ := hg v
      rcases h i with hm | ⟨w, hw, hD⟩
      · exact Or.inr ⟨.inr i, hm, hi⟩
      · rcases hrow w hw with rfl | ha
        · exact Or.inl hD
        · exact Or.inr ⟨.inl w, hD, ha⟩

variable [Fintype V] [Fintype E]

/-- All satisfying assignments, including redundant true variables. -/
def satCount (R : E → Finset V) : ℕ :=
  (univ.filter (Satisfies R)).card

/-- All dominating subsets, including the entire nonempty graph. -/
def domCount {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ :=
  (univ.filter (Dominates G)).card

def available (R : E → Finset V) (X : Finset V) : Finset E :=
  univ.filter fun i ↦ ¬ R i ⊆ X

theorem omittedIff (R : E → Finset V) (D : Finset (V ⊕ E)) :
    Satisfies R D ↔ Dᶜ.toRight ⊆ available R Dᶜ.toLeft := by
  constructor
  · intro hs i hi
    have ho : Sum.inr i ∉ D := mem_compl.mp (mem_toRight.mp hi)
    obtain ⟨v, hv, hd⟩ := (hs i).resolve_left ho
    exact mem_filter.mpr ⟨mem_univ _, fun H ↦ mem_compl.mp (mem_toLeft.mp (H hv)) hd⟩
  · intro hs i
    by_cases hi : Sum.inr i ∈ D
    · exact Or.inl hi
    have h := (mem_filter.mp (hs (mem_toRight.mpr (mem_compl.mpr hi)))).2
    obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp h
    refine Or.inr ⟨v,hv,?_⟩
    by_contra hc
    exact hn (mem_toLeft.mpr (mem_compl.mpr hc))

theorem partitionCount (R : E → Finset V) :
    satCount R = ∑ X : Finset V, 2 ^ (available R X).card := by
  let C := univ.sigma fun X : Finset V ↦ (available R X).powerset
  suffices satCount R = C.card by
    rw [this]
    simp [C, Finset.card_sigma]
  unfold satCount
  refine card_bij' (fun D _ ↦ ⟨Dᶜ.toLeft,Dᶜ.toRight⟩)
    (fun p _ ↦ (p.1.disjSum p.2)ᶜ) ?_ ?_ ?_ ?_
  · intro D h
    exact mem_sigma.mpr ⟨mem_univ _, mem_powerset.mpr
      ((omittedIff R D).mp (mem_filter.mp h).2)⟩
  · rintro ⟨X,T⟩ h
    apply mem_filter.mpr
    refine ⟨mem_univ _, (omittedIff R _).mpr ?_⟩
    simp only [compl_compl, toLeft_disjSum, toRight_disjSum]
    exact mem_powerset.mp (mem_sigma.mp h).2
  · intro D _
    ext x
    cases x <;> simp
  · rintro ⟨X,T⟩ _
    simp

theorem countIdentity (R : E → Finset V) (K : SimpleGraph V) (hg : Guards R K) :
    domCount (liftGraph R K) = ∑ X : Finset V, 2 ^ (available R X).card := by
  rw [← partitionCount]
  unfold satCount domCount
  congr 1
  ext D
  simp only [mem_filter, dominationIff R K hg]

theorem degreeLeft (R : E → Finset V) (K : SimpleGraph V) (v : V) :
    (liftGraph R K).degree (.inl v) =
      K.degree v + (univ.filter (fun i ↦ v ∈ R i)).card := by
  have hc : (liftGraph R K).neighborFinset (.inl v) =
      (K.neighborFinset v).disjSum (univ.filter fun i ↦ v ∈ R i) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [liftGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hc,
    card_disjSum, SimpleGraph.card_neighborFinset_eq_degree]

theorem degreeRight (R : E → Finset V) (K : SimpleGraph V) (i : E) :
    (liftGraph R K).degree (.inr i) = (R i).card := by
  have hc : (liftGraph R K).neighborFinset (.inr i) =
      (R i).disjSum (∅ : Finset E) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [liftGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hc, card_disjSum, card_empty, add_zero]

end Domination
