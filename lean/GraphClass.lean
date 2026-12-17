import GraphCounts

/-! The neighborhood condition used on the algorithmic side and verified on hard
outputs. A graph on disjoint sets is completely determined by its core graph and rows
when the second part is independent. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination

variable {V E : Type*}

/-- Closed neighborhood containment, with explicit reflexivity at the center. -/
def below {W : Type*} (G : SimpleGraph W) (i v : W) : Prop :=
  ∀ w, w = i ∨ G.Adj i w → w = v ∨ G.Adj v w

/-- The right-hand vertices are independent and dominate the list of constraints. -/
def independentRows (G : SimpleGraph (V ⊕ E)) : Prop :=
  (∀ i j : E, ¬G.Adj (.inr i) (.inr j)) ∧
  ∀ v, ∃ i : E, below G (.inr i) v

theorem guardedIff (R : E → Finset V) (K : SimpleGraph V) :
    independentRows (liftGraph R K) ↔ Guards R K := by
  constructor
  · intro h v
    obtain ⟨i, hi⟩ := h.2 (.inl v)
    refine ⟨i, ?_, ?_⟩
    · rcases hi (.inr i) (Or.inl rfl) with h | h
      · contradiction
      · exact h
    · intro w hw
      rcases hi (.inl w) (Or.inr hw) with e | h
      · exact Or.inl (Sum.inl.inj e)
      · exact Or.inr h
  · intro g
    refine ⟨fun _ _ ↦ id, ?_⟩
    rintro (v | e)
    · obtain ⟨i, hi, hr⟩ := g v
      refine ⟨i, ?_⟩
      rintro (w | j) h
      · rcases h with h | h
        · contradiction
        · rcases hr w h with rfl | a
          · exact Or.inl rfl
          · exact Or.inr a
      · rcases h with h | h
        · rw [Sum.inr.inj h]
          exact Or.inr hi
        · exact False.elim h
    · exact ⟨e, fun _ h ↦ h⟩

def core (G : SimpleGraph (V ⊕ E)) : SimpleGraph V where
  Adj v w := G.Adj (.inl v) (.inl w)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ ↦ G.loopless.irrefl _⟩

variable [Fintype V] [Fintype E]

def rows (G : SimpleGraph (V ⊕ E)) (i : E) : Finset V :=
  univ.filter fun v ↦ G.Adj (.inr i) (.inl v)

omit [Fintype E] in
theorem reconstruct (G : SimpleGraph (V ⊕ E)) (h : independentRows G) :
    liftGraph (rows G) (core G) = G := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · change x ∈ rows G y ↔ G.Adj _ _
    simp only [rows, mem_filter, mem_univ, true_and]
    exact ⟨fun hh ↦ hh.symm, fun hh ↦ hh.symm⟩
  · change y ∈ rows G x ↔ G.Adj _ _
    simp [rows]
  · exact iff_of_false id (h.1 x y)

/-- Both conclusions hold together for every admissible partition of the input. -/
theorem easyGraph (G : SimpleGraph (V ⊕ E)) (h : independentRows G)
    (hd : ∀ u, G.degree u ≤ 12) :
    (domCount G : ℝ) = 2 ^ Fintype.card E * spin (rows G) ∧
    ∀ v, (univ.filter fun i ↦ v ∈ rows G i ∧ 2 ≤ (rows G i).card).card ≤ 11 := by
  have hr := reconstruct G h
  have hg := (guardedIff (rows G) (core G)).mp (by rwa [hr])
  constructor
  · have hw := scaleDomination _ _ hg
    rwa [hr] at hw
  · apply removeSingletons (rows G) (core G) hg
    intro v
    rw [hr]
    exact hd _

theorem hardGraph (R : E → Finset V) (K : SimpleGraph V)
    (two : ∀ i, (R i).card = 2)
    (regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = 12)
    (matchDegree : ∀ v, K.degree v = 1)
    (fromRows : ∀ v w, K.Adj v w → ∃ i, R i = {v,w}) :
    independentRows (liftGraph R K) ∧
    (domCount (liftGraph R K) : ℝ) = 2 ^ Fintype.card E * spin R ∧
    (∀ v, (liftGraph R K).degree (.inl v) = 13) ∧
    (∀ i, (liftGraph R K).degree (.inr i) = 2) ∧
    Fintype.card (V ⊕ E) = 7 * Fintype.card V :=
  ⟨(guardedIff R K).mpr (guardFromMatching R K matchDegree fromRows),
   thirteen R K two regular matchDegree fromRows⟩

end Domination
