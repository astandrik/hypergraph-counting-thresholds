import GraphCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The host graph. Every edge receives two distinct subdivision ports, one near
each endpoint, and corresponding ports in the two copies are joined. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination

namespace Host

abbrev Port (E : Type*) := E × Bool
abbrev Site (V E : Type*) := Bool × (V ⊕ Port E)

variable {V E : Type*}

/-- p = (e, false) is near the first endpoint and (e, true) near the second. -/
def adj (a : Port E → V) : Site V E → Site V E → Prop
  | (b,.inl v), (c,.inr p) => b = c ∧ v = a p
  | (b,.inr p), (c,.inl v) => b = c ∧ v = a p
  | (b,.inr p), (c,.inr q) =>
    (b = c ∧ p.1 = q.1 ∧ p.2 = !q.2) ∨ (b = !c ∧ p = q)
  | (_, .inl _), (_, .inl _) => False

/-- A left inverse supplies one distinct port per old vertex. -/
def mate (a : Port E → V) (pick : V → Port E) : Site V E → Site V E
  | (b, .inl v) => (b, .inr (pick v))
  | (b, .inr p) =>
    if pick (a p) = p then (b, .inl (a p)) else (!b, .inr p)

theorem perfect (a : Port E → V) (pick : V → Port E) (h : ∀ v, a (pick v) = v) :
    Function.Involutive (mate a pick) ∧
    (∀ z, mate a pick z ≠ z) ∧ (∀ z, adj a z (mate a pick z)) := by
  constructor
  · rintro ⟨b,v | p⟩
    · simp [mate, h]
    · by_cases hs : pick (a p) = p <;> simp [mate, hs]
  constructor
  · rintro ⟨b,v | p⟩
    · simp [mate]
    · by_cases hs : pick (a p) = p <;> simp [mate, hs]
  · rintro ⟨b,v | p⟩
    · simp [mate, adj, h]
    · by_cases hs : pick (a p) = p <;> simp [mate, adj, hs]

def crossed (x y : Bool) : ℕ := if x = y then 0 else 1

def pathScore (x i j y : Bool) := crossed x i + crossed i j + crossed j y

def copyScore (a : Port E → V) (g : Site V E → Bool) (b : Bool) (e : E) :=
  pathScore (g (b, .inl (a (e,false)))) (g (b,.inr (e,false)))
    (g (b,.inr (e,true))) (g (b,.inl (a (e,true))))

def linkScore (g : Site V E → Bool) (e : E) (b : Bool) :=
  crossed (g (false,.inr (e,b))) (g (true,.inr (e,b)))

def extend (a : Port E → V) (x : V → Bool) : Site V E → Bool
  | (false,.inl v) => x v
  | (true,.inl v) => !(x v)
  | (false,.inr p) => !(x (a p))
  | (true,.inr p) => x (a p)

variable [Fintype E]

def cut (a : Port E → V) (x : V → Bool) :=
  ∑ e : E, crossed (x (a (e,false))) (x (a (e,true)))

def liftedCut (a : Port E → V) (g : Site V E → Bool) :=
  ∑ e : E, (copyScore a g false e + copyScore a g true e +
    linkScore g e false + linkScore g e true)

theorem upper (a : Port E → V) (g : Site V E → Bool) :
    liftedCut a g ≤ cut a (fun v ↦ g (false,.inl v)) +
      cut a (fun v ↦ g (true,.inl v)) + 6 * Fintype.card E := by
  have hl : ∀ x y i j, pathScore x i j y ≤ crossed x y + 2 := by
    intro x y i j
    cases x <;> cases y <;> cases i <;> cases j <;> decide
  have ht : ∀ x y, crossed x y ≤ 1 := by
    intro x y
    cases x <;> cases y <;> decide
  have hu : 6 * Fintype.card E = ∑ _ : E, 6 := by simp [mul_comm]
  unfold liftedCut cut
  rw [hu, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  unfold copyScore linkScore
  dsimp only
  have hf := hl (g (false,.inl (a (e,false)))) (g (false,.inl (a (e,true))))
    (g (false,.inr (e,false))) (g (false,.inr (e,true)))
  have hh := hl (g (true,.inl (a (e,false)))) (g (true,.inl (a (e,true))))
    (g (true,.inr (e,false))) (g (true,.inr (e,true)))
  have hv := ht (g (false,.inr (e,false))) (g (true,.inr (e,false)))
  have hw := ht (g (false,.inr (e,true))) (g (true,.inr (e,true)))
  omega

theorem attain (a : Port E → V) (x : V → Bool) :
    liftedCut a (extend a x) = 2 * cut a x + 6 * Fintype.card E := by
  have hu : 6 * Fintype.card E = ∑ _ : E, 6 := by simp [mul_comm]
  unfold liftedCut cut
  rw [hu, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [copyScore, extend, linkScore]
  cases x (a (e,false)) <;> cases x (a (e,true)) <;> decide

/-- Exact new optimum given an optimal original coloring. -/
theorem optimum (a : Port E → V) (x : V → Bool)
    (best : ∀ y, cut a y ≤ cut a x) :
    liftedCut a (extend a x) = 2 * cut a x + 6 * Fintype.card E ∧
    ∀ g, liftedCut a g ≤ liftedCut a (extend a x) := by
  refine ⟨attain a x, fun g ↦ ?_⟩
  rw [attain, two_mul]
  exact (upper a g).trans (Nat.add_le_add_right (Nat.add_le_add (best _) (best _)) _)

end Host
end Domination
