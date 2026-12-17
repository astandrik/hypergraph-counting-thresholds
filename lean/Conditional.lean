import GraphCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An exact finite probability calculation over a common state space.
A trial consists of successive tests in one factor. The original distribution
is restored between factors, then updated by exactly one penalty. -/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace PrivateCNF.Conditioning

variable {Ω : Type*}
abbrev Trial (Ω : Type*) := List (Ω → Prop)
abbrev Clause (Ω : Type*) := Trial Ω × ℝ

def mass (w : Ω → ℝ) (s : Finset Ω) := ∑ x ∈ s, w x

def event (q : Trial Ω) (x : Ω) : Prop := ∀ t ∈ q, t x

def chain (w : Ω → ℝ) (s : Finset Ω) : Trial Ω → ℝ
  | [] => 1
  | t :: rest => mass w (s.filter t) / mass w s * chain w (s.filter t) rest

def add (w : Ω → ℝ) (e : Clause Ω) : Ω → ℝ :=
  fun x ↦ w x * (if event e.1 x then 1-e.2 else 1)

def applyAll (w : Ω → ℝ) : List (Clause Ω) → (Ω → ℝ)
  | [] => w
  | e :: es => applyAll (add w e) es

def ratio (w : Ω → ℝ) (s : Finset Ω) : List (Clause Ω) → ℝ
  | [] => 1
  | e :: es => (1-e.2 * chain w s e.1) * ratio (add w e) s es

theorem massPos (w : Ω → ℝ) (s : Finset Ω) (hw : ∀ x, 0 < w x) (hne : s.Nonempty) :
    0 < mass w s := by
  exact sum_pos (fun x _ ↦ hw x) hne

theorem full (w : Ω → ℝ) (s : Finset Ω) (q : Trial Ω)
    (hw : ∀ x, 0 < w x) (x : Ω) (hs : x ∈ s) (hq : event q x) :
    chain w s q = mass w (s.filter (event q)) / mass w s := by
  induction q generalizing s with
  | nil =>
    have hf : s.filter (event []) = s := by ext; simp [event]
    rw [hf, div_self (massPos w s hw ⟨x,hs⟩).ne', chain]
  | cons t ts ih =>
    have ht : t x := hq t (by simp)
    have hv : event ts x := fun q h ↦ hq q (by simp [h])
    have hm : x ∈ s.filter t := mem_filter.mpr ⟨hs,ht⟩
    have he : (s.filter t).filter (event ts) = s.filter (event (t::ts)) := by
      ext; simp [event, and_assoc]
    rw [chain, ih _ hm hv, he]
    have h0 := massPos w (s.filter t) hw ⟨x,hm⟩
    have h1 := massPos w s hw ⟨x,hs⟩
    field_simp

theorem massInsertion (w : Ω → ℝ) (s : Finset Ω) (e : Clause Ω) :
    mass (add w e) s = mass w s - e.2 * mass w (s.filter (event e.1)) := by
  unfold mass
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  unfold add
  by_cases h : event e.1 x
  · simp [h]
    ring
  · simp [h]

theorem afterPositive (w : Ω → ℝ) (e : Clause Ω) (hw : ∀ x, 0 < w x)
    (he : e.2 < 1) : ∀ x, 0 < add w e x := by
  intro x
  apply mul_pos (hw x)
  split_ifs <;> linarith

/-- The prefix system in a repeated factor matters. This identity holds for any
positive starting weights, including dependent variables. -/
theorem reinsert (s : Finset Ω) (w : Ω → ℝ) (rows : List (Clause Ω))
    (hw : ∀ x, 0 < w x) (h : ∀ e ∈ rows, e.2 < 1)
    (x : Ω) (hx : x ∈ s) (hrows : ∀ e ∈ rows, event e.1 x) :
    ratio w s rows = mass (applyAll w rows) s / mass w s := by
  induction rows generalizing w with
  | nil =>
    rw [applyAll, div_self (massPos w s hw ⟨x,hx⟩).ne', ratio]
  | cons e es ih =>
    have hp := afterPositive w e hw (h e (by simp))
    have hi := ih (add w e) hp (fun a ha ↦ h a (by simp [ha]))
      (fun a ha ↦ hrows a (by simp [ha]))
    have hm : 1-e.2*chain w s e.1 = mass (add w e) s / mass w s := by
      rw [full w s e.1 hw x hx (hrows e (by simp)), massInsertion]
      have h0 := massPos w s hw ⟨x,hx⟩
      field_simp
    rw [ratio, applyAll, hi,hm]
    have h1 := massPos w s hw ⟨x,hx⟩
    have h2 := massPos _ s hp ⟨x,hx⟩
    field_simp

end PrivateCNF.Conditioning
