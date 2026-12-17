import Incidence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Scaling and the exact parameters of the degree-thirteen transformation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination


variable {V E : Type*} [Fintype V] [Fintype E]

/-- Weight of the soft occupancy system at penalty 1/2. -/
def spin (R : E → Finset V) : ℝ :=
  ∑ X : Finset V, (1/2 : ℝ) ^ (univ.filter fun i ↦ R i ⊆ X).card

theorem scaleCNF (R : E → Finset V) :
    (satCount R : ℝ) = 2 ^ Fintype.card E * spin R := by
  unfold spin
  rw [partitionCount, Nat.cast_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro X _
  have hs : Fintype.card E =
      (univ.filter fun i ↦ R i ⊆ X).card + (available R X).card := by
    unfold available
    rw [card_filter_add_card_filter_not, card_univ]
  rw [hs, pow_add, one_div_pow]
  push_cast
  field_simp

theorem scaleDomination (R : E → Finset V) (K : SimpleGraph V) (hg : Guards R K) :
    (domCount (liftGraph R K) : ℝ) = 2 ^ Fintype.card E * spin R := by
  rw [← scaleCNF, countIdentity R K hg, partitionCount]

omit [Fintype E] in
theorem guardFromMatching (R : E → Finset V) (K : SimpleGraph V)
    (matchDegree : ∀ v, K.degree v = 1)
    (fromRows : ∀ v w, K.Adj v w → ∃ i, R i = {v,w}) : Guards R K := by
  intro v
  obtain ⟨w, hw⟩ := (K.degree_pos_iff_exists_adj v).mp (by rw [matchDegree]; decide)
  obtain ⟨i, hi⟩ := fromRows _ _ hw
  refine ⟨i, by simp [hi], ?_⟩
  intro u hu
  rw [hi, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr hw

theorem rowCount (R : E → Finset V)
    (two : ∀ i, (R i).card = 2)
    (regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = 12) :
    Fintype.card E = 6 * Fintype.card V := by
  have h : ∑ v : V, (univ.filter fun i ↦ v ∈ R i).card =
      ∑ i : E, (R i).card := by
    calc
      _ = ∑ v : V, ∑ i : E, if v ∈ R i then 1 else 0 := by simp
      _ = _ := by rw [sum_comm]; simp
  simp [two, regular] at h
  omega

/-- The supplied matching is part of the input. Edge indices may be parallel.
The output graph uses distinct new vertices and has no multiple edges. -/
theorem thirteen (R : E → Finset V) (K : SimpleGraph V)
    (two : ∀ i, (R i).card = 2)
    (regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = 12)
    (matchDegree : ∀ v, K.degree v = 1)
    (fromRows : ∀ v w, K.Adj v w → ∃ i, R i = {v,w}) :
    (domCount (liftGraph R K) : ℝ) = 2 ^ Fintype.card E * spin R ∧
    (∀ v, (liftGraph R K).degree (.inl v) = 13) ∧
    (∀ i, (liftGraph R K).degree (.inr i) = 2) ∧
    Fintype.card (V ⊕ E) = 7 * Fintype.card V := by
  refine ⟨scaleDomination _ _ (guardFromMatching R K matchDegree fromRows), ?_, ?_, ?_⟩
  · intro v
    rw [degreeLeft, regular, matchDegree]
  · intro i
    rw [degreeRight, two]
  · rw [Fintype.card_sum, rowCount _ two regular]
    omega

/-- Once singleton penalties are absorbed, no core variable participates in
more than eleven remaining nontrivial rows. -/
theorem removeSingletons (R : E → Finset V) (K : SimpleGraph V) (hg : Guards R K)
    (hd : ∀ v, (liftGraph R K).degree (.inl v) ≤ 12) (v : V) :
    (univ.filter fun i ↦ v ∈ R i ∧ 2 ≤ (R i).card).card ≤ 11 := by
  have hb := hd v
  rw [degreeLeft] at hb
  let all := univ.filter fun i ↦ v ∈ R i
  let big := univ.filter fun i ↦ v ∈ R i ∧ 2 ≤ (R i).card
  change K.degree v + all.card ≤ 12 at hb
  change big.card ≤ _
  have hs : big ⊆ all := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  by_cases hk : 0 < K.degree v
  · have h := card_le_card hs
    omega
  obtain ⟨i, hi, hR⟩ := hg v
  have he : R i = {v} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      exact (hR _ hw).resolve_right (fun ha ↦
        hk ((K.degree_pos_iff_exists_adj v).mpr ⟨w, ha⟩))
    · rintro rfl
      exact hi
  have hsmall : big.card < all.card := by
    apply card_lt_card
    refine ⟨hs, fun h ↦ ?_⟩
    have hi' := (mem_filter.mp (h (show i ∈ all from mem_filter.mpr ⟨mem_univ _,hi⟩))).2.2
    simp [he] at hi'
  omega

end Domination
