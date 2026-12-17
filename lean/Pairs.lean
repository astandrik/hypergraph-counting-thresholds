import Deficiency
import Mathlib.Data.Fintype.BigOperators

/-! Partition any exposed set into groups of size two and possibly one singleton.
We track the product at the same time, including the empty case. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Rigidity

variable {V : Type*} {I : Type}

def partitions (P : I → Finset V) (T : Finset V) : Prop :=
  (∀ v, v ∈ T ↔ ∃ i, v ∈ P i) ∧ (∀ i j v, v ∈ P i → v ∈ P j → i = j) ∧
  (∀ i, 1 ≤ (P i).card ∧ (P i).card ≤ 2)

def leaves (d : ℕ) (P : I → Finset V) (i : I) := d+1-(P i).card

theorem splitPairs (d : ℕ) (hd : 2 ≤ d) (T : Finset V) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Finset V), partitions P T ∧
      (∏ i, (1 + 1 / (2:ℝ) ^ leaves d P i)) = minimum (1 / (2:ℝ)^d) T.card ∧
      Fintype.card I + (∑ i, leaves d P i) = d*(T.card/2)+(d+1)*(T.card%2) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.card = 0
    · have ht := card_eq_zero.mp he
      subst T
      refine ⟨Empty,inferInstance,fun _ ↦ ∅,?_,?_⟩
      · simp [partitions]
      · simp [minimum]
    by_cases hs : T.card = 1
    · refine ⟨Unit,inferInstance,fun _ ↦ T,?_,?_⟩
      · simp [partitions,hs]
      · norm_num [Fintype.prod_unique,minimum,leaves,hs]
        omega
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    obtain ⟨J,u,Q,hq,hr,hsize⟩ := ih _ (sdiff_ssubset hb (card_pos.mp (by omega)))
    let P : Option J → Finset V := fun i ↦ Option.elim i B Q
    refine ⟨Option J, inferInstance, P, ?_, ?_, ?_⟩
    · have hin : ∀ i v, v ∈ Q i → v ∈ T ∧ v ∉ B :=
        fun i v h ↦ mem_sdiff.mp ((hq.1 v).mpr ⟨i,h⟩)
      refine ⟨?_,?_,?_⟩
      · intro v
        constructor
        · intro hv
          by_cases h : v ∈ B
          · exact ⟨none,h⟩
          · obtain ⟨i,hi⟩ := (hq.1 v).mp (mem_sdiff.mpr ⟨hv,h⟩)
            exact ⟨some i,hi⟩
        · rintro ⟨_|i,hi⟩
          · exact hb hi
          · exact (hin _ _ hi).1
      · rintro (_|i) (_|j) v hi hj
        · rfl
        · exact False.elim ((hin j v hj).2 hi)
        · exact False.elim ((hin i v hi).2 hj)
        · exact congrArg some (hq.2.1 i j v hi hj)
      · rintro (_|i)
        · change 1 ≤ B.card ∧ B.card ≤ 2
          omega
        · exact hq.2.2 i
    · rw [Fintype.prod_option]
      change (1 + 1 / (2:ℝ) ^ (d+1-B.card)) *
        (∏ i, (1 + 1 / (2:ℝ) ^ leaves d Q i)) = _
      have heq := card_sdiff_add_card_eq_card hb
      rw [hc] at heq
      rw [hr,←heq,minTwo,hc]
      have hp : (2:ℝ)^d = 2^(d+1-2) * 2 := by
        rw [←pow_succ]
        congr 1
        omega
      rw [hp]
      field_simp
    · rw [Fintype.card_option,Fintype.sum_option]
      change Fintype.card J + 1 + (d+1-B.card + ∑ i, leaves d Q i) = _
      have heq := card_sdiff_add_card_eq_card hb
      rw [hc] at heq
      rw [←heq, Nat.add_div_right _ (by decide : 0 < 2), Nat.add_mod_right,hc,mul_add]
      omega

end Rigidity
