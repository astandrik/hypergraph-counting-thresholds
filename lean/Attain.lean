import Stars

/-! Count all fibers of the attaining graph by injections in both directions.
The proof never assumes multiplicative independence of a realizing graph. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E : Type*} {I : Type} [Fintype I]

def code (d : ℕ) (P : I → Finset V) (B : Finset (Aux d P)) (i : I) :
    Option (Finset (Fin (leaves d P i))) :=
  if Sum.inl i ∈ B then some (univ.filter fun j ↦ Sum.inr ⟨i,j⟩ ∈ B) else none

theorem forcedLeaf (R : E → Finset V) (M : Finset E) (d : ℕ) (P : I → Finset V)
    {T : Finset (V ⊕ E)} {B : Finset (Aux d P)} (hb : B ∈ extensions (stars R M d P) T)
    (i : I) (j : Fin (leaves d P i)) (h : Sum.inl i ∉ B) : Sum.inr ⟨i,j⟩ ∈ B := by
  rcases (mem_filter.mp hb).2 (.inr (.inr ⟨i,j⟩)) with hw|⟨v|(l|a),hv,ha⟩
  · exact inr_mem_disjSum.mp hw
  · exact False.elim (notMem_empty v ha)
  · have he : l=i := mem_singleton.mp ha
    apply False.elim
    apply h
    rw [←he]
    exact inr_mem_disjSum.mp hv
  · exact False.elim ha

theorem codeInj (R : E → Finset V) (M : Finset E) (d : ℕ) (P : I → Finset V)
    (T : Finset (V ⊕ E)) :
    Set.InjOn (code d P) (extensions (stars R M d P) T : Set (Finset (Aux d P))) := by
  intro B hb C hc h
  have center : ∀ i : I, Sum.inl i ∈ B ↔ Sum.inl i ∈ C := by
    intro i
    have hh := congrArg Option.isSome (congrFun h i)
    by_cases h1 : Sum.inl i ∈ B <;> by_cases h2 : Sum.inl i ∈ C <;>
      simp [code,h1,h2] at hh ⊢
  ext x
  rcases x with i|⟨i,j⟩
  · exact center i
  by_cases h1 : Sum.inl i ∈ B
  · have h2 := (center i).mp h1
    have hh := congrFun h i
    simp only [code,if_pos h1, if_pos h2, Option.some.injEq] at hh
    simpa using Finset.ext_iff.mp hh j
  · have h2 := mt (center i).mpr h1
    exact iff_of_true (forcedLeaf R M d P hb i j h1) (forcedLeaf R M d P hc i j h2)

theorem upperCount (R : E → Finset V) (M : Finset E) (d : ℕ) (P : I → Finset V)
    (T : Finset (V ⊕ E)) :
    (extensions (stars R M d P) T).card ≤ ∏ i, (2 ^ leaves d P i + 1) := by
  have h := card_le_card_of_injOn (code d P) (fun _ _ ↦ mem_univ _) (codeInj R M d P T)
  simpa only [card_univ,Fintype.card_pi,Fintype.card_option,Fintype.card_finset,
    Fintype.card_fin] using h

theorem lowerCount [Fintype V] (R : E → Finset V) (M : Finset E) (d : ℕ)
    (P : I → Finset V) (hp : partitions P (freeSet R M))
    (T : Finset (V ⊕ E)) (ok : Satisfies R T) :
    (∏ i, 2 ^ leaves d P i) ≤ (extensions (stars R M d P) T).card := by
  have h : (univ : Finset (Finset (Leaf d P))).card ≤ (extensions (stars R M d P) T).card := by
    apply card_le_card_of_injOn (fun B ↦ univ.disjSum B)
    · exact fun B _ ↦ allCenters R M d P hp ok B
    · intro B _ C _ he
      simpa using congrArg Finset.toRight he
  simpa only [card_univ,Fintype.card_finset,Leaf,Fintype.card_sigma,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] using h

theorem ratioStars [Fintype V] (R : E → Finset V) (M : Finset E) (d : ℕ)
    (P : I → Finset V) (hp : partitions P (freeSet R M))
    (S T : Finset (V ⊕ E)) (ok : Satisfies R T) :
    ((extensions (stars R M d P) S).card:ℝ) ≤
      (∏ i, (1 + 1 / (2:ℝ) ^ leaves d P i)) * (extensions (stars R M d P) T).card := by
  have hs : ((extensions (stars R M d P) S).card:ℝ) ≤
      ∏ i, ((2:ℝ) ^ leaves d P i + 1) := by exact_mod_cast upperCount R M d P S
  have ht : (∏ i, (2:ℝ) ^ leaves d P i) ≤ (extensions (stars R M d P) T).card := by
    exact_mod_cast lowerCount R M d P hp T ok
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht
    (Finset.prod_nonneg (fun _ _ ↦ by positivity))))
  rw [← prod_mul_distrib]
  apply le_of_eq
  exact prod_congr rfl (fun _ _ ↦ by field_simp)

end Rigidity
