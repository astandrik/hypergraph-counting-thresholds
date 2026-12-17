import Misses

/-! An erasure operation at the full terminal assignment. Earlier required
rows can be arbitrary hits provided that the erased coordinate is outside. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion
variable {V A : Type*} [Fintype V] [Fintype A]

def adjAux (G : SimpleGraph (V ⊕ A)) (a : A) :=
  univ.filter (fun b ↦ G.Adj (.inr a) (.inr b))

def patch (G : SimpleGraph (V ⊕ A)) (a : A) (B : Finset A) := B.erase a ∪ adjAux G a

def flexible (G : SimpleGraph (V ⊕ A)) (F : Family A) (L : Finset A) :=
  ∀ B ∈ F, ∀ a ∈ L, patch G a B ∈ F

theorem fullFlex (G : SimpleGraph (V ⊕ A)) (v : V) :
    flexible G (fiber G ∅) (link G v) := by
  intro B hb a ha
  have hv := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (x|b)
  · exact .inl (inl_mem_disjSum.mpr (by simp))
  by_cases he : b=a
  · subst b
    exact .inr ⟨.inl v,inl_mem_disjSum.mpr (by simp),hv⟩
  rcases (mem_filter.mp hb).2 (.inr b) with hh | ⟨w|c,hm,h⟩
  · exact .inl (inr_mem_disjSum.mpr (mem_union_left _
      (mem_erase.mpr ⟨he,inr_mem_disjSum.mp hh⟩)))
  · exact .inr ⟨.inl w,inl_mem_disjSum.mpr (by simp),h⟩
  · by_cases hc : c = a
    · subst c
      exact .inl (inr_mem_disjSum.mpr (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,h.symm⟩)))
    · exact .inr ⟨.inr c,inr_mem_disjSum.mpr (mem_union_left _
        (mem_erase.mpr ⟨hc,inr_mem_disjSum.mp hm⟩)),h⟩

omit [Fintype V] in
theorem afterHit {G : SimpleGraph (V ⊕ A)} {F : Family A} {T U : Finset A}
    (h : flexible G F U) (hd : Disjoint T U) :
    flexible G (given F (hit T)) U := by
  intro B hb a ha
  obtain ⟨hm,b,ht,hb⟩ := Upward.mem.mp hb
  exact Upward.mem.mpr ⟨h _ hm _ ha,b,ht,mem_union_left _
    (mem_erase.mpr ⟨fun e ↦ disjoint_left.mp hd ht (e.symm ▸ ha),hb⟩)⟩

omit [Fintype V] in
theorem off {G : SimpleGraph (V ⊕ A)} {F : Family A} {T : Finset A} {a : A}
    (h : flexible G F T) (ha : a ∈ T) {m : ℕ} (hc : (adjAux G a).card ≤ m) :
    size F ≤ (1+(2:ℝ)^m)*size (given F (no a)) := by
  let f := fun B ↦ (patch G a B,B ∩ adjAux G a)
  have hn : (given F (yes a)).card ≤ ((given F (no a)) ×ˢ (adjAux G a).powerset).card := by
    apply card_le_card_of_injOn f
    · intro B hb
      have hm := (Upward.mem.mp hb).1
      exact mem_product.mpr ⟨Upward.mem.mpr ⟨h _ hm _ ha,by simp [no,f,patch,adjAux]⟩,
        mem_powerset.mpr inter_subset_right⟩
    · intro B hb C hc he
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      change patch G a B = patch G a C at he1
      change B ∩ adjAux G a = C ∩ adjAux G a at he2
      ext x
      by_cases hh : x=a
      · subst x
        exact iff_of_true (Upward.mem.mp hb).2 (Upward.mem.mp hc).2
      by_cases hm : x ∈ adjAux G a
      · simpa [hm] using Finset.ext_iff.mp he2 x
      · simpa [patch,hh,hm] using Finset.ext_iff.mp he1 x
  rw [card_product,card_powerset] at hn
  have hm : (given F (yes a)).card ≤ (given F (no a)).card * 2 ^ m :=
    hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hc))
  have hl : size (given F (yes a)) ≤ size (given F (no a)) * 2 ^ m := by
    unfold size; exact_mod_cast hm
  linarith [splitSize F a]

theorem adjBudget (G : SimpleGraph (V ⊕ A)) (a : A) (T : Finset V)
    (h : ∀ v ∈ T, incidence G a v) : T.card + (adjAux G a).card ≤ G.degree (.inr a) := by
  have hs : T.disjSum (adjAux G a) ⊆ G.neighborFinset (.inr a) := by
    rintro (v|b) hh
    · exact (G.mem_neighborFinset _ _).mpr (h _ (inl_mem_disjSum.mp hh))
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (inr_mem_disjSum.mp hh)).2
  simpa using card_le_card hs

omit [Fintype V] [Fintype A] in
theorem offShared {F : Family A} {a : A} {P : Event A} {r b δ : ℝ}
    (partialHit : size (given (given F (no a)) P) ≤ r * size (given F (no a)))
    (cost : size F ≤ b * size (given F (no a))) (hs : 0 ≤ δ) (hb : δ * b ≤ 1-r) :
    size (given F P) ≤ (1-δ) * size F := by
  have hE : given (given F (no a)) P = given (given F P) (no a) := by
    ext B; simp only [given,mem_filter]; tauto
  have hl : size (given (given F P) (yes a)) ≤ size (given F (yes a)) := by
    apply size_le
    intro B hB
    exact Upward.mem.mpr ⟨(Upward.mem.mp (Upward.mem.mp hB).1).1,(Upward.mem.mp hB).2⟩
  rw [hE] at partialHit
  have term := mul_le_mul_of_nonneg_left cost hs
  have term' := mul_le_mul_of_nonneg_right hb (nonneg (given F (no a)))
  linarith [splitSize F a,splitSize (given F P) a]

end Distortion
