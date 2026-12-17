import Overlap

/-! Real inequalities are expressed without division by the size of a fiber. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward
namespace Stability

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
open Terminal

def during (G : SimpleGraph (V ⊕ A)) (X : Finset V) : Event A := fun B ↦ B ∈ fiber G X

def withoutPrivate (G : SimpleGraph (V ⊕ A)) (v : V) :=
  ∀ a ∈ link G v, ∃ w, w ≠ v ∧ incidence G a w

def oldNeighbor (G : SimpleGraph (V ⊕ A)) (v : V) :=
  ∃ w : V, G.Adj (.inl v) (.inl w)

def outside (G : SimpleGraph (V ⊕ A)) (v : V) (S : Finset V) :=
  ∃ w ∉ S, G.Adj (.inl v) (.inl w)

def near (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (δ : ℝ) : Prop :=
  ∀ X : Finset V, X.card ≤ 2 →
    |2^(active R X).card * size (fiber G X) - size (fiber G ∅)| ≤ δ * size (fiber G ∅)

structure Setup (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (d : ℕ) (δ : ℝ) : Prop where
  hd : 3 ≤ d
  two : ∀ i, (R i).card = 2
  linear : Rigidity.linear R
  regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d
  nonneg : 0 ≤ δ
  small : δ < cutoff d
  close : near R G δ

variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {δ : ℝ}

theorem Setup.tiny (h : Setup R G d δ) : δ < 1/8 := h.small.trans_le (cutoffRange h.hd).2

theorem Setup.single (h : Setup R G d δ) (v : V) :
    (1-δ)*size (fiber G ∅) ≤ size (fiber G {v}) := by
  have hn : active R {v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hc := card_le_card (mem_filter.mp hi).2
    rw [h.two,card_singleton] at hc
    omega
  have hh := (abs_le.mp (h.close {v} (by simp))).1
  rw [hn,card_empty,pow_zero,one_mul] at hh
  linarith

theorem Setup.pair (h : Setup R G d δ) (i : E) :
    size (fiber G (R i)) ≤ ((1+δ)/2)*size (fiber G ∅) := by
  have hn : active R (R i) = {i} := by
    ext j
    simp only [active,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨different R h.two h.linear,fun e ↦ e ▸ Subset.refl _⟩
  have hh := (abs_le.mp (h.close (R i) (h.two i).le)).2
  rw [hn,card_singleton,pow_one] at hh
  linarith

theorem singleFree (v : V) (ho : oldNeighbor G v) (hs : withoutPrivate G v) :
    fiber G {v} = fiber G ∅ := by
  apply Subset.antisymm (inside G _)
  intro B hb
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (w|a)
  · by_cases he : w=v
    · subst w
      obtain ⟨x,hx⟩ := ho
      have hn : v ≠ x := fun e ↦ hx.ne (by rw [e])
      exact .inr ⟨.inl x,inl_mem_disjSum.mpr (by simp [hn.symm]),hx⟩
    · exact .inl (inl_mem_disjSum.mpr (by simp [he]))
  · rcases (mem_filter.mp hb).2 (.inr a) with hi|⟨w|b,hm,ha⟩
    · exact .inl (inr_mem_disjSum.mpr (inr_mem_disjSum.mp hi))
    · by_cases he : w=v
      · subst w
        obtain ⟨x,hx,hh⟩ := hs a (mem_filter.mpr ⟨mem_univ _,ha⟩)
        exact .inr ⟨.inl x,inl_mem_disjSum.mpr (by simp [hx]),hh⟩
      · exact .inr ⟨.inl w,inl_mem_disjSum.mpr (by simp [he]),ha⟩
    · exact .inr ⟨.inr b,inr_mem_disjSum.mpr (inr_mem_disjSum.mp hm),ha⟩

def both (G : SimpleGraph (V ⊕ A)) (x y : V) := fiber G {x} ∩ fiber G {y}

theorem bothUp (G : SimpleGraph (V ⊕ A)) (x y : V) : allows (both G x y) ∅ := by
  apply free
  intro B C hb hs
  obtain ⟨hx,hy⟩ := mem_inter.mp hb
  exact mem_inter.mpr ⟨fiberUp G _ _ _ hx hs,fiberUp G _ _ _ hy hs⟩

theorem bothMass {x y : V} {p q : ℝ}
    (hx : (1-p)*size (fiber G ∅) ≤ size (fiber G {x}))
    (hy : (1-q)*size (fiber G ∅) ≤ size (fiber G {y})) :
    (1-p-q)*size (fiber G ∅) ≤ size (both G x y) := by
  have ht : size (fiber G {x} ∪ fiber G {y}) ≤ size (fiber G ∅) :=
    size_le (union_subset (inside G _) (inside G _))
  have he : size (fiber G {x} ∪ fiber G {y}) + size (both G x y) =
      size (fiber G {x}) + size (fiber G {y}) := by
    unfold size both
    exact_mod_cast card_union_add_card_inter (fiber G {x}) (fiber G {y})
  linarith

theorem Setup.compare (h : Setup R G d δ) {F : Family A} {u v : ℝ} {i : E}
    (mass : u*size (fiber G ∅) ≤ size F)
    (surv : lower F (during G (R i)) v) (hv : 0 ≤ v)
    (gap : (1+δ)/2 < u*v) : False := by
  have hh : given F (during G (R i)) ⊆ fiber G (R i) := fun _ h ↦ (Upward.mem.mp h).2
  have hp : 0 < size (fiber G ∅) := by unfold size; exact_mod_cast fullPos G
  have ht := (mul_le_mul_of_nonneg_left mass hv).trans
    (surv.trans ((size_le hh).trans (h.pair i)))
  rw [←mul_assoc,mul_comm v u] at ht
  exact (not_lt_of_ge ht) (mul_lt_mul_of_pos_right gap hp)

end Stability
