import Survival

/-! All other incident input rows can demand distinct auxiliary contacts.
Those contacts never have a private terminal neighborhood. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Stability

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {δ : ℝ}

def others (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (i : E) (v : V) :=
  (link G v).filter fun a ↦ ∃ j, j ≠ i ∧ witness R G j a

omit [Fintype V] in
theorem smaller (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (i : E) (v : V) :
    others R G i v ⊆ link G v := filter_subset _ _

theorem Setup.disjoint (h : Setup R G d δ) (i : E) {a : A} (ha : witness R G i a)
    (v : V) : a ∉ others R G i v := by
  intro hm
  obtain ⟨j,hj,hw⟩ := (mem_filter.mp hm).2
  exact hj (separate R G h.two h.linear hw ha)

theorem Setup.many (h : Setup R G d δ) (i : E) (v : V) (hv : v ∈ R i)
    (hw : ∀ j, j ≠ i → v ∈ R j → ∃ a, witness R G j a) :
    d-1 ≤ (others R G i v).card := by
  let L := (univ.filter fun j ↦ v ∈ R j).erase i
  have hs : ∀ j : L, ∃ a, witness R G j a := by
    intro j
    obtain ⟨hne,hj⟩ := mem_erase.mp j.property
    exact hw _ hne (mem_filter.mp hj).2
  choose f hf using hs
  have inj : Function.Injective f := by
    intro j l e
    exact Subtype.ext (separate R G h.two h.linear (hf j) (by rw [e]; exact hf l))
  have sub : L.attach.image f ⊆ others R G i v := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨hne,hj⟩ := mem_erase.mp j.property
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hf j v).mpr (mem_filter.mp hj).2⟩,
      j.val,hne,hf j⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj,card_attach] at hc
  unfold L at hc
  have he : i ∈ (univ.filter fun j ↦ v ∈ R j) := mem_filter.mpr ⟨mem_univ _,hv⟩
  rwa [card_erase_of_mem he, h.regular] at hc

theorem Setup.reserve (h : Setup R G d δ) (i : E) (v : V) (hv : v ∈ R i)
    (no : ¬ outside G v (R i)) : d-1 ≤ (others R G i v).card := by
  apply h.many i v hv
  intro j hne hj
  obtain ⟨w,hn,hw⟩ := pairAt R h.two hj
  have ha : w ∉ R i := fun hm ↦ hn (h.linear i j hne v w hv hj hm (by simp [hw]))
  exact h.absence hw (fun he ↦ no ⟨w,ha,he⟩)

theorem Setup.notSole (h : Setup R G d δ) {j : E} {a : A} {v : V}
    (ha : witness R G j a) (hv : a ∈ link G v) : ∃ w, w ≠ v ∧ incidence G a w := by
  have hi := (ha v).mp (mem_filter.mp hv).2
  obtain ⟨w,hw,he⟩ := pairAt R h.two hi
  exact ⟨w,hw.symm,(ha w).mpr (by simp [he])⟩

theorem Setup.guaranteed (h : Setup R G d δ) (i : E) (v : V)
    (a : A) (ha : a ∈ others R G i v) : ∃ w, w ≠ v ∧ incidence G a w := by
  obtain ⟨hv,j,_,hw⟩ := mem_filter.mp ha
  exact h.notSole hw hv

omit [Fintype V] [Fintype E] in
theorem enough {v : V} {X : Finset V} {B T : Finset A} (h : T ⊆ link G v)
    (ht : hit T B) : cover G X v B := by
  obtain ⟨a,ha,hb⟩ := ht
  exact .inr ⟨a,hb,(mem_filter.mp (h ha)).2⟩

theorem Setup.alternative (h : Setup R G d δ) (i : E) (v : V) (hv : v ∈ R i)
    (hold : oldNeighbor G v) :
    ∃ e s : ℝ, ((e=0 ∧ s=3/4) ∨ (e=δ ∧ s=7/8)) ∧
      (1-e)*size (fiber G ∅) ≤ size (fiber G {v}) ∧
      ∀ F, allows F ∅ → lower F (cover G (R i) v) s := by
  by_cases ho : outside G v (R i)
  · exact ⟨δ,7/8,.inr ⟨rfl,rfl⟩,h.single v, fun F _ ↦
      weaker (certainty (F:=F) (P:=cover G (R i) v) (fun _ _ ↦ .inl ho))
        (by norm_num) (fun _ _ e ↦ e)⟩
  have hc := h.reserve i v hv ho
  have hs := smaller R G i v
  have hp := h.hd
  by_cases hu : 3 ≤ (link G v).card
  · refine ⟨δ,7/8,.inr ⟨rfl,rfl⟩,h.single v,?_⟩
    intro F hF
    exact weaker (hitMany hF hu (fun _ _ ↦ notMem_empty _))
      (by norm_num) (fun _ _ h ↦ enough (Subset.refl _) h)
  · have he := eq_of_subset_of_card_le hs (by omega)
    have hp' : withoutPrivate G v :=
      fun a ha ↦ h.guaranteed i v a (by rw [he]; exact ha)
    refine ⟨0,3/4,.inl ⟨rfl,rfl⟩,by rw [singleFree v hold hp']; simp,?_⟩
    intro F hF
    have hb : 2 ≤ (others R G i v).card := by omega
    exact weaker (hitMany hF hb (fun _ _ ↦ notMem_empty _))
      (by norm_num) (fun _ _ h ↦ enough hs h)

end Stability
