import CostsMany

/-! A whole group with a common auxiliary neighbor can be bounded using
the two distinct sets of d incident clean witnesses at any two members. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

def independent (R : E → Finset V) (S : Finset V) := ∀ i, ¬ R i ⊆ S

theorem Skeleton.lone (h : Skeleton R G d f) {Z : Finset V} {v : V}
    (hv : v ∈ Z) (hs : ∀ w ∈ Z.erase v, Disjoint (link G w) (link G v)) :
    size (kept G Z) ≤ (1-p d)^(weight G d v)*size (kept G (Z.erase v)) := by
  have hf := flexKept G _ v hs
  have hl : kept G Z ⊆ given (kept G (Z.erase v)) (hit (link G v)) :=
    fun _ hb ↦ Upward.mem.mpr ⟨keptSubset G (erase_subset _ _) hb,hitKept hb v hv⟩
  apply (size_le hl).trans
  unfold weight
  split
  next ho =>
    obtain ⟨w,hw⟩ := ho
    have ht := hitUpper (h.erase hf)
    rw [h.card,h.terminal (show (base G).Adj v w from hw)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (premiumCost h.hd) (nonneg _))
  next => rw [pow_one]; exact h.single hf

theorem Skeleton.joined (h : Skeleton R G d f) {S : Finset V} (ind : independent R S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    {a : A} (ha : a ∈ link G x) (hb : a ∈ link G y) :
    insert a (main R f x) = link G x ∧ ¬ Stability.oldNeighbor G x := by
  have hsub : ({x,y} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have hm : a ∉ main R f x := fun H ↦ h.avoid hne (fun i he ↦ ind i (Subset.trans he hsub)) H hb
  refine ⟨h.oneMore ha hm,?_⟩
  rintro ⟨z,hz⟩
  exact hm (by rw [h.terminal (show (base G).Adj x z from hz)]; exact ha)

theorem Skeleton.together (h : Skeleton R G d f) {Z : Finset V} (ind : independent R Z)
    (S : Finset V) (a : A) (sub : S ⊆ Z)
    (all : ∀ v ∈ Z, v ∈ S ↔ a ∈ link G v) (count : 2 ≤ S.card) :
    size (kept G Z) ≤ (1-p d)^(score G d S)*size (kept G (Z \ S)) := by
  have group : ∀ v ∈ S, insert a (main R f v) = link G v ∧ ¬ Stability.oldNeighbor G v := by
    intro v hv
    have he : 0 < (S.erase v).card := by rw [card_erase_of_mem hv]; omega
    obtain ⟨u,hu⟩ := card_pos.mp he
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    exact h.joined ind (sub hv) (sub hu) hne.symm ((all _ (sub hv)).mp hv) ((all _ (sub hu)).mp hu)
  have wt : score G d S = S.card := by
    unfold score
    rw [sum_congr rfl (show ∀ v ∈ S, weight G d v = 1 from
      fun v hv ↦ if_neg (group v hv).2)]
    simp
  have hf : ∀ v ∈ S, flexible G (kept G (Z \ S)) (link G v) := by
    intro v hv
    apply flexKept
    intro u hu
    obtain ⟨hum,hun⟩ := mem_sdiff.mp hu
    have hne : v ≠ u := fun e ↦ hun (e ▸ hv)
    have hs : ({v,u} : Finset V) ⊆ Z :=
      insert_subset_iff.mpr ⟨sub hv,singleton_subset_iff.mpr hum⟩
    apply disjoint_left.mpr
    intro c hc hh
    rw [←(group _ hv).1] at hh
    rcases mem_insert.mp hh with e|hm
    · subst c; exact hun ((all _ hum).mpr hc)
    · exact h.avoid hne (fun i hi ↦ ind i (Subset.trans hi hs)) hm hc
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < S.card from count)
  have hs : ({x,y} : Finset V) ⊆ Z :=
    insert_subset_iff.mpr ⟨sub hx,singleton_subset_iff.mpr (sub hy)⟩
  have hdis : Disjoint (main R f x) (main R f y) :=
    disjoint_left.mpr fun _ hm ht ↦ h.avoid hne (fun i hi ↦ ind i (Subset.trans hi hs))
      hm (h.sub _ ht)
  have bb := (adjBudget G a S (fun v hv ↦ (mem_filter.mp ((all _ (sub hv)).mp hv)).2)).trans
    (h.cap _)
  rw [add_comm] at bb
  have hh := twoHits h.hd (h.card x) (h.card y) (still (h.erase (hf x hx)) a)
    (still (h.erase (hf y hy)) a) hdis
  let P := fun B ↦ ∀ v ∈ S, hit (link G v) B
  let F := kept G (Z \ S)
  have dropHit : ∀ B ∈ given F (no a), P B → ∀ v ∈ S, hit (main R f v) B := by
    intro B hB hp v hv
    obtain ⟨z,hz,hm⟩ := hp v hv
    rw [←(group _ hv).1] at hz
    exact ⟨z,(mem_insert.mp hz).resolve_left (fun e ↦ (Upward.mem.mp hB).2 (e ▸ hm)),hm⟩
  have hu : given (given F (no a)) P ⊆ given (given F (no a))
      (fun B ↦ hit (main R f x) B ∧ hit (main R f y) B) := by
    intro B hb
    obtain ⟨hm,hp⟩ := Upward.mem.mp hb
    exact Upward.mem.mpr ⟨hm,dropHit _ hm hp _ hx,dropHit _ hm hp _ hy⟩
  have hc := off (hf x hx) ((all _ (sub hx)).mp hx) (le_refl _)
  have he := offShared ((size_le hu).trans hh) hc (budgetRange h.hd S.card).1
    (sharedCost h.hd count bb)
  have hl : kept G Z ⊆ given F P := fun B hb ↦
    Upward.mem.mpr ⟨keptSubset G sdiff_subset hb,fun v hv ↦ hitKept hb v (sub hv)⟩
  rw [wt]
  unfold budget at he
  rw [sub_sub_cancel] at he
  exact (size_le hl).trans he

end Distortion
