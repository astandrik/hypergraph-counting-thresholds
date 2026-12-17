import Joint

/-! A direct greedy packing. If an old edge outside the input touches the
remaining exposed set, take both endpoints. Discard their two input
neighborhoods and their old partners before recursing. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

def ball (R : E → Finset V) (v : V) :=
  insert v ((univ.filter fun i ↦ v ∈ R i).biUnion (fun i ↦ (R i).erase v))

omit [Fintype V] in
theorem center (R : E → Finset V) (x : V) : x ∈ ball R x := mem_insert_self _ _

omit [Fintype V] in
theorem ballPair (R : E → Finset V) {i : E} {x : V} (hx : x ∈ R i) :
    R i ⊆ ball R x := by
  intro y hy
  by_cases hh : y=x
  · exact mem_insert.mpr (.inl hh)
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,
    mem_erase.mpr ⟨hh,hy⟩⟩)

theorem Skeleton.ballSize (h : Skeleton R G d f) (x : V) : (ball R x).card ≤ d+1 := by
  let L := univ.filter fun i ↦ x ∈ R i
  have he : L.card = d := h.reg x
  have hs : (L.biUnion fun i ↦ (R i).erase x).card ≤ d := by
    apply card_biUnion_le.trans
    have hb : ∀ i ∈ L, ((R i).erase x).card = 1 := by
      intro i hi
      rw [card_erase_of_mem (mem_filter.mp hi).2,h.two]
    rw [sum_congr rfl hb]
    simp [he]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right hs _)

def reach (G : SimpleGraph (V ⊕ A)) (X : Finset V) :=
  X ∪ X.biUnion (fun v ↦ (base G).neighborFinset v)

omit [Fintype A] in
theorem reachMem {X : Finset V} {v : V} :
    v ∈ reach G X ↔ v ∈ X ∨ ∃ u ∈ X, (base G).Adj u v := by
  simp [reach,SimpleGraph.mem_neighborFinset]

omit [Fintype A] in
theorem selfReach (G : SimpleGraph (V ⊕ A)) (X : Finset V) : X ⊆ reach G X :=
  fun _ hx ↦ reachMem.mpr (.inl hx)

omit [Fintype A] in
theorem reachMono (G : SimpleGraph (V ⊕ A)) {X Y : Finset V} (h : X ⊆ Y) :
    reach G X ⊆ reach G Y := by
  intro v hv
  apply reachMem.mpr
  rcases reachMem.mp hv with hm|⟨u,hu,he⟩
  · exact .inl (h hm)
  · exact .inr ⟨u,h hu,he⟩

omit [Fintype A] in
theorem separated (G : SimpleGraph (V ⊕ A)) (X Y : Finset V) :
    Disjoint (reach G (X \ reach G Y)) Y := by
  apply disjoint_left.mpr
  intro v hv hy
  rcases reachMem.mp hv with h|⟨w,hw,ha⟩
  · exact (mem_sdiff.mp h).2 (selfReach G Y hy)
  · exact (mem_sdiff.mp hw).2 (reachMem.mpr (.inr ⟨v,hy,ha.symm⟩))

theorem Skeleton.reachSize (h : Skeleton R G d f) (X : Finset V) :
    (reach G X).card ≤ 2*X.card := by
  have hh : (X.biUnion fun v ↦ (base G).neighborFinset v).card ≤ X.card := by
    apply card_biUnion_le.trans
    have hb : ∀ v ∈ X, ((base G).neighborFinset v).card ≤ 1 := by
      intro v _
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact h.degree v
    exact (sum_le_card_nsmul X _ 1 hb).trans (by simp)
  unfold reach
  exact (card_union_le _ _).trans (by omega)

theorem Skeleton.pairClosed (h : Skeleton R G d f) {x y : V} (he : (base G).Adj x y) :
    closed G {x,y} := by
  intro v hv u hu
  have hd := h.degree v
  rw [←SimpleGraph.card_neighborFinset_eq_degree] at hd
  have hh := card_le_one.mp hd u (((base G).mem_neighborFinset _ _).mpr hu)
  rw [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_insert.mpr (.inr (mem_singleton.mpr (hh _ (((base G).mem_neighborFinset _ _).mpr he))))
  · exact mem_insert.mpr (.inl (hh _ (((base G).mem_neighborFinset _ _).mpr he.symm)))

omit [Fintype V] [Fintype A] in
theorem pairScore (d : ℕ) {x y : V} (he : (base G).Adj x y) :
    score G d {x,y} = 2 * premium d := by
  have hx : Stability.oldNeighbor G x := ⟨y,he⟩
  have hy : Stability.oldNeighbor G y := ⟨x,he.symm⟩
  simp [score,weight,hx,hy,he.ne,two_mul]

end Distortion
