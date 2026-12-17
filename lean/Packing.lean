import Vicinity

/-! Selection of at most t omissions for an arbitrary auxiliary graph. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

def exposed (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (X : Finset V) :=
  ∀ x ∈ X, ∀ y, (base G).Adj x y → independent R {x,y}

omit [Fintype V] in
theorem addPair (R : E → Finset V) {x y : V} (hp : independent R {x,y})
    {Z : Finset V} (hi : independent R Z) (hd : Disjoint Z (ball R x ∪ ball R y)) :
    independent R ({x,y} ∪ Z) := by
  intro i hh
  by_cases h : R i ⊆ Z
  · exact hi _ h
  obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp h
  have hs : R i ⊆ ball R x ∪ ball R y := by
    have he := (mem_union.mp (hh hv)).resolve_right hn
    rw [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact fun _ ht ↦ mem_union_left _ (ballPair R hv ht)
    · exact fun _ ht ↦ mem_union_right _ (ballPair R hv ht)
  exact hp _ (fun u hu ↦ (mem_union.mp (hh hu)).resolve_right
    (fun hz ↦ disjoint_left.mp hd hz (hs hu)))

theorem Skeleton.pack (h : Skeleton R G d f) (t : ℕ) (ht : 2 ≤ t)
    (X : Finset V) (hi : independent R X) (he : exposed R G X) :
    ∃ Z ⊆ reach G X, Z.card ≤ t ∧ independent R Z ∧ closed G Z ∧
      min t X.card ≤ score G d Z := by
  induction t using Nat.strong_induction_on generalizing X with
  | h t ih =>
    by_cases hh : ∃ x ∈ X, Stability.oldNeighbor G x
    · obtain ⟨x,hx,y,hy⟩ := hh
      have edge : (base G).Adj x y := hy
      have hn := edge.ne
      have hp := he x hx y edge
      have sub : ({x,y} : Finset V) ⊆ reach G X := insert_subset_iff.mpr
        ⟨selfReach G X hx,singleton_subset_iff.mpr (reachMem.mpr (.inr ⟨x,hx,hy⟩))⟩
      have prem := plusOne d h.hd
      by_cases small : t < 4
      · refine ⟨{x,y},sub,by rwa [card_pair hn],hp,h.pairClosed edge,?_⟩
        rw [pairScore d edge]
        omega
      let Y := ball R x ∪ ball R y
      let W := X \ reach G Y
      have ww : W ⊆ X := sdiff_subset
      have limit : (reach G Y).card ≤ 2*premium d := by
        have h1 : Y.card ≤ premium d :=
          (card_union_le _ _).trans (by
            have := h.ballSize x
            have := h.ballSize y
            omega)
        exact (h.reachSize Y).trans (by omega)
      have hw : X.card ≤ W.card + 2*premium d := by
        have hu : X ⊆ W ∪ reach G Y := by
          intro a ha
          by_cases ho : a ∈ reach G Y
          · exact mem_union_right _ ho
          · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,ho⟩)
        exact (card_le_card hu).trans ((card_union_le _ _).trans (by omega))
      obtain ⟨Z,hz,hc,hi',hcl,hscore⟩ := ih (t-2) (by omega) (by omega) W
        (fun i hiw ↦ hi i (Subset.trans hiw ww)) (fun _ hW ↦ he _ (ww hW))
      have ds : Disjoint Z Y := Disjoint.mono_left hz (separated G X Y)
      have hd : Disjoint ({x,y} : Finset V) Z := by
        apply Disjoint.mono_left _ ds.symm
        exact insert_subset_iff.mpr ⟨mem_union_left _ (center R x),
          singleton_subset_iff.mpr (mem_union_right _ (center R y))⟩
      refine ⟨{x,y} ∪ Z,union_subset sub (Subset.trans hz (reachMono G ww)),?_,
        addPair R hp hi' ds,?_,?_⟩
      · rw [card_union_of_disjoint hd,card_pair hn]
        omega
      · intro v hv w he'
        rcases mem_union.mp hv with hm|hm
        · exact mem_union_left _ (h.pairClosed edge _ hm w he')
        · exact mem_union_right _ (hcl _ hm w he')
      · have ht : score G d ({x,y} ∪ Z) = score G d {x,y} + score G d Z := sum_union hd
        rw [ht,pairScore d edge]
        omega
    · push Not at hh
      obtain ⟨Z,hz,hc⟩ := exists_subset_card_eq (min_le_right t X.card)
      refine ⟨Z,Subset.trans hz (selfReach G X),by omega,
        fun i hiZ ↦ hi i (Subset.trans hiZ hz),?_,?_⟩
      · intro x hx y hy
        exact False.elim (hh x (hz hx) ⟨y,hy⟩)
      · have hw : ∀ z ∈ Z, weight G d z = 1 := fun z hv ↦ if_neg (hh z (hz hv))
        unfold score
        rw [sum_congr rfl hw]
        simp [hc]

theorem Skeleton.selection (h : Skeleton R G d f) (t : ℕ) (ht : 2 ≤ t) :
    ∃ Z, Z.card ≤ t ∧ independent R Z ∧ closed G Z ∧
      min t (Rigidity.defect R) ≤ score G d Z := by
  obtain ⟨X,hs,hc,hi⟩ := Rigidity.exposedSubset R (used R G) (Rigidity.matchNumber R)
    h.two h.usedMatching (Rigidity.matchUpper R)
  have he : exposed R G X := by
    intro x hx y hy i hu
    have heq := eq_of_subset_of_card_le hu (by rw [h.two]; exact card_le_two)
    have hm : i ∈ used R G := mem_filter.mpr ⟨mem_univ _,x,y,heq,hy⟩
    exact mem_compl.mp (hs hx) (mem_biUnion.mpr ⟨i,hm,by simp [heq]⟩)
  obtain ⟨Z,_,hz,hz',hh,hscore⟩ := h.pack t ht X hi he
  change X.card = Rigidity.defect R at hc
  rw [hc] at hscore
  exact ⟨Z,hz,hz',hh,hscore⟩

end Distortion
