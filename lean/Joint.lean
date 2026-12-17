import Groups

/-! The terminal partners of omitted vertices count more, since all of a
matched vertex's remaining neighbors are incident labels. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

theorem Skeleton.multiply (h : Skeleton R G d f) (Z : Finset V) (ind : independent R Z) :
    size (kept G Z) ≤ (1-p d)^(score G d Z) * size (fiber G ∅) := by
  have hp : 0 ≤ 1-p d := by
    obtain ⟨_,h1,h2,h3⟩ := bounds h.hd
    linarith
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases he : Z = ∅
    · subst Z
      have hsub : kept G ∅ ⊆ fiber G ∅ := fun _ h ↦ (Upward.mem.mp h).1
      simpa [score] using size_le hsub
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    by_cases lone : ∀ w ∈ Z.erase x, Disjoint (link G w) (link G x)
    · have ss := erase_ssubset hx
      have hh := ih _ ss (fun i hi ↦ ind i (Subset.trans hi ss.1))
      have hw : score G d Z = weight G d x + score G d (Z.erase x) := by
        unfold score
        rw [add_comm,sum_erase_add _ _ hx]
      rw [hw,pow_add,mul_assoc]
      exact (h.lone hx lone).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    push Not at lone
    obtain ⟨y,hy,hn⟩ := lone
    obtain ⟨hxy,hy⟩ := mem_erase.mp hy
    obtain ⟨a,hya,hxa⟩ := Finset.not_disjoint_iff.mp hn
    let S := Z.filter (fun v ↦ a ∈ link G v)
    have hs : S ⊆ Z := filter_subset _ _
    have hh : ∀ v ∈ Z, v ∈ S ↔ a ∈ link G v :=
      fun _ hv ↦ ⟨fun hb ↦ (mem_filter.mp hb).2,fun ha ↦ mem_filter.mpr ⟨hv,ha⟩⟩
    have hm := (hh x hx).mpr hxa
    have hc : 2 ≤ S.card := one_lt_card.mpr ⟨y,(hh y hy).mpr hya,x,hm,hxy⟩
    have ss := sdiff_ssubset hs ⟨x,hm⟩
    have hle := ih _ ss (fun i hi ↦ ind i (Subset.trans hi ss.1))
    have hw : score G d Z = score G d S + score G d (Z \ S) := by
      unfold score
      rw [add_comm,sum_sdiff hs]
    rw [hw,pow_add,mul_assoc]
    exact (h.together ind S a hs hh hc).trans (mul_le_mul_of_nonneg_left hle (by positivity))

def closed (G : SimpleGraph (V ⊕ A)) (Z : Finset V) :=
  ∀ v ∈ Z, ∀ w, (base G).Adj v w → w ∈ Z

theorem Skeleton.joint (h : Skeleton R G d f) (Z : Finset V) (ind : independent R Z)
    (hc : closed G Z) :
    size (fiber G Z) ≤ (1-p d)^(score G d Z) * size (fiber G ∅) := by
  have hs : fiber G Z ⊆ kept G Z := fun B hb ↦
    Upward.mem.mpr ⟨inside G _ hb,fun v hv ↦ forcedHit hv (hc _ hv) hb⟩
  exact (size_le hs).trans (h.multiply Z ind)

end Distortion
