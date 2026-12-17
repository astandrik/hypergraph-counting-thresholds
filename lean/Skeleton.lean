import Erasure

/-! The chosen clean coordinates are erasable. Every terminal has at most
one other contact, either a terminal or a residual auxiliary vertex. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

structure Skeleton (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (d : ℕ) (f : E → A) : Prop where
  hd : 3 ≤ d
  two : ∀ i, (R i).card = 2
  linear : Rigidity.linear R
  reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d
  cap : ∀ z, G.degree z ≤ d+1
  inj : Function.Injective f
  cleanRows : ∀ i, clean R G i (f i)

def main (R : E → Finset V) (f : E → A) (v : V) :=
  (univ.filter fun i ↦ v ∈ R i).image f

variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

theorem Skeleton.card (h : Skeleton R G d f) (v : V) : (main R f v).card = d := by
  unfold main
  rw [card_image_of_injective _ h.inj, h.reg]

theorem Skeleton.sub (h : Skeleton R G d f) (v : V) : main R f v ⊆ link G v := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨mem_univ _,((h.cleanRows i).1 v).mpr (mem_filter.mp hi).2⟩

theorem Skeleton.degree (h : Skeleton R G d f) (v : V) : (base G).degree v ≤ 1 := by
  have hc := h.cap (.inl v)
  have ht := card_le_card (h.sub v)
  rw [separateDegree] at hc
  rw [h.card] at ht
  omega

theorem Skeleton.terminal (h : Skeleton R G d f) {v w : V} (hv : (base G).Adj v w) :
    main R f v = link G v := by
  apply eq_of_subset_of_card_le (h.sub v)
  rw [h.card]
  exact Stability.linkedBudget (show Stability.terminalCap G d from fun _ ↦ h.cap _) ⟨w,hv⟩

theorem Skeleton.oneMore (h : Skeleton R G d f) {v : V} {a : A}
    (ha : a ∈ link G v) (he : a ∉ main R f v) : insert a (main R f v) = link G v := by
  apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,h.sub _⟩)
  rw [card_insert_of_notMem he,h.card]
  exact Stability.linkBudget (show Stability.terminalCap G d from fun _ ↦ h.cap _) v

theorem Skeleton.avoid (h : Skeleton R G d f) {u v : V} (huv : u ≠ v)
    (hs : ∀ i, ¬ R i ⊆ {u,v}) {a : A} (ha : a ∈ main R f u) : a ∉ link G v := by
  intro hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hx := (mem_filter.mp hi).2
  have hy := ((h.cleanRows i).1 v).mp (mem_filter.mp hv).2
  have sub : ({u,v} : Finset V) ⊆ R i := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  exact hs i (eq_of_subset_of_card_le sub (by rw [card_pair huv,h.two])).symm.subset

theorem Skeleton.erase (h : Skeleton R G d f) {v : V} {F : Family A}
    (hf : flexible G F (link G v)) : deletable F (main R f v) := by
  intro B hb a ha
  have he := hf B hb a (h.sub _ ha)
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have hn : adjAux G (f i) = ∅ := by
    ext b
    simp [adjAux,(h.cleanRows i).2 b]
  simpa [patch,hn] using he

omit [Fintype V] [Fintype A] in
theorem still {F : Family A} {T : Finset A} (h : deletable F T) (a : A) :
    deletable (given F (no a)) T := by
  intro B hb b hm
  obtain ⟨hB,ha⟩ := Upward.mem.mp hb
  exact Upward.mem.mpr ⟨h _ hB b hm, fun hx ↦ ha (mem_erase.mp hx).2⟩

theorem Skeleton.single (h : Skeleton R G d f) {v : V} {F : Family A}
    (hf : flexible G F (link G v)) :
    size (given F (hit (link G v))) ≤ (1-p d)*size F := by
  obtain ⟨_,_,hp,hl⟩ := bounds h.hd
  by_cases hs : link G v ⊆ main R f v
  · rw [Subset.antisymm hs (h.sub v)]
    have hm := hitUpper (h.erase hf)
    rw [h.card] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (Upward.nonneg _))
  obtain ⟨a,ha,he⟩ := Finset.not_subset.mp hs
  have hd : (adjAux G a).card ≤ d := by
    have hh := (adjBudget G a {v} (by
      intro x hx; have := mem_singleton.mp hx; subst x; exact (mem_filter.mp ha).2)).trans (h.cap _)
    rw [card_singleton] at hh
    omega
  have h1 := hitUpper (still (h.erase hf) a)
  rw [h.card] at h1
  have same : given (given F (no a)) (hit (link G v)) =
      given (given F (no a)) (hit (main R f v)) := by
    rw [←h.oneMore ha he]
    ext B
    simp only [Upward.mem,no,hit,exists_mem_insert]
    tauto
  rw [←same] at h1
  apply offShared h1 (off hf ha hd) hp.le
  rw [p,div_mul_cancel₀ _ (by positivity)]
  linarith

end Distortion
