import Uncovered

/-! The sharp lower bound on worst relative error for radius two. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal Stability
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

theorem Skeleton.freeLoss (h : Skeleton R G d f) (S : Finset V)
    (hs : S.card ≤ 2) (hi : ∀ i, ¬ R i ⊆ S)
    (hu : ∀ v ∈ S, ∀ w, ¬ (base G).Adj v w) :
    size (fiber G S) ≤ (1-budget d S.card)*size (fiber G ∅) := by
  have hh : ∀ B ∈ fiber G S, ∀ v ∈ S, hit (link G v) B :=
    fun _ hb _ hv ↦ forcedHit hv (fun w hw ↦ False.elim (hu _ hv w hw)) hb
  unfold budget
  rw [sub_sub_cancel]
  obtain he|he|he : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [he,pow_zero,one_mul]
    exact size_le (inside G S)
  · rw [he,pow_one]
    obtain ⟨v,hv⟩ := card_eq_one.mp he
    have hs : fiber G S ⊆ given (fiber G ∅) (hit (link G v)) :=
      fun B hb ↦ Upward.mem.mpr ⟨inside G _ hb,hh B hb v (by simp [hv])⟩
    exact (size_le hs).trans (h.single (fullFlex G v))
  · rw [he]
    obtain ⟨u,v,hne,heq⟩ := card_eq_two.mp he
    have hs : fiber G S ⊆ given (fiber G ∅) (fun B ↦ hit (link G u) B ∧ hit (link G v) B) :=
      fun B hb ↦ Upward.mem.mpr ⟨inside G _ hb,hh B hb u (by simp [heq]),
        hh B hb v (by simp [heq])⟩
    exact (size_le hs).trans (h.pair hne (by rwa [←heq]))

theorem pairLower (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (d : ℕ) (δ : ℝ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (nonneg : 0 ≤ δ) (close : near R G δ) (hc : ∀ z, G.degree z ≤ d+1) :
    1-(1-(1/(2:ℝ)^d)/(1+2^d))^(min 2 (Rigidity.defect R)) ≤ δ := by
  change budget d (min 2 (Rigidity.defect R)) ≤ δ
  by_contra! bad
  obtain ⟨low,small⟩ := twoSmall hd (min_le_left 2 (Rigidity.defect R))
  obtain ⟨f,hf,hc'⟩ := recognized R G d δ hd two hl reg nonneg (bad.trans small)
    close (fun _ ↦ hc _)
  have h : Skeleton R G d f := ⟨hd,two,hl,reg,hc,hf,hc'⟩
  obtain ⟨S,hk,hi,hu⟩ := h.freeSet close (bad.trans low)
  have hs : S.card ≤ 2 := by rw [hk]; exact min_le_left _ _
  have hh := limit close hs hi (h.freeLoss S hs hi hu)
  rw [hk] at hh
  exact not_lt_of_ge hh bad

end Distortion
