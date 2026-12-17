import Integrality

/-! Minimum number of additional vertices among extremizers. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

theorem freeBits (C : Finset (Finset A)) (L : Finset A)
    (forced : ∀ B ∈ C, L ⊆ B) :
    C.card ≤ 2 ^ (Fintype.card A - L.card) := by
  rw [←card_compl,←card_powerset]
  apply card_le_card_of_injOn (fun B ↦ B \ L)
  · intro B _
    exact mem_powerset.mpr (fun _ hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2)
  · intro B hB D hD he
    have := congrArg (fun S ↦ S ∪ L) he
    simpa only [sdiff_union_of_subset (forced B hB),sdiff_union_of_subset (forced D hD)] using this

theorem optimalSize (R : E → Finset V) (d : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2) (hl : linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (G : SimpleGraph (Site V E A)) (project : models R G)
    (cap : ∀ z, G.degree z ≤ d+1)
    (tight : ∀ T, Satisfies R T →
      ((extensions G univ).card:ℝ) ≤ charge R d * (extensions G T).card) :
    d*(defect R/2)+(d+1)*(defect R%2) ≤ Fintype.card A := by
  obtain ⟨hg,S,hk,ok,hmiss⟩ := independentMissing R G d (matchNumber R) hd two hl
    reg project cap (matchUpper R)
  change S.card = defect R at hk
  obtain ⟨cnt,contact,size,forced⟩ := guardData G d cap hg S hmiss
  let T := omitOld E S
  let L := need G S
  let r : A → ℕ := fun a ↦ (block G S a).card
  let x := 1/(2:ℝ)^d
  have pos : 0 < (extensions G T).card := card_pos.mpr ((project _).mpr ok)
  have upper := tight T ok
  unfold charge at upper
  have he : minimum x (defect R) * (extensions G T).card = (extensions G univ).card := by
    apply le_antisymm _ upper
    rw [←hk]
    exact loss G d hd cap hg S hmiss
  have dn := divisor d (defect R) _ _ hd he
  have heq : (∑ a ∈ L, r a) = defect R := cnt.trans hk
  have hx : x ≤ 1/4 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) hd)).trans (by norm_num)
  have hp := groupedBound G T L r d contact size forced
  have hloss : (∏ a ∈ L, (1+2^(r a)*x/2)) ≤ minimum x (∑ a ∈ L, r a) := by
    rw [heq]
    exact le_of_mul_le_mul_right (hp.trans upper) (by exact_mod_cast pos)
  have hlb := pairLimit L r (by unfold x; positivity) hx hloss
  rw [heq] at hlb
  have bitBound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd pos dn).trans (freeBits _ L forced))
  have hlc := L.card_le_univ
  have ht : d*(defect R/2)+(d+1)*(defect R%2) =
      exponent d (defect R) + defect R / 2 + defect R % 2 := by
    unfold exponent
    rw [show d = d-1+1 by omega]
    simp only [Nat.add_sub_cancel]
    ring
  omega

end Rigidity
