import Branches

/-! The two exceptional auxiliary rows can overlap arbitrarily. This
calculation includes failures of the endpoint rows even on single omissions. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Upward

variable {A : Type*} {d : ℕ}

theorem oneExtra (F : Family A) (P : Event A) (h : allows F ∅)
    (hd : 3 ≤ d) (a x : A) (hax : a ≠ x)
    (T U : Finset A) (hT : d-1 ≤ T.card) (hU : d-1 ≤ U.card)
    (ht : a ∉ T) (hu : a ∉ U)
    (works : ∀ B ∈ F, a ∈ B ∨ (x ∈ B ∧ hit T B ∧ hit U B) → P B) :
    lower F P (1/2+(alpha d)^2/4) := by
  have hn := enableNo h a
  have hp : lower (given F (yes a)) P 1 :=
    certainty (fun B hb ↦ works B (mem.mp hb).1 (.inl (mem.mp hb).2))
  have hboth := bothHits (restrict hn (risesYes x)) hd hT hU
    (by simpa using ht) (by simpa using hu)
  have h0 : lower (given F (no a)) P ((1/2)*(alpha d)^2) :=
    weaker (chain (pick hn (by simp [hax.symm] : x ∉ insert a ∅)) hboth (sq_nonneg _))
      le_rfl (fun B hb hv ↦ works B (mem.mp hb).1 (.inr hv))
  have hc : (1:ℝ)/2*(alpha d)^2 ≤ 1 := by
    obtain ⟨h1,h2⟩ := alphaRange hd
    nlinarith
  exact weaker (halves h a (notMem_empty _) P hp h0 hc) (by linarith) (fun _ _ e ↦ e)

theorem twoExtra (F : Family A) (P : Event A) (h : allows F ∅)
    (hd : 3 ≤ d) (a b x y : A) (hab : a ≠ b) (hax : a ≠ x) (hby : b ≠ y)
    (T U : Finset A) (hT : d-1 ≤ T.card) (hU : d-1 ≤ U.card)
    (ht : a ∉ T ∧ b ∉ T) (hu : a ∉ U ∧ b ∉ U)
    (works : ∀ B ∈ F, (a ∈ B ∨ x ∈ B) → (b ∈ B ∨ y ∈ B) →
      (a ∈ B ∨ b ∈ B ∨ (hit T B ∧ hit U B)) → P B) :
    lower F P ((1+cutoff d)/2) := by
  let Y := given F (yes a)
  let N := given F (no a)
  let Q := given N (yes b)
  let W := given N (no b)
  have hy := restrict h (risesYes a)
  have hn := enableNo h a
  have hq := restrict hn (risesYes b)
  have hw := enableNo hn b
  have h1 : lower Y P (if y=a then 1 else 3/4) := by
    split
    next he =>
      apply certainty
      intro B hb
      have ha : a ∈ B := (mem.mp hb).2
      exact works _ (mem.mp hb).1 (.inl ha) (.inr (he.symm ▸ ha)) (.inl ha)
    next =>
      apply weaker (oneOf hy (notMem_empty _) (notMem_empty _) hby) le_rfl
      intro B hb h'
      exact works _ (mem.mp hb).1 (.inl (mem.mp hb).2) h' (.inl (mem.mp hb).2)
  have h2 : lower Q P (if x=b then 1 else 1/2) := by
    have key : ∀ B ∈ Q, x ∈ B → P B := by
      intro B hb hx
      obtain ⟨hB,hb⟩ := mem.mp hb
      exact works _ (mem.mp hB).1 (.inr hx) (.inl hb) (.inr (.inl hb))
    split
    next he =>
      exact certainty (fun _ hb ↦ key _ hb (by rw [he]; exact (mem.mp hb).2))
    next => exact weaker (pick hq (by simp [hax.symm] : x ∉ insert a ∅)) le_rfl key
  have h3 : lower W P (if x=b ∨ y=a then 0 else (1/2)*(1/2)*(alpha d)^2) := by
    split
    next => exact trivialBound W P
    next hh =>
      obtain ⟨hxb,hya⟩ := not_or.mp hh
      have hs := pick hw (by simp [hax.symm,hxb] : x ∉ insert b (insert a ∅))
      have he := pick (restrict hw (risesYes x))
        (by simp [hby.symm,hya] : y ∉ insert b (insert a ∅))
      have ht' : ∀ t ∈ T, t ∉ insert b (insert a (∅ : Finset A)) := by
        intro t hmem
        simp only [mem_insert,notMem_empty,or_false]
        exact not_or.mpr ⟨fun e ↦ ht.2 (e ▸ hmem),fun e ↦ ht.1 (e ▸ hmem)⟩
      have hu' : ∀ t ∈ U, t ∉ insert b (insert a (∅ : Finset A)) := by
        intro t hmem
        simp only [mem_insert,notMem_empty,or_false]
        exact not_or.mpr ⟨fun e ↦ hu.2 (e ▸ hmem),fun e ↦ hu.1 (e ▸ hmem)⟩
      have hrest := bothHits (restrict (restrict hw (risesYes x)) (risesYes y))
        hd hT hU ht' hu'
      have hlast := chain he hrest (sq_nonneg _)
      have allHits := chain hs hlast (by positivity)
      apply weaker allHits (by linarith)
      intro B hb hB
      exact works _ (mem.mp (mem.mp hb).1).1 (.inr hB.1) (.inr hB.2.1)
        (.inr (.inr hB.2.2))
  obtain ⟨hal,hau⟩ := alphaRange hd
  have bound : (alpha d)^2 ≤ 1 := by nlinarith
  have nh : b ∉ insert a (∅ : Finset A) := by simp [hab.symm]
  have off := halves hn b nh P h2 h3 (by split_ifs <;> linarith)
  have both := halves h a (notMem_empty _) P h1 off (by split_ifs <;> linarith)
  apply weaker both _ (fun _ _ e ↦ e)
  unfold cutoff
  by_cases hxb : x=b <;> by_cases hya : y=a <;> simp [hxb,hya] <;> linarith

end Upward
