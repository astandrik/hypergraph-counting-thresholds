import Observations

/-! Reduce feasibility after two omissions to the rows whose terminal
part is precisely the pair and the two endpoint rows. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Stability

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

omit [Fintype E] in
theorem remains (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2)
    (i : E) {B : Finset A} (hb : B ∈ fiber G ∅)
    (sing : ∀ v ∈ R i, B ∈ fiber G {v} ∨ withoutPrivate G v)
    (oldOk : ∀ v ∈ R i, cover G (R i) v B)
    (auxOk : ∀ a, witness R G i a → a ∈ B ∨ ∃ b ∈ B, G.Adj (.inr a) (.inr b)) :
    B ∈ fiber G (R i) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (v|a)
  · by_cases h : v ∈ R i
    · rcases oldOk v h with ⟨w,hw,ha⟩|⟨b,hb,ha⟩
      · exact .inr ⟨.inl w,inl_mem_disjSum.mpr (mem_compl.mpr hw),ha⟩
      · exact .inr ⟨.inr b,inr_mem_disjSum.mpr hb,ha.symm⟩
    · exact .inl (inl_mem_disjSum.mpr (mem_compl.mpr h))
  · by_cases h : a ∈ B ∨ ∃ b ∈ B, G.Adj (.inr a) (.inr b)
    · rcases h with h|⟨b,hb,ha⟩
      · exact .inl (inr_mem_disjSum.mpr h)
      · exact .inr ⟨.inr b,inr_mem_disjSum.mpr hb,ha⟩
    by_cases ho : ∃ v ∉ R i, incidence G a v
    · obtain ⟨v,hv,ha⟩ := ho
      exact .inr ⟨.inl v,inl_mem_disjSum.mpr (mem_compl.mpr hv),ha⟩
    apply False.elim
    apply h
    apply auxOk
    intro v
    constructor
    · intro hv
      exact by_contra fun hn ↦ ho ⟨v,hn,hv⟩
    · intro hv
      obtain ⟨w,_,hw⟩ := pairAt R two hv
      rcases sing w (by simp [hw]) with hs|hsolo
      · rcases (mem_filter.mp hs).2 (.inr a) with hi|⟨u|b,hm,ha⟩
        · exact False.elim (h (.inl (inr_mem_disjSum.mp hi)))
        · have hu : u ∈ R i := by_contra fun hn ↦ ho ⟨u,hn,ha⟩
          rw [hw] at hu
          have := (mem_insert.mp hu).resolve_right (mem_compl.mp (inl_mem_disjSum.mp hm))
          subst u
          exact ha
        · exact False.elim (h (.inr ⟨b,inr_mem_disjSum.mp hm,ha⟩))
      · rcases (mem_filter.mp hb).2 (.inr a) with hi|⟨u|b,hm,ha⟩
        · exact False.elim (h (.inl (inr_mem_disjSum.mp hi)))
        · have hu : u ∈ R i := by_contra fun hn ↦ ho ⟨u,hn,ha⟩
          rw [hw,mem_insert,mem_singleton] at hu
          rcases hu with hu|hu
          · subst u; exact ha
          · subst u
            obtain ⟨z,hz,hz'⟩ := hsolo a (mem_filter.mpr ⟨mem_univ _,ha⟩)
            have he : z ∈ R i := by_contra fun hn ↦ ho ⟨z,hn,hz'⟩
            rw [hw,mem_insert,mem_singleton] at he
            exact (he.resolve_right hz) ▸ hz'
        · exact False.elim (h (.inr ⟨b,inr_mem_disjSum.mp hm,ha⟩))

variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {δ : ℝ}

omit [Fintype E] in
theorem fromBoth (two : ∀ i, (R i).card = 2) {i : E} {x y : V} (hi : R i = {x,y})
    {B : Finset A} (hb : B ∈ both G x y)
    (hx : cover G (R i) x B) (hy : cover G (R i) y B)
    (ha : ∀ a, witness R G i a → a ∈ B ∨ ∃ b ∈ B, G.Adj (.inr a) (.inr b)) :
    during G (R i) B := by
  obtain ⟨h1,h2⟩ := mem_inter.mp hb
  refine remains R G two i (inside G _ h1) ?_ ?_ ha
  · intro v hv
    rw [hi,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact .inl h1
    · exact .inl h2
  · intro v hv
    rw [hi,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hx
    · exact hy

omit [Fintype E] in
theorem noPairEdge {x y : V} (h : ¬G.Adj (.inl x) (.inl y))
    {B : Finset A} (hb : B ∈ fiber G {x}) :
    cover G {x,y} x B := by
  rcases (mem_filter.mp hb).2 (.inl x) with hi|⟨u|a,hm,ha⟩
  · simp at hi
  · have hx : u ≠ x := fun e ↦ ha.ne (by rw [e])
    have hy : u ≠ y := fun e ↦ h (by rwa [←e])
    exact .inl ⟨u,by simp [hx,hy],ha⟩
  · exact .inr ⟨a,inr_mem_disjSum.mp hm,ha.symm⟩

theorem Setup.absence (h : Setup R G d δ) {i : E} {x y : V}
    (hi : R i = {x,y}) (he : ¬G.Adj (.inl x) (.inl y)) :
    ∃ a, witness R G i a := by
  by_contra! hn
  have coverAll : lower (both G x y) (during G (R i)) 1 := by
    apply certainty
    intro B hb
    obtain ⟨h1,h2⟩ := mem_inter.mp hb
    refine fromBoth h.two hi hb ?_ ?_ (fun a ha ↦ False.elim (hn a ha))
    · rw [hi]; exact noPairEdge he h1
    · rw [hi,pair_comm]; exact noPairEdge (fun ha ↦ he ha.symm) h2
  exact h.compare (bothMass (h.single x) (h.single y)) coverAll (by norm_num)
    (by linarith [h.tiny])

end Stability
