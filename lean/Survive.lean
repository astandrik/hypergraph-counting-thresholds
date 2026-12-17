import Terminal

/-! Two independent fair coordinates can only understate the probability of
an increasing event under an upward-closed constraint. We need just a
two-coordinate counting argument, with no independence assumptions. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Terminal

variable {V E A : Type*}

theorem twoChoices (F : Finset (Finset A)) (a : A)
    (add : ∀ B ∈ F, insert a B ∈ F) :
    (F.filter (fun B ↦ a ∉ B)).card * 2 ≤ F.card := by
  have h : (F.filter (fun B ↦ a ∉ B)).card ≤ (F.filter (fun B ↦ a ∈ B)).card := by
    apply card_le_card_of_injOn (insert a)
    · intro B h
      exact mem_filter.mpr ⟨add _ (mem_filter.mp h).1,mem_insert_self _ _⟩
    · intro B hb C hc he
      simpa only [erase_insert (mem_filter.mp hb).2,erase_insert (mem_filter.mp hc).2]
        using congrArg (fun T : Finset A ↦ T.erase a) he
  have := card_filter_add_card_filter_not (s := F) (fun B ↦ a ∈ B)
  omega

theorem atLeastOne (F : Finset (Finset A)) (up : upward F)
    {a b : A} (hne : a ≠ b) (p : Finset A → Prop)
    (hit : ∀ B ∈ F, a ∈ B ∨ b ∈ B → p B) :
    3 * F.card ≤ 4 * (F.filter p).card := by
  have h := twoChoices F a (fun B hb ↦ up _ _ hb (subset_insert _ _))
  let T := F.filter (fun B ↦ a ∉ B)
  have hh := twoChoices T b (by
    intro B hb
    obtain ⟨hB,hb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨up _ _ hB (subset_insert _ _),by simp [hne,hb]⟩)
  have hs : (F.filter fun B ↦ ¬ p B) ⊆ (T.filter fun B ↦ b ∉ B) := by
    intro B hb
    obtain ⟨hB,hb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hB,fun ha ↦ hb (hit _ hB (.inl ha))⟩,
      fun ha ↦ hb (hit _ hB (.inr ha))⟩
  change T.card * 2 ≤ F.card at h
  have := card_le_card hs
  have := card_filter_add_card_filter_not (s := F) p
  omega

def cover (G : SimpleGraph (V ⊕ A)) (X : Finset V) (v : V) (B : Finset A) :=
  (∃ w ∉ X, G.Adj (.inl v) (.inl w)) ∨ ∃ a ∈ B, incidence G a v

theorem filterUp (G : SimpleGraph (V ⊕ A)) (X : Finset V) (v : V)
    (F : Finset (Finset A)) (up : upward F) : upward (F.filter (cover G X v)) := by
  intro B C hb hs
  obtain ⟨h,hb⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨up _ _ h hs, ?_⟩
  rcases hb with h|⟨a,hm,ha⟩
  · exact .inl h
  · exact .inr ⟨a,hs hm,ha⟩

variable [Fintype V] [Fintype E] [Fintype A]

/-- Only rows with precisely the tested pair as their terminal part
can newly fail, once singleton tests preserve all extensions. -/
theorem survive (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (tests : twoTests R G)
    (i : E) {B : Finset A} (hb : B ∈ fiber G ∅)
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
      obtain ⟨x,y,hne,he⟩ := card_eq_two.mp (two i)
      obtain ⟨w,hw⟩ : ∃ w, R i = {v,w} := by
        rw [he] at hv ⊢
        rcases mem_insert.mp hv with h|h
        · subst v; exact ⟨y,rfl⟩
        · have hh := mem_singleton.mp h
          subst v; exact ⟨x,pair_comm _ _⟩
      have hs : B ∈ fiber G {w} := by rwa [removeOne R G two tests]
      rcases (mem_filter.mp hs).2 (.inr a) with hi|⟨u|b,hm,ha⟩
      · exact False.elim (h (.inl (inr_mem_disjSum.mp hi)))
      · have hu : u ∈ R i := by_contra fun hn ↦ ho ⟨u,hn,ha⟩
        rw [hw] at hu
        have := (mem_insert.mp hu).resolve_right (mem_compl.mp (inl_mem_disjSum.mp hm))
        subst u
        exact ha
      · exact False.elim (h (.inr ⟨b,inr_mem_disjSum.mp hm,ha⟩))

end Terminal
