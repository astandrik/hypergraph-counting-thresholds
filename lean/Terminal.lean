import Size

/-! Conditional counts on the original terminals only. There is no given
subdivision set, no assumption about adjacency and no auxiliary degree bound. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination

namespace Terminal

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def fiber (G : SimpleGraph (V ⊕ A)) (X : Finset V) : Finset (Finset A) :=
  univ.filter fun B ↦ Dominates G (Xᶜ.disjSum B)

def active (R : E → Finset V) (X : Finset V) := univ.filter fun i ↦ R i ⊆ X

def correct (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (X : Finset V) : Prop :=
  (fiber G X).card * 2 ^ (active R X).card = (fiber G ∅).card

def twoTests (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) :=
  ∀ X : Finset V, X.card ≤ 2 → correct R G X

def incidence (G : SimpleGraph (V ⊕ A)) (a : A) (v : V) : Prop :=
  G.Adj (.inr a) (.inl v)

def witness (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (i : E) (a : A) : Prop :=
  ∀ v, incidence G a v ↔ v ∈ R i

def clean (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (i : E) (a : A) : Prop :=
  witness R G i a ∧ ∀ b, ¬ G.Adj (.inr a) (.inr b)

def link (G : SimpleGraph (V ⊕ A)) (v : V) : Finset A :=
  univ.filter fun a ↦ incidence G a v

def bare (G : SimpleGraph (V ⊕ A)) := univ.filter fun a ↦ ∀ v, ¬ incidence G a v

theorem bareOk (G : SimpleGraph (V ⊕ A)) : bare G ∈ fiber G ∅ := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (v|a)
  · exact .inl (inl_mem_disjSum.mpr (by simp))
  · by_cases h : ∀ v, ¬ incidence G a v
    · exact .inl (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,h⟩))
    push Not at h
    obtain ⟨v,hv⟩ := h
    exact .inr ⟨.inl v,inl_mem_disjSum.mpr (by simp),hv⟩

theorem fullPos (G : SimpleGraph (V ⊕ A)) : 0 < (fiber G ∅).card :=
  card_pos.mpr ⟨_,bareOk G⟩

theorem enlarge (G : SimpleGraph (V ⊕ A)) {X Y : Finset V} {B C : Finset A}
    (h : X ⊆ Y) (hbc : B ⊆ C) (hb : B ∈ fiber G Y) : C ∈ fiber G X := by
  have hsub : Yᶜ.disjSum B ⊆ Xᶜ.disjSum C :=
    disjSum_mono (compl_subset_compl.mpr h) hbc
  refine mem_filter.mpr ⟨mem_univ _,fun z ↦ ?_⟩
  rcases (mem_filter.mp hb).2 z with hz | ⟨w,hw,ha⟩
  · exact .inl (hsub hz)
  · exact .inr ⟨w,hsub hw,ha⟩

theorem inside (G : SimpleGraph (V ⊕ A)) (X : Finset V) :
    fiber G X ⊆ fiber G ∅ :=
  fun _ h ↦ enlarge G (empty_subset _) (Subset.refl _) h

theorem noEdge (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (tests : twoTests R G) {X : Finset V} (hs : X.card ≤ 2) (ind : ∀ i, ¬ R i ⊆ X) :
    fiber G X = fiber G ∅ := by
  have ha : active R X = ∅ := by
    ext i; simp [active, ind i]
  have hh := tests X hs
  unfold correct at hh
  rw [ha,card_empty,pow_zero,mul_one] at hh
  exact eq_of_subset_of_card_le (inside G X) hh.ge

theorem removeOne (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (tests : twoTests R G) (v : V) :
    fiber G {v} = fiber G ∅ := by
  apply noEdge R G tests (by simp)
  intro i h
  have := card_le_card h
  rw [two,card_singleton] at this
  omega

omit [Fintype V] [Fintype E] in
theorem different (R : E → Finset V) (two : ∀ i, (R i).card = 2)
    (hl : Rigidity.linear R) {i j : E} (h : R i ⊆ R j) : i = j := by
  by_contra hn
  obtain ⟨x,y,hne,heq⟩ := card_eq_two.mp (two i)
  have hx : x ∈ R i := by simp [heq]
  have hy : y ∈ R i := by simp [heq]
  exact hne (hl i j (Ne.symm hn) x y hx (h hx) hy (h hy))

theorem removePair (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (tests : twoTests R G) (i : E) :
    (fiber G (R i)).card * 2 = (fiber G ∅).card := by
  have ha : active R (R i) = {i} := by
    ext j
    simp only [active,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨different R two hl,fun h ↦ h ▸ Subset.refl _⟩
  have hh := tests (R i) (two i).le
  unfold correct at hh
  rwa [ha,card_singleton,pow_one] at hh

theorem anchor (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (two : ∀ i, (R i).card = 2) (tests : twoTests R G) (v : V) :
    ∃ w : V, G.Adj (.inl v) (.inl w) := by
  have h : bare G ∈ fiber G {v} := by rw [removeOne R G two tests]; exact bareOk G
  rcases (mem_filter.mp h).2 (.inl v) with hi|⟨w|a,hw,ha⟩
  · simp at hi
  · exact ⟨w,ha⟩
  · exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hw)).2 _ ha.symm)

def upward (F : Finset (Finset A)) : Prop := ∀ B C, B ∈ F → B ⊆ C → C ∈ F

theorem fiberUp (G : SimpleGraph (V ⊕ A)) (X : Finset V) : upward (fiber G X) :=
  fun _ _ hb hs ↦ enlarge G (Subset.refl _) hs hb

end Terminal
