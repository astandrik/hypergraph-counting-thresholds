import GraphClass

/-! Recover the visible graph rows from the mere existence of extensions.
No condition on or bound for the hidden subgraph is used. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

abbrev Site (V E A : Type*) := (V ⊕ E) ⊕ A
variable {V E A : Type*}

def old (v : V) : Site V E A := .inl (.inl v)
def label (e : E) : Site V E A := .inl (.inr e)
def touches (G : SimpleGraph (Site V E A)) (v w : Site V E A) := w = v ∨ G.Adj v w
def visible (R : E → Finset V) (e : E) := (R e).disjSum ({e} : Finset E)
def row (R : E → Finset V) (e : E) : Finset (Site V E A) :=
  (visible R e).disjSum (∅ : Finset A)

theorem outside (R : E → Finset V) (e : E) (v : V) :
    old v ∈ row (A := A) R e ↔ v ∈ R e := by simp [row,visible,old]

theorem tag (R : E → Finset V) (e f : E) :
    label f ∈ row (A := A) R e ↔ f = e := by simp [row,visible,label]

theorem noneHidden (R : E → Finset V) (e : E) (a : A) :
    Sum.inr a ∉ row R e := by simp [row]

/-- The original graph has a second edge at either endpoint. -/
def shared (R : E → Finset V) := ∀ e v, v ∈ R e → ∃ f, f ≠ e ∧ v ∈ R f

/-- Distinct input edges intersect in at most one old vertex. -/
def linear (R : E → Finset V) :=
  ∀ e f, f ≠ e → ∀ u v, u ∈ R e → u ∈ R f → v ∈ R e → v ∈ R f → u = v

theorem onePoint (R : E → Finset V) (h : linear R) {e f : E} (hne : f ≠ e)
    {v : V} (he : v ∈ R e) (hf : v ∈ R f)
    {z : Site V E A} (ha : z ∈ row R e) (hb : z ∈ row R f) : z = old v := by
  rcases z with (w|i)|a
  · have hw := h e f hne w v ((outside (A := A) R e w).mp ha)
      ((outside (A := A) R f w).mp hb) he hf
    rw [hw]
    rfl
  · have hi := (tag (A := A) R e i).mp ha
    have hj := (tag (A := A) R f i).mp hb
    exact False.elim (hne (hj.symm.trans hi))
  · exact False.elim (noneHidden R e a ha)

variable [Fintype V] [Fintype E] [Fintype A]

def extensions (G : SimpleGraph (Site V E A)) (S : Finset (V ⊕ E)) : Finset (Finset A) :=
  univ.filter fun Y ↦ Dominates G (S.disjSum Y)

/-- Exact existential projection, without any multiplicity requirement. -/
def models (R : E → Finset V) (G : SimpleGraph (Site V E A)) :=
  ∀ S, (extensions G S).Nonempty ↔ Satisfies R S

omit [Fintype A] in
theorem missRow (R : E → Finset V) (e : E) : ¬ Satisfies R (visible R e)ᶜ := by
  intro h
  rcases h e with hi | ⟨v, hv, hm⟩
  · exact mem_compl.mp hi (by simp [visible])
  · exact mem_compl.mp hm (by simp [visible,hv])

omit [Fintype A] in
theorem insertRow (R : E → Finset V) (e : E) {y : V ⊕ E} (hy : y ∈ visible R e) :
    Satisfies R (insert y (visible R e)ᶜ) := by
  intro f
  by_cases hf : f = e
  · subst f
    rcases y with v|i
    · exact Or.inr ⟨v, by simpa [visible] using hy, mem_insert_self _ _⟩
    · left
      have := show i=e by simpa [visible] using hy
      subst i
      exact mem_insert_self _ _
  · left
    exact mem_insert_of_mem (mem_compl.mpr (by simp [visible,hf]))

theorem recoverRow (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (project : models R G) (e : E) :
    ∃ z, ∀ y, touches G z y ↔ y ∈ row R e := by
  let D := (visible R e)ᶜ.disjSum (univ : Finset A)
  have hn : ¬ Dominates G D := by
    intro h
    exact missRow R e ((project _).mp ⟨univ,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨z,hz⟩ := not_forall.mp hn
  have ho : ∀ y ∈ D, ¬ touches G z y := by
    rintro y hy (rfl | h)
    · exact hz (.inl hy)
    · exact hz (.inr ⟨y,hy,h⟩)
  refine ⟨z, fun y ↦ ?_⟩
  constructor
  · intro ht
    by_contra h
    apply ho y _ ht
    rcases y with y|a
    · exact inl_mem_disjSum.mpr (mem_compl.mpr (fun hm ↦ h (inl_mem_disjSum.mpr hm)))
    · exact inr_mem_disjSum.mpr (mem_univ _)
  · rcases y with y|a
    · intro hy
      obtain ⟨Y,hY⟩ := (project _).mpr (insertRow R e (inl_mem_disjSum.mp hy))
      have hcov := (mem_filter.mp hY).2
      have hit : ∀ w ∈ (insert y (visible R e)ᶜ).disjSum Y, touches G z w →
          touches G z (.inl y) := by
        rintro (w|a) hw ht
        · rcases mem_insert.mp (inl_mem_disjSum.mp hw) with rfl|hw'
          · exact ht
          · exact False.elim (ho _ (inl_mem_disjSum.mpr hw') ht)
        · exact False.elim (ho _ (inr_mem_disjSum.mpr (mem_univ a)) ht)
      rcases hcov z with hi|⟨w,hw,ha⟩
      · exact hit z hi (.inl rfl)
      · exact hit w hw (.inr ha)
    · intro h
      exact False.elim (noneHidden R e a h)

/-- Every edge label, and no other center, realizes its row. -/
theorem forcedCenter (R : E → Finset V) (G : SimpleGraph (Site V E A))
    (project : models R G) (hs : shared R) (hl : linear R) (e : E) :
    ∀ y, touches G (label e) y ↔ y ∈ row R e := by
  choose z hz using recoverRow R G project
  have hn : ∀ f, z f ∈ row R f := fun f ↦ (hz f _).mp (Or.inl rfl)
  suffices h : z e = label e by rw [← h]; exact hz e
  have he := hn e
  generalize hh : z e = u at he ⊢
  rcases u with (v|i)|a
  · have hv := (outside (A := A) R e v).mp he
    obtain ⟨f,hfe,hv'⟩ := hs e v hv
    have hi : z e ∈ row (A := A) R f := by rw [hh]; exact (outside R f v).mpr hv'
    have hr := (hz f _).mpr hi
    have hmem : z f ∈ row R e := (hz e _).mp (by
      rcases hr with h|h
      · exact .inl h.symm
      · exact .inr h.symm)
    have hEq : z f = z e := by
      rw [hh]
      exact onePoint R hl hfe hv hv' hmem (hn f)
    have htag : label f ∈ row (A := A) R f := (tag _ _ _).mpr rfl
    have hbad := (hz f _).mpr htag
    rw [hEq] at hbad
    exact False.elim (hfe ((tag R e f).mp ((hz e _).mp hbad)))
  · have hi := (tag (A := A) R e i).mp he
    subst i
    rfl
  · exact False.elim (noneHidden R e a he)

end Rigidity
