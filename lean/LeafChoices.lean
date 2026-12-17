import Pool
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Canonical
variable {V E : Type*} [Fintype E] {S X Z : Finset V} {d : ℕ} {R : E → Finset V}

theorem preserve {B C : Finset (Aux E S d)}
    (hb : B ∈ pool R S d X Z) (ok : auxOK C)
    (hc : ∀ i, label S d i ∈ B → label S d i ∈ C)
    (hg : ∀ v : S, guard E d v ∈ B → guard E d v ∈ C) :
    C ∈ pool R S d X Z := by
  obtain ⟨_,hf,hs⟩ := poolMem.mp hb
  refine poolMem.mpr ⟨ok,fun i hi ↦ hc i (hf i hi),?_⟩
  intro v hv z hz
  rcases hs v hv z hz with ⟨a,ha,hm⟩|hm
  · obtain ⟨i,hi,rfl⟩ := mainIff.mp ha
    exact .inl ⟨_,mainIff.mpr ⟨i,hi,rfl⟩,hc _ hm⟩
  · exact .inr (hg _ hm)

theorem poolUp (R : E → Finset V) (S : Finset V) (d : ℕ) (X Z : Finset V) :
    upward (pool R S d X Z) := by
  intro B C hb hs
  apply preserve hb _ (fun _ ↦ @hs _) (fun _ ↦ @hs _)
  intro z j
  exact ((poolMem.mp hb).1 z j).imp (@hs _) (@hs _)

def changeStar (v : S) (B : Finset (Aux E S d)) (D : Finset (Fin d)) :=
  (insert (guard E d v) B) \ D.image (leaf E v)

omit [Fintype E] in
theorem changedFirst (v : S) (B : Finset (Aux E S d)) (D : Finset (Fin d))
    (a : E ⊕ ↥S) : Sum.inl a ∈ changeStar v B D ↔
      Sum.inl a = guard E d v ∨ Sum.inl a ∈ B := by simp [changeStar,guard,leaf]

omit [Fintype E] in
theorem changedLeaf (v : S) (B : Finset (Aux E S d)) (D : Finset (Fin d))
    (z : S) (j : Fin d) : leaf E z j ∈ changeStar v B D ↔
      leaf E z j ∈ B ∧ ¬(j ∈ D ∧ v=z) := by
  simp [changeStar,guard,leaf]

theorem alter (v : S) (D : Finset (Fin d)) {B : Finset (Aux E S d)}
    (hb : B ∈ pool R S d X Z) : changeStar v B D ∈ pool R S d X Z := by
  apply preserve hb
  · intro z j
    by_cases hz : v=z
    · subst z; exact .inl ((changedFirst _ _ _ _).mpr (Or.inl rfl))
    rcases (poolMem.mp hb).1 z j with he|he
    · exact .inl ((changedFirst _ _ _ _).mpr (Or.inr he))
    · exact .inr ((changedLeaf _ _ _ _ _).mpr ⟨he,fun h ↦ hz h.2⟩)
  · exact fun _ hi ↦ (changedFirst _ _ _ _).mpr (Or.inr hi)
  · exact fun _ hi ↦ (changedFirst _ _ _ _).mpr (Or.inr hi)

omit [Fintype E] in
theorem changeInj (v : S) {B C : Finset (Aux E S d)} {D T : Finset (Fin d)}
    (hb : auxOK B) (hc : auxOK C) (nb : guard E d v ∉ B) (nc : guard E d v ∉ C)
    (he : changeStar v B D = changeStar v C T) : B=C ∧ D=T := by
  have b : ∀ j, leaf E v j ∈ B := fun j ↦ (hb _ j).resolve_left nb
  have c : ∀ j, leaf E v j ∈ C := fun j ↦ (hc _ j).resolve_left nc
  constructor
  · ext a
    rcases a with a|⟨z,j⟩
    · by_cases hh : Sum.inl a = guard E d v
      · rw [hh]
        exact iff_of_false nb nc
      · simpa only [changedFirst,hh,false_or] using Finset.ext_iff.mp he (.inl a)
    · by_cases hz : v=z
      · subst z; exact iff_of_true (b j) (c j)
      · change leaf E z j ∈ B ↔ leaf E z j ∈ C
        simpa [changedLeaf,hz] using Finset.ext_iff.mp he (leaf E z j)
  · ext j
    apply not_iff_not.mp
    simpa [changedLeaf,b j,c j] using Finset.ext_iff.mp he (leaf E v j)

def incidentLabels (R : E → Finset V) (v : V) (S : Finset V) (d : ℕ) :=
  Distortion.main R (label S d) v

theorem afterChange (R : E → Finset V) (z : S) (B : Finset (Aux E S d))
    (D : Finset (Fin d)) (v : V) (hn : ¬hit (incidentLabels R v S d) B) :
    ¬hit (incidentLabels R v S d) (changeStar z B D) := by
  rintro ⟨a,ha,hm⟩
  obtain ⟨i,hi,rfl⟩ := mainIff.mp ha
  rcases (changedFirst _ _ _ _).mp hm with e|hm
  · simp [guard] at e
  · exact hn ⟨_,mainIff.mpr ⟨i,hi,rfl⟩,hm⟩

end Canonical
