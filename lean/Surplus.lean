import LeafChoices
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal Distortion
namespace Canonical

variable {V E : Type*} [Fintype E] {S : Finset V} {d : ℕ}

def blanks (R : E → Finset V) (S : Finset V) (d : ℕ) (X Z : Finset V) (v : V) :=
  given (pool R S d X Z) (fun B ↦ ¬ hit (incidentLabels R v S d) B)

theorem offRatio (R : E → Finset V) (d : ℕ) (X Z : Finset V) (v : S) :
    (1+(2:ℝ)^d)*size (given (blanks R S d X Z v) (no (guard E d v))) ≤
      size (blanks R S d X Z v) := by
  let F := blanks R S d X Z v
  let off := given F (no (guard E d v))
  let on := given F (yes (guard E d v))
  have hs : (off ×ˢ (univ : Finset (Finset (Fin d)))).card ≤ on.card := by
    apply card_le_card_of_injOn (fun b ↦ changeStar v b.1 b.2)
    · rintro ⟨B,D⟩ h
      obtain ⟨hh,_⟩ := Upward.mem.mp (mem_product.mp h).1
      obtain ⟨hm,hn⟩ := Upward.mem.mp hh
      exact Upward.mem.mpr ⟨Upward.mem.mpr ⟨alter v D hm, afterChange _ _ _ _ _ hn⟩,
        (changedFirst _ _ _ _).mpr (.inl rfl)⟩
    · rintro ⟨B,D⟩ hb ⟨C,T⟩ hc he
      obtain ⟨hB,nb⟩ := Upward.mem.mp (mem_product.mp hb).1
      obtain ⟨hC,nc⟩ := Upward.mem.mp (mem_product.mp hc).1
      obtain ⟨e1,e2⟩ := changeInj v (poolMem.mp (Upward.mem.mp hB).1).1
        (poolMem.mp (Upward.mem.mp hC).1).1 nb nc he
      exact Prod.ext e1 e2
  rw [card_product,card_univ,Fintype.card_finset,Fintype.card_fin] at hs
  have he : size off * (2:ℝ)^d ≤ size on := by unfold size; exact_mod_cast hs
  have ht : size on + size off = size F := splitSize F _
  change (1+(2:ℝ)^d) * size off ≤ size F
  linarith

theorem mainSize {A : Type*} (R : E → Finset V) {f : E → A} (inj : Function.Injective f)
    (v : V) : (Distortion.main R f v).card = (univ.filter fun i ↦ v ∈ R i).card := by
  unfold Distortion.main
  rw [card_image_of_injective _ inj]

theorem blanksBound (R : E → Finset V) (S : Finset V) (d : ℕ) (X Z : Finset V)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (v : V) :
    size (blanks R S d X Z v) ≤ q d * size (pool R S d X Z) := by
  let T := incidentLabels R v S d
  have hc : T.card = d := by
    exact (mainSize R (labelInj S d) v).trans (reg _)
  have hs := hitCost (free (poolUp R S d X Z)) T (fun _ _ ↦ notMem_empty _)
  rw [hc] at hs
  change size (given (pool R S d X Z) (fun B ↦ ¬ hit T B)) ≤ (1/(2:ℝ)^d) * _
  unfold lower at hs
  linarith [Distortion.split (pool R S d X Z) (hit T)]

theorem adding (R : E → Finset V) (d : ℕ) (X Z : Finset V)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (v : S) :
    (1-p d)*size (pool R S d X Z) ≤ size (pool R S d X (insert v.val Z)) := by
  let B := given (blanks R S d X Z v) (no (guard E d v))
  let T := pool R S d X Z
  let T' := pool R S d X (insert v.val Z)
  have sub : T ⊆ T' ∪ B := by
    intro C h
    by_cases ok : hit (incidentLabels R v S d) C ∨ guard E d v ∈ C
    · obtain ⟨ha,hb,hc⟩ := poolMem.mp h
      apply mem_union_left
      refine poolMem.mpr ⟨ha,hb,?_⟩
      intro w hw z hz
      rcases mem_insert.mp hw with h'|h'
      · have he := Subtype.ext (hz.trans h')
        subst w
        have hz' : z = v := he
        subst z
        exact ok
      · exact hc w h' z hz
    · obtain ⟨ha,hb⟩ := not_or.mp ok
      exact mem_union_right _ (Upward.mem.mpr ⟨Upward.mem.mpr ⟨h,ha⟩,hb⟩)
  have ht : size T ≤ size T' + size B := by
    unfold size
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have hb : size B ≤ p d * size T := by
    unfold p
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm]
    exact (offRatio R d X Z v).trans (blanksBound R S d X Z reg v)
  change (1-p d)*size T ≤ size T'
  linarith

theorem population (R : E → Finset V) (S : Finset V) (d : ℕ) (X Z : Finset V)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (hd : 3 ≤ d) (hz : Z ⊆ S) :
    (1-p d)^Z.card * size (pool R S d X ∅) ≤ size (pool R S d X Z) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert v Z hv ih =>
    rw [card_insert_of_notMem hv,pow_succ',mul_assoc]
    obtain ⟨_,h1,_,h2⟩ := bounds hd
    exact (mul_le_mul_of_nonneg_left (ih (Subset.trans (subset_insert _ _) hz))
      (by linarith : 0 ≤ 1-p d)).trans
      (adding R d X Z reg (S:=S) ⟨v,hz (mem_insert_self _ _)⟩)

end Canonical
