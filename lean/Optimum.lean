import Attain

/-! An extremal theorem for the labelled projection model. Each possible
realization has a positive fiber certifying the lower bound. A single graph
attains the matching upper bound simultaneously for every pair of fibers. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination
namespace Rigidity

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def matchNumber (R : E → Finset V) := (univ.filter (matching R)).sup Finset.card
def defect (R : E → Finset V) := Fintype.card V - 2 * matchNumber R

omit [Fintype V] in
theorem matchUpper (R : E → Finset V) (N : Finset E) (hn : matching R N) :
    N.card ≤ matchNumber R :=
  Finset.le_sup (mem_filter.mpr ⟨mem_univ _,hn⟩)

theorem maxMatch (R : E → Finset V) (two : ∀ i, (R i).card = 2) :
    ∃ M, matching R M ∧ (freeSet R M).card = defect R := by
  have hmem : (univ.filter (matching R)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [matching]⟩⟩
  obtain ⟨M,hm,hs⟩ := exists_mem_eq_sup _ hmem card
  have h := (mem_filter.mp hm).2
  refine ⟨M,h,?_⟩
  unfold freeSet defect matchNumber
  rw [hs,card_compl,card_biUnion h,sum_congr rfl (fun i _ ↦ two i),sum_const,smul_eq_mul,
    mul_comm M.card]

def charge (R : E → Finset V) (d : ℕ) := minimum (1/(2:ℝ)^d) (defect R)

theorem universal (R : E → Finset V) (d : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2) (hl : linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (G : SimpleGraph (Site V E A)) (project : models R G)
    (cap : ∀ z, G.degree z ≤ d+1) :
    (∀ v, G.degree (old v) = d+1) ∧
    ∃ T, Satisfies R T ∧ 0 < (extensions G T).card ∧
      charge R d * (extensions G T).card ≤ (extensions G univ).card := by
  refine ⟨fun v ↦ le_antisymm (cap _) (degreeLower R G d two hl (otherRow R d hd reg)
    reg project v),lower R G d (matchNumber R) hd two hl reg project cap (matchUpper R)⟩

theorem optimal (R : E → Finset V) (d : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) :
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (Site V E A)),
      Fintype.card A = d*(defect R/2)+(d+1)*(defect R%2) ∧
      models R G ∧ (∀ z, G.degree z ≤ d+1) ∧
      ∀ S T, Satisfies R T →
        ((extensions G S).card:ℝ) ≤ charge R d * (extensions G T).card := by
  obtain ⟨M,hm,hk⟩ := maxMatch R two
  obtain ⟨I,fi,P,hp,hr,hsize⟩ := splitPairs d hd (freeSet R M)
  rw [hk] at hsize hr
  refine ⟨Aux d P,inferInstance,stars R M d P,?_,?_,starCap R M d P hm two hd reg hp,?_⟩
  · simpa only [Aux,Leaf,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hsize
  · intro T
    constructor
    · rintro ⟨B,hB⟩
      exact necessaryRow R M d P hB
    · intro ok
      exact ⟨_,allCenters R M d P hp ok ∅⟩
  · intro S T ok
    unfold charge
    rw [←hr]
    exact ratioStars R M d P hp S T ok

theorem exactOptimum (R : E → Finset V) (d : ℕ)
    (hd : 2 ≤ d) (two : ∀ i, (R i).card = 2) (hl : linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) (w : ℝ) :
    (∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (Site V E A)),
      models R G ∧ (∀ z, G.degree z ≤ d+1) ∧
      ∀ S T, Satisfies R T → ((extensions G S).card:ℝ) ≤ w * (extensions G T).card)
      ↔ charge R d ≤ w := by
  constructor
  · rintro ⟨A,fa,G,project,cap,h⟩
    obtain ⟨T,ok,hp,hm⟩ := (universal R d hd two hl reg G project cap).2
    exact le_of_mul_le_mul_right (hm.trans (h univ T ok)) (by exact_mod_cast hp)
  · intro hw
    obtain ⟨A,fa,G,_,project,cap,h⟩ := optimal R d hd two reg
    exact ⟨A,fa,G,project,cap,fun S T ok ↦
      (h S T ok).trans (mul_le_mul_of_nonneg_right hw (by positivity))⟩

end Rigidity
