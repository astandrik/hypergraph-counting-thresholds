import Surplus

/-! Sharp radius-two relative error. The general upper bound uses the
same graph at every radius. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal Distortion Stability
namespace Canonical

variable {V E : Type*} [Fintype V] [Fintype E]

theorem rangeBound (R : E → Finset V) (M : Finset E) (S : Finset V) (d : ℕ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (he : S = Rigidity.freeSet R M) (hk : S.card = Rigidity.defect R)
    (t : ℕ) (X : Finset V) (hx : X.card ≤ t) :
    |2^(active R X).card * size (fiber (graph R M S d) X) -
      size (fiber (graph R M S d) ∅)| ≤
      budget d (min t (Rigidity.defect R)) * size (fiber (graph R M S d) ∅) := by
  let G := graph R M S d
  let a := (active R X).card
  let N := min t (Rigidity.defect R)
  have hs : size (fiber G X) ≤ size (pool R S d X ∅) := size_le (fun _ h ↦ necessary h)
  have ht : size (pool R S d X (S ∩ X)) ≤ size (fiber G X) :=
    size_le (fun _ h ↦ sufficient he hd h)
  have heq : (2:ℝ)^a * size (pool R S d X ∅) = size (fiber G ∅) := by
    rw [mul_comm]
    unfold size
    exact_mod_cast initial R M S d two he hd X
  have ub := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^a)).trans_eq heq
  have hh : (S ∩ X).card ≤ N :=
    le_min ((card_le_card inter_subset_right).trans hx) ((card_le_card inter_subset_left).trans hk.le)
  obtain ⟨_,h1,h2,h3⟩ := bounds hd
  have hp : (1-p d)^N ≤ (1-p d)^(S ∩ X).card :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hh
  have hl := (mul_le_mul_of_nonneg_right hp (nonneg (pool R S d X ∅))).trans
    ((population R S d X (S ∩ X) reg hd inter_subset_left).trans ht)
  have lb : (1-p d)^N * size (fiber G ∅) ≤ (2:ℝ)^a * size (fiber G X) := by
    rw [←heq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  change |(2:ℝ)^a * size (fiber G X) - size (fiber G ∅)| ≤
    (1-(1-p d)^N)*size (fiber G ∅)
  rw [abs_of_nonpos (sub_nonpos.mpr ub)]
  linarith only [lb]

end Canonical

namespace Distortion

variable {V E : Type} [Fintype V] [Fintype E]

theorem allRadii (R : E → Finset V) (d : ℕ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) :
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (V ⊕ A)),
      Fintype.card A = Fintype.card E + (d+1)*Rigidity.defect R ∧
      (∀ z, G.degree z ≤ d+1) ∧
      ∀ (t : ℕ) (X : Finset V), X.card ≤ t →
        |2^(active R X).card * size (fiber G X) - size (fiber G ∅)| ≤
          budget d (min t (Rigidity.defect R)) * size (fiber G ∅) := by
  obtain ⟨M,hm,hk⟩ := Rigidity.maxMatch R two
  let S := Rigidity.freeSet R M
  refine ⟨Canonical.Aux E S d,inferInstance,Canonical.graph R M S d,?_,
    Canonical.cap R M S d hd two reg hm rfl,Canonical.rangeBound R M S d hd two reg rfl hk⟩
  rw [Canonical.auxCount]
  exact congrArg (fun n ↦ Fintype.card E + (d+1)*n) hk

theorem exactTwo (R : E → Finset V) (d : ℕ) (δ : ℝ)
    (hd : 3 ≤ d) (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (nonneg : 0 ≤ δ) :
    (∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (V ⊕ A)),
      (∀ z, G.degree z ≤ d+1) ∧ near R G δ) ↔
      1-(1-(1/(2:ℝ)^d)/(1+2^d))^(min 2 (Rigidity.defect R)) ≤ δ := by
  constructor
  · rintro ⟨A,fA,G,cap,h⟩
    exact pairLower R G d δ hd two hl reg nonneg h cap
  · intro h
    obtain ⟨A,fA,G,_,cap,hs⟩ := allRadii R d hd two reg
    exact ⟨A,fA,G,cap,fun X hx ↦
      (hs 2 X hx).trans (mul_le_mul_of_nonneg_right h (Upward.nonneg _))⟩

end Distortion
