import Packing

/-! Joint conditional counts over every radius. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal Stability
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def accurate (R : E → Finset V) (G : SimpleGraph (V ⊕ A)) (t : ℕ) (δ : ℝ) :=
  ∀ X : Finset V, X.card ≤ t →
    |2^(active R X).card * size (fiber G X) - size (fiber G ∅)| ≤ δ * size (fiber G ∅)

theorem Skeleton.floor {R : E → Finset V} {G : SimpleGraph (V ⊕ A)}
    {d t : ℕ} {δ : ℝ} {f : E → A} (sk : Skeleton R G d f)
    (ht : 2 ≤ t) (close : accurate R G t δ) :
    budget d (min t (Rigidity.defect R)) ≤ δ := by
  obtain ⟨Z,hz,hi,hc,hw⟩ := sk.selection t ht
  have hn : active R Z = ∅ := by ext i; simp [active,hi i]
  have hh := (abs_le.mp (close Z hz)).1
  rw [hn,card_empty,pow_zero,one_mul] at hh
  have hp : 0 < size (fiber G ∅) := by unfold size; exact_mod_cast fullPos G
  obtain ⟨_,h1,h2,h3⟩ := bounds sk.hd
  have he := pow_le_pow_of_le_one (by linarith : 0 ≤ 1-p d) (by linarith) hw
  have hu := (sk.joint Z hi hc).trans (mul_le_mul_of_nonneg_right he hp.le)
  apply le_of_mul_le_mul_right _ hp
  unfold budget
  linarith only [hu,hh]

theorem jointLower (R : E → Finset V) (G : SimpleGraph (V ⊕ A))
    (d t : ℕ) (δ : ℝ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)
    (nonneg : 0 ≤ δ) (close : accurate R G t δ) (cap : ∀ z, G.degree z ≤ d+1) :
    min (cutoff d) (budget d (min t (Rigidity.defect R))) ≤ δ := by
  by_cases h : cutoff d ≤ δ
  · exact (min_le_left _ _).trans h
  have test : near R G δ := fun X hx ↦ close X (hx.trans ht)
  obtain ⟨f,hf,hc⟩ := recognized R G d δ hd two hl reg nonneg (lt_of_not_ge h) test
    (fun _ ↦ cap _)
  have sk : Skeleton R G d f := ⟨hd,two,hl,reg,cap,hf,hc⟩
  exact (min_le_right _ _).trans (sk.floor ht close)

theorem simultaneous {V E : Type} [Fintype V] [Fintype E]
    (R : E → Finset V) (d : ℕ) (hd : 3 ≤ d)
    (two : ∀ i, (R i).card = 2) (hl : Rigidity.linear R)
    (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d) :
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (V ⊕ A)),
      Fintype.card A = Fintype.card E + (d+1)*Rigidity.defect R ∧
      (∀ z, G.degree z ≤ d+1) ∧
      ∀ t, 2 ≤ t → ∀ δ : ℝ, 0 ≤ δ →
        (accurate R G t δ ↔ budget d (min t (Rigidity.defect R)) ≤ δ) := by
  obtain ⟨A,fa,G,ha,hcap,hub⟩ := allRadii R d hd two reg
  refine ⟨A,fa,G,ha,hcap,?_⟩
  intro t ht δ hd'
  constructor
  · intro hh
    have h2 : near R G (budget d (min 2 (Rigidity.defect R))) := hub 2
    have lo := twoSmall hd (min_le_left 2 (Rigidity.defect R))
    obtain ⟨f,hf,hc⟩ := recognized R G d _ hd two hl reg (budgetRange hd _).1 lo.2 h2 (fun _ ↦ hcap _)
    have sk : Skeleton R G d f := ⟨hd,two,hl,reg,hcap,hf,hc⟩
    exact sk.floor ht hh
  · intro hh X hx
    exact (hub t X hx).trans (mul_le_mul_of_nonneg_right hh (Upward.nonneg _))

end Distortion
