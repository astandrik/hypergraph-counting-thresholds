import RadiusOpt

/-! Elementary losses used for the joint omission bound. A shared guard
can pay for the whole group using just two of its incident terminals. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

def premium (d : ℕ) : ℕ := 1+2^d

theorem plusOne (d : ℕ) (hd : 3 ≤ d) : 2*(d+1) ≤ premium d := by
  unfold premium
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [Nat.two_pow_succ]; omega

theorem budgetRange {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    0 ≤ budget d n ∧ budget d n ≤ n*p d := by
  obtain ⟨_,h1,hp,h3⟩ := bounds hd
  have hn : 0 ≤ 1-p d := by linarith
  have hb : 1-p d ≤ 1 := by linarith
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ hn hb)
  · unfold budget
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right (show (1-p d)^n ≤ 1 from pow_le_one₀ hn hb) hp.le]

theorem premiumCost {d : ℕ} (hd : 3 ≤ d) :
    1 - q d ≤ (1-p d)^(premium d) := by
  have hl := (budgetRange hd (premium d)).2
  unfold budget premium at hl
  push_cast at hl
  have hh : (1+(2:ℝ)^d)*p d = q d := by
    unfold p; field_simp
  unfold premium
  linarith

theorem sharedCost {d r m : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) (hc : m+r ≤ d+1) :
    budget d r * (1 + 2^m) ≤ 1-(1-q d)^2 := by
  have h1 : 2*r ≤ 1+2^d := (Nat.mul_le_mul_left _ (by omega : r ≤ d+1)).trans (plusOne d hd)
  have h2 : r * 2^m ≤ 2^d := by
    have ht := Nat.lt_two_pow_self (n:=r-1)
    have he : r ≤ 2^(r-1) := by omega
    exact (Nat.mul_le_mul_right _ he).trans (by
      rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have a : 2*(r:ℝ) ≤ 1+2^d := by exact_mod_cast h1
  have b : (r:ℝ) * 2^m ≤ 2^d := by exact_mod_cast h2
  have hpost : (r:ℝ) * (1+2^m) ≤ 3/2*(1+2^d) := by linarith
  obtain ⟨hq,hq1,hp,_⟩ := bounds hd
  have eq : p d * (1+2^d) = q d := div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ r*p d*(1+2^m) := mul_le_mul_of_nonneg_right (budgetRange hd r).2 (by positivity)
    _ ≤ 3/2*q d := by linarith only [eq,mul_le_mul_of_nonneg_left hpost hp.le]
    _ ≤ _ := by nlinarith

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]

def weight (G : SimpleGraph (V ⊕ A)) (d : ℕ) (v : V) :=
  if Stability.oldNeighbor G v then premium d else 1

def score (G : SimpleGraph (V ⊕ A)) (d : ℕ) (S : Finset V) :=
  ∑ v ∈ S, weight G d v

def kept (G : SimpleGraph (V ⊕ A)) (S : Finset V) :=
  given (fiber G ∅) (fun B ↦ ∀ v ∈ S, hit (link G v) B)

theorem hitKept {G : SimpleGraph (V ⊕ A)} {S : Finset V} {B : Finset A}
    (h : B ∈ kept G S) : ∀ v ∈ S, hit (link G v) B := (Upward.mem.mp h).2

theorem keptSubset (G : SimpleGraph (V ⊕ A)) {S T : Finset V} (h : S ⊆ T) :
    kept G T ⊆ kept G S := by
  intro B hb
  exact Upward.mem.mpr ⟨(Upward.mem.mp hb).1,fun v hv ↦ hitKept hb v (h hv)⟩

theorem flexKept (G : SimpleGraph (V ⊕ A)) (S : Finset V)
    (v : V) (hd : ∀ u ∈ S, Disjoint (link G u) (link G v)) :
    flexible G (kept G S) (link G v) := by
  intro B hb a ha
  refine Upward.mem.mpr ⟨fullFlex _ v _ (Upward.mem.mp hb).1 _ ha,?_⟩
  intro u hu
  obtain ⟨b,hm,ht⟩ := hitKept hb u hu
  have hne : b ≠ a := fun e ↦ disjoint_left.mp (hd _ hu) hm (e.symm ▸ ha)
  exact ⟨b,hm,mem_union_left _ (mem_erase.mpr ⟨hne,ht⟩)⟩

end Distortion
