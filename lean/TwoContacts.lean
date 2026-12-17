import Skeleton

/-! Two independent terminals with a shared spare contact lose at least
as much as terminals that have separate contacts. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
variable {R : E → Finset V} {G : SimpleGraph (V ⊕ A)} {d : ℕ} {f : E → A}

theorem stronger (hd : 3 ≤ d) :
    budget d 2 * (1 + 2^(d-1)) ≤ 1-(1-q d)^2 := by
  obtain ⟨hq,hq1,hp,_⟩ := bounds hd
  have hh : (2:ℝ)^d = 2^(d-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have hh' : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have eq : p d * (1+2^d) = q d := div_mul_cancel₀ _ (by positivity)
  have hb : 2 * (1 + (2:ℝ)^(d-1)) ≤ 3/2 * (1 + (2:ℝ)^d) := by linarith
  calc
    _ ≤ 2*p d*(1+2^(d-1)) := mul_le_mul_of_nonneg_right
      (by unfold budget; nlinarith [sq_nonneg (p d)]) (by positivity)
    _ ≤ 3/2*q d := by linarith [mul_le_mul_of_nonneg_left hb hp.le]
    _ ≤ _ := by nlinarith

theorem Skeleton.shared (h : Skeleton R G d f) {u v : V} (huv : u ≠ v)
    (hs : ∀ i, ¬ R i ⊆ {u,v}) {a : A} (hu : a ∈ link G u) (hv : a ∈ link G v) :
    size (given (fiber G ∅) (fun B ↦ hit (link G u) B ∧ hit (link G v) B)) ≤
      (1-p d)^2*size (fiber G ∅) := by
  have hs' : ∀ i, ¬ R i ⊆ {v,u} := by rw [pair_comm]; exact hs
  have hu' := h.oneMore hu (fun e ↦ h.avoid huv hs e hv)
  have hv' := h.oneMore hv (fun e ↦ h.avoid huv.symm hs' e hu)
  have hdis : Disjoint (main R f u) (main R f v) :=
    disjoint_left.mpr fun _ hm ha ↦ h.avoid huv hs hm (h.sub v ha)
  have hd : (adjAux G a).card ≤ d-1 := by
    have hh := (adjBudget G a {u,v} (by
      intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (mem_filter.mp hu).2
      · exact (mem_filter.mp hv).2)).trans (h.cap _)
    rw [card_pair huv] at hh
    omega
  let F := fiber G ∅
  let P := fun B ↦ hit (link G u) B ∧ hit (link G v) B
  have he : given (given F (no a)) P = given (given F (no a))
      (fun B ↦ hit (main R f u) B ∧ hit (main R f v) B) := by
    unfold P
    rw [←hu',←hv']
    ext B
    simp only [Upward.mem,no,hit,exists_mem_insert]
    tauto
  have hh := twoHits h.hd (h.card u) (h.card v) (still (h.erase (fullFlex G u)) a)
    (still (h.erase (fullFlex G v)) a) hdis
  rw [←he] at hh
  have hp : 0 ≤ budget d 2 := by
    obtain ⟨_,h1,h2,h3⟩ := bounds h.hd
    unfold budget
    nlinarith
  have hh' := offShared hh (off (fullFlex G u) hu hd) hp (stronger h.hd)
  unfold budget at hh'
  rwa [sub_sub_cancel] at hh'

theorem Skeleton.pair (h : Skeleton R G d f) {u v : V} (huv : u ≠ v)
    (hs : ∀ i, ¬ R i ⊆ {u,v}) :
    size (given (fiber G ∅) (fun B ↦ hit (link G u) B ∧ hit (link G v) B)) ≤
      (1-p d)^2*size (fiber G ∅) := by
  by_cases hd : Disjoint (link G u) (link G v)
  · have he : given (fiber G ∅) (fun B ↦ hit (link G u) B ∧ hit (link G v) B) =
        given (given (fiber G ∅) (hit (link G u))) (hit (link G v)) := by
      ext B; simp only [Upward.mem,and_assoc]
    have hp : 0 ≤ 1-p d := by
      obtain ⟨_,h1,h2,h3⟩ := bounds h.hd
      linarith
    rw [he,sq,mul_assoc]
    exact (h.single (afterHit (fullFlex G v) hd)).trans
      (mul_le_mul_of_nonneg_left (h.single (fullFlex G u)) hp)
  · obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp hd
    exact h.shared huv hs ha ha'

end Distortion
