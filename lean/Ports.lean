import Host

/-! A deterministic reserved share of each side of the Sly–Sun port gadget. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination

namespace Ports

/-- The losses on one side, one missing color per port, sum to six times k. -/
theorem smallColor {T : Type*} (P : Finset T) (color : T → Fin 12)
    (k : ℕ) (hc : P.card = 6*k) :
    ∃ c : Fin 12, 2 * (P.filter (fun t ↦ color t = c)).card ≤ k := by
  have ht : (∑ c : Fin 12, (P.filter fun t ↦ color t = c).card) = 6*k := by
    calc
      _ = ∑ c : Fin 12, ∑ t ∈ P, if color t = c then 1 else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [hc]
  by_contra h
  have hb : ∀ c : Fin 12, k + 1 ≤ 2 * (P.filter fun t ↦ color t = c).card := by
    intro c
    exact Nat.lt_of_not_ge (fun h' ↦ h ⟨c,h'⟩)
  have hr := Finset.sum_le_sum (s := univ) (fun c _ ↦ hb c)
  rw [← mul_sum, ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hr
  omega

/-- Assign an equal quota to each of three incident host edges. All ports
unmatched internally land in the reserved quota A. -/
theorem quotas {T : Type*} (P U : Finset T) (k : ℕ)
    (hp : P.card = 6*k) (hu : U ⊆ P) (hn : U.card ≤ 2*k) :
    ∃ A B C : Finset T, U ⊆ A ∧ A.card = 2*k ∧ B.card = 2*k ∧ C.card = 2*k ∧
      A ∪ B ∪ C = P ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨A, ha, hA, hca⟩ := exists_subsuperset_card_eq hu hn (by omega)
  have hr := card_sdiff_of_subset hA
  obtain ⟨B, hB, hcb⟩ :=
    exists_subset_card_eq (show 2*k ≤ (P \ A).card by omega)
  let C := (P \ A) \ B
  have hcc : C.card = 2*k := by
    have := card_sdiff_of_subset hB
    unfold C
    omega
  refine ⟨A,B,C,ha,hca,hcb,hcc,?_,?_,?_,?_⟩
  · ext x
    have hb := @hB x
    have hh := @hA x
    simp only [C, mem_union, mem_sdiff] at *
    tauto
  · exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (hB hy)).2 hx
  · exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (mem_sdiff.mp hy).1).2 hx
  · exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 hx

/-- Cross-copy match on the vertices left single by the partial matching.
The host involution is fixed-point-free. Equality of position labels is intentional. -/
def join {B T : Type*} (partner : B → B) (inner : T → T) (z : B × T) : B × T :=
  if inner z.2 = z.2 then (partner z.1, z.2) else (z.1, inner z.2)

theorem wires {B T : Type*} (partner : B → B) (inner : T → T)
    (external : B → B → T → Prop) (internal : T → T → Prop)
    (hp : Function.Involutive partner) (hn : ∀ b, partner b ≠ b)
    (hi : Function.Involutive inner)
    (hs : ∀ b t, inner t = t → external b (partner b) t)
    (hm : ∀ t, inner t ≠ t → internal t (inner t)) :
    Function.Involutive (join partner inner) ∧
    (∀ z, join partner inner z ≠ z) ∧
    ∀ z, let y := join partner inner z
         (z.1 = y.1 ∧ internal z.2 y.2) ∨ (z.2 = y.2 ∧ external z.1 y.1 z.2) := by
  constructor
  · rintro ⟨b,t⟩
    by_cases h : inner t = t
    · simp [join, h, hp b]
    · have hr : t ≠ inner t := Ne.symm h
      simp [join, hi t, h, hr]
  constructor
  · rintro ⟨b,t⟩
    by_cases h : inner t = t <;> simp [join, h, hn b]
  · rintro ⟨b,t⟩
    by_cases h : inner t = t
    · simp [join, h, hs b t h]
    · simp [join, h, hm t h]

end Ports
end Domination
