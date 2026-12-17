import Recognition

/-! Upper bounds on simultaneous hits from erasing coordinates. No
independence is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Domination Upward Terminal
namespace Distortion

variable {A : Type*}

def q (d : ℕ) : ℝ := 1/(2:ℝ)^d
def p (d : ℕ) : ℝ := q d / (1 + 2^d)
def budget (d n : ℕ) : ℝ := 1 - (1 - p d)^n

theorem bounds {d : ℕ} (h : 3 ≤ d) :
    0 < q d ∧ q d ≤ 1/8 ∧ 0 < p d ∧ 9 * p d ≤ q d := by
  have h8 : (8:ℝ) ≤ 2^d := by
    rw [show (8:ℝ) = 2^3 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) h
  have hq : 0 < q d := by unfold q; positivity
  refine ⟨hq,one_div_le_one_div_of_le (by norm_num) h8,by unfold p; positivity,?_⟩
  unfold p
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem twoSmall {d n : ℕ} (hd : 3 ≤ d) (hn : n ≤ 2) :
    budget d n < q d ∧ budget d n < cutoff d := by
  obtain ⟨h1,h2,h3,h4⟩ := bounds hd
  have ht := (cutoffRange hd).1
  unfold budget
  obtain rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 := by omega
  all_goals constructor <;> nlinarith [sq_nonneg (p d)]

def deletable (F : Family A) (T : Finset A) := ∀ B ∈ F, ∀ a ∈ T, B.erase a ∈ F

theorem eraseAll {F : Family A} {T : Finset A} (h : deletable F T)
    (B : Finset A) (hb : B ∈ F) : B \ T ∈ F := by
  induction T using Finset.induction_on generalizing B with
  | empty => simpa
  | @insert a T _ ih =>
    have he : B \ insert a T = B.erase a \ T := by
      ext x
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [he]
    exact ih (fun C hc x hx ↦ h _ hc x (mem_insert_of_mem hx)) _
      (h _ hb a (mem_insert_self _ _))

theorem misses {F : Family A} {T : Finset A} (h : deletable F T) :
    q T.card * size F ≤ size (given F (fun B ↦ ¬hit T B)) := by
  let M := given F (fun B ↦ ¬ hit T B)
  have hc : F.card ≤ (M ×ˢ T.powerset).card := by
    apply card_le_card_of_injOn (fun B ↦ (B \ T,B ∩ T))
    · intro B hb
      refine mem_product.mpr ⟨Upward.mem.mpr ⟨eraseAll h B hb,?_⟩,
        mem_powerset.mpr inter_subset_right⟩
      rintro ⟨a,ha,hh⟩
      exact (mem_sdiff.mp hh).2 ha
    · intro B _ C _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change B \ T = C \ T at h1
      change B ∩ T = C ∩ T at h2
      ext a
      by_cases ha : a ∈ T
      · simpa [ha] using Finset.ext_iff.mp h2 a
      · simpa [ha] using Finset.ext_iff.mp h1 a
  rw [card_product,card_powerset] at hc
  unfold q
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  change size F ≤ size M * _
  unfold size
  exact_mod_cast hc

theorem split (F : Family A) (P : Event A) :
    size (given F P) + size (given F (fun B ↦ ¬P B)) = size F := by
  have h : given F (fun B ↦ ¬P B) = F.filter (fun B ↦ ¬P B) := by ext B; simp [given]
  rw [h]
  unfold given size
  exact_mod_cast card_filter_add_card_filter_not (s := F) P

theorem hitUpper {F : Family A} {T : Finset A} (h : deletable F T) :
    size (given F (hit T)) ≤ (1-q T.card) * size F := by
  linarith [misses h, split F (hit T)]

theorem restrictDelete {F : Family A} {T U : Finset A} (h : deletable F U)
    (hd : Disjoint T U) : deletable (given F (hit T)) U := by
  intro B hb a ha
  obtain ⟨hB,b,hb,hm⟩ := Upward.mem.mp hb
  exact Upward.mem.mpr ⟨h _ hB _ ha,b,hb,
    mem_erase.mpr ⟨fun he ↦ disjoint_left.mp hd hb (he.symm ▸ ha),hm⟩⟩

theorem twoHits {F : Family A} {T U : Finset A} {d : ℕ}
    (hd : 3 ≤ d) (ht : T.card = d) (hu : U.card = d)
    (h : deletable F T) (h' : deletable F U) (ds : Disjoint T U) :
    size (given F (fun B ↦ hit T B ∧ hit U B)) ≤ (1-q d)^2 * size F := by
  have he : given F (fun B ↦ hit T B ∧ hit U B) = given (given F (hit T)) (hit U) := by
    ext B; simp only [given,mem_filter,and_assoc]
  have h1 := hitUpper h
  have h2 := hitUpper (restrictDelete h' ds)
  rw [ht] at h1
  rw [hu] at h2
  rw [he,sq,mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith [(bounds hd).2.1]))

end Distortion
