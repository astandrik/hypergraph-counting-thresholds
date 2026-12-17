import Upward

/-! Reveal a potentially biased bit. The lower branch may pin a zero,
so future choices must avoid that coordinate. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Upward

variable {A : Type*}

def yes (a : A) : Event A := fun B ↦ a ∈ B
def no (a : A) : Event A := fun B ↦ a ∉ B

theorem risesYes (a : A) : rises (yes a) := fun _ _ h hs ↦ hs h

theorem enableNo {F : Family A} {L : Finset A} (h : allows F L) (a : A) :
    allows (given F (no a)) (insert a L) := by
  intro B hb b hn
  obtain ⟨hm,ha⟩ := mem.mp hb
  obtain ⟨hne,hn⟩ := not_or.mp (mt mem_insert.mpr hn)
  exact mem.mpr ⟨h _ hm _ hn,fun e ↦ (mem_insert.mp e).elim (Ne.symm hne) ha⟩

theorem yesEq (F : Family A) (a : A) :
    given F (yes a) = F.filter (fun B ↦ a ∈ B) := by ext B; simp [given,yes]

theorem noEq (F : Family A) (a : A) :
    given F (no a) = F.filter (fun B ↦ a ∉ B) := by ext B; simp [given,no]

theorem splitSize (F : Family A) (a : A) :
    size (given F (yes a)) + size (given F (no a)) = size F := by
  rw [yesEq,noEq]
  unfold size
  exact_mod_cast card_filter_add_card_filter_not (s := F) (fun B ↦ a ∈ B)

theorem halves {F : Family A} {L : Finset A} (h : allows F L) (a : A) (ha : a ∉ L)
    (P : Event A) {p q : ℝ} (h1 : lower (given F (yes a)) P p)
    (h0 : lower (given F (no a)) P q) (hq : q ≤ p) :
    lower F P ((p+q)/2) := by
  have sum1 : size (given F (yes a)) + size (given F (no a)) = size F := by
    exact splitSize F a
  have sum2 : size (given (given F (yes a)) P) + size (given (given F (no a)) P) =
      size (given F P) := by
    have eq : ∀ Q, given (given F Q) P = given (given F P) Q := by
      intro Q; ext B; simp only [given,mem_filter]; tauto
    rw [eq,eq (no a)]
    exact splitSize _ a
  have ho : size (given F (no a)) * 2 ≤ size F := by
    rw [noEq]
    unfold size
    exact_mod_cast Terminal.twoChoices F a (fun B hb ↦ h B hb a ha)
  have diff : 0 ≤ size (given F (yes a)) - size (given F (no a)) := by linarith
  unfold lower at h1 h0 ⊢
  rw [←sum1,←sum2]
  linarith only [h1,h0,mul_nonneg (sub_nonneg.mpr hq) diff]

theorem pick {F : Family A} {L : Finset A} (h : allows F L) {a : A} (ha : a ∉ L) :
    lower F (yes a) (1/2) := by
  have ht := hitCost h {a} (by simpa)
  apply weaker ht (by norm_num)
  rintro B _ ⟨x,hx,hm⟩
  exact (mem_singleton.mp hx) ▸ hm

theorem oneOf {F : Family A} {L : Finset A} (h : allows F L)
    {a b : A} (ha : a ∉ L) (hb : b ∉ L) (hne : a ≠ b) :
    lower F (fun B ↦ a ∈ B ∨ b ∈ B) (3/4) := by
  have ht := hitCost h {a,b} (by simp [ha,hb])
  apply weaker ht (by rw [card_pair hne]; norm_num)
  rintro B _ ⟨x,hx,hm⟩
  rcases mem_insert.mp hx with hx|hx
  · exact .inl (hx ▸ hm)
  · exact .inr ((mem_singleton.mp hx) ▸ hm)

def alpha (d : ℕ) : ℝ := 1-1/(2:ℝ)^(d-1)
def cutoff (d : ℕ) : ℝ := (alpha d)^2 / 8

theorem alphaRange {d : ℕ} (hd : 3 ≤ d) : 3/4 ≤ alpha d ∧ alpha d ≤ 1 := by
  have h : (4:ℝ) ≤ 2^(d-1) := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ d-1 by omega)
  unfold alpha
  constructor
  · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h]
  · exact sub_le_self _ (by positivity)

theorem cutoffRange {d : ℕ} (hd : 3 ≤ d) : 9/128 ≤ cutoff d ∧ cutoff d ≤ 1/8 := by
  obtain ⟨h1,h2⟩ := alphaRange hd
  unfold cutoff
  constructor <;> nlinarith

theorem hitMany {F : Family A} {L : Finset A} (h : allows F L) {d : ℕ}
    {T : Finset A} (hd : d ≤ T.card) (ht : ∀ a ∈ T, a ∉ L) :
    lower F (hit T) (1-1/(2:ℝ)^d) := by
  apply weaker (hitCost h T ht) _ (fun _ _ e ↦ e)
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hd)) _

theorem bothHits {F : Family A} {L : Finset A} (h : allows F L) {d : ℕ}
    (hd : 3 ≤ d) {T U : Finset A}
    (hT : d-1 ≤ T.card) (hU : d-1 ≤ U.card)
    (ht : ∀ a ∈ T, a ∉ L) (hu : ∀ a ∈ U, a ∉ L) :
    lower F (fun B ↦ hit T B ∧ hit U B) ((alpha d)^2) := by
  rw [sq]
  exact chain (hitMany h hT ht) (hitMany (restrict h (moves T)) hU hu)
    (show 0 ≤ alpha d by linarith [(alphaRange hd).1])

end Upward
