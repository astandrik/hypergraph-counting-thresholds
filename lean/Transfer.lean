import Ports
import Spin

/-! Degree balancing, phase factors, and local gap equalities for a host obtained
from a gap version of Max-E3-SAT. The probabilistic gadget theorem remains external. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Domination


namespace Transfer

def nae (x y z : Bool) : ℕ := if x = y ∧ y = z then 0 else 1
def hit (x y z : Bool) : ℕ := if x || y || z then 1 else 0

/-- Anchoring the common literal to false, each satisfiable clause earns one
additional satisfied NAE test. -/
theorem naeIdentity (x y z : Bool) :
    max (nae x y false + nae true z false) (nae x y true + nae false z false)
      = 1 + hit x y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- The score of a signed triangle when opposite signs use paths of length two. -/
theorem signedPair (x y s t : Bool) :
    (if s = t then Host.crossed x y
     else max (Host.crossed x false + Host.crossed false y)
              (Host.crossed x true + Host.crossed true y)) =
    (if s = t then 0 else 1) + Host.crossed (xor x s) (xor y t) := by
  cases x <;> cases y <;> cases s <;> cases t <;> decide

theorem triangle (x y z : Bool) :
    Host.crossed x y + Host.crossed y z + Host.crossed z x = 2 * nae x y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- A strict majority repair for a nonuniform occurrence cloud. -/
theorem rounding (L e r oldInternal oldOutside newInternal newOutside : ℕ)
    (pay : 2*r < L*e) (i : oldInternal + L*e ≤ newInternal)
    (o : oldOutside ≤ newOutside + 2*r) :
    oldInternal + oldOutside < newInternal + newOutside := by omega

variable {V : Type*} [Fintype V]

def balancedScore (f : (V → Bool) → ℕ) (m : V → ℕ)
    (x y : V → Bool) :=
  f x + f y + ∑ i : V, m i * Host.crossed (x i) (y i)

/-- The optimum after inserting a possibly different multiplicity at each twin pair. -/
theorem balanced (f : (V → Bool) → ℕ) (m : V → ℕ) (x : V → Bool)
    (hx : ∀ y, f y ≤ f x) (hflip : f (fun i ↦ !(x i)) = f x) :
    balancedScore f m x (fun i ↦ !(x i)) = 2 * f x + ∑ i, m i ∧
    ∀ y z, balancedScore f m y z ≤ 2 * f x + ∑ i, m i := by
  constructor
  · have h : ∀ a : Bool, Host.crossed a (!a) = 1 := by intro a; cases a <;> decide
    simp [balancedScore, h, hflip, two_mul]
  · intro y z
    unfold balancedScore
    rw [two_mul]
    apply Nat.add_le_add (Nat.add_le_add (hx y) (hx z))
    apply sum_le_sum
    intro i _
    have hv : ∀ a b : Bool, Host.crossed a b ≤ 1 := by
      intro a b
      cases a <;> cases b <;> decide
    exact (Nat.mul_le_mul_left _ (hv (y i) (z i))).trans (by simp)

/-- There are enough stubs across an entire bundle of twin edges. -/
theorem bundle (D₀ d k j : ℕ) (hd : d ≤ D₀) (hj : 12*j ≤ 2*(3*D₀)*k) :
    j ≤ (3*D₀-d)*(2*k) ∧ 2*(3*D₀)*k = 6*(D₀*k) := by
  have h : D₀ ≤ 3*D₀-d := by omega
  refine ⟨?_, by ring⟩
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  nlinarith

/-- Any homogeneous binary edge matrix with equal diagonal U and cross weight V. -/
def factor (U V p q : ℝ) := U*(p*q+(1-p)*(1-q)) + V*(p*(1-q)+q*(1-p))

theorem determinant (U V p q : ℝ) :
    (factor U V p q)^2 - factor U V p p * factor U V q q =
    (p-q)^2 * (V^2-U^2) := by
  unfold factor
  ring

theorem preference (U V p q : ℝ) (hu : 0 < U) (hv : U < V) (hd : p ≠ q) :
    factor U V p p * factor U V q q < (factor U V p q)^2 := by
  rw [← sub_pos, determinant]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)) (by nlinarith)

/-- Conjugacy at incoming odds qR, specialized to d = 12. -/
theorem gauge (q R : ℝ) (hq : 0 < q) (he : q^2 = 1/2) (hr : 0 ≤ R) :
    q^12 * ((q*(q*R)+1)/(q*R+q))^11 = q * PrivateCNF.treeMap R := by
  have hs : q * ((q*(q*R)+1)/(q*R+q)) = (1+R/2)/(1+R) := by
    rw [← mul_assoc, ← pow_two, he]
    field_simp
    ring
  unfold PrivateCNF.treeMap
  rw [← hs, mul_pow, ← mul_assoc q (q ^ 11), ← pow_succ']

/-- A cut value gap δ t after two copies of the expanded instance. -/
theorem amplifiedGap (C p n high low : ℝ) (hc : 0 < C)
    (size : n ≤ 2*C*p) (gap : p/4 ≤ high-low) :
    (1/(8*C))*n ≤ high-low := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Transfer
end Domination
