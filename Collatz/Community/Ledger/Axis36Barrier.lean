import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314SevenBudget

/-!
A prefix obstruction for the original Height 1 comparison. The interval can
come from any source. The coefficient is the exact parity slope, without
enlarging the factor 3 at each odd step. No lower cutoff on the start is
needed in the first theorem. Each arm can use its own stopping prefix.
-/
namespace CollatzConjecture.Axis36Barrier

set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {P : ℕ → Prop} {A B : ℕ}

def Paid (P : ℕ → Prop) (A B : ℕ) : Prop :=
  ∀ y, 0 < y → A*y ≤ B → (P y ↔ P 1)

/-- Every prefix of an unpaid orbit has a large exact slope. The error
is additive in the clock. If the tail expands, restart the estimate at
the first iterate using the interval itself. -/
theorem obstruction (inv : ∀ x, P x ↔ P (shortcutStep x))
    (pay : Paid P A B) {x : ℕ} (pos : 0 < x) (bad : ¬(P x ↔ P 1)) (n : ℕ) :
    2^n*(2*B) < 2*A*x*shortcutSlope n x + 2^n*(A*n) := by
  induction n generalizing x with
  | zero =>
    have gt : B < A*x := lt_of_not_ge fun h => bad (pay x pos h)
    simp only [shortcutSlope,pow_zero,one_mul,mul_one,mul_zero,add_zero, Nat.mul_assoc]
    omega
  | succ n ih =>
    let y := shortcutStep x
    let q : ℕ := if Even x then 1 else 3
    have yp : 0<y := by
      dsimp [y,shortcutStep]
      split <;> rename_i hx <;> rw [Nat.even_iff] at hx <;> omega
    have step : 2*y ≤ x*q + 1 := by
      dsimp [y,shortcutStep,q]
      split <;> omega
    have hy : ¬(P y ↔ P 1) := fun h => bad ((inv x).trans h)
    have gt : B < A*y := lt_of_not_ge fun h => hy (pay y yp h)
    have recu := ih yp hy
    have sq : 2*A*y ≤ A*x*q + A := by
      simpa only [Nat.mul_add,mul_one,mul_assoc,mul_left_comm,mul_comm] using
        Nat.mul_le_mul_left A step
    have est : 2^n*(2*B) < A*x*q*shortcutSlope n y + 2^n*(A*(n+1)) := by
      by_cases small : shortcutSlope n y ≤ 2^n
      · have h1 := Nat.mul_le_mul_right (shortcutSlope n y) sq
        have h2 := Nat.mul_le_mul_left A small
        nlinarith only [recu,h1,h2]
      · have h1 := Nat.mul_le_mul_left (A*x*q) (le_of_not_ge small)
        have h2 : 2*B < A*x*q + A := by nlinarith only [gt,sq]
        have h3 := Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0 < 2^n)
        have h4 : 0 ≤ 2^n*(A*n) := Nat.zero_le _
        nlinarith only [h1,h3,h4]
    rw [pow_succ,shortcutSlope]
    change 2^n*2*(2*B) < 2*A*x*(q*shortcutSlope n y)+2^n*2*(A*(n+1))
    nlinarith only [est]

/-- Every affine lift by a parity period has the same slope. -/
theorem period (n x t : ℕ) :
    shortcutSlope n (x+2^n*t) = shortcutSlope n x := by
  have h := shortcutIterate_add_pow n (x+2^n*t) 1
  rw [mul_one,mul_one,show x+2^n*t+2^n=x+2^n*(t+1) by ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow,Nat.mul_add,mul_one] at h
  omega

/-- An arbitrary earlier label on the input side may be used. The residual
condition on that side is simultaneous over all prefix lengths. -/
theorem lift (inv : ∀ x, P x ↔ P (shortcutStep x)) (pay : Paid P A B)
    {x a t n : ℕ} (pos : 0<x) (form : x=a+2^n*t)
    (exit : 2*A*x*shortcutSlope n a + 2^n*(A*n) ≤ 2^n*(2*B)) :
    P x ↔ P 1 := by
  by_contra bad
  have h := obstruction inv pay pos bad n
  rw [show shortcutSlope n x = shortcutSlope n a by rw [form,period]] at h
  exact (not_lt_of_ge exit) h

def Survives (A B x : ℕ) : Prop :=
  ∀ n : ℕ, 2^n*(2*B) < 2*A*x*shortcutSlope n x + 2^n*(A*n)

/-- A failed comparison forces one fixed arm to pass every prefix test,
including the tests after every label-preserving replacement. -/
theorem fixed_side (inv : ∀ x, P x ↔ P (shortcutStep x)) (pay : Paid P A B)
    {x y : ℕ} (bad : ¬(P x ↔ P y)) :
    (∀ z, 0<z → (P x ↔ P z) → Survives A B z) ∨
    (∀ z, 0<z → (P y ↔ P z) → Survives A B z) := by
  by_cases h : P x ↔ P 1
  · exact Or.inr fun z p e => obstruction inv pay p fun u => bad (h.trans (e.trans u).symm)
  · exact Or.inl fun z p e => obstruction inv pay p fun u => h (e.trans u)

/-- Lower bound in the main range. The complementary short initial
interval in the parameter can be retained in the periodic cover. -/
theorem necessary (inv : ∀ x, P x ↔ P (shortcutStep x)) (pay : Paid P A B)
    {x c d n a t : ℕ} (pos : 0<x) (bad : ¬(P x ↔ P 1))
    (form : x=a+2^n*t) (cap : d*x≤c*B) (dp : 0<d)
    (room : A*n ≤ B) :
    d*2^n < 2*A*c*shortcutSlope n a := by
  have h := obstruction inv pay pos bad n
  rw [show shortcutSlope n x = shortcutSlope n a by rw [form,period]] at h
  have hb : 0<B := by
    have p := (Nat.mul_pos dp pos).trans_le cap
    by_contra! u
    rw [Nat.eq_zero_of_le_zero u,mul_zero] at p
    exact (Nat.lt_irrefl _) p
  have h' : 2^n*B < 2*A*x*shortcutSlope n a := by
    nlinarith only [h,Nat.mul_le_mul_left (2^n) room]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le B)
  nlinarith only [Nat.mul_lt_mul_of_pos_left h' dp,
    Nat.mul_le_mul_right (2*A*shortcutSlope n a) cap]

#print axioms obstruction
#print axioms lift
#print axioms fixed_side
#print axioms necessary

open Row314CriticalOriginal (old L lp two_original)
open Row314CriticalTransfer (Active Valid)
open Row314CommonRank (Below)
open Row314SevenBudget (interval constants)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192

/-- At the original price, all actual failures obey the barrier. This
includes discounted buyers. No hypothesis about which gate issued b. -/
theorem original {b : ℕ} (active : Active old b) :
    Survives (2^2119) b b ∨ Survives (2^2119) b (9*b-1) := by
  have lower : b ≤ old b := by
    rcases (two_original active).2 with h | h
    · exact h.ge
    · rw [h]
      exact Nat.le_mul_of_pos_left b lp
  obtain ⟨⟨pos,_⟩,R,inv,below,bad⟩ := active
  have pay : Paid R (2^2119) b := by
    intro y p room
    have h : Row314SharperInterval.A*(38*y) ≤ old b := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ constants.2.2.1.le).trans (room.trans lower)
    exact interval Row314SharperInterval.old inv h below y p le_rfl
  rcases fixed_side inv pay bad with left | right
  · exact Or.inl (left b pos Iff.rfl)
  · exact Or.inr (right _ (by omega : 0<9*b-1) Iff.rfl)

/-- An unmarked Shield gets the larger terminal interval. -/
theorem retained {b : ℕ} (active : Active old b) (fee : L*b ≤ old b) :
    Survives (2^1760) b b ∨ Survives (2^1760) b (9*b-1) := by
  obtain ⟨⟨pos,_⟩,R,inv,below,bad⟩ := active
  have pay : Paid R (2^1760) b := by
    intro y p room
    have h : Row314SharperInterval.A*(38*y) ≤ old b := by
      rw [← Nat.mul_assoc]
      refine (Nat.mul_le_mul_right y constants.2.2.2.2).trans ?_
      refine le_trans ?_ fee
      calc
        _ = L*(2^1760*y) := by unfold L; ac_rfl
        _ ≤ L*b := Nat.mul_le_mul_left _ room
    exact interval Row314SharperInterval.old inv h below y p le_rfl
  rcases fixed_side inv pay bad with left | right
  · exact Or.inl (left b pos Iff.rfl)
  · exact Or.inr (right _ (by omega : 0<9*b-1) Iff.rfl)

/-- Exits may use completely different clocks. -/
theorem original_pay {b : ℕ} (valid : Valid b)
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P b)
    (left : ¬Survives (2^2119) b b) (right : ¬Survives (2^2119) b (9*b-1)) :
    Q P b := by
  by_contra bad
  exact (original ⟨valid,P,inv,below,bad⟩).elim left right

#print axioms original
#print axioms retained
#print axioms original_pay
end CollatzConjecture.Axis36Barrier
