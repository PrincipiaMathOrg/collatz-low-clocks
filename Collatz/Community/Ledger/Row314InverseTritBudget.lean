import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.Row314OriginalUniversalFloor

namespace CollatzConjecture.Row314InverseTritBudget
open Function
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option exponentiation.threshold 4096

theorem cost {r z t b : ℕ} (cap : 32*(2^2131*r) ≤ z) (eqn : 32*b=5+z*t) :
    2^2131*(r*t-1) ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
  calc
    32*(2^2131*(r*t-1)) ≤ 32*(2^2131*(r*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (32*(2^2131*r))*t := by simp only [Nat.mul_assoc]
    _ ≤ z*t := Nat.mul_le_mul_right t cap
    _ ≤ 32*b := by omega

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b x : ℕ} (below : Below old P b) (xp : 0 < x) (room : 2^2131*x ≤ b) : P x ↔ P 1 := by
  have h : Row314SharperInterval.A*(196609*x) ≤ old b := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right x Row314SharperInterval.arithmetic.2.2.2).trans
      (room.trans (Row314OriginalUniversalFloor.original_floor b))
  exact Row314SharperInterval.interval Row314SharperInterval.old inv h below x xp le_rfl

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j x y : ℕ) (e : shortcutStep^[j] x=y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

theorem from_predecessors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b x y i j : ℕ} (below : Below old P b) (xp : 0 < x) (yp : 0 < y)
    (lx : 2^2131*x ≤ b) (ly : 2^2131*y ≤ b)
    (l : shortcutStep^[i] x=b) (r : shortcutStep^[j] y=9*b-1) : Q P b :=
  ((along inv i x b l).symm.trans (label inv below xp lx)).trans
    ((label inv below yp ly).symm.trans (along inv j y (9*b-1) r))

#print axioms cost
#print axioms from_predecessors
end CollatzConjecture.Row314InverseTritBudget
