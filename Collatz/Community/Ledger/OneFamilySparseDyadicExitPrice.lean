import Collatz.Community.Ledger.OneFamilySparseOddExit
import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers

namespace CollatzConjecture.OneFamilySparseDyadicExitPrice
open Function OneFamilyChainEndToEnd OneFamilySparseVariableClockBuyers
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

private theorem at_exit (a s h f g j : ℕ) (pos : 0<f)
    (run : replay h a s = some (f-1,g))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    P (a+s*j) ↔ P (f+g*j-1) := by
  have edge := result h a s (f-1) g j run
  rw [show f-1+g*j = f+g*j-1 by omega] at edge
  exact move (k := 0) inv edge

theorem affordable_half (a s b d h f g : ℕ) (p : Arm)
    (size : 2<f) (fee : 196609*f ≤ 2*b) (rate : 196609*g ≤ 2*d)
    (run : replay h a s = some (f-1,g))
    (hi : armOK b d (2*f-1) (2*g) p = true)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : P (a+s*j) ↔ P 1 := by
  have budget : 196609*(f+g*j) ≤ 2*(b+d*j) := by
    calc
      196609*(f+g*j) = 196609*f+(196609*g)*j := by ring
      _ ≤ 2*b+(2*d)*j := Nat.add_le_add fee (Nat.mul_le_mul_right j rate)
      _ = 2*(b+d*j) := by ring
  refine (at_exit a s h f g j (by omega) run inv).trans
    (OneFamilySparseOddExit.label_of_flanks _ (by omega) inv ?_ ?_ ?_)
  · intro odd
    exact price inv below (by omega) (by omega)
  · intro even
    exact price inv below (by omega) (by omega)
  · intro even
    have eqn : 2*(f+g*j)-1 = (2*f-1)+(2*g)*j := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    rw [eqn]
    exact OneFamilySparseVariableClockBuyers.label _ _ _ _ _ hi j inv below

theorem purchased_flanks (a s b d h l q : ℕ) (low high : Arm) (pos : 0<l)
    (run : replay h a s = some (2*l-1,2*q))
    (lo : armOK b d (l-1) q low = true)
    (hi : armOK b d (4*l-1) (4*q) high = true)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : P (a+s*j) ↔ P 1 := by
  have mid := at_exit a s h (2*l) (2*q) j (by omega) run inv
  rw [show 2*l+(2*q)*j-1=2*(l+q*j)-1 by simp only [Nat.mul_add, Nat.mul_assoc]] at mid
  rcases OneFamilySparseOddExit.flanks (l+q*j) (by omega) inv with left | right
  · have eqn : l+q*j-1=(l-1)+q*j := by omega
    rw [eqn] at left
    exact mid.trans (left.trans (OneFamilySparseVariableClockBuyers.label _ _ _ _ _ lo j inv below))
  · have eqn : 4*(l+q*j)-1=(4*l-1)+(4*q)*j := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    rw [eqn] at right
    exact mid.trans (right.trans (OneFamilySparseVariableClockBuyers.label _ _ _ _ _ hi j inv below))

#print axioms affordable_half
#print axioms purchased_flanks
end CollatzConjecture.OneFamilySparseDyadicExitPrice
