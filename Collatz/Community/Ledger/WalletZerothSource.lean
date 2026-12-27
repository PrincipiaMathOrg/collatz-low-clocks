import Collatz.Community.Ledger.WalletStaticOwnerReference
namespace CollatzConjecture.WalletZerothSource
set_option exponentiation.threshold 1200
open WalletWholeCalledExit (Y O)
def v (n : ℕ) := 2478712805931 + 68630377364883*n
def C (n : ℕ) := 78681401838564412006450 + 2178523581616950626746368*n
def offset : ℕ := 1008719901189616355224568782270896232005023317105714473259681726935320435574161146906

theorem ticket (n : ℕ) : C n=170422476850+61917364224*(1270748566650+35184372088832*n) := by
  unfold C
  omega

theorem price (n : ℕ) : C n<O (v n) := by unfold C O v;omega

theorem row (n : ℕ) : C n%9=1 := by unfold C;omega

theorem pos (n : ℕ) : 0<C n := by unfold C;omega

theorem raw {n U X : ℕ} (h : Y (v n)+112=2^199*U) (s : 3^130*U=5+X) :
    3^175 * C n + offset = 2^264 * X := by
  unfold Y v at h
  unfold C offset
  norm_num at h s ⊢
  linarith only [h,s]

#print axioms ticket
#print axioms raw
end CollatzConjecture.WalletZerothSource
