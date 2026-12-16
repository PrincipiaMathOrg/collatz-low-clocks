import Collatz.Community.Ledger.WalletTwoPlacePrice
namespace CollatzConjecture.WalletForwardBoundary
open WalletWholeCalledExit (B Y)
open WalletInverseSquare (oddMoves)
local notation "T" =>shortcutStep
set_option maxHeartbeats 1500000

private theorem transfer {s d y n b e : ℕ} (dy : 0 < d) (yp : 0 < y)
    (chart : 10460353203*b+19694071892=268435456*y)
    (lower : s*y ≤ d*n) (upper : d*n ≤ s*y+e)
    (large : 10460353203*e+19694071892*d ≤ y) :
    n ≤ b ↔ 10460353203*s < 268435456*d :=by
  constructor
  · intro fit
    by_contra! bad
    have py:=Nat.mul_le_mul_right y bad
    have dn:=Nat.mul_le_mul_left d fit
    have ch:=congrArg (fun x:ℕ=>d*x) chart
    nlinarith only [py,dn,lower,ch,dy]
  · intro cost
    by_contra! bad
    have py:=Nat.mul_le_mul_right y (show 10460353203*s+1 ≤ 268435456*d by omega)
    have dn:=Nat.mul_le_mul_left d (show b+1 ≤ n by omega)
    have ch:=congrArg (fun x:ℕ=>d*x) chart
    nlinarith only [py,dn,upper,ch,large,dy]

theorem exact_hit {L v j : ℕ} (time : j ≤ L) (size : 3^L ≤ 84*v) :
    T^[j] (Y v) ≤ 2*B v ↔ 3^(21+oddMoves (Y v) j) < 2^(28+j) :=by
  have ch:10460353203*(2*B v)+19694071892=268435456*Y v :=by unfold B Y;omega
  have lo:=WalletTwoPlacePrice.lower j (Y v)
  have up:=WalletInverseFirstPrice.grow j (Y v)
  have raw:2^j*T^[j] (Y v) ≤ 3^(oddMoves (Y v) j)*Y v+3^j :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans up
  have limit:3^j ≤ 3^L :=Nat.pow_le_pow_right (by decide) time
  have two:(2:ℕ)^j ≤ 3^j:=Nat.pow_le_pow_left (by decide) j
  have ample:10460353203*3^j+19694071892*2^j ≤ Y v :=by unfold Y;omega
  have got:=transfer (by positivity) (show 0 < Y v by unfold Y;omega) ch lo raw ample
  simpa only [pow_add,show (3:ℕ)^21=10460353203 by decide,show (2:ℕ)^28=268435456 by decide] using got

#print axioms exact_hit
end CollatzConjecture.WalletForwardBoundary
