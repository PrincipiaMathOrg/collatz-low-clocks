import Collatz.Community.Ledger.WalletWholeH1
namespace CollatzConjecture.WalletWholePairZero
open WalletWholeH1 (b low high)
open WalletSuffixKernel (M)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxRecDepth 6500
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10000
def Hit (q : ℕ) :=2^2138∣81*low q+266
theorem join {k j x y z : ℕ} (pre : shortcutStep^[j] x=y) (tail : shortcutStep^[k] y=z) :
    shortcutStep^[k+j] x=z :=(Function.iterate_add_apply ..).trans ((congrArg (shortcutStep^[k]) pre).trans tail)
theorem cell (seed m : ℕ) (odd : Odd m) :
    ∃ r<2^2138,∀ n,Hit (seed+m*(r+2^2138*n)) :=by
  have os : Odd (59049*m):=(show Odd (59049:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,w,all⟩:=WalletSuffixKernel.residue (81*low seed+266) (59049*m) 2138 os
  refine ⟨r,rb,?_⟩
  intro n;refine ⟨w+59049*m*n,?_⟩
  rw [←all n];dsimp [low];ring
theorem price {X B u g R : ℕ} (core : 81*X+266=2^g*u) (base : 81*X+266≤110*B)
    (bp : 0<B) (cheap : 110*R<2^g) : R*u<B :=by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^g)
  calc
    _ = R*(2^g*u) :=by ring
    _ = R*(81*X+266) :=by rw [core]
    _ ≤ R*(110*B) :=Nat.mul_le_mul_left _ base
    _ = (110*R)*B :=by ring
    _ < _ :=Nat.mul_lt_mul_of_pos_right cheap bp
end CollatzConjecture.WalletWholePairZero
