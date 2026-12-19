import Collatz.Community.Ledger.WalletFullBinary
namespace CollatzConjecture.WalletFullBinaryCost
open WalletFullBinary (buyer arg small address Buys)
open WalletRayFortyTwoForms (B q n)
open WalletRayFortyZero (Hit)
set_option exponentiation.threshold 10000
set_option maxHeartbeats 500000
def Good (w : ℕ):=2^2125∣9*small w+20
private theorem transfer {d w R : ℕ} (late : 2125 ≤ d) (eq : w≡address R [MOD 2^d]) : Good w ↔ Hit R:=by
  have at_: w≡address R [MOD 2^2125]:=eq.of_dvd (pow_dvd_pow 2 late)
  have moved : small w≡n R [MOD 2^2125]:=by
    rw [←(WalletFullBinary.root R).2];exact (at_.mul_left 14348907).add_left 6133283
  have line:=(moved.mul_left 9).add_right 20
  unfold Good Hit;rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨fun a=>line.symm.trans a,fun a=>line.trans a⟩
theorem exact {d w m : ℕ} (mo : Odd m) (lo : 2125 ≤ d) (hi : d ≤ 2126) : Buys w d m ↔ Good w:=by
  obtain ⟨R,eq⟩:=WalletFullBinary.lift w d
  have core:=WalletRayFortyUnique.fixed (seed:=R) (d:=d) (m:=1) (by decide) lo hi
  simp only [Nat.mul_one] at core
  exact (WalletFullBinary.same mo eq).trans (core.trans (transfer lo eq).symm)
theorem before {d w m : ℕ} (mo : Odd m) (small : d ≤ 2124) : ¬Buys w d m:=by
  obtain ⟨R,eq⟩:=WalletFullBinary.lift w d
  have no:=WalletRayFortyThreshold.impossible small R 1 (by decide)
  simp only [Nat.mul_one] at no
  exact fun h=>no ((WalletFullBinary.same mo eq).mp h)
#print axioms exact
end CollatzConjecture.WalletFullBinaryCost
