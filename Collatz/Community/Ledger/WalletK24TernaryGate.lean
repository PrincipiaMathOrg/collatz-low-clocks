import Collatz.Community.Ledger.WalletCriticalSampleCheck
namespace CollatzConjecture.WalletK24TernaryGate
open WalletCriticalSampleCheck (axis)
open WalletLadderWords (C up)
open WalletDifferentPermanent (run eqT)
local notation "T" => shortcutStep
def owner (z:ℕ):ℕ:=axis .k24 (4235+19683*z)
def donor (z:ℕ):ℕ:=C (31011528329585437+144115188075855872*z)
def A:ℕ:=owner 0
def B:ℕ:=donor 0
def S:ℕ:=190210142896128*4096*19683
def V:ℕ:=61917364224*144115188075855872
theorem ds (z:ℕ):donor z=B+V*z:=by unfold B donor V C;ring
theorem os (z:ℕ):owner z=A+S*z:=by unfold A owner S axis WalletCriticalSampleCheck.A WalletCriticalSampleCheck.S;ring
theorem verified (z:ℕ):donor z<2^30*owner z ∧ T^[42] (owner z)=T^[77] (donor z) ∧ T^[42] (up (owner z))=T^[77] (up (donor z)):=by
  have tests:run 42 A=run 77 B ∧ run 42 (A+S)=run 77 (B+V) ∧
      run 42 (up A)=run 77 (up B) ∧ run 42 (up A+9*S)=run 77 (up B+9*V):=by decide +kernel
  simp only [eqT] at tests
  have bp:0<B:=by decide
  have ap:0<A:=by decide
  rw [os,ds,WalletDifferentSeeds.up_add _ _ ap,WalletDifferentSeeds.up_add _ _ bp,←Nat.mul_assoc,←Nat.mul_assoc]
  refine ⟨?_,WalletGateSheet.equal_on_ray (by decide:2^42∣S) (by decide:2^77∣V) tests.1 tests.2.1 z,
    WalletGateSheet.equal_on_ray (by decide:2^42∣9*S) (by decide:2^77∣9*V) tests.2.2.1 tests.2.2.2 z⟩
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le (by decide:B<2^30*A) (Nat.mul_le_mul_right _ (by decide:V≤2^30*S))
#print axioms verified
end CollatzConjecture.WalletK24TernaryGate
