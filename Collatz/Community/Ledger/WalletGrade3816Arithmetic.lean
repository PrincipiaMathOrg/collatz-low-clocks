import Collatz.Community.Ledger.WalletFixedReleasePorts
namespace CollatzConjecture.WalletGrade3816Arithmetic
open WalletWholeCalledExit (Y O)
set_option maxHeartbeats 600000
set_option exponentiation.threshold 5000

def C (n : ℕ) := 2710+6561*(n/531441)

theorem form {n U : ℕ} (shell : 3^130*U=5+2^3813*n) :
    14+81*C n=n :=by
  have div : 531441 ∣ 5+2^3813*n:=by
    rw [←shell]
    exact dvd_mul_of_dvd_left (by decide +kernel) _
  have together : 5+2^3813*n ≡ 5+2^3813*219524 [MOD 531441]:=
    div.modEq_zero_nat.trans (by decide +kernel)
  have reduce : n ≡ 219524 [MOD 531441]:=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel) (Nat.ModEq.add_left_cancel' 5 together)
  have val:=Nat.mod_add_div n 531441
  change n%531441=219524 at reduce
  rw [reduce] at val
  calc
    _ = 219524+531441*(n/531441) :=by unfold C;ring
    _ = n :=val

theorem row {n U : ℕ} (shell : 3^130*U=5+2^3813*n) (low : 64∣n) :
    C n%419904=396370 :=by
  have af:=form shell
  have together : 14+81*C n ≡ 14+81*396370 [MOD 64]:=by
    rw [af]
    exact low.modEq_zero_nat.trans (by decide +kernel)
  have one : C n ≡ 396370 [MOD 64]:=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel) (Nat.ModEq.add_left_cancel' 14 together)
  have two : C n ≡ 396370 [MOD 6561]:=by unfold C Nat.ModEq;simp [Nat.add_mod]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 64 6561)).mp ⟨one,two⟩

theorem cash {n U v : ℕ} (shell : 3^130*U=5+2^3813*n) (head : Y v+112=2^199*U) :
    2^128*C n < O v :=by
  have form:=form shell
  have linear : 3^130*(Y v+112)=2^199*5+2^4012*n :=by
    rw [head,show 3^130*(2^199*U)=2^199*(3^130*U) by ring,shell]
    ring
  unfold Y at linear
  unfold O
  norm_num at linear ⊢
  clear shell head
  linarith only [linear,form,Nat.zero_le v]

#print axioms form
#print axioms row
#print axioms cash
end CollatzConjecture.WalletGrade3816Arithmetic
