import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletHighGradeTariff
private theorem periodic (k x n : ℕ) : shortcutSlope k (x+2^k*n)=shortcutSlope k x :=by
  let f:=shortcutStep^[k]
  have delta : f (x+2^k*n)+shortcutSlope k (x+2^k*n)=f x+shortcutSlope k x*n+shortcutSlope k x :=calc
    _ = f ((x+2^k*n)+2^k) :=by
      have plus:=shortcutIterate_add_pow k (x+2^k*n) 1
      simpa only [Nat.mul_one] using plus.symm
    _ = f (x+2^k*(n+1)) :=congrArg f (by ring)
    _ = _ :=(shortcutIterate_add_pow k x (n+1)).trans (by ring)
  have base : f (x+2^k*n)=f x+shortcutSlope k x*n:=shortcutIterate_add_pow k x n
  rw [base] at delta;omega
private theorem product (j k x : ℕ) : shortcutSlope (j+k) x=shortcutSlope j x*shortcutSlope k (shortcutStep^[j] x) :=by
  induction j generalizing x with
  | zero=>simp [shortcutSlope]
  | succ j ih=>
    rw [Nat.succ_add,shortcutSlope,shortcutSlope,ih,Function.iterate_succ_apply];ring
private theorem upper (j n : ℕ) : shortcutSlope j n ≤ 3^j := by
  induction j generalizing n with
  | zero => simp [shortcutSlope]
  | succ j ih =>
    rw [shortcutSlope,pow_succ, Nat.mul_comm (3^j)]
    exact Nat.mul_le_mul (by split <;> decide) (ih _)

theorem two_even {e n : ℕ} (he : 5≤e) (addr : n%32=18 ∨ n%32=1) :
    shortcutSlope e n ≤ 3^(e-2) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le he
  have first : shortcutSlope 5 n=27 := by
    have shape := Nat.mod_add_div n 32
    rcases addr with a|a
    all_goals rw [a] at shape
              rw [←shape,show (32:ℕ)=2^5 by decide,periodic]
              decide +kernel
  rw [product,first,show 5+j-2=3+j by omega,pow_add]
  exact Nat.mul_le_mul_left 27 (upper _ _)

theorem strict_fee {e w n factor : ℕ} (he : 5≤e) (hw : 2≤w)
    (addr : n%32=18 ∨ n%32=1) (f : factor≤9)
    (grade : 3^28≤factor*3^w*shortcutSlope e n) :
    2304*3^30 < 2^30*(2^e*3^w) := by
  have step := two_even he addr
  have limit := Nat.mul_le_mul (Nat.mul_le_mul_right (3^w) f) step
  have shape : 9*3^w*3^(e-2)=3^(w+e) := by
    have de : w+e = w+(e-2)+2 := by omega
    rw [de,pow_add,pow_add];ring
  rw [shape] at limit
  have length : 28≤w+e := by
    by_contra! small
    exact (Nat.pow_lt_pow_right (by decide : 1<3) small).not_ge (grade.trans limit)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hw
  have minPower : 2^26≤2^(e+j) := Nat.pow_le_pow_right (by decide) (by omega)
  have lower : 9*2^26≤2^e*3^(2+j) := calc
    9*2^26 ≤ 9*2^(e+j) := Nat.mul_le_mul_left 9 minPower
    _ = 9*(2^e*2^j) := by rw [pow_add]
    _ ≤ 9*(2^e*3^j) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
    _ = _ := by rw [pow_add];ring
  exact (by decide +kernel : 2304*3^30<2^30*(9*2^26)).trans_le (Nat.mul_le_mul_left _ lower)
#print axioms strict_fee
end CollatzConjecture.WalletHighGradeTariff
