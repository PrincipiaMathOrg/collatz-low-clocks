import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
namespace CollatzConjecture.Remaining729ExactPhase

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem cofactor (k : ℕ) : (k%2=0 ∧ ∃ x,x%9=1 ∧ 531441*x+6703253=524288*(256+288*k)) ↔
    ∃ q,k=454880+1062882*q := by
  constructor
  · rintro ⟨even,x,xr,h⟩
    have key : 16777216*k ≡ 16777216*454880 [MOD 531441] := by
      have d:=Nat.mod_add_div x 9
      rw [xr] at d
      have e : 16777216*k+14109226=531441*(x/9) := by omega
      have z : 16777216*k+14109226 ≡ 16777216*454880+14109226 [MOD 531441] := by
        rw [e]
        change (531441*(x/9))%531441=(16777216*454880+14109226)%531441
        rw [Nat.mul_mod_right]
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 14109226) z
    have cop : Nat.gcd 531441 16777216=1 := by decide +kernel
    have reduced:=Nat.ModEq.cancel_left_of_coprime cop key
    change k%531441=454880%531441 at reduced
    have div:=Nat.mod_add_div k 531441
    refine ⟨(k/531441)/2,?_⟩
    clear key cop h xr x
    omega
  rintro ⟨q,rfl⟩
  exact ⟨by omega,129242395+301989888*q,by omega,by omega⟩

private abbrev m := 4782969
private def two : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (by decide +kernel)
private theorem cast_powers (a b : ℕ) : two^a=two^b ↔ (2:ℕ)^a ≡ 2^b [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · intro h
    have eq:=congrArg (fun u:(ZMod m)ˣ=>(u:ZMod m)) h
    simpa only [Units.val_pow_eq_pow_val,two,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using eq
  · intro h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,two,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using h

private theorem order : orderOf (two^54)=59049 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (p:=3) (n:=9)
  · rw [←pow_mul,←pow_zero two,(cast_powers _ _)]
    change ¬(2^(54*3^9))%m=(2^0)%m
    rw [←Nat.powMod_def];decide +kernel
  · rw [←pow_mul,←pow_zero two,(cast_powers _ _)]
    change (2^(54*3^(9+1)))%m=(2^0)%m
    rw [←Nat.powMod_def];decide +kernel

theorem exponent (s : ℕ) : (2:ℕ)^(770+54*s) ≡ 2^(770+54*10935) [MOD m] ↔ s%59049=10935 := by
  rw [←cast_powers, pow_add,pow_add, mul_right_inj, pow_mul, pow_mul, pow_eq_pow_iff_modEq,order]
  rfl

#print axioms cofactor
#print axioms exponent
end CollatzConjecture.Remaining729ExactPhase
