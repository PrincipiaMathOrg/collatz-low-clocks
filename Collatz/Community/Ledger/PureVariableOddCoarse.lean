import Collatz.Community.Ledger.PureVariableOddPhase

namespace CollatzConjecture.PureVariableOddCoarse

private theorem expMod (m i j : ℕ)
    (eq : (2:ℕ)^i ≡ 2^j [MOD 3^(m+2)]) : i ≡ j [MOD 6*3^m] := by
  let u : (ZMod (3^(m+2)))ˣ :=
    ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (m+2))
  have ho : orderOf u=6*3^m := by
    have hh := Monks.order_two_ternary (m+1)
    change orderOf u=2*3^(m+1) at hh
    rw [hh,pow_succ]
    ring
  have hcast : (((2:ℕ)^i : ℕ) : ZMod (3^(m+2))) = (((2:ℕ)^j : ℕ) : ZMod (3^(m+2))) :=
    (ZMod.natCast_eq_natCast_iff ..).2 eq
  have hv : (u : ZMod (3^(m+2)))=2 := ZMod.coe_unitOfCoprime _ _
  have ee : u^i=u^j := by
    apply Units.ext
    simpa [hv] using hcast
  have step := pow_orderOf_eq_one u
  rw [ho] at step
  have red (k : ℕ) : u^k=u^(k%(6*3^m)) := by
    conv_lhs => rw [←Nat.mod_add_div k (6*3^m),pow_add,pow_mul,step,one_pow,mul_one]
  rw [red i,red j] at ee
  have low (k : ℕ) : k%(6*3^m)<orderOf u := by
    rw [ho]
    exact Nat.mod_lt _ (by positivity)
  exact pow_injOn_Iio_orderOf (low i) (low j) ee

theorem gradeMod (m a t r : ℕ)
    (eq : (2:ℕ)^(a+66*t) ≡ 2^(a+66*r) [MOD 3^(m+2)]) :
    t ≡ r [MOD 3^m] := by
  have ex := expMod m _ _ eq
  have ex1 : 66*t ≡ 66*r [MOD 6*3^m] := by
    first
    | exact Nat.ModEq.add_left_cancel' _ ex
    | exact Nat.ModEq.add_left_cancel ex
    | exact Nat.ModEq.add_left_cancel' ex
  change (66*t)%(6*3^m)=(66*r)%(6*3^m) at ex1
  rw [show 66*t=6*(11*t) by ring,show 66*r=6*(11*r) by ring,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at ex1
  have ex2 : 11*t ≡ 11*r [MOD 3^m] := by
    change (11*t)%3^m=(11*r)%3^m
    omega
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 11).pow_left m) ex2

#print axioms gradeMod
end CollatzConjecture.PureVariableOddCoarse
