import Mathlib.Tactic
namespace CollatzConjecture.WalletFaultNoDescent
theorem odd_charge {i s h k C z y:ℕ} (before:3^h*C≤2^i*z)
    (after:3^k*(3*z+1)≤2^(s+1)*y):
    (3*z+1)*3^(h+1+k)*C≤(3*z)*2^(i+1+s)*y:=by
  calc
    _=((3*z+1)*3^k*3)*(3^h*C):=by rw [pow_add,pow_succ];ring
    _≤((3*z+1)*3^k*3)*(2^i*z):=Nat.mul_le_mul_left _ before
    _=(2^i*(3*z))*(3^k*(3*z+1)):=by ring
    _≤(2^i*(3*z))*(2^(s+1)*y):=Nat.mul_le_mul_left _ after
    _=_:=by simp only [pow_add,pow_one];ring
theorem odd_floor {C B z y a S W H J g x A R:ℕ}
    (ay:a*A≤S*x) (shape:B=A+S*R) (target:y=x+a*R)
    (cost:W*B≤2^g*C) (strict:2^g*a*2^J<W*S*3^H)
    (charge:(3*z+1)*3^H*C≤(3*z)*2^J*y) (pos:0<z) (yp:0<y) (Wp:0<W):
    a*B<3*z*(S*x-a*A):=by
  have diff:S*x-a*A+a*A=S*x:=Nat.sub_add_cancel ay
  have ep:(3^H*W)*(a*((3*z+1)*B))<(3^H*W)*(3*z*S*y):=by
    calc
      _=(a*(3*z+1)*3^H)*(W*B):=by ring
      _≤(a*(3*z+1)*3^H)*(2^g*C):=Nat.mul_le_mul_left _ cost
      _=(a*2^g)*((3*z+1)*3^H*C):=by ring
      _≤(a*2^g)*((3*z)*2^J*y):=Nat.mul_le_mul_left _ charge
      _=(2^g*a*2^J)*(3*z*y):=by ring
      _<(W*S*3^H)*(3*z*y):=Nat.mul_lt_mul_of_pos_right strict (by positivity)
      _=_:=by ring
  have got:=Nat.lt_of_mul_lt_mul_left ep
  rw [target,shape] at got
  rw [shape]
  linear_combination got-3*z*diff
#print axioms odd_floor
end CollatzConjecture.WalletFaultNoDescent
