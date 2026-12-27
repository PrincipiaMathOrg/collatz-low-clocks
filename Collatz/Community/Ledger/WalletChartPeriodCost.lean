import Collatz.Community.Ledger.WalletFarClockPhysical
import Collatz.Community.Ledger.WalletFaultReciprocals
namespace CollatzConjecture.WalletChartPeriodCost
open WalletPositiveFareFloor (Path)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem least_add {j h x y} (p:Path j h x y):3^h*x≤2^j*(y-1)+2^h:=by
  induction p with
  | nil=>simp
  | @odd j h x y z prev eq ih=>
    have he:(2:ℤ)^h≤2^j:=pow_le_pow_right₀ (by decide) (WalletFarClockPhysical.h_le prev)
    rw [pow_succ,pow_succ,pow_succ]
    linear_combination 3*ih-2^j*eq+he
  | @even j h x y z prev eq ih=>
    rw [pow_succ];linear_combination ih-2^j*eq

theorem most_add {j h x y} (p:Path j h x y):2^j*y≤3^h*(x-1)+3^j:=by
  induction p with
  | nil=>simp
  | @odd j h x y z prev eq ih=>
    rw [pow_succ,pow_succ 3 h,pow_succ 3 j]
    linear_combination 3*ih+2^j*eq
  | @even j h x y z prev eq ih=>
    have le:(2:ℤ)^j≤3^j:=pow_le_pow_left₀ (by decide) (by decide) _
    have pos:0≤(3:ℤ)^j:=by positivity
    rw [pow_succ,pow_succ]
    linear_combination ih+2^j*eq+le+pos

theorem maximal_run {v:ℕ} (vp:0<v) (i:ℕ):2^i*(T^[i] v)≤4^(O i v)*v:=by
  induction i with
  | zero=>simp [shortcutOddCount]
  | succ i ih=>
    let y:=T^[i] v
    have yp:0<y:=WalletFaultReciprocals.positive vp i
    rw [Function.iterate_succ_apply',shortcutOddCount_add]
    change 2^(i+1)*T y ≤4^(O i v+O 1 y)*v
    by_cases e:Even y
    · have eq:2*T y=y:=by simp [shortcutStep,e];rw [Nat.even_iff] at e;omega
      simp only [shortcutOddCount,e,if_true,Nat.zero_add,Nat.add_zero,pow_succ]
      rw [Nat.mul_assoc,eq];exact ih
    · have eq:2*T y≤4*y:=by simp [shortcutStep,e];omega
      simp only [shortcutOddCount,e,if_false,Nat.zero_add,pow_succ]
      have up:=Nat.mul_le_mul_left (2^i) eq
      dsimp [y] at up
      linear_combination up+4*ih

theorem expensive_cycle {v p:ℕ} (big:3^12<v) (pp:0<p) (period:T^[p] v=v):
    3^(O p v)*(16*v+15)≤16*2^p*v:=by
  have vp:0<v:=by omega
  have path:=WalletChartSignedReplay.actual p v
  rw [period] at path
  have gain:(3:ℕ)^(O p v)<2^p:=by exact_mod_cast WalletPositiveFareFloor.positive_period path (by positivity) pp
  have many:7≤O p v:=by
    by_contra! few
    have up:=maximal_run vp p
    rw [period] at up
    have le:=Nat.le_of_mul_le_mul_right up vp
    have six:4^(O p v)≤4^6:=Nat.pow_le_pow_right (by decide) (by omega)
    have time:p≤12:=by
      by_contra! no
      have lo:2^13≤(2:ℕ)^p:=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have cs:3^p≤(3:ℕ)^12:=Nat.pow_le_pow_right (by decide) time
    have aff:2^p*(v+1)≤3^(O p v)*v+3^p:=by
      have h:=most_add path
      simp only [add_sub_cancel_right] at h
      exact_mod_cast h
    have cost:=Nat.mul_le_mul_right v (Nat.succ_le_of_lt gain)
    nlinarith only [aff,cost,cs,big,Nat.zero_le (2^p)]
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le many
  have rat:16*2^(O p v)≤(3:ℕ)^(O p v):=by
    rw [hs,pow_add,pow_add]
    have a:16*2^7≤(3:ℕ)^7:=by decide
    have b:(2:ℕ)^s≤3^s:=Nat.pow_le_pow_left (by decide) _
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul a b
  have affine:3^(O p v)*(v+1)≤2^p*v+2^(O p v):=by
    have h:=least_add path
    simp only [add_sub_cancel_right] at h;exact_mod_cast h
  nlinarith only [affine,rat]

#print axioms expensive_cycle
end CollatzConjecture.WalletChartPeriodCost
