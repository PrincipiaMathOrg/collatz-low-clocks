import Collatz.Community.Ledger.BoundedActualInversePrefixNow
import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreTwoOddTerminalCoreNow
open Function
open BoundedActualInversePrefixNow (inverse_block)
set_option maxHeartbeats 4000000

/-- A pair of positive literal inverse odd blocks after the first
actual odd tick. The two cleared equalities certify the exact contact.
The cash bound saves two bits relative to the total inverse clock. -/
theorem two_odd (x v u a j k : ℕ) (hx : 1<x) (ho : x%2=1)
    (hj : 0<j) (hjo : j%2=1) (hk : 0<k) (hK : 3≤a+j+k)
    (b1 : 3*v+1=2^j*shortcutStep x) (b2 : 3*u+1=2^k*v) :
    x≤2^a*u ∧ 2^a*u<2^(a+j+k-2)*x ∧
      shortcutStep^[a+j+k] (2^a*u)=shortcutStep x := by
  let Z := shortcutStep x
  have hZ : 2*Z=3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one ho
  change 3*v+1=2^j*Z at b1
  have j2 : (2:ℕ)≤2^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hj
  have k2 : (2:ℕ)≤2^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hk
  have vge : x≤v := by
    have h := Nat.mul_le_mul_right Z j2
    rw [hZ,←b1] at h
    omega
  have ay : u≤2^a*u := by
    have h : 1≤(2:ℕ)^a := Nat.pow_pos (by decide)
    simpa only [one_mul] using Nat.mul_le_mul_right u h
  have yge : x≤2^a*u := by
    by_cases h3 : 3≤j
    · have jp : (8:ℕ)≤2^j := by
        change (2:ℕ)^3≤2^j
        exact Nat.pow_le_pow_right (by decide) h3
      have vv := Nat.mul_le_mul_right Z jp
      rw [←b1] at vv
      have hz8 : 8*Z=4*(3*x+1) := by rw [←hZ];ring
      have vg : 4*x≤v := by omega
      have uu := Nat.mul_le_mul_right v k2
      rw [←b2] at uu
      exact (by omega : x≤u).trans ay
    · have j1 : j=1 := by omega
      by_cases kge : 2≤k
      · have kp : (4:ℕ)≤2^k := by
          change (2:ℕ)^2≤2^k
          exact Nat.pow_le_pow_right (by decide) kge
        have ug := Nat.mul_le_mul_right v kp
        rw [←b2] at ug
        exact (by omega : x≤u).trans ay
      · have k1 : k=1 := by omega
        have ap : (2:ℕ)≤2^a := by
          have ha : 1≤a := by omega
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) ha
        have h := Nat.mul_le_mul_right u ap
        rw [k1,pow_one] at b2
        omega
  have he : (2:ℕ)^(a+j+k)*Z=9*(2^a*u)+2^a*(2^k+3) := calc
    _ = 2^a*(2^k*(2^j*Z)) := by rw [pow_add,pow_add];ring
    _ = 2^a*(2^k*(3*v+1)) := by rw [b1]
    _ = 2^a*(3*(2^k*v)+2^k) := by ring
    _ = _ := by rw [←b2];ring
  have Zlt : Z<2*x := by omega
  have hlt := Nat.mul_lt_mul_of_pos_left Zlt (by positivity : 0<(2:ℕ)^(a+j+k))
  rw [he] at hlt
  have pwr : (2:ℕ)^(a+j+k)*(2*x)=8*(2^(a+j+k-2)*x) := by
    conv_lhs => rw [show a+j+k=(a+j+k-2)+2 by omega,pow_add]
    norm_num <;> ring
  rw [pwr] at hlt
  have yl : 2^a*u<2^(a+j+k-2)*x := by omega
  refine ⟨yge,yl,?_⟩
  have hit1 := inverse_block v Z j hj b1
  have hit2 := inverse_block u v k hk b2
  rw [show a+j+k=(j+k)+a by omega,iterate_add_apply,shortcutIterate_two_pow_mul,
    iterate_add_apply,hit2,hit1]

#print axioms two_odd
end CollatzConjecture.WeightedCentreTwoOddTerminalCoreNow
