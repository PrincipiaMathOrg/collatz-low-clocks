import Collatz.Community.Ledger.B09OddGap

namespace CollatzConjecture.B09GapPrice
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09OddGap

def upper (m k : ℕ) := 2^m*4^k
def lower (m k : ℕ) := 3^m*3^k

theorem scale {m k : ℕ} (h : 3*m≤2*k) : lower m k ≤ upper m k := by
  unfold lower upper
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    match m with
    | 0 => simpa using Nat.pow_le_pow_left (show 3≤4 by decide) k
    | 1 =>
      obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
      rw [pow_add,pow_add]
      have := Nat.pow_le_pow_left (show 3≤4 by decide) j
      norm_num;omega
    | m+2 =>
      obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
      have z := ih m (by omega) (k:=j) (by omega)
      rw [show 3^(m+2)*3^(j+3)=243*(3^m*3^j) by rw [pow_add,pow_add];ring,
          show 2^(m+2)*4^(j+3)=256*(2^m*4^j) by rw [pow_add,pow_add];ring]
      omega

theorem offset {m k : ℕ} (r : ℕ) (h : 3*m+2*r≤2*k) :
    4^r*lower m k ≤ 3^r*upper m k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+r := ⟨k-r,by omega⟩
  have z := scale (m:=m) (k:=j) (by omega)
  have e := Nat.mul_le_mul_left (4^r*3^r) z
  unfold lower upper at e ⊢
  rw [pow_add,pow_add]
  convert e using 1 <;> ring

theorem early {m k : ℕ} (r : ℕ) (h : 3*m≤2*k+2*r) :
    3^r*lower m k ≤ 4^r*upper m k := by
  have z := scale (m:=m) (k:=k+r) (by omega)
  unfold lower upper at z ⊢
  rw [pow_add,pow_add] at z
  convert z using 1 <;> ring

theorem exponent {m k u : ℕ} (p : 0<u) (h : 3*m+2≤2*k) :
    20*(lower m k*u) < 16*(upper m k*u) := by
  have e := Nat.mul_le_mul_right u (offset (m:=m) (k:=k) 1 h)
  have pos : 0<lower m k*u := by unfold lower;positivity
  rw [mul_assoc,mul_assoc (3^1)] at e
  norm_num at e;omega

theorem price {m k q u : ℕ} {b : Bool} (p : 0<u)
    (x : 3^(m+1)*q=start k u b) (y : 4*(2^m*q)-1 ≤ finish k u b) :
    if b then 8*upper m k < 3*lower m k else 4*upper m k < 5*lower m k := by
  have z := Nat.mul_le_mul_left (3^(m+1)) (show 4*(2^m*q)≤finish k u b+1 by omega)
  rw [show 3^(m+1)*(4*(2^m*q))=4*(2^m*start k u b) by rw [←x];ring] at z
  have g : 0<3^k*u := by positivity
  cases b
  · change 4*upper m k < 5*lower m k
    by_cases zero : k=0
    · subst k
      simp only [upper,lower,pow_zero,mul_one]
      have := Nat.pow_le_pow_left (show 2≤3 by decide) m
      have : 0<3^m := by positivity
      omega
    have k3 : 3≤3^k := by simpa using Nat.pow_le_pow_right (show 0<3 by decide) (show 1≤k by omega)
    have j : finish k u false + 1 ≤ 20*(3^k*u)/3 := by
      have := Nat.mul_le_mul_right u k3
      change 2*(3^(k+1)*u)+1+1≤_
      rw [pow_succ',mul_assoc 3];omega
    have a := Nat.mul_le_mul_left (3^m) (show 3*(finish k u false+1)≤20*(3^k*u) by omega)
    rw [←mul_assoc,←pow_succ] at a
    have t := z.trans a
    rw [show 4*(2^m*start k u false)=16*(upper m k*u)+4*2^m by
      change 4*(2^m*(4*(4^k*u)+1))=_
      unfold upper;ring,
      show 3^m*(20*(3^k*u))=20*(lower m k*u) by unfold lower;ring] at t
    have : 0<2^m := by positivity
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
    rw [mul_assoc,mul_assoc 5];omega
  · change 8*upper m k < 3*lower m k
    have j : finish k u true+1 ≤ 4*(3^k*u) := by
      change 3^(k+1)*u+1≤_
      rw [pow_succ',mul_assoc 3];omega
    have t := z.trans (Nat.mul_le_mul_left _ j)
    rw [show 4*(2^m*start k u true)=32*(upper m k*u)+4*2^m by
      change 4*(2^m*(8*(4^k*u)+1))=_
      unfold upper;ring,
      show 3^(m+1)*(4*(3^k*u))=12*(lower m k*u) by unfold lower;ring] at t
    have : 0<2^m := by positivity
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
    rw [mul_assoc,mul_assoc 3];omega

#print axioms scale
#print axioms offset
#print axioms early
#print axioms exponent
#print axioms price
end CollatzConjecture.B09GapPrice
