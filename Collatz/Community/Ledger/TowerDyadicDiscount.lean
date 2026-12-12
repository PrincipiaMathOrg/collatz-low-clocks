import Collatz.Community.Ledger.TowerDyadicSkew

namespace CollatzConjecture.TowerDyadicDiscount
open Function TowerDyadicSkew TowerMeetingOffsets
open private split_time from Collatz.Community.Ledger.TowerMeetingOffsets
open private price from Collatz.Community.Ledger.TowerDyadicSkew

/-- The two large tower arms have identical endpoints for arbitrary positive
multiples of the initial dyadic block. The third arm is the odd cofactor z. -/
theorem endpoints {m c z : ℕ} (pos : 0  <  m) (form : c=1+2^(exponent m)*z) :
    shortcutStep^[exponent m] (c-1)=z ∧
    shortcutStep^[exponent m] (3*c-1)=1+3^(m+1)*z ∧
    shortcutStep^[exponent m] (9*c-1)=1+3^(m+1)*z := by
  have silver (r : ℕ) : shortcutStep^[r] 0=0 ∧ shortcutSlope r 0=1 := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [iterate_succ_apply',ih.1,shortcutSlope_add,ih.1,ih.2]
      exact ⟨by decide,by decide⟩
  have base : shortcutStep^[exponent m] 2=1 := by
    rw [exponent,iterate_succ_apply',(price m).1];decide
  have slope : shortcutSlope (exponent m) 2=3^m := by
    rw [exponent,shortcutSlope_add,(price m).1,(price m).2,show shortcutSlope 1 2=1 by decide,Nat.mul_one]
  have low : c-1=0+2^(exponent m)*z := by omega
  have mid : 3*c-1=2+2^(exponent m)*(3*z) := by rw [form];ring_nf;omega
  have l : shortcutStep^[exponent m] (c-1)=z := by
    rw [low,shortcutIterate_add_pow,(silver _).1,(silver _).2];simp
  have h : shortcutStep^[exponent m] (3*c-1)=1+3^(m+1)*z := by
    rw [mid,shortcutIterate_add_pow,base,slope,pow_succ];ring
  have two : 2 ≤ exponent m := by unfold exponent;omega
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le two
  let q:=2^k*z
  have mf : c=1+4*q := by rw [form,eq,pow_add];dsimp [q];ring
  have lo2 : 3*c-1=2+2^2*(3*q) := by omega
  have hi2 : 9*c-1=8+2^2*(9*q) := by omega
  have join : shortcutStep^[2] (3*c-1)=shortcutStep^[2] (9*c-1) := by
    rw [lo2,hi2,shortcutIterate_add_pow,shortcutIterate_add_pow,
        show shortcutStep^[2] 2=2 by decide,show shortcutStep^[2] 8=2 by decide,
        show shortcutSlope 2 2=3 by decide,show shortcutSlope 2 8=1 by decide];ring
  refine ⟨l,h,?_⟩
  rw [eq,split_time] at h ⊢
  rwa [←join]

private theorem grow {s m : ℕ} (time : 64+4*s ≤ m) :
    14155848*3^(m+s) ≤ 4^m := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le time
  have budget : 14155848*3^64 ≤ (4:ℕ)^64 := by decide +kernel
  have grade : (3^5)^s ≤ ((4:ℕ)^4)^s := Nat.pow_le_pow_left (by decide) s
  have rest := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) t
  have all:=Nat.mul_le_mul (Nat.mul_le_mul budget grade) rest
  rw [←pow_mul,←pow_mul] at all
  rw [show 64+4*s+t+s=64+5*s+t by omega,pow_add,pow_add (3:ℕ) 64,
      pow_add (4:ℕ) (64+4*s),pow_add (4:ℕ) 64]
  convert all using 1;ring

/-- The old rank pays both endpoints for every cofactor in this cylinder at
every original parent that can afford its binary price. -/
theorem affordable {B s v m z : ℕ} (time : 64+4*s ≤ m) (pz : 0 < z)
    (form : 3^(s+2)*v=1+2^(exponent m)*z) (fee : 2^s*v ≤ 2*B) :
    196609*(1+3^(m+1)*z) < B := by
  have small:=Nat.mul_le_mul_right z (grow time)
  have pow4 : (4:ℕ)^m=2^(2*m) := by rw [pow_mul];rfl
  have room : 4^m*z  <  3^(s+2)*v := by rw [form,exponent,pow_succ,←pow4];nlinarith only [Nat.zero_le (4^m*z)]
  have budget : 14155848*(3^s*3^m*z)  <  9*3^s*v := by
    rw [pow_add] at small room
    nlinarith only [small,room]
  have positive : 0 < 3^m*z := Nat.mul_pos (by positivity) pz
  have target_le : 1+3^(m+1)*z  ≤  4*(3^m*z) := by rw [pow_succ];nlinarith only [positive]
  have a : 3^s*(2*196609*(1+3^(m+1)*z))  ≤  3^s*(2*196609*(4*(3^m*z))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ target_le)
  have scaled : (9*3^s)*(2*196609*(1+3^(m+1)*z))  <  (9*3^s)*v := by
    nlinarith only [a,budget]
  have lt:=Nat.lt_of_mul_lt_mul_left scaled
  have vfee : v ≤ 2^s*v := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)
  omega

#print axioms endpoints
#print axioms affordable
end CollatzConjecture.TowerDyadicDiscount
