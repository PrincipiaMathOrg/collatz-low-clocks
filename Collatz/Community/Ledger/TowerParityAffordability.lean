import Collatz.Community.Ledger.TowerParityAllGrades
import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Reduction

namespace CollatzConjecture.TowerParityAffordability
open Function TowerParityPrefixCount TowerParityAllGrades

private theorem scale {s n : ℕ} (large : 16 ≤ n) (low : s ≤ n) :
    (2*196609*162)*3^(60*n+s) ≤ 2^(100*n+s) := by
  have diagonal : (2*196609*162)*3^(61*n) ≤ 2^(101*n) := by
    obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le large
    have seed : (2*196609*162)*3^(61*16) ≤ (2:ℕ)^(101*16) := by decide +kernel
    have step := Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^61 ≤ 2^101) t
    rw [←pow_mul,←pow_mul] at step
    rw [ht,Nat.mul_add,Nat.mul_add,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul seed step
  let j:=n-s
  have e : 61*n=(60*n+s)+j := by dsimp [j];omega
  have f : 101*n=(100*n+s)+j := by dsimp [j];omega
  rw [e,f,pow_add (3:ℕ) (60*n+s) j,pow_add (2:ℕ) (100*n+s) j,←Nat.mul_assoc] at diagonal
  have small := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) j
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ small).trans diagonal) (Nat.two_pow_pos j)

private theorem additive {n : ℕ} (large : 16 ≤ n) :
    (2*196609)*3^(60*n) ≤ 2^(300*n) := by
  obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le large
  have seed : (2*196609)*3^(60*16) ≤ (2:ℕ)^(300*16) := by decide +kernel
  have step:=Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^60 ≤ 2^300) t
  rw [←pow_mul,←pow_mul] at step
  rw [ht,Nat.mul_add,Nat.mul_add,pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul seed step

/-- Each passing arm reaches a positive endpoint strictly affordable at both original ranks. -/
theorem endpoint {B n s v d : ℕ} (large : 16 ≤ n) (size : 2^(300*n) ≤ B)
    (low : s ≤ n) (vp : 0 < v) (dp : 0 < d) (dh : d ≤ 9)
    (fee : 2^s*v ≤ 2*B) (odds : ¬arm n (d*3^(s+2)) v) :
    0 < shortcutStep^[100*n] ((d*3^(s+2))*v-1) ∧
    196609*shortcutStep^[100*n] ((d*3^(s+2))*v-1) < B := by
  let x := (d*3^(s+2))*v-1
  let M := 2^(100*n)
  let A := 3^(60*n)
  let H := 2^s
  have mp : 0 < M := Nat.two_pow_pos _
  have hp : 0 < H := Nat.two_pow_pos _
  have mass : H*x ≤ 162*3^s*B := by
    have p:=Nat.mul_le_mul_left (d*3^(s+2)) fee
    have h:=Nat.mul_le_mul_right (3^s*B) dh
    dsimp [x,H];rw [pow_add] at p ⊢
    have lower : (2:ℕ)^s*((d*(3^s*3^2))*v-1) ≤ 2^s*((d*(3^s*3^2))*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [p,h,lower]
  have factor : (2*196609*162)*A*3^s ≤ M*H := by
    simpa only [A,M,H,pow_add,←Nat.mul_assoc] using scale large low
  have term : (2*196609)*A*x ≤ M*B := by
    have e1:=Nat.mul_le_mul_left ((2*196609)*A) mass
    have e2:=Nat.mul_le_mul_right B factor
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [e1,e2]
  have add : (2*196609)*A ≤ B := (additive large).trans size
  have cap : x < M*(x/M+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have eq:=Nat.mod_add_div x M
    have lt:=Nat.mod_lt x mp
    omega
  have close := (shortcutIterate_lt_slope_mul_iff (100*n) x (x/M+1)).mpr cap
  have oh : shortcutOddCount (100*n) x ≤ 60*n := Nat.le_of_not_gt odds
  rw [shortcutSlope_eq_three_pow] at close
  have ylt := close.trans_le (Nat.mul_le_mul_right (x/M+1) (Nat.pow_le_pow_right (by decide) oh))
  have quotient : (2*196609)*A*(x/M) ≤ B := by
    have h1:=Nat.mul_le_mul_left ((2*196609)*A) (Nat.div_mul_le_self x M)
    apply Nat.le_of_mul_le_mul_right _ mp
    nlinarith only [term,h1]
  have v3 : 1 ≤ 3^s := by change 0 < 3^s; positivity
  have dv : 1 ≤ d*v := Nat.mul_pos dp vp
  have xx : 0<x := by
    have masspos : 2 ≤ d*3^(s+2)*v := by rw [pow_add];nlinarith only [Nat.mul_le_mul v3 dv]
    dsimp [x];omega
  constructor
  · obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate (100*n) x
    rw [←hi];exact iterate_collatzStep_pos xx i
  · change 196609*(shortcutStep^[100*n] x) < B
    have y : 196609*(shortcutStep^[100*n] x) < 196609*(A*(x/M+1)) :=
      Nat.mul_lt_mul_of_pos_left ylt (by decide)
    nlinarith only [y,add,quotient]

end CollatzConjecture.TowerParityAffordability
