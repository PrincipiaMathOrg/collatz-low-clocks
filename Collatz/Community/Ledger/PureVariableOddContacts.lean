import Collatz.Community.Ledger.PureBelowSeventySeven
import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS

namespace CollatzConjecture.PureVariableOddContacts
open Function
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open TriplingProfile214ThickOriginalS (odd_run_endpoint)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem affine (k b stride scale value step q : ℕ)
    (hs : 2^k*scale=stride) (hv : shortcutStep^[k] b=value)
    (hd : shortcutSlope k b*scale=step) :
    shortcutStep^[k] (b+stride*q)=value+step*q := by
  rw [←hs,mul_assoc,shortcutIterate_add_pow,hv,←mul_assoc,hd]

private theorem stock667 (c : ℕ) (hc : c%9216=667) :
    1024*(shortcutStep^[10] (9*c-1)+1)=729*c+1181 ∧
    256*(shortcutStep^[8] c+1)=729*c+1181 := by
  let q:=c/9216
  have ec : c=667+9216*q := by
    have eq := Nat.mod_add_div c 9216
    rw [hc] at eq
    exact eq.symm
  have ea : 9*c-1=6002+82944*q := by omega
  have a := affine 10 6002 82944 81 475 6561 q (by decide) (by decide +kernel) (by decide +kernel)
  have b := affine 8 667 9216 36 1903 26244 q (by decide) (by decide +kernel) (by decide +kernel)
  rw [ea,a,ec,b]
  omega

private theorem stock91 (c : ℕ) (hc : c%9216=91) :
    1024*(shortcutStep^[10] (9*c-1)+1)=3*(243*c+415) ∧
    128*(shortcutStep^[7] c+1)=243*c+415 := by
  let q:=c/9216
  have ec : c=91+9216*q := by
    have eq := Nat.mod_add_div c 9216
    rw [hc] at eq
    exact eq.symm
  have ea : 9*c-1=818+82944*q := by omega
  have a := affine 10 818 82944 81 65 6561 q (by decide) (by decide +kernel) (by decide +kernel)
  have b := affine 7 91 9216 72 175 17496 q (by decide) (by decide +kernel) (by decide +kernel)
  rw [ea,a,ec,b]
  omega

private theorem oddBridge {n pLen clock sLen factor : ℕ}
    (hp : shortcutStep^[pLen] n + 1 = 2 ^ clock * factor) (hp0 : 0 < factor) :
    shortcutStep^[pLen + clock + sLen] n = shortcutStep^[sLen] (3 ^ clock * factor - 1) := by
  have eq : shortcutStep^[pLen] n = 2 ^ clock * factor - 1 := by omega
  rw [show pLen+clock+sLen=sLen+(clock+pLen) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, eq, odd_run_endpoint clock factor hp0]

private theorem mulSub (a c d q : ℕ) (pos : 0<a*c) :
    a*(c+d*q)-1=(a*c-1)+(a*d)*q := by
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem crossed667 (h c z q : ℕ) (hc : c%9216=667)
    (eq : 729*c+1181=2^(20+h)*z) (split : 3^h*z=2631+4096*q) :
    let b := 294937300+459165024*q
    shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b ∧
    shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1) := by
  let b := 294937300+459165024*q
  change shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b ∧
    shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1)
  have zp : 0<z := by
    by_contra hh
    have hz : z=0 := by omega
    simp only [hz,Nat.mul_zero] at split
    omega
  obtain ⟨a,u⟩ := stock667 c hc
  rw [eq,pow_add,show (2:ℕ)^20=1048576 by decide,mul_assoc] at a u
  have al : shortcutStep^[10] (9*c-1)+1=2^h*(1024*z) := by
    rw [show 2^h*(1024*z)=1024*(2^h*z) by ring]
    omega
  have au : shortcutStep^[8] c+1=2^h*(4096*z) := by
    rw [show 2^h*(4096*z)=4096*(2^h*z) by ring]
    omega
  have low := oddBridge (sLen:=22) al (Nat.mul_pos (by decide) zp)
  have up := oddBridge (sLen:=23) au (Nat.mul_pos (by decide) zp)
  rw [show 3^h*(1024*z)=1024*(3^h*z) by ring,split,mulSub _ _ _ _ (by decide)] at low
  rw [show 3^h*(4096*z)=4096*(3^h*z) by ring,split,mulSub _ _ _ _ (by decide)] at up
  have eb : 9*b-1=2654435699+4132485216*q := by unfold b;omega
  have meetL : Original54HeightOneBook.pair 22 5 2694143 294937300 4194304 459165024 := by decide +kernel
  have meetU : Original54HeightOneBook.pair 23 4 10776575 2654435699 16777216 4132485216 := by decide +kernel
  constructor
  · rw [show 32+h=10+h+22 by omega,low]
    exact lift meetL q
  · rw [show 31+h=8+h+23 by omega,up,eb]
    exact lift meetU q

theorem crossed91 (h c z q : ℕ) (hc : c%9216=91)
    (eq : 243*c+415=2^(20+h)*z) (split : 3^h*z=877+4096*q) :
    let b := 294937300+1377495072*q
    shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b ∧
    shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1) := by
  let b := 294937300+1377495072*q
  change shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b ∧
    shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1)
  have zp : 0<z := by
    by_contra hh
    have hz : z=0 := by omega
    simp only [hz,Nat.mul_zero] at split
    omega
  obtain ⟨a,u⟩ := stock91 c hc
  rw [eq,pow_add,show (2:ℕ)^20=1048576 by decide,mul_assoc] at a u
  have al : shortcutStep^[10] (9*c-1)+1=2^h*(3072*z) := by
    rw [show 2^h*(3072*z)=3072*(2^h*z) by ring]
    omega
  have au : shortcutStep^[7] c+1=2^h*(8192*z) := by
    rw [show 2^h*(8192*z)=8192*(2^h*z) by ring]
    omega
  have low := oddBridge (sLen:=22) al (Nat.mul_pos (by decide) zp)
  have up := oddBridge (sLen:=24) au (Nat.mul_pos (by decide) zp)
  rw [show 3^h*(3072*z)=3072*(3^h*z) by ring,split,mulSub _ _ _ _ (by decide)] at low
  rw [show 3^h*(8192*z)=8192*(3^h*z) by ring,split,mulSub _ _ _ _ (by decide)] at up
  have eb : 9*b-1=2654435699+12397455648*q := by unfold b;omega
  have meetL : Original54HeightOneBook.pair 22 5 2694143 294937300 12582912 1377495072 := by decide +kernel
  have meetU : Original54HeightOneBook.pair 24 4 7184383 2654435699 33554432 12397455648 := by decide +kernel
  constructor
  · rw [show 32+h=10+h+22 by omega,low]
    exact lift meetL q
  · rw [show 31+h=7+h+24 by omega,up,eb]
    exact lift meetU q

#print axioms crossed667
#print axioms crossed91
end CollatzConjecture.PureVariableOddContacts
