import Collatz.Community.Ledger.OriginalPairShiftedDivisor

/-! # A physical original pair with a delayed odd-tower meeting

A fixed twelve/thirteen-step prefix gives a shifted common divisor of
arbitrary size. The full odd towers leave adjacent crests in the free
phase, and the first simultaneous meeting occurs two steps later. The
smaller crest can be arbitrarily large relative to the original input.
-/
namespace CollatzConjecture.OriginalShiftedDivisorPhysical

open Function
open OriginalPairShiftedDivisor (gap)
open TriplingProfile214ThickOriginalS (odd_run_endpoint)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private crest_pair from Collatz.Community.Ledger.SparseRow6138Meeting
local notation "T" => shortcutStep

private theorem count_line {i x step : ℕ} (period : 2^i∣step) (t : ℕ) :
    shortcutOddCount i (x+step*t)=shortcutOddCount i x := by
  obtain ⟨u,rfl⟩:=period
  apply Nat.pow_right_injective (by decide : 2≤(3:ℕ))
  change 3^(shortcutOddCount i (x+2^i*u*t))=3^(shortcutOddCount i x)
  rw [←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,Nat.mul_assoc,shortcutSlope_add_pow]

set_option maxRecDepth 10000 in
theorem head (t : ℕ) :
    let B:=6394+8192*t
    let z:=570+729*t
    T^[12] B+1=2*z ∧ T^[13] (9*B-1)+1=z ∧ gap 12 13 B=1 := by
  dsimp only
  have up:=positive_upper (by decide : 0<6394) 8192 t
  refine ⟨?_,?_,?_⟩
  · rw [line (by decide : 2^12∣8192),show T^[12] 6394=1139 by decide +kernel,
      show shortcutSlope 12 6394*(8192/2^12)=1458 by decide +kernel]
    omega
  · rw [up,line (by decide : 2^13∣9*8192),show T^[13] (9*6394-1)=569 by decide +kernel,
      show shortcutSlope 13 (9*6394-1)*(9*8192/2^13)=729 by decide +kernel]
    omega
  · unfold gap
    rw [up,count_line (by decide : 2^12∣8192),count_line (by decide : 2^13∣9*8192)]
    decide +kernel

/-- The two genuine original arms first coincide synchronously at exactly
clock d+15 whenever the reduced adjacent crest has residue three modulo four. -/
theorem first {t d w : ℕ} (wp : 0<w) (form : 570+729*t=2^d*w)
    (phase : 3^d*w%4=3) :
    let B:=6394+8192*t
    let h:=3^d*w
    T^[d+13] B=3*h-1 ∧ T^[d+13] (9*B-1)=h-1 ∧
    T^[d+15] B=(3*h-1)/4 ∧ T^[d+15] (9*B-1)=(3*h-1)/4 ∧
    ∀ i<d+15, T^[i] B≠T^[i] (9*B-1) := by
  dsimp only
  obtain ⟨low,high,_⟩:=head t
  let B:=6394+8192*t
  let h:=3^d*w
  have lo : T^[d+13] B=3*h-1 := by
    have addr : T^[12] B=2^(d+1)*w-1 := by
      change T^[12] B+1=2*(570+729*t) at low
      rw [form] at low
      rw [pow_succ,show 2^d*2*w=2*(2^d*w) by ring]
      omega
    rw [show d+13=(d+1)+12 by omega,iterate_add_apply,addr,odd_run_endpoint _ _ wp]
    dsimp only [h]
    rw [pow_succ];ring_nf
  have hi : T^[d+13] (9*B-1)=h-1 := by
    have addr : T^[13] (9*B-1)=2^d*w-1 := by
      change T^[13] (9*B-1)+1=570+729*t at high
      rw [form] at high
      omega
    rw [iterate_add_apply,addr,odd_run_endpoint _ _ wp]
  obtain ⟨apart,l,r⟩:=crest_pair phase
  have l' : T^[d+15] B=(3*h-1)/4 := by rw [show d+15=2+(d+13) by omega,iterate_add_apply,lo];exact l
  have r' : T^[d+15] (9*B-1)=(3*h-1)/4 := by rw [show d+15=2+(d+13) by omega,iterate_add_apply,hi];exact r
  refine ⟨lo,hi,l',r',?_⟩
  intro i early collide
  have eqn := congrArg (T^[d+14-i]) collide
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel (by omega : i≤d+14)] at eqn
  have diff : T^[d+14] B≠T^[d+14] (9*B-1) := by
    rw [show d+14=(d+13)+1 by omega,iterate_succ_apply' T (d+13) B,iterate_succ_apply' T (d+13) (9*B-1),lo,hi];exact apart
  exact diff eqn

set_option exponentiation.threshold 2000 in
/-- Parameter m prescribes an unbounded lower bound on the ratio of the
smaller terminal crest to its physical parent. -/
theorem family (m : ℕ) :
    let d:=342+1458*m
    let h:=3^(d+1)
    ∃ B : ℕ, m<B ∧ B%144=10 ∧ 243*B+2738=2^(d+13) ∧ B.log2=d+5 ∧
      (T^[12] B+1).gcd (T^[13] (9*B-1)+1)=3*2^d ∧ 9*3^(12+13)<3*2^d ∧ gap 12 13 B=1 ∧
      2^m*B<h-1 ∧ T^[d+13] B=3*h-1 ∧ T^[d+13] (9*B-1)=h-1 ∧
      T^[d+15] B=(3*h-1)/4 ∧ T^[d+15] (9*B-1)=(3*h-1)/4 ∧
      ∀ i<d+15, T^[i] B≠T^[i] (9*B-1) := by
  let d:=342+1458*m
  change ∃ B : ℕ, m<B ∧ B%144=10 ∧ 243*B+2738=2^(d+13) ∧ B.log2=d+5 ∧ _
  have address : 2^d ≡ 919 [MOD 2187] := by
    dsimp only [d]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (by decide +kernel : 2^342 ≡ 919 [MOD 2187]).mul
      ((by decide +kernel : 2^1458 ≡ 1 [MOD 2187]).pow m)
  let z:=2^d/2187
  have residue : 2^d=919+2187*z := by
    have h:=Nat.mod_add_div (2^d) 2187
    rw [show 2^d%2187=919 from address] at h
    exact h.symm
  let t:=3+9*z
  let B:=6394+8192*t
  have form : 570+729*t=2^d*3 := by dsimp [t];omega
  have balance : 243*B+2738=2^(d+13) := by
    rw [pow_add]
    change 243*(6394+8192*t)+2738=2^d*8192
    omega
  have dBig : 2^342≤(2:ℕ)^d := Nat.pow_le_pow_right (by decide) (by dsimp only [d];omega)
  have past : 9*3^(12+13)<3*2^d := (by decide +kernel : 9*3^(12+13)<3*2^342).trans_le (Nat.mul_le_mul_left 3 dBig)
  have horizon : B.log2=d+5 := by
    have balance':=balance
    rw [pow_add,show (2:ℕ)^13=8192 by decide] at balance'
    have baseLarge : (10:ℕ)≤2^d := (by decide +kernel : 10≤(2:ℕ)^342).trans dBig
    have lower : 2^(d+5)≤B := by rw [pow_add,show (2:ℕ)^5=32 by decide];omega
    have upper : B<2^(d+6) := by rw [pow_add,show (2:ℕ)^6=64 by decide];omega
    have nonzero : B≠0 := by dsimp only [B];omega
    have l:=(Nat.le_log2 nonzero).mpr lower
    have u:=(Nat.log2_lt nonzero).mpr upper
    omega
  have cheap : 2^d≤B := by dsimp only [B];omega
  have big : m<B := (m.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp [d];omega : m≤d))).trans_le cheap
  have phase : 3^d*3%4=3 := by
    have ev : d=2*(171+729*m) := by dsimp only [d];ring
    rw [ev,pow_mul]
    have one:=(by decide : (3:ℕ)^2 ≡ 1 [MOD 4]).pow (171+729*m)
    change (3^2)^(171+729*m)*3 ≡ 3 [MOD 4]
    simpa only [one_pow,one_mul] using one.mul_right 3
  obtain ⟨lo,hi,lateL,lateH,early⟩:=first (by decide : 0<3) form phase
  obtain ⟨initialL,initialH,exponent⟩:=head t
  have gcd : (T^[12] B+1).gcd (T^[13] (9*B-1)+1)=3*2^d := by
    change (T^[12] (6394+8192*t)+1).gcd (T^[13] (9*(6394+8192*t)-1)+1)=3*2^d
    rw [initialL,initialH,Nat.gcd_eq_right (by exact dvd_mul_left _ _),form,Nat.mul_comm]
  have gain : 2^m*2^(d+13)≤3^d := by
    have law : 2^m*2^(1458*m)≤3^(1458*m) := by
      rw [pow_mul,pow_mul,←mul_pow]
      exact Nat.pow_le_pow_left (by decide +kernel) m
    calc 2^m*2^(d+13)=2^(342+13)*(2^m*2^(1458*m)) := by dsimp only [d];rw [pow_add,pow_add,pow_add];ring
         _≤3^342*3^(1458*m) := Nat.mul_le_mul (by decide +kernel) law
         _=3^d := by rw [←pow_add]
  have price : 2^m*B<3^(d+1)-1 := by
    have b : B<2^(d+13) := by omega
    have strict:=(Nat.mul_lt_mul_of_pos_left b (by positivity : 0<2^m)).trans_le gain
    rw [pow_succ];omega
  refine ⟨B,big,by dsimp only [B,t];omega,balance,horizon,gcd,past,exponent,price,?_⟩
  simpa only [←pow_succ (3:ℕ) d] using And.intro lo (And.intro hi (And.intro lateL (And.intro lateH early)))

#print axioms first
#print axioms family
end CollatzConjecture.OriginalShiftedDivisorPhysical
