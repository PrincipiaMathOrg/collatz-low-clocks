import Collatz.Community.Ledger.PureUpperMersenneEntry

namespace CollatzConjecture.PureMersenneUpperDonor
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b upper_exit)
open UniversalIntegerRelay (M K D f C donor upper_paid)
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Adjacent prepared odd/even Mersenne exponents coalesce after two ticks. -/
theorem adjacent_two (h : ℕ) (odd : h%2=1) :
    shortcutStep^[2] (3^h-1)=shortcutStep^[2] (3^(h+1)-1) := by
  have he : h=2*(h/2)+1 := by omega
  have cyc : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
  have m : (3:ℕ)^h ≡ 3 [MOD 4] := by
    conv_lhs => rw [he,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (cyc.pow (h/2)).mul_right 3
  change (3:ℕ)^h%4=3 at m
  let z := (3:ℕ)^h/4
  have hz : (3:ℕ)^h=3+4*z := by
    have hm := Nat.mod_add_div ((3:ℕ)^h) 4
    change (3:ℕ)^h%4+4*z=3^h at hm
    omega
  have e0 : (3:ℕ)^h-1=2+2^2*(1*z) := by rw [hz]; omega
  have e1 : (3:ℕ)^(h+1)-1=8+2^2*(3*z) := by rw [pow_succ,hz]; omega
  rw [e0,e1,affine 2 2 1 2 3 (by decide +kernel) (by decide +kernel) z,
    affine 2 8 3 2 3 (by decide +kernel) (by decide +kernel) z]

theorem adjacent (H h : ℕ) (ht : 2≤H) (odd : h%2=1) :
    shortcutStep^[H] (3^h-1)=shortcutStep^[H] (3^(h+1)-1) := by
  rw [show H=H-2+2 by omega]
  simp only [iterate_add_apply]
  rw [adjacent_two h odd]

private theorem even_phases (e : ℕ) (even : e%2=0) :
    e%6=0 ∨ e%6=2 ∨ e%6=4 := by omega

private theorem even_K (e : ℕ) (even : e%2=0) : K e≤196608 := by
  change (match e%6 with
    | 0 => 8192 | 1 => 786432 | 2 => 196608
    | 3 => 786432 | 4 => 196608 | _ => 1024) ≤ 196608
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

private theorem positive_D (e : ℕ) (even : e%2=0) : 0<D e := by
  change 0 < (match e%6 with
    | 0 => 325 | 1 => 2741 | 2 => 1541
    | 3 => 2741 | 4 => 1541 | _ => 142)
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

private theorem even_f (e : ℕ) (even : e%2=0) : f e=81000 := by
  change (match e%6 with
    | 0 => 81000 | 1 => 81000 | 2 => 81000
    | 3 => 81000 | 4 => 81000 | _ => 243000)=81000
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

theorem even_fee (e : ℕ) (he : 64≤e) (even : e%2=0) :
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e := by
  obtain ⟨pos,unit,fee,_,_,_,_,_,_⟩ := donor e he
  rw [even_f e even] at fee
  exact ⟨pos,unit,fee⟩

/-- The explicit universal relay donor is at the original full W1 tariff,
with strict dyadic shrink independent of the contact clock. -/
theorem even_shrink (t e : ℕ) (he : 64≤e) (even : e%2=0)
    (room : e+18≤a t) :
    2^(a t-e-18)*C e<B t := by
  let d := a t-e-18
  have hd : d+e+18=a t := by dsimp [d]; omega
  have hp : 0<C e := (even_fee e he even).1
  have less : C e<K e*2^e := by
    have z := positive_D e even
    change 0<K e*2^e-D e at hp
    change K e*2^e-D e<K e*2^e
    omega
  have k := Nat.mul_le_mul_right (2^e) (even_K e even)
  have hmul : 2^d*C e<2^d*(196608*2^e) :=
    Nat.mul_lt_mul_of_pos_left (less.trans_le k) (Nat.two_pow_pos d)
  have powEq : (2:ℕ)^d*2^e=2^(a t-18) := by
    rw [←pow_add]
    congr 1
    omega
  have slope : (2:ℕ)^d*(196608*2^e)=3*2^(a t-2) := by
    rw [show (2:ℕ)^d*(196608*2^e)=196608*(2^d*2^e) by ring,powEq,
      show (196608:ℕ)=3*2^16 by decide, mul_assoc,←pow_add]
    rw [show 16+(a t-18)=a t-2 by omega]
  have powB : 4*(2:ℕ)^(a t-2)=2^a t := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    congr 1
    change 2+(812+66*t-2)=812+66*t
    omega
  have head : (2:ℕ)^4≤(2:ℕ)^(a t-2) :=
    Nat.pow_le_pow_right (by decide) (by change 4≤812+66*t-2; omega)
  rw [slope] at hmul
  change 2^d*C e<(2:ℕ)^a t-12
  omega

/-- Every prepared odd-exponent upper entry yields an actual contact
with the very small even-exponent full-W1 donor. No B lower-arm
contact with this donor is asserted. -/
theorem upper_contact (t H h : ℕ) (ht : 2≤H) (odd : h%2=1)
    (he : 64≤h+1) (room : h+1+18≤a t)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[H] (3^h-1)) :
    let e := h+1
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e ∧
      2^(a t-e-18)*C e<B t ∧
      ∃ cl pl : ℕ, shortcutStep^[cl] (C e)=shortcutStep^[pl] (9*B t-1) := by
  let e := h+1
  have even : e%2=0 := by dsimp [e]; omega
  obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor e he
  have fee' : EvenCoverActualParent.W (C e)=81000*C e := by
    rw [even_f e even] at fee
    exact fee
  have shrink := even_shrink t e he even room
  have tower : shortcutStep^[e] (M e)=3^e-1 := by
    change shortcutStep^[e] (2^e-1)=3^e-1
    simpa only [Nat.mul_one] using run e 1 (by decide)
  have bridge : shortcutStep^[H+a t] (9*B t-1)=shortcutStep^[H+e] (M e) := by
    simp only [iterate_add_apply,upper_exit,tower]
    exact hit.trans (adjacent H h ht odd)
  have contact : shortcutStep^[pl+(H+a t)] (9*B t-1)=
      shortcutStep^[(H+e)+cl] (C e) := calc
    _ = shortcutStep^[pl] (shortcutStep^[H+a t] (9*B t-1)) := by rw [iterate_add_apply]
    _ = shortcutStep^[pl] (shortcutStep^[H+e] (M e)) := congrArg (shortcutStep^[pl]) bridge
    _ = shortcutStep^[H+e] (shortcutStep^[pl] (M e)) := by
      simp only [←iterate_add_apply, Nat.add_comm pl (H+e)]
    _ = shortcutStep^[H+e] (shortcutStep^[cl] (C e)) := congrArg (shortcutStep^[H+e]) lo.symm
    _ = _ := by simp only [iterate_add_apply]
  exact ⟨pos,unit,fee',shrink,_,_,contact.symm⟩

/-- All canonical even-shift contacts within 32 of b give the explicit
same-full-W1 upper donor of factor at least 2^244. -/
theorem named_shrink (t H h : ℕ) (ht : 2≤H) (odd : h%2=1)
    (rangeLo : b t≤h+32) (rangeHi : h≤b t+32)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[H] (3^h-1)) :
    0<C (h+1) ∧ C (h+1)%9=1 ∧ EvenCoverActualParent.W (C (h+1))=81000*C (h+1) ∧
      2^244*C (h+1)<B t ∧
      ∃ cl pl : ℕ, shortcutStep^[cl] (C (h+1))=shortcutStep^[pl] (9*B t-1) := by
  change 517+42*t≤h+32 at rangeLo
  change h≤517+42*t+32 at rangeHi
  have he : 64≤h+1 := by omega
  have room : h+1+18≤a t := by change h+1+18≤812+66*t; omega
  obtain ⟨pos,unit,fee,shrink,cl,pl,contact⟩ := upper_contact t H h ht odd he room hit
  have d : 244≤a t-(h+1)-18 := by change 244≤812+66*t-(h+1)-18; omega
  exact ⟨pos,unit,fee,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) d)).trans_lt shrink,
    cl,pl,contact⟩

#print axioms adjacent_two
#print axioms adjacent
#print axioms even_fee
#print axioms even_shrink
#print axioms upper_contact
#print axioms named_shrink
end CollatzConjecture.PureMersenneUpperDonor
