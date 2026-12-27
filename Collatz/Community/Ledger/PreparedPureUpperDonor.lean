import Collatz.Community.Ledger.PureMersenneUpperDonor
import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedPureUpperDonor
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open PureUpperMersenneEntry (b upper_exit)
open UniversalIntegerRelay (M K D C)
open PureMersenneUpperDonor (adjacent even_fee even_shrink)
open private C0 C2 C4 atom0 atom2 atom4 mod6 power_split
  from Collatz.Community.Ledger.PureIntegerRelayTail
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- The even phases of the earlier checked universal donor, now retaining
the explicit contact clocks (instead of dropping them to existentials). -/
theorem even_clock (e : ℕ) (he : 64≤e) (even : e%2=0) :
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) := by
  let w := (2:ℕ)^(e-64)
  have hA : (2:ℕ)^e=2^64*w := power_split he
  have phases : e%6=0 ∨ e%6=2 ∨ e%6=4 := by omega
  rcases phases with ph|ph|ph
  · have hr : w%9=4 := by
      unfold w
      rw [mod6,show (e-64)%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by unfold v;omega
    have eq : C e=C0 v := by
      change K e*2^e-D e=604462909807314587352763+1360041547066457821544448*v
      have kEq : K e=8192 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=8192
        rw [ph] <;> decide
      have dEq : D e=325 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=325
        rw [ph] <;> decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom0 v
    dsimp only
    simp only [ph,if_true]
    rw [eq]
    change shortcutStep^[21] (C0 v)=shortcutStep^[8] (2^e-1)
    rw [hA,hw]
    exact lo
  · have hr : w%9=7 := by
      unfold w
      rw [mod6,show (e-64)%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by unfold v;omega
    have eq : C e=C2 v := by
      change K e*2^e-D e=25387442211907212668828155+32640997129594987717066752*v
      have kEq : K e=196608 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=196608
        rw [ph] <;> decide
      have dEq : D e=1541 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=1541
        rw [ph] <;> decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom2 v
    dsimp only
    simp only [ph,show (2:ℕ)≠0 by decide,if_false]
    rw [eq]
    change shortcutStep^[28] (C2 v)=shortcutStep^[12] (2^e-1)
    rw [hA,hw]
    exact lo
  · have hr : w%9=1 := by
      unfold w
      rw [mod6,show (e-64)%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by unfold v;omega
    have eq : C e=C4 v := by
      change K e*2^e-D e=3626777458843887524116987+32640997129594987717066752*v
      have kEq : K e=196608 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=196608
        rw [ph] <;> decide
      have dEq : D e=1541 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=1541
        rw [ph] <;> decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom4 v
    dsimp only
    simp only [ph,show (4:ℕ)≠0 by decide,if_false]
    rw [eq]
    change shortcutStep^[28] (C4 v)=shortcutStep^[12] (2^e-1)
    rw [hA,hw]
    exact lo

private theorem not_short (b h H : ℕ) (hb : 17≤(3:ℕ)^b)
    (hit : shortcutStep^[H] (3^b-17)=shortcutStep^[H] (3^h-1))
    (counts : b+shortcutOddCount H (3^b-17)=h+shortcutOddCount H (3^h-1)) :
    2≤H := by
  have hbodd : (3:ℕ)^b%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hhodd : (3:ℕ)^h%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hh : 1≤(3:ℕ)^h := by
    have : 0<(3:ℕ)^h := by positivity
    omega
  have xb : ((3:ℕ)^b-17)%2=0 := by omega
  have xh : ((3:ℕ)^h-1)%2=0 := by omega
  by_contra! short
  interval_cases H
  · change b+0=h+0 at counts
    have eq : h=b := by omega
    change (3:ℕ)^b-17=3^h-1 at hit
    rw [eq] at hit
    omega
  · have cb : shortcutOddCount 1 ((3:ℕ)^b-17)=0 := by
      change shortcutOddCount (0+1) ((3:ℕ)^b-17)=0
      rw [shortcutOddCount_succ_mod,xb] <;> rfl
    have ch : shortcutOddCount 1 ((3:ℕ)^h-1)=0 := by
      change shortcutOddCount (0+1) ((3:ℕ)^h-1)=0
      rw [shortcutOddCount_succ_mod,xh] <;> rfl
    rw [cb,ch] at counts
    have eq : h=b := by omega
    change shortcutStep ((3:ℕ)^b-17)=shortcutStep (3^h-1) at hit
    have h1 := two_mul_shortcutStep_of_mod_two_eq_zero xb
    have h2 := two_mul_shortcutStep_of_mod_two_eq_zero xh
    rw [hit] at h1
    rw [eq] at h1 h2
    omega

/-- Conditional actual prepared contact at independent clocks. All grade,
exponent and shrink bounds are retained in its conclusion. -/
theorem bounded_donor (t h H J d : ℕ) (hd : 2≤d)
    (room : max H J+d≤276+24*t)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    H=J ∧ 2≤H ∧ 64≤e ∧ e%2=0 ∧ e+d+18≤a t ∧
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e ∧
    2^d*C e<B t ∧
    e+cl+H≤b t+2*(max H J)+29 ∧
    a t+pl+H≤a t+max H J+12 ∧
    shortcutStep^[e+cl+H] (C e)=shortcutStep^[a t+pl+H] (9*B t-1) := by
  let e := h+h%2
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have wedge : 49*(max H J)≤15420+1260*t := by omega
  obtain ⟨clk,counts,_,hi,lo⟩ :=
    PreparedMersenneClockSync.pure_upper t h H J wedge hit
  subst J
  have hh0 : 17≤(3:ℕ)^(b t) := by
    exact (by decide : 17≤(3:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by change 3≤517+42*t;omega))
  have ht := not_short (b t) h H hh0 hit counts
  have even : e%2=0 := by dsimp [e];omega
  have he : 64≤e := by dsimp [e];omega
  have elo : e≤b t+H+1 := by change e≤517+42*t+H+1;dsimp [e];omega
  have eroom : e+d+18≤a t := by change e+d+18≤812+66*t;dsimp [e];omega
  have hcl : cl≤28 := by dsimp [cl];split_ifs <;> decide
  have hpl : pl≤12 := by dsimp [pl];split_ifs <;> decide
  obtain ⟨pos,unit,fee⟩ := even_fee e he even
  have sh := even_shrink t e he even (by omega : e+18≤a t)
  have shrink : 2^d*C e<B t :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : d≤a t-e-18))).trans_lt sh
  have prepared : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[H] (3^e-1) := by
    by_cases eh : h%2=0
    · simpa only [e,eh,add_zero] using hit
    · have oh : h%2=1 := by omega
      have es : e=h+1 := by dsimp [e];omega
      rw [es]
      exact hit.trans (adjacent H h ht oh)
  have tower : shortcutStep^[e] (M e)=3^e-1 := by
    change shortcutStep^[e] (2^e-1)=3^e-1
    simpa only [Nat.mul_one] using run e 1 (by decide)
  have bridge : shortcutStep^[H+a t] (9*B t-1)=shortcutStep^[H+e] (M e) := by
    simp only [iterate_add_apply,upper_exit,tower]
    exact prepared
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) := even_clock e he even
  have contact : shortcutStep^[e+cl+H] (C e)=shortcutStep^[a t+pl+H] (9*B t-1) := by
    calc
      _ = shortcutStep^[H+e] (shortcutStep^[cl] (C e)) := by
        rw [←iterate_add_apply,show e+cl+H=H+e+cl by omega]
      _ = shortcutStep^[H+e] (shortcutStep^[pl] (M e)) := congrArg (shortcutStep^[H+e]) lc
      _ = shortcutStep^[pl] (shortcutStep^[H+e] (M e)) := by
        simp only [←iterate_add_apply,Nat.add_comm (H+e) pl]
      _ = shortcutStep^[pl] (shortcutStep^[H+a t] (9*B t-1)) := congrArg (shortcutStep^[pl]) bridge.symm
      _ = _ := by rw [←iterate_add_apply,show pl+(H+a t)=a t+pl+H by omega]
  have cb : e+cl+H≤b t+2*(max H H)+29 := by
    simp only [max_self]
    omega
  have pb : a t+pl+H≤a t+max H H+12 := by
    simp only [max_self]
    omega
  exact ⟨rfl,ht,he,even,eroom,pos,unit,fee,shrink,cb,pb,contact⟩

/-- The explicit tiny donor pays the original upper label, using only
matching Below at the original B and the strictly cheaper relay tail. -/
theorem upper_label (t h H J d : ℕ) (hd : 2≤d)
    (room : max H J+d≤276+24*t)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[J] (3^h-1))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (9*B t-1) ↔ P 1 := by
  obtain ⟨_,_,he,even,_,pos,_,fee,shrink,_,_,contact⟩ := bounded_donor t h H J d hd room hit
  let e := h+h%2
  change 64≤e at he
  change e%2=0 at even
  change 0<C e at pos
  change EvenCoverActualParent.W (C e)=81000*C e at fee
  change 2^d*C e<B t at shrink
  have feeLt : EvenCoverActualParent.W (C e)<EvenCoverActualParent.W (B t) := by
    rw [fee,parent_fee]
    have le : C e≤2^d*C e := by
      have p : 1≤(2:ℕ)^d := by
        have : 0<(2:ℕ)^d := by positivity
        omega
      simpa only [one_mul] using Nat.mul_le_mul_right (C e) p
    omega
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) := even_clock e he even
  have link : P (9*B t-1) ↔ P (C e) := (invariantLabel_of_meet inv contact).symm
  exact link.trans ((invariantLabel_of_meet inv lc).trans
    (UniversalIntegerRelay.tail inv below e (by omega) (fun _ => feeLt)))

#print axioms even_clock
#print axioms bounded_donor
#print axioms upper_label
end CollatzConjecture.PreparedPureUpperDonor
