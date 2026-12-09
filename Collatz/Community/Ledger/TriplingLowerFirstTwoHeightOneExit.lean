import Collatz.Community.Ledger.TriplingLowerFirstTwoHeightOne

/-! Original-budget comparisons after the first exit from the signed five-cycle. -/

namespace CollatzConjecture.TriplingLowerFirstTwoHeightOneExit

open Function TriplingAffineRoute
open private native from Collatz.Community.Ledger.TriplingLowerFirstTwoHeightOne
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem lap {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (a : ℕ) (pos : 0<a) : P (8*a-5) ↔ P (9*a-5) := by
  have h := link hp (3,8) (4,9) 3 0 (by decide +kernel) (a-1)
  dsimp only [value] at h
  simpa only [show 3+8*(a-1)=8*a-5 by omega,show 4+9*(a-1)=9*a-5 by omega] using h

private theorem laps {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (L a : ℕ) (pos : 0<a) : P (8^L*a-5) ↔ P (9^L*a-5) := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    rw [show 8^(L+1)*a=8*(8^L*a) by rw [pow_succ];ring]
    refine (lap hp _ (by positivity)).trans ?_
    rw [show 9*(8^L*a)=8^L*(9*a) by ring,show 9^(L+1)*a=9^L*(9*a) by rw [pow_succ];ring]
    exact ih _ (by positivity)

private theorem exit {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {V : ℕ} (od : Odd V) (large : 29≤V) (r : ℕ) (rr : r≤2) :
    P (2^r*V-5) ↔
      P ((3^(if r=0 then 0 else if r=1 then 1 else 3)*V-1)/2 -
        (if r=0 then 2 else if r=1 then 3 else 14)) := by
  obtain ⟨n,eq⟩ : ∃ n,V=29+2*n := ⟨(V-29)/2,by have := Nat.odd_iff.mp od;omega⟩
  interval_cases r
  · have h:=link hp (24,2) (12,1) 1 0 (by decide +kernel) n
    dsimp only [value] at h
    norm_num
    convert h using 2 <;> omega
  · have h:=link hp (53,4) (40,3) 2 0 (by decide +kernel) n
    dsimp only [value] at h
    norm_num
    convert h using 2 <;> omega
  · have h:=link hp (111,8) (377,27) 3 0 (by decide +kernel) n
    dsimp only [value] at h
    norm_num
    convert h using 2 <;> omega

private theorem release {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {L r a : ℕ} (od : Odd a) (hl : 12≤L) (rr : r≤2) :
    P (8^L*(2^r*a)-5) ↔
      P ((3^(2*L+(if r=0 then 0 else if r=1 then 1 else 3))*a-1)/2 -
        (if r=0 then 2 else if r=1 then 3 else 14)) := by
  have ap := od.pos
  have le : 9^2≤(9:ℕ)^L := Nat.pow_le_pow_right (by decide) (by omega)
  have ge : 29≤9^L*a := by have := Nat.le_mul_of_pos_right (9^L) ap;omega
  have h := exit hp ((show Odd (9^L:ℕ) from (show Odd (9:ℕ) by decide).pow).mul od) ge r rr
  have run := laps hp L (2^r*a) (by positivity)
  rw [show 9^L*(2^r*a)=2^r*(9^L*a) by ring] at run
  rw [pow_add,pow_mul]
  norm_num only [Nat.reducePow]
  refine run.trans ?_
  have comm (b : ℕ) : (9^L*b)*a=b*(9^L*a) := by ring
  rwa [comm]


private theorem reference {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B n u : ℕ} (ou : Odd u)
    (np : 1≤n) (fee : 38*(2^n*u-1)<B) (below : TriplingAgreementBelowWith W P B) :
    P ((3^n*u-1)/2) ↔ P 1 := by
  have up:=ou.pos
  have a : 2^1≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide) np
  have b := Nat.le_mul_of_pos_right (2^n) up
  have pay := TriplingInitialInterval38.initial_interval hp hw below (n:=2^n*u-1) (by omega)
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have odd := Nat.odd_iff.mp ((show Odd (3^n:ℕ) from (show Odd (3:ℕ) by decide).pow).mul ou)
  have half:=label hp (shortcutFork_halvings 1 ((3^n*u-1)/2))
  rw [show 2^1*((3^n*u-1)/2)=3^n*u-1 by omega] at half
  exact half.symm.trans ((label hp (adaptive_odd_shift n u up)).symm.trans pay)

private theorem buy_exit {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {a B : ℕ}
    (pos : 0<a) (adm : (8*a)%81=28) (price : 12*(8*a)-2<B)
    (below : TriplingAgreementBelowWith W P B) : P (9*(8*a)-1) ↔ P (243*a-5) := by
  let g:=12*(8*a)-2
  have bin : g%16=14 := by dsimp [g];omega
  have trit : g%81=10 := by dsimp [g];omega
  have eq : g=value (334,1296) (g/1296) := by dsimp [value];clear * -bin trit;omega
  have weight : W g≤g := by
    conv_lhs => rw [eq]
    exact (light_sound hw (c:=(334,1296)) (by decide) _).trans_eq eq.symm
  have gate:=below g (by dsimp [g];omega) (by clear * -trit;omega)
    (weight.trans_lt (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have lo:=link hp (94,96) (71,72) 2 0 (by decide +kernel) (a-1)
  have hi:=link hp (845,864) (238,243) 5 0 (by decide +kernel) (a-1)
  dsimp only [value] at lo hi
  have a1 : P g↔P (9*(8*a)-1) := by
    dsimp only [g]
    convert lo using 2 <;> omega
  have a2 : P (9*g-1)↔P (243*a-5) := by
    dsimp only [g]
    convert hi using 2 <;> omega
  exact a1.symm.trans (gate.trans a2)

/-- On the physical height-one family the exit from the five-cycle gives gaps
two, three and fourteen in the three height residues. The earlier pair is paid
at the same original parent. -/
theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q Y L r u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=32*q+4) (odd : Odd q) (ys : 3*q+1=4*Y)
    (fac : Y=8^(L+1)*(2^r*u)) (ou : Odd u) (rr : r≤2) (hl : 12≤L)
    (below : TriplingAgreementBelowWith W P B) :
    let e:=2*L+(if r=0 then 0 else if r=1 then 1 else 3)
    let δ:=if r=0 then 2 else if r=1 then 3 else 14
    let R:=fun n : ℕ => (3^n*u-1)/2
    (P (R (e+5))↔P 1) ∧ (P (R e)↔P 1) ∧ (P (R e-δ)↔P 1) ∧
      ((P B↔P (9*B-1)) ↔ (P (R (e+5))↔P (R (e+5)-δ))) := by
  dsimp only
  let s:=if r=0 then 0 else if r=1 then 1 else 3
  let e:=2*L+s
  let δ:=if r=0 then 2 else if r=1 then 3 else 14
  let R:=fun n : ℕ => (3^n*u-1)/2
  change (P (R (e+5))↔P 1) ∧ (P (R e)↔P 1) ∧ (P (R e-δ)↔P 1) ∧
    ((P B↔P (9*B-1)) ↔ (P (R (e+5))↔P (R (e+5)-δ)))
  have up:=ou.pos
  have vp : 0<v := by rw [physical];positivity
  have lift : 65536*Y=3^36*v+18745 := by linarith only [cv,gap,ys]
  have residue : Y%81=28 := by
    have h : 65536*Y=81*(3^32*v)+18745 := by rw [lift];ring
    have eqn : 65536*Y≡65536*28 [MOD 81] := by
      change (65536*Y)%81=_
      rw [h,Nat.add_mod,Nat.mul_mod]
      norm_num
    exact Nat.ModEq.cancel_left_of_coprime (c:=65536) (by decide) eqn
  have price : 12*Y-2<B := by
    have h:=Nat.sub_le (12*Y) 2
    linarith only [parent,lift,h,Nat.succ_le_of_lt vp]
  let a:=8^L*(2^r*u)
  have fact : Y=8*a := by rw [fac,pow_succ'];dsimp only [a];ring
  have alarge : 6≤a := by
    have le : 8^1≤(8:ℕ)^L:=Nat.pow_le_pow_right (by decide) (by clear * -hl;omega)
    have :=Nat.le_mul_of_pos_right (8^L) (show 0<2^r*u by positivity)
    dsimp only [a];clear * -le this;omega
  have ax:=buy_exit hp hw (a:=a) (by clear * -alarge;omega) (fact ▸ residue) (fact ▸ price) below
  have lowfee := TriplingInitialInterval38.initial_interval hp hw below (n:=a-5) (by clear * -alarge;omega)
    ((show 38*(a-5)<B by clear * -fact price alarge;omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have lower := release hp ou hl rr
  change P (a-5) ↔ P (R e-δ) at lower
  have upper := release hp ((show Odd (243:ℕ) by decide).mul ou) hl rr
  have left : 8^L*(2^r*(243*u))=243*a := by dsimp only [a];ring
  have right : 3^e*(243*u)=3^(e+5)*u := by rw [pow_add];ring
  change P (8^L*(2^r*(243*u))-5) ↔ P ((3^e*(243*u)-1)/2-δ) at upper
  rw [left,right] at upper
  have pay (n : ℕ) (np : 1≤n) (fit : n+2≤3*(L+1)+r) : P (R n)↔P 1 := by
    have rep : Y=2^(3*(L+1)+r)*u := by rw [fac,pow_add 2 (3*(L+1)) r,pow_mul];ring
    have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) fit)
    rw [←rep,pow_add] at le
    have le' : 4*(2^n*u)≤Y := by
      calc
        4*(2^n*u) = (2^n*2^2)*u := by ring
        _ ≤ Y := le
    exact reference hp hw ou np (by clear * -le' price;omega) below
  have se : s≤3 := by dsimp only [s];split <;> (try split) <;> decide
  have p0:=pay e (by dsimp only [e];clear * -hl se rr;omega) (by dsimp only [e];clear * -hl se rr;omega)
  have p5:=pay (e+5) (by dsimp only [e];clear * -hl se rr;omega) (by dsimp only [e];clear * -hl se rr;omega)
  have high:=label hp (adaptive_odd_shift 2 Y (by clear * -fact alarge;omega))
  change P (4*Y-1)↔P (9*Y-1) at high
  rw [show 4*Y-1=3*q by clear * -ys;omega,fact] at high
  have old:=(native hp hw physical parent cv gap odd below).1
  have track:=high.trans (ax.trans upper)
  refine ⟨p5,p0,lower.symm.trans lowfee,old.trans ?_⟩
  exact ⟨fun h=>p5.trans (track.symm.trans h).symm,fun h=>track.trans (h.symm.trans p5)⟩

#print axioms transfer
end CollatzConjecture.TriplingLowerFirstTwoHeightOneExit
