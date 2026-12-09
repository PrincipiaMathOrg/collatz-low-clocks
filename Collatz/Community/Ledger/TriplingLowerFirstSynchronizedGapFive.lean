import Collatz.Community.Ledger.TriplingLowerFirstThreeOddGaps
import Collatz.Community.Ledger.TriplingLowerFirstShortTwo
import Collatz.Community.Ledger.ClockTwo4510LastExit

namespace CollatzConjecture.TriplingLowerFirstSynchronizedGapFive
open TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private avoid from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest

def base (h w : ℕ) : ℕ := 9^((h+2)/3)*(2^((h+2)%3)*w)

private theorem half {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (2*n)↔P n := by simpa [shortcutStep] using hp (2*n)

private theorem ten {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (j n : ℕ) (hn : 0<n) :
    P (8^j*n-10)↔P (9^j*n-10) := by
  cases j with
  | zero => simp
  | succ j =>
    have a:=label hp (ClockTwo4510LastExit.lowLadderThreeStepIterate j (8*n) (by omega))
    have b : P (8*(9^j*n)-10)↔P (9*(9^j*n)-10) := by
      by_cases sz : 2≤9^j*n
      · simpa using label hp (ClockTwo4510LastExit.lowLadderThreeStepIterate 1 (9^j*n) sz)
      · have pos : 0<9^j*n := by positivity
        have one : 9^j*n=1 := by omega
        simp [one]
    rw [show 9^j*(8*n)=8*(9^j*n) by ring] at a
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm,Nat.mul_comm] using a.trans b

private theorem five {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (j n : ℕ) (hn : 0<n) :
    P (8^j*n-5)↔P (9^j*n-5) := by
  have a:=ten hp j (2*n) (by omega)
  rw [show 8^j*(2*n)-10=2*(8^j*n-5) by rw [show 8^j*(2*n)=2*(8^j*n) by ring];omega,
      show 9^j*(2*n)-10=2*(9^j*n-5) by rw [show 9^j*(2*n)=2*(9^j*n) by ring];omega] at a
  exact (half hp _).symm.trans (a.trans (half hp _))

/-- The same number of complete signed periods transports both differences.
The lower scalar carries at most two factors of two when w is odd. -/
theorem transport {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {d h w : ℕ}
    (fac : d=2^h*w) (wp : 0<w) :
    (P (4*d-5)↔P (base h w-5)) ∧ (P (4*d-10)↔P (base h w-10)) ∧
    (P (16*d-5)↔P (9*base h w-10)) ∧ (P (32*d-5)↔P (9*base h w-5)) := by
  let j:=(h+2)/3
  let r:=(h+2)%3
  let n:=2^r*w
  have ex : 3*j+r=h+2 := by dsimp [j,r];omega
  have src : 8^j*n=4*d := by
    calc
      _ = 2^(3*j+r)*w := by rw [pow_add,pow_mul];dsimp [n];ring
      _ = _ := by rw [ex,fac,pow_add];ring
  have np : 0<n := by dsimp [n];positivity
  have a:=five hp j n np
  have b:=ten hp j n np
  have c:=ten hp (j+1) n np
  have e:=five hp (j+1) n np
  have dst : 9^j*n=base h w := rfl
  rw [src,dst] at a b
  have src' : 8^(j+1)*n=32*d := by rw [pow_succ,show 8^j*8*n=8*(8^j*n) by ring,src];ring
  have dst' : 9^(j+1)*n=9*base h w := by rw [pow_succ,←dst];ring
  rw [src',dst'] at c e
  rw [show 32*d-10=2*(16*d-5) by omega] at c
  exact ⟨a,b,(half hp _).symm.trans c,e⟩

private theorem light2 {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {x : ℕ}
    (dy : x%4=2) (a : x%81≠1) (b : x%81≠64) : W x≤x := by
  have off {m r : ℕ} (div : 4∣m) (bad : r%4≠2) : x%m≠r := avoid div (by rw [dy];exact Ne.symm bad)
  have t1 : x%4782969≠1 := avoid (k:=81) (by decide) a
  have t2 : x%4782969≠4782952 := avoid (k:=81) (by decide) b
  apply hw.2.2 _ _ (Or.inl (by omega)) (off (by decide) (by decide))
  simp only [extendedTriplingWeight,off (m:=16) (r:=1) (by decide) (by decide),
    off (m:=8192) (r:=2031) (by decide) (by decide),
    off (m:=1099511627776) (r:=1099511627775) (by decide) (by decide),
    off (m:=1099511627776) (r:=1099511627768) (by decide) (by decide),
    off (m:=1099511627776) (r:=1099511627759) (by decide) (by decide),
    off (m:=1099511627776) (r:=0) (by decide) (by decide),t1,t2,ite_false,one_mul]

private theorem twoGates {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d B : ℕ} (dp : 0<d) (deep : 65536∣d)
    (tri : d%81=68 ∨ d%81=26 ∨ d%81=44) (cap : 16*d≤B)
    (below : TriplingAgreementBelowWith W P B) :
    (P (4*d-5)↔P 1) ∧ (P (4*d-10)↔P 1) := by
  obtain ⟨k,hk⟩:=deep
  let i:=k-1
  have eqn : d=65536+65536*i := by dsimp [i];clear * -hk dp;omega
  let g:=786418+786432*i
  let s:=995302+995328*i
  have tg : g%81=73 ∨ g%81=55 ∨ g%81=28 := by
    have id : g+14=12*d := by rw [eqn];dsimp [g];ring
    clear * -id tri
    rcases tri with t|t|t <;> omega
  have ts : s%81=55 := by dsimp [s];clear * -i;omega
  have lwg:=light2 hw (x:=g) (by dsimp [g];clear * -i;omega) (by clear * -tg;omega) (by clear * -tg;omega)
  have lws:=light2 hw (x:=s) (by dsimp [s];clear * -i;omega) (by clear * -ts;omega) (by clear * -ts;omega)
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have upper (x : ℕ) (pos : 0<x) (ad : x%9=1) (light : W x≤x) (fee : x<B) :=
    below x pos ad (light.trans_lt (fee.trans_le rank))
  have gc:=upper g (by dsimp [g];omega) (by clear * -tg;omega) lwg (by dsimp [g];clear * -eqn cap;omega)
  have sc:=upper s (by dsimp [s];omega) (by clear * -ts;omega) lws (by dsimp [s];clear * -eqn cap;omega)
  have p:=TriplingInitialInterval38.initial_interval hp hw below (n:=value (1023,1024) i)
    (by dsimp [value];omega) (by dsimp [value];clear * -eqn cap rank;omega)
  change P (value (786418,786432) i)↔P (9*g-1) at gc
  change P (value (995302,995328) i)↔P (9*s-1) at sc
  rw [show 9*g-1=value (7077761,7077888) i by dsimp [g,value];clear * -i;omega] at gc
  rw [show 9*s-1=value (8957717,8957952) i by dsimp [s,value];clear * -i;omega] at sc
  rw [show 4*d-5=value (262139,262144) i by rw [eqn];dsimp [value];clear * -i;omega,
      show 4*d-10=value (262134,262144) i by rw [eqn];dsimp [value];clear * -i;omega]
  exact ⟨(join hp (262139,262144) (786418,786432) 1 1 (by decide) i).trans
    (gc.trans ((join hp (7077761,7077888) (1023,1024) 18 10 (by decide) i).trans p)),
    (join hp (262134,262144) (995302,995328) 11 5 (by decide) i).trans
    (sc.trans ((join hp (8957717,8957952) (1023,1024) 11 9 (by decide) i).trans p))⟩

/-- Across all three physical odd coordinates the lower fixed-gap pair is
already paid. Only the upper member one factor of nine later remains. -/
theorem paidLowerPair {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d h w : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (coord : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4)
    (fac : d=2^h*w) (odd : Odd w) (deep : 65536∣d) (below : TriplingAgreementBelowWith W P B) :
    (P (base h w-5)↔P 1) ∧ (P (base h w-10)↔P 1) ∧ (P (9*base h w-10)↔P 1) ∧
    ((P B↔P (9*B-1))↔(P (9*base h w-5)↔P 1)) := by
  obtain ⟨fund,orig⟩:=TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent cv coord below
  obtain ⟨a,b,cx,e⟩:=transport hp fac odd.pos
  have cc : c%81=73 := by
    have eqn : 512*c+0=81*(3^27*v)+35 := by rw [Nat.add_zero,cv];ring
    have h:=Nat.mod_add_div c 81
    clear * -eqn h;omega
  have tri : d%81=68 ∨ d%81=26 ∨ d%81=44 := by
    clear * -coord cc
    rcases coord with x|x|x <;> omega
  have dp : 0<d := fac ▸ Nat.mul_pos (pow_pos (by decide) _) odd.pos
  have cap : 16*d≤B := by
    rcases coord with x|x|x <;> linarith only [x,cv,parent,physical,Nat.zero_le k]
  obtain ⟨p,s⟩:=twoGates hp hw dp deep tri cap below
  refine ⟨a.symm.trans p,b.symm.trans s,cx.symm.trans fund,?_⟩
  constructor
  · intro h
    exact e.symm.trans ((orig.mp h).symm.trans fund)
  · intro h
    exact orig.mpr (fund.trans (e.trans h).symm)

#print axioms transport
#print axioms paidLowerPair
end CollatzConjecture.TriplingLowerFirstSynchronizedGapFive
