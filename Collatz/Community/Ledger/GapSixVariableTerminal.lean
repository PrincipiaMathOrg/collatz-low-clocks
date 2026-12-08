import Collatz.Community.Ledger.GapSixMixedPhysical
import Collatz.Community.Ledger.TriplingRelativeMinusFiveExits

/-! The mixed terminal has the same comparison z versus 9z+2 as the
low-clock H1 reduction. Its next variable signed clock can use the
relative minus-five exit at the original physical parent. -/
namespace CollatzConjecture.GapSixVariableTerminal
open Function GapSixMixedReturns GapSixPhysicalReturn TriplingRelativeMinusFiveExits
set_option maxHeartbeats 1500000

private theorem lab {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {a b n : ℕ}
    (e : shortcutStep^[n] a=b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

private theorem row {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (i a p b q t : ℕ) (e : shortcutStep^[i] a=b) (f : shortcutSlope i a=p) :
    P (a+2^i*(q*t)) ↔ P (b+p*(q*t)) := lab hp (by rw [shortcutIterate_add_pow,e,f])

/-- The same ordinary six-step comparison with reversed endpoint order. -/
theorem commonHOneForm {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u : ℕ} (hu : 0<u) :
    (P (729*u-7) ↔ P (729*u-1)) ↔ (P (64*u-1) ↔ P (9*(64*u-1)+2)) := by
  obtain ⟨t,rfl⟩ : ∃ t,u=t+1 := ⟨u-1,by omega⟩
  have a:=row hp 6 63 729 728 1 t (by decide) (by decide)
  have b:=row hp 6 569 81 722 9 t (by decide) (by decide)
  rw [show 64*(t+1)-1=63+2^6*(1*t) by omega,
    show 9*(63+2^6*(1*t))+2=569+2^6*(9*t) by omega,a,b]
  rw [show 729*(t+1)-7=722+81*(9*t) by omega,show 729*(t+1)-1=728+729*(1*t) by omega]
  exact iff_comm

private theorem pairHeads {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : 0<u) : (P (729*u-7) ↔ P (432*u-5)) ∧ (P (729*u-1) ↔ P (96*u-1)) := by
  obtain ⟨t,rfl⟩ : ∃ t,u=t+1 := ⟨u-1,by omega⟩
  have l:=row hp 4 427 27 722 27 t (by decide) (by decide)
  have r:=row hp 5 95 243 728 3 t (by decide) (by decide)
  rw [show 729*(t+1)-7=722+27*(27*t) by omega,show 432*(t+1)-5=427+2^4*(27*t) by omega,
      show 729*(t+1)-1=728+243*(3*t) by omega,show 96*(t+1)-1=95+2^5*(3*t) by omega]
  exact ⟨l.symm,r.symm⟩

/-- At u=2^s b, the minus-one arm is 3^(s+6)b-1 and the other arm
is the minus-five remainder 2^r N-5, where N=3^(2k)·27b. -/
theorem signedNormalForm {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u s b k r : ℕ} (hb : 0<b) (uf : u=2^s*b) (clock : s+4=3*k+r) (hk : 0<k) :
    (P (729*u-7) ↔ P (729*u-1)) ↔
      (P (2^r*(3^(2*k)*(27*b))-5) ↔ P (3^(s+6)*b-1)) := by
  have hu : 0<u := by rw [uf];positivity
  obtain ⟨l,rh⟩:=pairHeads hp hu
  have s1:=lab hp (adaptive_odd_shift (s+5) (3*b) (by omega))
  have s5:=lab hp (shortcut_signedFive_periods_of_positive hk (show 0<2^r*(27*b) by positivity))
  have f5 : 432*u=2^(3*k)*(2^r*(27*b)) := by
    rw [←Nat.mul_assoc,←pow_add,←clock,uf,pow_add];ring
  have f1 : 96*u=2^(s+5)*(3*b) := by rw [uf,pow_add];ring
  rw [←f5,show 3^(2*k)*(2^r*(27*b))=2^r*(3^(2*k)*(27*b)) by ring] at s5
  rw [←f1,show 3^(s+5)*(3*b)=3^(s+6)*b by rw [show s+6=(s+5)+1 by omega,pow_succ];ring] at s1
  rw [l,rh,s5,s1]

/-- Original-budget closure if the minus-five exit is eligible and the
signed other head reaches a paid positive dyadic divisor. -/
theorem terminalWithRelativeExit {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B u s b k r drop j n : ℕ}
    (hb : 0<b) (uf : u=2^s*b) (clock : s+4=3*k+r) (hk : 0<k)
    (exit : ExitAtGrade k r (3^(2*k)*(27*b)) drop) (grade : 6≤k+r+drop)
    (size : 729*u-7<8*B) (split : 3^(s+6)*b=1+2^j*n) (hn : 0<n)
    (donor : 38*n<W B) (below : TriplingAgreementBelowWith W P B) :
    P (729*u-7) ↔ P (729*u-1) := by
  have hu : 0<u := by rw [uf];positivity
  obtain ⟨l,rh⟩:=pairHeads hp hu
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have bound : 64≤2^(k+r+drop) := Nat.pow_le_pow_right (by decide : 0<2) grade
  have pb:=Nat.mul_le_mul_right (W B) bound
  have sh : 432*u-5+5=2^(3*k+r)*(27*b) := by
    rw [show 432*u-5+5=432*u by omega,←clock,uf,pow_add];ring
  have a:=relativeMinusFiveOfTernarySource hp hw below hk (show 0<27*b by omega) sh
    (show 27*b=3^3*b by rfl) (by omega) exit
  have odd:=lab hp (adaptive_odd_shift (s+5) (3*b) (by omega))
  have f1 : 96*u=2^(s+5)*(3*b) := by rw [uf,pow_add];ring
  rw [←f1,show 3^(s+5)*(3*b)=3^(s+6)*b by rw [show s+6=(s+5)+1 by omega,pow_succ];ring,split,
    show 1+2^j*n-1=2^j*n by omega] at odd
  have ws:=odd.trans ((lab hp (shortcutFork_halvings j n)).trans
    (TriplingInitialInterval38.initial_interval hp hw below hn donor))
  exact (l.trans a).trans (rh.trans ws).symm

#print axioms commonHOneForm
#print axioms signedNormalForm
#print axioms terminalWithRelativeExit

/-- The graded exit and the paid dyadic divisor prove the original
comparison on every physical family after a swapped return. -/
theorem physicalSwapRelativeExit {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B y t m s b k r drop j n : ℕ}
    (family : GapSixParent B y) (it : Itinerary m y (4533+8192*t))
    (hb : 0<b) (uf : 5+9*t=2^s*b) (clock : s+4=3*k+r) (hk : 0<k)
    (exit : ExitAtGrade k r (3^(2*k)*(27*b)) drop) (grade : 6≤k+r+drop)
    (split : 3^(s+6)*b=1+2^j*n) (hn : 0<n) (donor : 38*n<W B)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨_,bud,eq⟩:=gapSixParentGeometry hp hw family below
  have le:=(itinerarySite it).1
  have h:=terminalWithRelativeExit hp hw hb uf clock hk exit grade (by omega) split hn donor below
  rw [show 729*(5+9*t)-7=3638+6561*t by omega,show 729*(5+9*t)-1=3638+6561*t+6 by omega] at h
  exact eq.mpr ((itineraryComparison hp it).mpr ((returnComparison hp (.two t)).mpr h))

/-- A compatible unbounded parameter window for the two simultaneous
guards; on each physical progression the dyadic condition is one residue
on the odd part b and may be combined with its odd progression stride. -/
theorem unboundedWindowExample {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B y t m s b k l n : ℕ}
    (family : GapSixParent B y) (it : Itinerary m y (4533+8192*t))
    (hb : 0<b) (uf : 5+9*t=2^s*b) (ks : k=37+64*l) (ss : s+3=3*k)
    (split : 3^(s+6)*b=1+2^(s+10)*n) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  let N:=3^(2*k)*(27*b)
  have form : 3^k*N=3^(s+6)*b := by
    dsimp [N];rw [←Nat.mul_assoc,←pow_add,show k+2*k=s+3 by omega,
      show s+6=(s+3)+3 by omega,pow_add (3:ℕ) (s+3) 3];ring
  have scale : 2^(s+10)=256*2^(s+2) := by
    rw [show s+10=8+(s+2) by omega,pow_add];rfl
  have a : 3^k*N ≡ 1 [MOD 256] := by
    change (3^k*N)%256=1
    rw [form,split,scale,Nat.mul_assoc];omega
  have pk : 3^k ≡ (3:ℕ)^37 [MOD 256] := by
    rw [ks,pow_add,pow_mul]
    have h : ((3:ℕ)^64)^l ≡ 1^l [MOD 256] := (show (3:ℕ)^64 ≡ 1 [MOD 256] by decide).pow l
    simpa only [one_pow,mul_one] using (h.mul_left ((3:ℕ)^37))
  have inv : 3^k*187 ≡ 1 [MOD 256] := (pk.mul_right 187).trans (by decide)
  have cop : Nat.Coprime 256 (3^k) := (show Nat.Coprime 256 3 by decide).pow_right k
  have ph : N%256=187 := Nat.ModEq.cancel_left_of_coprime cop (a.trans inv.symm)
  have ex : ExitAtGrade k 1 N 0 :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ph⟩)))
  have cheapN : n < 5+9*t := by
    have mulp:=Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide : 3≤4) s)
    have four : (4:ℕ)^s=2^s*2^s := by rw [show (4:ℕ)=2*2 by decide,mul_pow]
    have high : 3^(s+6)*b ≤ 2^(s+10)*(5+9*t) := calc
      _ = 729*(3^s*b) := by rw [pow_add];ring
      _ ≤ 729*(4^s*b) := Nat.mul_le_mul_left _ mulp
      _ ≤ 1024*(4^s*b) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [uf,pow_add,four];ring
    exact Nat.lt_of_mul_lt_mul_left (show 2^(s+10)*n<2^(s+10)*(5+9*t) by omega)
  have hn : 0<n := by
    have sh : 6 ≤ s + 6 := by omega
    have powb : 729 ≤ 3^(s+6) := Nat.pow_le_pow_right (by decide : 0<3) sh
    have big: 729≤3^(s+6)*b := powb.trans (Nat.le_mul_of_pos_right _ hb)
    by_contra! h
    rw [show n=0 by omega,Nat.mul_zero] at split
    omega
  obtain ⟨_,bud,_⟩:=gapSixParentGeometry hp hw family below
  have le:=(itinerarySite it).1
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  exact physicalSwapRelativeExit hp hw family it hb uf (by omega : s+4=3*k+1)
    (by omega) ex (by omega) split hn (by omega) below

#print axioms physicalSwapRelativeExit
#print axioms unboundedWindowExample

end CollatzConjecture.GapSixVariableTerminal
