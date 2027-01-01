import Collatz.Community.Ledger.WalletChartPrimitivePeriod
namespace CollatzConjecture.WalletChartHeightGap
open WalletChartNaturalPrice (Match W D)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (S A axis)
open WalletChartNaturalPorts (slope owner intercept)
open WalletFarClockPhysical (num den common)
open WalletChartPrimitivePeriod (period multiplier)
open WalletLadderWords (C)

theorem near {z b R j h k u g} (p:Match z b R j h k (u:ℕ)) (f:Funded z b j h k g)
    (debt:W*axis z R≤2^g*C u):R*(den z h-num z b j g)<2*num z b j g:=by
  let P:=2^g*D*2^j
  let Q:=W*3^19*3^h
  let a:=slope z b
  have bad:¬WalletChartExactEnvelope.Point z b j h g R:=fun ok=>debt.not_gt (WalletChartExactEnvelope.pay p.1 ok)
  change ¬P*(owner z b R+1)≤W*axis z R*(3^19*3^h) at bad
  have bound:=Nat.lt_of_not_ge bad
  unfold owner axis at bound
  have xlt:intercept z b+1≤2*a:=by cases z <;> cases b <;> decide
  have l:=f.1
  change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at l
  have en:=WalletFarClockPhysical.norm_num' z b j g
  have ed:=WalletFarClockPhysical.norm_den z h
  rw [en,ed] at l
  have small:=Nat.lt_of_mul_lt_mul_right l
  have eq:=Nat.sub_add_cancel small.le
  have n: P*a=num z b j g*common z:=by dsimp [P,a];linear_combination en
  have d: Q*S z=den z h*common z:=by dsimp [Q];linear_combination ed
  have rem:(den z h-num z b j g)*common z+P*a=Q*S z:=by rw [n,d,←Nat.add_mul,eq]
  have cap: R*((den z h-num z b j g)*common z) < 2*(P*a):=by
    have ba:Q*(A z+S z*R)<P*(intercept z b+a*R+1):=by dsimp [Q,a];linear_combination bound
    have le:=Nat.mul_le_mul_left P xlt
    nlinarith only [ba,rem,congrArg (fun m:ℕ=>R*m) rem,le,Nat.zero_le (Q*A z)]
  have final : (R*(den z h-num z b j g))*common z < (2*num z b j g)*common z := by
    rw [n] at cap
    simpa only [Nat.mul_assoc] using cap
  exact Nat.lt_of_mul_lt_mul_right final

theorem polynomial {z b R j h k u g B} (p:Match z b R j h k (u:ℕ)) (f:Funded z b j h k g)
    (debt:W*axis z R≤2^g*C u) (gap:num z b j g≤B*(den z h-num z b j g)):R<2*B:=by
  have xy: R*(den z h-num z b j g)<2*B*(den z h-num z b j g):=by
    calc
      _<2*num z b j g:=near p f debt
      _≤2*(B*(den z h-num z b j g)):=Nat.mul_le_mul_left _ gap
      _=_:=by ring
  exact Nat.lt_of_mul_lt_mul_right xy

theorem depth {z b j h k g} (f:Funded z b j h k g) (clock:54≤j):2^j<W*S z*period z b h:=by
  have stronger:=WalletChartPrimitivePeriod.spread f clock
  have pos:0 < multiplier z b h:=by unfold multiplier;positivity
  have co:0<2^g*D:=by unfold D;positivity
  have lo:2^j≤2^g*D*2^j*multiplier z b h:=
    (Nat.le_mul_of_pos_left _ co).trans (Nat.le_mul_of_pos_right _ pos)
  have sp:0<WalletChartPrimitivePeriod.spacing:=by decide
  omega

#print axioms near
#print axioms polynomial
#print axioms depth
end CollatzConjecture.WalletChartHeightGap
