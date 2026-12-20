import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.MixedForwardWall
namespace CollatzConjecture.PureExitParityPrice
open Function MixedBundleTrajectory PureExitSandwich PureExitOdds

theorem physical (k r : ℕ) :
    (665*r≤63*k+1054*odds r (U k)+665 →
      81000*B k 1<196609*shortcutStep^[r] (U k)) ∧
    (r≤11*k → 29*k+485*odds r (U k)+612≤306*r →
      196609*shortcutStep^[r] (U k)<81000*B k 1) :=
  ⟨fun h=>necessary k r 1 196609 h (by decide +kernel),
   fun win h=>sufficient k r 2 196609 win h (by decide +kernel) (by decide)⟩

open EvenCoverActualParent TriplingNineStackedThree MixedLateSquare

theorem gate_price (t r : ℕ) :
    let k:=MixedLateSquare.grade t
    let x:=shortcutStep^[r] (U k)
    (665*r≤63*k+1054*odds r (U k)+665*93 → W (source t)<ExactEvenGatePrice.rate*ExactEvenGatePrice.last x) ∧
    (r≤11*k → 29*k+485*odds r (U k)+306*94≤306*r → MixedLateActualWallet.full (source t) x) := by
  let k:=MixedLateSquare.grade t
  let b:=source t
  let x:=shortcutStep^[r] (U k)
  have fee : W b=81000*b := by unfold b;rw [(origin t).2,MixedForwardWall.shape,MixedPhysicalMember.price]
  have pos : 0<x := by
    have lo:=(PureExitOdds.lower r (U k))
    have pu : 0<U k := by
      have p : 0<(3:ℕ)^(7*k):=pow_pos (by decide) _
      unfold U;rw [pow_add];omega
    have p:=Nat.mul_pos (pow_pos (by decide : 0<(3:ℕ)) (odds r (U k))) pu
    change 3^odds r (U k)*U k≤2^r*x at lo
    by_contra! off;rw [show x=0 by omega,Nat.mul_zero] at lo;omega
  constructor
  · intro h
    have floor : 196321*x≤ExactEvenGatePrice.last x := by unfold ExactEvenGatePrice.last;omega
    have v:=necessary k r 93 (ExactEvenGatePrice.rate*196321) h (by decide +kernel)
    change 81000*b<ExactEvenGatePrice.rate*196321*x at v
    change W b<ExactEvenGatePrice.rate*ExactEvenGatePrice.last x
    rw [fee];rw [Nat.mul_assoc] at v
    exact v.trans_le (Nat.mul_le_mul_left _ floor)
  intro win h
  have less:=sufficient k r 94 (ExactEvenGatePrice.rate*196609) win h (by decide +kernel) (by decide +kernel)
  change ExactEvenGatePrice.rate*196609*x<81000*b at less
  refine ⟨pos,?_⟩
  intro f lo
  change W (10+288*f.val)<W b
  rw [ExactEvenGatePrice.price,fee];rw [Nat.mul_assoc] at less
  exact (Nat.mul_le_mul_left _ lo.le).trans_lt less

#print axioms physical
#print axioms gate_price
end CollatzConjecture.PureExitParityPrice
