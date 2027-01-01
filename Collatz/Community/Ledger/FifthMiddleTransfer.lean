import Collatz.Community.Ledger.FifthCarryFoot
import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.FifthMiddleTransfer
open FifthCarryAxis (b d h)
open Row314MiddleFootprints (weight Explicit Kept)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Tight)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private theorem kept {x : ℕ} (row : x%576=82) : ¬Row314MiddleFootprints.Promoted x := by
  intro raised
  have five := raised.1
  omega

theorem prices (L t : ℕ) : weight L (b t)=2^30*b t ∧ weight L (d t)=2^30*d t ∧
    11352*weight L (d t)<weight L (b t) := by
  obtain ⟨_,_,_,br,dr,_⟩ := FifthCarryAxis.source t
  have eb := Row314MiddleRaise.weight_eq (E:=Row314MiddleFootprints.Allowed) (kept br) L
  have ed := Row314MiddleRaise.weight_eq (E:=Row314MiddleFootprints.Allowed) (kept dr) L
  change Row314MiddleRaise.weight _ _ _ = _ ∧ Row314MiddleRaise.weight _ _ _ = _ ∧
    11352*Row314MiddleRaise.weight _ _ _ < Row314MiddleRaise.weight _ _ _
  rw [eb,ed]
  exact FifthCarryFoot.prices L t

private theorem cheaper (L t : ℕ) : weight L (d t)<weight L (b t) := by
  have bound := (prices L t).2.2
  omega

theorem swapped (L t : ℕ) : Original54CrossedRank.Swapped (weight L) (b t) := by
  obtain ⟨_,_,_,_,_,pos,unit,_⟩ := FifthCarryAxis.source t
  exact ⟨d t,42,0,42,0,pos,unit,cheaper L t,FifthCarryAxis.upper t,FifthCarryAxis.lower t⟩

theorem strict {r : ℕ} (pos : 0<r) (L t : ℕ) :
    weight L (b t) < FifthRankReplacement.weight (weight L) r (b t) ∧
    FifthRankReplacement.weight (weight L) r (d t) = weight L (d t) :=
  ⟨FifthRankReplacement.strict _ pos t,FifthRankReplacement.at_donor _ r t⟩

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (b t)) : Q P (b t) := by
  obtain ⟨_,_,_,_,_,pos,unit,_⟩ := FifthCarryAxis.source t
  exact FifthCarryAxis.purchase inv t (below _ pos unit (cheaper L t))

theorem explicit (t : ℕ) : Explicit (h t) := by
  obtain ⟨form,even,special,_⟩:=FifthCarryAxis.source t
  exact ⟨Or.inl ⟨even,by change Row314TwoFamilyIndependentFootprints.Shield (82+288*h t);rw [←form];exact (FifthCarryFoot.shield t).1⟩,special,FifthCarryFoot.clear_six t,FifthCarryFoot.clear_checked t⟩

def Guard (L h : ℕ) : Prop :=
  Tight Shield Kept h ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧
    ¬Row314CommonRank.Paid (weight L) h ∧ ¬Checked h

theorem old {L : ℕ} {P : ℕ→Prop} : Row314MiddleFootprints.Remaining L P ↔
    FifthRankReplacement.Prior (weight L) (Guard L) P := by
  constructor
  · intro previous h g
    exact previous h g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  · intro grouped h a b c d e
    exact grouped h ⟨a,b,c,d,e⟩

theorem replay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L r x : ℕ)
    (budget : TriplingAgreementBelowWith (FifthRankReplacement.weight (weight L) r) P x) :
    TriplingAgreementBelowWith (weight L) P x := FifthRankReplacement.replay inv (cheaper L) r x budget

theorem successor {L : ℕ} (big : 2^77<L) (r : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FifthRankReplacement.Remaining (weight L) (Guard L) ReachesOne r :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (old.trans (FifthRankReplacement.transfer invariant (cheaper L) (Guard L) r))

#print axioms explicit
#print axioms paid
#print axioms strict
#print axioms swapped
#print axioms prices
#print axioms replay
#print axioms successor
end CollatzConjecture.FifthMiddleTransfer
