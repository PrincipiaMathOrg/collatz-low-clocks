import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.FifthShieldRebooked
import Collatz.Community.Ledger.FifthCarryRank
import Collatz.Community.Ledger.FifthRankReplacement
namespace CollatzConjecture.FifthCarryFoot
open FifthCarryAxis (b d pb pd kb kd h)
open Row314FootRank (b243_65 b81_37)
open Row314IndependentOwnOne (replace729_146)
open Row314JointOwnOne (tickets729_499)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield weight)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TariffBottom (parent Tight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 36000
set_option maxHeartbeats 3600000

theorem old_b (t : ℕ) : Row314RebookedFootprints.Shield (b t) := by
  obtain ⟨eq,_,_,_,row⟩:=FifthCarryAxis.edge_b t
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  refine ⟨row,b243_65,.of243_65,by decide +kernel,b243_65[4]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change b t%15116544=19172818%15116544
  rw [eq];simp

theorem carry_b (t : ℕ) : Row314CarrySix.Edge (pb t) (b t) := by
  obtain ⟨g,p,_,_,_⟩:=FifthCarryAxis.edge_b t
  exact ⟨_,_,Row314CarrySix.Book.b243_65,b243_65[4]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),FifthCarryAxis.ib t,p,g⟩

theorem cheap_b (t : ℕ) : SixDonor (pb t) := by
  obtain ⟨_,_,receipt,six,_⟩:=FifthCarryAxis.edge_b t
  exact ⟨six,replace729_146,Row314TwoFamilyIndependentOne.Used.breplace729_146,
    replace729_146[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),kb t,receipt⟩

theorem shield_b {R : ℕ→Prop} (t : ℕ) (cheap : R (pb t)) :
    Row314CarrySixShield.Shield R (b t) :=
  .seed (old_b t) (Or.inr ⟨pb t,cheap,carry_b t⟩)

theorem old_d (t : ℕ) : Row314RebookedFootprints.Shield (d t) := by
  obtain ⟨eq,_,_,_,row⟩:=FifthCarryAxis.edge_d t
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  refine ⟨row,b81_37,.of81_37,by decide +kernel,b81_37[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change d t%663552=968338%663552
  rw [eq];simp

theorem carry_d (t : ℕ) : Row314CarrySix.Edge (pd t) (d t) := by
  obtain ⟨g,p,_,_,_⟩:=FifthCarryAxis.edge_d t
  exact ⟨_,_,Row314CarrySix.Book.b81_37,b81_37[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),FifthCarryAxis.id t,p,g⟩

theorem cheap_d (t : ℕ) : SixDonor (pd t) := by
  obtain ⟨_,_,receipt,six,_⟩:=FifthCarryAxis.edge_d t
  exact ⟨six,tickets729_499,Row314TwoFamilyIndependentOne.Used.btickets729_499,
    tickets729_499[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),kd t,receipt⟩

theorem shield_d {R : ℕ→Prop} (t : ℕ) (cheap : R (pd t)) :
    Row314CarrySixShield.Shield R (d t) :=
  .seed (old_d t) (Or.inr ⟨pd t,cheap,carry_d t⟩)


theorem shield (t : ℕ) : Shield (b t) ∧ Shield (d t) :=
  ⟨shield_b t (R:=CheapSix) (Or.inl (cheap_b t)),shield_d t (R:=CheapSix) (Or.inl (cheap_d t))⟩

theorem clear_checked {X : ℕ→Prop} (t : ℕ) : ¬Row314GradedCriterion.Checked X (h t) := by
  have even:=(FifthCarryAxis.source t).2.1
  have old:=FifthShieldRebooked.clear_of_test even (fun _ _ mem=>FifthCarryAxis.old_clear t mem)
  rintro (a|b|c|⟨v,eq,_⟩)
  · exact old (Or.inl a)
  · exact old (Or.inr (Or.inl b))
  · exact old (Or.inr (Or.inr (Or.inl c)))
  · omega

theorem clear_six (t : ℕ) : ¬Row314CompSixCuts.Six (h t) := by
  rintro ⟨u,a|a|a|a|a|a⟩ <;> (unfold h at a;omega)

theorem explicit (t : ℕ) : Row314TwoFamilyIndependentFootprints.Explicit (h t) := by
  obtain ⟨eq,even,special,_⟩:=FifthCarryAxis.source t
  exact ⟨Or.inl ⟨even,by change Shield (82+288*h t);rw [←eq];exact (shield t).1⟩,special,clear_six t,clear_checked t⟩

private noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Row314TwoFamilyIndependentFootprints.Donors grade

private theorem h1 {x : ℕ} (row : x%576=82) (on : Shield x) : fee x=2^30 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega : x%4608≠946),Row314FlexiblePrice.at_low grade row on] <;> rfl

theorem prices (L t : ℕ) : weight L (b t)=2^30*b t ∧ weight L (d t)=2^30*d t ∧
    11352*weight L (d t)<weight L (b t) := by
  obtain ⟨_,_,_,br,dr,_,_,small,_⟩:=FifthCarryAxis.source t
  obtain ⟨sb,sd⟩:=shield t
  obtain ⟨lb,ld⟩:=FifthCarryRank.live t
  have bi : weight L (b t)=fee (b t)*b t := ThreeRow314Price.at_open314 lb (by omega)
  have di : weight L (d t)=fee (d t)*d t := ThreeRow314Price.at_open314 ld (by omega)
  rw [h1 br sb] at bi;rw [h1 dr sd] at di
  exact ⟨bi,di,by rw [bi,di];omega⟩

theorem swapped (L t : ℕ) : Original54CrossedRank.Swapped (weight L) (b t) := by
  obtain ⟨_,_,_,br,dr,_⟩:=FifthCarryAxis.source t
  obtain ⟨lb,ld⟩:=shield t
  apply FifthCarryRank.weighted L _ t fee
  · rw [h1 br lb];decide
  · rw [h1 br lb,h1 dr ld];decide

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (b t)) : Q P (b t) :=
  Original54CrossedRank.buy inv (swapped L t) below

def Guard (L h : ℕ) : Prop :=
  Tight Shield (Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors) h ∧
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Row314CommonRank.Paid (weight L) h ∧
    ¬Row314TwoFamilyIndependentFootprints.Checked h

theorem old {L : ℕ} {P : ℕ→Prop} : Row314TwoFamilyIndependentFootprints.Remaining L P ↔
    FifthRankReplacement.Prior (weight L) (Guard L) P := by
  constructor
  · intro previous h g;exact previous h g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  · intro grouped h a b c d e;exact grouped h ⟨a,b,c,d,e⟩

theorem successor {L : ℕ} (big : 2^77<L) (r : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FifthRankReplacement.Remaining (weight L) (Guard L) ReachesOne r := by
  apply (Row314TwoFamilyIndependentFootprints.open_steps_iff_remaining big).trans
  apply old.trans
  apply FifthRankReplacement.transfer invariant
  intro t;have bound:=(prices L t).2.2;omega

#print axioms prices
#print axioms successor
#print axioms shield
#print axioms swapped
#print axioms paid
end CollatzConjecture.FifthCarryFoot
