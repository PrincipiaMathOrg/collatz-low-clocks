import Collatz.Ledger.PowerDirectCharge
import Collatz.Ledger.PowerHalfTable

/-!
# One rank with only h equal to two modulo four

All direct calls start at a real active comparison of the previous
rank. Every call is a named edge at the same parameter in the table.
The starting comparison may be marked. No direct bid is allowed at
the four large lines, the 504 chart or the exceptional 226 line.
-/
namespace CollatzConjecture.PowerHalfRank
open Row314CommonRank (parent Guard Below)
open Row314CriticalTransfer (Active Inv Link Distinct Valid)
open Row314OwnTwoLift (OwnOne)
open PowerDirectBid (M key weight Offer)
open PowerDirectCharge (Sponsor Receipt Move)
open PowerBidDisplacement (Only)
open PowerOwnerRelease (price)
open PowerDirectForest (Outside)
open PowerHalfTable (Call Allowed at_call)
open PowerBidFrontier (Former former)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 80000
set_option maxHeartbeats 68000000
set_option exponentiation.threshold 8192

def rule (v d : ℕ) := v%1152=82 ∧ Call v d
noncomputable abbrev rank := weight rule

variable {b d v h j : ℕ} {P : ℕ → Prop}

theorem distinct : Distinct rank := PowerDirectBid.distinct rule

theorem own (p : Allowed v d) : OwnOne d :=
  ⟨by have t:=p.1;omega,p.2.2.1⟩

theorem outside (p : Allowed v d) : Outside d := by
  obtain ⟨row,_,_,a,b,c,e⟩:=p
  constructor
  · unfold PowerGate504Demand.InChart
    omega
  rintro (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩)
  · exact a (Nat.add_mul_mod_self_left _ _ _)
  · exact b (Nat.add_mul_mod_self_left _ _ _)
  · exact c (Nat.add_mul_mod_self_left _ _ _)
  exact e (Nat.add_mul_mod_self_left _ _ _)

theorem blocked (t : b%1152=82) : ∀ v, ¬Offer rule v b := by
  intro v p
  have x:=(at_call p.2.1.2).1
  omega

theorem start (act : Active price b) (t : b%1152=82) (call : Call b d) :
    Offer rule b d := by
  have p:=at_call call
  exact ⟨act,⟨t,call⟩,own p,p.2.1.trans_le
    (Nat.mul_le_mul_right _ (by decide +kernel))⟩

theorem eliminate (t : b%1152=82) : ¬Active rank b := by
  apply PowerDirectBid.settle (blocked t)
  intro act P inv all
  obtain ⟨n,rfl⟩ : ∃ n, b=82+1152*n := ⟨b/1152,by omega⟩
  apply PowerHalfTable.whole n inv
  intro d call
  exact all d (start act t call)

theorem pay (t : b%1152=82) (inv : Inv P) (low : Below rank P b) :
    Q P b := by
  by_contra bad
  exact eliminate t ⟨⟨by omega,by omega⟩,P,inv,low,bad⟩

theorem at_four (hit : 4 ∣ h) (inv : Inv P) (low : Below rank P (parent h)) :
    Q P (parent h) := pay (by unfold parent;omega) inv low

theorem position (a : Active rank d) : d%1152=658 ∧ OwnOne d ∧ Outside d := by
  have row:=(PowerDirectBid.address a).1
  have on : d%1152=658 := by
    by_contra off
    exact eliminate (by omega) a
  refine ⟨on,?_⟩
  rcases PowerDirectBid.chosen rule d with eq|⟨v,o,_⟩
  · have old:=(PowerDirectBid.stay a eq).flip.active
    obtain ⟨h,rfl,_,cb⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable old
    exact ⟨Row314CostedPointed.only_height_one cb,PowerStockShield.outside old⟩
  exact ⟨o.2.2.1,outside (at_call o.2.1.2)⟩

theorem only_two (a : Active rank (parent h)) : h%4=2 := by
  have r:=(position a).1
  unfold parent at r
  omega

def Origin (b : ℕ) := ∃ j, b=parent j ∧ Former j

theorem origin : Active price b ↔ Origin b := by
  constructor
  · intro a
    obtain ⟨j,rfl,_⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable a
    exact ⟨j,rfl,former.mp a⟩
  rintro ⟨j,rfl,hj⟩
  exact former.mpr hj

def Bill (b d : ℕ) := Receipt rule b d ∧ Origin b ∧
  ∃! v, Sponsor rule d v ∧ Origin v ∧ v%1152=82 ∧ ¬Active rank v ∧
    Call v d ∧ d<2^54*v ∧ (v=b ∨ price v<price b)

theorem bill (a : Active price b) (r : Receipt rule b d) : Bill b d := by
  obtain ⟨v,⟨s,lt⟩,_⟩:=r.2.2
  have row:=s.1.2.1.1
  have call:=s.1.2.1.2
  exact ⟨r,origin.mp a,v,⟨s,origin.mp s.1.1,row,eliminate row,
    call,(at_call call).2.1,lt⟩,fun u t => PowerDirectCharge.unique t.1 s⟩

def Match (b d : ℕ) :=
  Link rank d price b ∧ Origin b ∧ (d=b ∨ Bill b d)

theorem link (l : Link rank d price b) : Match b d :=
  ⟨l,origin.mp l.flip.active,(PowerDirectCharge.link l).imp_right (bill l.flip.active)⟩

theorem matched : Active rank d ↔ ∃! b, Match b d := by
  constructor
  · intro a
    obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link a PowerOwnerRelease.distinct
    exact ⟨b,link l,fun z h => u z h.1⟩
  rintro ⟨_,p,_⟩
  exact p.1.active

def Arrival (b d : ℕ) := Move rule b d ∧ Bill b d

theorem arrival (p : Move rule b d) : Arrival b d := ⟨p,bill p.1.1.1 p.2⟩

theorem removed : Only price rank b ↔ ∃! d, Arrival b d := by
  rw [PowerDirectCharge.removed (R:=rule)]
  constructor
  · rintro ⟨d,p,f⟩
    exact ⟨d,arrival p,fun y q => f y q.1⟩
  rintro ⟨d,p,f⟩
  exact ⟨d,p.1,fun y q => f y (arrival q)⟩

theorem gained : Only rank price d ↔ ∃! b, Arrival b d := by
  rw [PowerDirectCharge.gained (R:=rule)]
  constructor
  · rintro ⟨b,p,f⟩
    exact ⟨b,arrival p,fun y q => f y q.1⟩
  rintro ⟨b,p,f⟩
  exact ⟨b,p.1,fun y q => f y (arrival q)⟩

theorem exact_loss (a : Active price b) (t : b%1152=82) : ∃! d, Arrival b d :=
  removed.mp ⟨a,eliminate t⟩

theorem other_loss (m : Arrival b d) (r : b%1152=658) :
    ∃ v, Sponsor rule d v ∧ price v<price b := by
  apply PowerDirectCharge.earlier m.1.2
  rintro ⟨t,_⟩
  omega

def Physical (h : ℕ) := h%4=2 ∧ Guard h ∧ OwnOne (parent h) ∧
  Outside (parent h) ∧ ¬Row314PaidCrossed.PaidCrossed rank h

def Demand (h : ℕ) := Physical h ∧ (∃! b, Match b (parent h)) ∧
  (Former h ∨ ∃! b, Arrival b (parent h))

theorem physical (a : Active rank (parent h)) : Physical h := by
  obtain ⟨j,e,g⟩:=PowerDirectBid.guarded a
  have same : h=j := by unfold parent at e;omega
  subst j
  refine ⟨only_two a,g,(position a).2.1,(position a).2.2,?_⟩
  obtain ⟨_,P,inv,low,bad⟩:=a
  exact fun p => bad (Row314PaidCrossed.pay inv p low)

theorem exact_demand : Active rank (parent h) ↔ Demand h := by
  constructor
  · intro a
    refine ⟨physical a,matched.mp a,?_⟩
    by_cases earlier : Active price (parent h)
    · exact .inl (former.mp earlier)
    exact .inr (gained.mp ⟨a,earlier⟩)
  exact fun p => matched.mpr p.2.1

def Remaining (P : ℕ → Prop) :=
  ∀ h, Demand h → Below rank P (parent h) → Q P (parent h)

theorem all {P : ℕ → Prop} (inv : Inv P) (solve : Remaining P) :
    ∀ b, Valid b → Q P b := by
  have pay (k : ℕ) : ∀ d, Valid d → rank d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v e
      have low : Below rank P d := fun c p q lt => ih _ (lt.trans_eq e) c ⟨p,q⟩ rfl
      by_contra miss
      have act : Active rank d := ⟨v,P,inv,low,miss⟩
      obtain ⟨h,rfl,_⟩:=PowerDirectBid.guarded act
      exact miss (solve h (exact_demand.mp act) low)
  exact fun d v => pay _ d v rfl

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro ok h _ _
    have gates := collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (gates _ (by unfold parent;omega)) (gates _ (by unfold parent;omega))
  intro solve
  have gates:=all reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent;omega,by unfold parent;omega⟩

def Line (P : ℕ → Prop) := ∀ n, Q P (658+1152*n)

theorem line (s : Line P) : Remaining P := by
  intro h d _
  have t:=d.1.1
  rw [show parent h=658+1152*(h/4) by unfold parent;omega]
  exact s _

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Line ReachesOne := by
  constructor
  · intro ok n
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  exact fun s => open_steps_iff.mpr (line s)

#print axioms distinct
#print axioms own
#print axioms outside
#print axioms blocked
#print axioms start
#print axioms eliminate
#print axioms pay
#print axioms at_four
#print axioms position
#print axioms only_two
#print axioms origin
#print axioms bill
#print axioms link
#print axioms matched
#print axioms arrival
#print axioms removed
#print axioms gained
#print axioms exact_loss
#print axioms other_loss
#print axioms physical
#print axioms exact_demand
#print axioms all
#print axioms open_steps_iff
#print axioms line
#print axioms line_iff
end CollatzConjecture.PowerHalfRank
