import Collatz.Ledger.PowerBidWide

/-!
# The bid rank, exact physical frontier and actual arrivals

A single link and an exchange of support need not have the same start.
In each case retain the whole previous test at the start. Charge every
displacement to a physical owner and one of two specific buyer lines.
-/
namespace CollatzConjecture.PowerBidFrontier
open PowerBidWide (rank chosen menu floorRatio)
open PowerOwnerBids (weight key Request)
open PowerOwnerRelease (price)
open PowerBidLedger (Transfer Receipt)
open PowerBidDisplacement (Only)
open PowerDepth12Protocol (On narrow wide Restriction)
open PowerDirectForest (Outside)
open PowerReleasedFrontier (Matched)
open Row314CostedPointed (K)
open Row314CriticalOriginal (L lp)
open Row314CriticalTransfer (Active Inv Link Valid)
open Row314CommonRank (parent Guard Below)
open Row314TwoFamilyIndependentFootprints (Shield)
open PowerThreadPair (Marked)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
set_option maxRecDepth 72000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

variable {b d h j : ℕ}

/-- Keep the old and the previous repriced filters at their own addresses. -/
def Former (h : ℕ) := PowerReleasedFrontier.Demand h ∧ Restriction h ∧
  ∀ k, Matched k (parent h) → Restriction k

theorem former : Active price (parent h) ↔ Former h := by
  have eq := PowerReleasedFrontier.exact_demand (h:=h) PowerReleasedFrontier.closed
  exact ⟨fun a => ⟨eq.mp a,PowerDepth12Cut.physical a,fun _ e =>
    PowerDepth12Cut.source e.2.1.1⟩,fun r => eq.mpr r.1⟩

def Bill (b d : ℕ) :=
  Receipt chosen b d ∧
    ∃ i v, Request chosen i d ∧ key chosen d=K*parent i-1 ∧ On wide v ∧
      floorRatio*v ≤ parent i ∧ parent i < 2^30*v ∧
      parent i ≤ 2^30*b ∧ 79*v<100*b ∧
      (price b=b → 2^357*v < b)

theorem bill (act : Active price b) (r : Receipt chosen b d) : Bill b d := by
  obtain ⟨i,req,bid,size,c,mem,n,lo,hi⟩:=PowerBidLedger.bound PowerBidWide.checked r
  have hit : On wide (value c.caller n) := by
    simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨_,List.mem_cons_self,n,rfl⟩
    exact ⟨(2023144685650,1320903770112),by decide +kernel,n,rfl⟩
  have upper : price b ≤ L*b := by
    obtain ⟨_,two⟩:=PowerOwnerTariff.class_price PowerOwnerRelease.affordable act
    change price b=b ∨ price b=L*b at two
    rcases two with a|a
    · exact a.trans_le (Nat.le_mul_of_pos_left _ lp)
    exact a.le
  have cap:=size.trans upper
  rw [L,Nat.mul_assoc] at cap
  have limit:=Nat.le_of_mul_le_mul_left cap (Nat.succ_pos _)
  have pos : 0 < value c.caller n := by
    obtain ⟨⟨a,m⟩,hm,t,eq⟩:=hit
    simp only [wide,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [eq] <;> dsimp <;> omega
  refine ⟨r,i,_,req,bid,hit,lo,hi,limit,?_,?_⟩
  · unfold floorRatio at lo
    omega
  intro unit
  have strong : 2^357<K*floorRatio := by decide +kernel
  have gap:=Nat.mul_lt_mul_of_pos_right strong pos
  rw [Nat.mul_assoc] at gap
  exact gap.trans_le ((Nat.mul_le_mul_left _ lo).trans (size.trans_eq unit))

def AtStart (j d : ℕ) :=
  Link rank d price (parent j) ∧ Former j ∧ (d=parent j ∨ Bill (parent j) d)

theorem match_start (l : Link rank d price (parent j)) : AtStart j d := by
  refine ⟨l,former.mp l.flip.active,?_⟩
  exact (PowerBidLedger.match_cost l).imp_right (bill l.flip.active)

theorem matched : Active rank d ↔ ∃! j, AtStart j d := by
  constructor
  · intro a
    obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link a PowerOwnerRelease.distinct
    obtain ⟨j,rfl,_⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable l.flip.active
    refine ⟨j,match_start l,?_⟩
    intro k m
    have eq:=u _ m.1
    unfold parent at eq
    omega
  rintro ⟨_,m,_⟩
  exact m.1.active

def Arrival (b d : ℕ) :=
  Transfer chosen b d ∧ Bill b d ∧ (∃ j, b=parent j ∧ Former j) ∧ ¬PowerBidDepth12.Slice d

theorem arrival (p : Transfer chosen b d) : Arrival b d := by
  have first:=p.1.1.1
  refine ⟨p,bill first p.2,?_,?_⟩
  · obtain ⟨j,rfl,_⟩:=PowerOwnerTariff.callback PowerOwnerRelease.affordable first
    exact ⟨j,rfl,former.mp p.1.1.1⟩
  intro slice
  exact p.1.2.1.2 (PowerBidWide.inherited p.1.2.1.1 slice)

theorem removed : Only price rank b ↔ ∃! d, Arrival b d := by
  rw [PowerBidLedger.forward chosen]
  constructor
  · rintro ⟨d,p,u⟩
    exact ⟨d,arrival p,fun z h => u z h.1⟩
  rintro ⟨d,p,u⟩
  exact ⟨d,p.1,fun z h => u z (arrival h)⟩

theorem gained : Only rank price d ↔ ∃! b, Arrival b d := by
  rw [PowerBidLedger.backward chosen]
  constructor
  · rintro ⟨b,p,u⟩
    exact ⟨b,arrival p,fun z h => u z h.1⟩
  rintro ⟨b,p,u⟩
  exact ⟨b,p.1,fun z h => u z (arrival h)⟩

theorem loss_on_wide (a : Active price b) (hit : On wide b) :
    ∃! d, Arrival b d := removed.mp ⟨a,PowerBidWide.no_wide hit⟩

def Physical (h : ℕ) :=
  Guard h ∧ Outside (parent h) ∧ ¬Row314PaidCrossed.PaidCrossed rank h ∧
    ¬(2:ℕ)^13 ∣ h ∧ ¬On narrow (parent h) ∧ ¬On wide (parent h) ∧
    (2^12 ∣ h → Former h ∧ Marked (parent h) ∧ ¬Shield (parent h))

def Demand (h : ℕ) := Physical h ∧ (∃! j, AtStart j (parent h)) ∧
  (Former h ∨ ∃! b, Arrival b (parent h))

theorem physical (act : Active rank (parent h)) : Physical h := by
  obtain ⟨j,eq,guard⟩:=PowerOwnerBids.guarded act
  have same : h=j := by unfold parent at eq;omega
  subst j
  refine ⟨guard,(PowerBidGuards.retain PowerBidWide.safe act).2,?_,
    PowerBidWide.no_high act,?_,fun wide => PowerBidWide.no_wide wide act,?_⟩
  · obtain ⟨_,P,inv,low,bad⟩:=act
    exact fun p => bad (Row314PaidCrossed.pay inv p low)
  · intro narrow
    have mem : PowerBidDepth12.Slice (parent h) := by
      obtain ⟨r,m,n,e⟩:=narrow
      rw [e]
      have ready : PowerDepth12Protocol.narrow.all
          (fun z => decide (z.1%1179648=82 ∧ z.2%1179648=0))=true := by decide +kernel
      obtain ⟨f,g⟩:=of_decide_eq_true (List.all_eq_true.mp ready r m)
      unfold PowerBidDepth12.Slice
      rw [Nat.add_mod,Nat.mul_mod,g,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
      exact f
    exact (PowerDepth12Cut.physical (PowerBidWide.inherited act mem)).1 narrow
  intro dv
  obtain ⟨old,_,marked,sh⟩:=PowerBidWide.retained act dv
  exact ⟨former.mp old,marked,sh⟩

theorem exact_demand : Active rank (parent h) ↔ Demand h := by
  constructor
  · intro act
    refine ⟨physical act,matched.mp act,?_⟩
    by_cases old : Active price (parent h)
    · exact .inl (former.mp old)
    exact .inr (gained.mp ⟨act,old⟩)
  exact fun ask => matched.mpr ask.2.1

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
      obtain ⟨h,rfl,_⟩:=PowerOwnerBids.guarded act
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

#print axioms former
#print axioms bill
#print axioms match_start
#print axioms matched
#print axioms arrival
#print axioms removed
#print axioms gained
#print axioms loss_on_wide
#print axioms physical
#print axioms exact_demand
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.PowerBidFrontier
