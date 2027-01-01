import Collatz.Ledger.PowerStockShield
import Collatz.Ledger.PowerTerminal13B
import Collatz.Ledger.PowerTerminal13A

/-!
# The released price, its unchanged demands, and its exact losses

There are no active buyers on the depth-13 slice at this price. A
changed old source has a unique new position. Its former filters stay
at the old address. Its sparse match is recorded there as well.
The only new demands are precisely the shifted, old-inactive ones.
-/
namespace CollatzConjecture.PowerReleasedFrontier
open PowerOwnerTariff (Changed)
open PowerOwnerRelease (price affordable covered Eligible Stalled)
open PowerOwnerShift (Shift)
open PowerTariffPaths (Funded)
open PowerDepth13Mask (buyerA buyerB)
open PowerDepth13Money (Slice)
open PowerDepth13Both (Allowed)
open PowerDirectForest (Outside)
open Row314CommonRank (parent Guard Below)
open Row314CriticalTransfer (Active Link Valid)
open Row314CriticalHead (Head)
open Row314CriticalOriginal (old L lp original_distinct)
open Row314CommonSparse (cost Moved)
open Row314ResidualBuyerRank (Source)
open PowerThreadPair (Marked)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 42000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {h t j d s b : ℕ}

def Closed := ∀ b, Slice b → ¬Active price b

theorem on_slice (left : ∀ n, Funded (buyerA n)) : Closed := by
  intro b addr act
  obtain ⟨h,rfl,_,_⟩:=PowerOwnerTariff.callback affordable act
  have m := PowerStockShield.marked act addr
  apply PowerStockShield.no_funding act addr
  rcases PowerDepth13Money.bounds ⟨addr,m⟩ with ⟨n,e⟩|⟨n,e⟩
  · rw [e]
    exact left n
  rw [e]
  exact PowerTerminal13B.paid n

/-- A unique match from a changed original b to its new position d
and the already matched sparse s have an additional size restriction. -/
def Joint (b d s : ℕ) : Prop :=
  d=b ∨ s=b ∨
  (Moved s ∧ 2^358*s<b ∧ 1917*s<1729*d ∧ (Marked d → 2^358*s<d))

theorem joint (link : Link price d old b) (sparse : Link cost s old b) : Joint b d s := by
  by_cases eq : d=b
  · exact .inl eq
  rcases Row314CommonSparse.shifted sparse with ⟨e,_⟩|⟨m,_⟩
  · exact .inr (.inl e)
  obtain ⟨q,_,_,alt⟩ := PowerOwnerShift.moved affordable covered link eq
  obtain ⟨lt,drop⟩ := PowerDepth13Reduction.unit_drop sparse (PowerOwnerTariff.unit q.2) m
  refine .inr (.inr ⟨m,drop,?_,?_⟩)
  · have less : b<L*d := by
      rcases alt with ⟨_,_,_,small,_⟩|⟨_,_,_,_,small⟩
      · exact small.trans_le (Nat.le_mul_of_pos_left d lp)
      exact small
    have cmp := lt.trans (Nat.mul_lt_mul_of_pos_left less (by decide : 0<1729))
    rw [mul_left_comm 1917 L,mul_left_comm 1729 L] at cmp
    exact Nat.lt_of_mul_lt_mul_left cmp
  intro mark
  rcases alt with ⟨_,_,_,small,_⟩|⟨no,_⟩
  · exact drop.trans small
  exact (no mark).elim

def Matched (j d : ℕ) :=
  Link price d old (parent j) ∧ Head j ∧ Allowed j ∧
  (d=parent j ∨ Shift Eligible (parent j) d) ∧
  ∃! s, PowerDirectMatch.Match j s ∧ Joint (parent j) d s

theorem paired (l : Link price d old (parent j)) : Matched j d := by
  have src := PowerDirectMatch.exact_source.mpr l.flip.active
  obtain ⟨s,m,only⟩:=PowerDirectMatch.forward.mp src
  obtain ⟨k,e,head⟩:=Row314CriticalHead.guards l.flip.active
  have same : j=k := by unfold parent at e;omega
  subst k
  refine ⟨l,head,PowerDepth13Both.retain src,?_,s,⟨m,joint l m.1⟩,fun z h => only z h.1⟩
  by_cases fixed : d=parent j
  · exact .inl fixed
  exact .inr (PowerOwnerShift.moved affordable covered l fixed)

theorem forward : Source j ↔ ∃! d, Matched j d := by
  constructor
  · intro src
    obtain ⟨d,l,u⟩:=(PowerOwnerShift.unique affordable).mp src
    exact ⟨d,paired l,fun e r => u e r.1⟩
  rintro ⟨d,m,_⟩
  exact m.2.1.1

theorem reverse : Active price d ↔ ∃! j, Matched j d := by
  constructor
  · intro act
    obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link act original_distinct
    obtain ⟨h,rfl,_⟩:=Row314CriticalHead.guards l.flip.active
    refine ⟨h,paired l,?_⟩
    intro j r
    have eq:=u _ r.1
    unfold parent at eq
    omega
  rintro ⟨h,m,_⟩
  exact m.1.active

def Physical (h : ℕ) : Prop :=
  Guard h ∧ Callback h ∧ ¬Row314PaidCrossed.PaidCrossed price h ∧
    Outside (parent h) ∧ Stalled (parent h) ∧ ¬(2:ℕ)^13 ∣ h

def New (h : ℕ) : Prop :=
  ¬Source h ∧ ∃ j, Matched j (parent h) ∧ Shift Eligible (parent j) (parent h)

def Demand (h : ℕ) := Physical h ∧
  ((Source h ∧ Allowed h ∧ ¬Changed Eligible (parent h)) ∨ New h)

theorem physical (done : Closed) (act : Active price (parent h)) : Physical h := by
  obtain ⟨k,e,gd,cb⟩:=PowerOwnerTariff.callback affordable act
  have same : h=k := by unfold parent at e;omega
  subst k
  refine ⟨gd,cb,?_,PowerStockShield.outside act,PowerOwnerRelease.stalls act,
    fun dv => done _ (PowerDepth13Money.at_parent.mpr dv) act⟩
  obtain ⟨_,P,inv,low,bad⟩:=act
  exact fun paid => bad (Row314PaidCrossed.pay inv paid low)

theorem exact_demand (done : Closed) : Active price (parent h) ↔ Demand h := by
  constructor
  · intro act
    refine ⟨physical done act,?_⟩
    obtain ⟨j,m,_⟩:=reverse.mp act
    rcases m.2.2.2.1 with fixed|shift
    · have e : h=j := by unfold parent at fixed;omega
      subst j
      exact .inl ⟨m.2.1.1,m.2.2.1,PowerOwnerTariff.off covered act⟩
    exact .inr ⟨fun src => shift.2.2.1 (PowerDirectMatch.exact_source.mp src),j,m,shift⟩
  rintro ⟨_,⟨src,_,unchanged⟩|⟨_,j,m,_⟩⟩
  · exact (PowerOwnerShift.fixed (PowerDirectMatch.exact_source.mp src) unchanged).active
  exact m.1.active

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Demand h → Below price P (parent h) → Q P (parent h)

theorem all (done : Closed) {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (solve : Remaining P) : ∀ b, Valid b → Q P b := by
  have pay (k : ℕ) : ∀ d, Valid d → price d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below price P d := fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra miss
      have act : Active price d := ⟨v,P,inv,low,miss⟩
      obtain ⟨h,rfl,_,_⟩:=PowerOwnerTariff.callback affordable act
      exact miss (solve h ((exact_demand done).mp act) low)
  exact fun d v => pay _ d v rfl

theorem reduce (done : Closed) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro ok h _ _
    have all := collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (all _ (by unfold parent;omega)) (all _ (by unfold parent;omega))
  intro solve
  have gates:=all done reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent;omega,by unfold parent;omega⟩

theorem closed : Closed := on_slice PowerTerminal13A.paid

theorem no_active (t : ℕ) : ¬Active price (parent (2^13*t)) :=
  closed _ (PowerDepth13Money.at_parent.mpr ⟨t,rfl⟩)

theorem pay_all {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P) (addr : Slice b) :
    Below price P b → Q P b := by
  intro low
  by_contra bad
  apply closed b addr
  unfold Slice at addr
  exact ⟨⟨by omega,by omega⟩,P,inv,low,bad⟩

theorem shifted_at_depth (src : Source (2^13*t)) :
    ∃! d, Matched (2^13*t) d ∧ Shift Eligible (parent (2^13*t)) d ∧
      ¬Slice d ∧ ∃ h, d=parent h ∧ New h ∧ Demand h := by
  obtain ⟨d,m,u⟩:=forward.mp src
  have newpos := m.1.active
  have off : ¬Slice d := fun a => closed d a newpos
  have shift : Shift Eligible (parent (2^13*t)) d := by
    rcases m.2.2.2.1 with same|new
    · rw [same] at newpos
      exact (no_active t newpos).elim
    exact new
  refine ⟨d,⟨m,shift,off,?_⟩,fun e h => u e h.1⟩
  obtain ⟨h,rfl,_,_⟩:=PowerOwnerTariff.callback affordable newpos
  refine ⟨h,rfl,?_,(exact_demand closed).mp newpos⟩
  exact ⟨fun orig => shift.2.2.1 (PowerDirectMatch.exact_source.mp orig),_,m,shift⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  reduce closed

#print axioms closed
#print axioms no_active
#print axioms pay_all
#print axioms shifted_at_depth
#print axioms open_steps_iff
#print axioms on_slice
#print axioms joint
#print axioms paired
#print axioms forward
#print axioms reverse
#print axioms physical
#print axioms exact_demand
#print axioms all
#print axioms reduce
end CollatzConjecture.PowerReleasedFrontier
