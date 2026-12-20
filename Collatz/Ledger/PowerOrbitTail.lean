import Collatz.Ledger.PowerOrbitRank
import Collatz.Ledger.PowerFiveHundredTwelfthFirst
import Collatz.Ledger.PowerCycleLifts

/-!
# Eliminate the periodic tail at one price

On the surviving progression, any center whose two arms have reached
the cycle by time k admits a contraction of the displacement from 4u
to 3u at that clock. The latter address must stay in the region.
At 7570 this removes the entire class modulo 9 times 2^87.
-/
namespace CollatzConjecture.PowerOrbitTail
open Row314CommonRank (Below Guard parent)
open Row314CriticalTransfer (Active Valid Inv)
open Row314OwnTwoLift (OwnOne)
open PowerDirectForest (Outside)
open PowerOrbitRank (Region Match)
open PowerCycleLifts (Ready pair orbit)
open PowerRayState (Stage)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 128000
set_option maxHeartbeats 54000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c d x k u : ℕ}

def Keep (x : ℕ) := x%294912=7570 ∧ Outside x

def region : Region where
  keep := Keep
  valid := by intro x h; have := h.1; constructor <;> omega

noncomputable abbrev prior := PowerFiveHundredTwelfthRank.rank
noncomputable abbrev rank := region.price prior
noncomputable abbrev rep := region.rep

theorem kept (a : Active prior b) : Keep b :=
  ⟨PowerFiveHundredTwelfthRank.residue a, PowerFiveHundredTwelfthRank.outside a⟩

theorem sponsor (a : Active rank d) :
    ∃ b, Active prior b ∧ rep b=d ∧ rank d=2*prior b ∧ d≤b := by
  obtain ⟨b,o,rfl,e⟩:=region.original a
  exact ⟨b,o,rfl,e,region.small b⟩

theorem keep (a : Active rank d) : Keep d := by
  obtain ⟨b,o,rfl,_⟩:=sponsor a
  exact region.stays (kept o)

theorem own (a : Active rank d) : OwnOne d := by
  have := (keep a).1
  unfold OwnOne
  omega

theorem shape (a : Active rank d) : OwnOne d ∧ d≤rank d := by
  obtain ⟨b,o,_,e,l⟩:=sponsor a
  have t : b ≤ prior b := (PowerFiveHundredTwelfthRank.stage.level.shape o).2
  exact ⟨own a, by omega⟩

theorem top : PowerHeightFloor.Back rank PowerOwnerRelease.price 722 :=
  PowerHeightFloor.join (region.back prior) PowerFiveHundredTwelfthFirst.top

theorem minimal (a : Active rank d) (h : Keep c) (m : Match d c) : d ≤ c :=
  region.no_smaller a (.inr ⟨keep a,h,m⟩)

theorem paired (p : 0<c) (done : pair c k) (u : ℕ) :
    Match (c+2^k*(4*u)) (c+2^k*(3*u)) := by
  have step {z : ℕ} (h : Ready z k) (w : ℕ) :
      Row314OrbitSource.Orbit (z+2^k*(4*w)) (z+2^k*(3*w)) := by
    refine ⟨2*1+k,k,?_⟩
    simpa only [pow_one,shortcutIterate_add_pow] using orbit h 1 w
  have add (n : ℕ) : 9*(c+2^k*(n*u))-1=9*c-1+2^k*(n*(9*u)) := by
    rw [show 2^k*(n*(9*u))=9*(2^k*(n*u)) by ring]
    omega
  refine .inl ⟨step done.1 u,?_⟩
  rw [add,add]
  exact step done.2 (9*u)

def Lifted (d : ℕ) := ∃ c k u, 0<c ∧ pair c k ∧ 0<u ∧
  d=c+2^k*(4*u) ∧ Keep (c+2^k*(3*u))

theorem no_lift (a : Active rank d) : ¬Lifted d := by
  rintro ⟨c,k,u,p,g,r,rfl,h⟩
  have t:=minimal a h (paired p g u)
  have l:=Nat.mul_lt_mul_of_pos_left (show 3*u < 4*u by omega) (Nat.two_pow_pos k)
  omega

theorem pay_lifted (v : Valid d) (g : Lifted d) (inv : Inv P) (l : Below rank P d) :
    Q P d := by
  by_contra bad
  exact no_lift ⟨v,P,inv,l,bad⟩ g

theorem completed : pair 7570 85 := by unfold pair Ready; decide +kernel

theorem inner (u : ℕ) : Keep (7570+2^85*(3*(9*u))) := by
  let d:=7570+2^85*(3*(9*u))
  have a : d%294912=7570 := by unfold d; omega
  refine ⟨a,PowerQuarterRank.clear (s:=⟨0,294912,7570,2⟩) (v:=d) ?_ ?_⟩
  · unfold PowerRayTable.Allowed
    dsimp [d]
    refine ⟨a,?_⟩
    omega
  change d%1152=658
  omega

theorem tail (a : Active rank d) : d%(9*2^87)≠7570 := by
  intro e
  obtain ⟨v,P,inv,low,bad⟩:=a
  let u:=d/(9*2^87)
  have g : d=7570+2^85*(4*(9*u)) := by
    have t:=Nat.mod_add_div d (9*2^87)
    unfold u
    omega
  by_cases p : u=0
  · have z : d=7570 := by simpa [p] using g
    exact bad (z.symm ▸ PowerCycleLifts.center inv completed)
  exact bad (pay_lifted v ⟨7570,85,9*u,by decide,completed,by omega,g,inner u⟩ inv low)

theorem pay_tail (e : d%(9*2^87)=7570) (inv : Inv P) (low : Below rank P d) :
    Q P d := by
  by_contra bad
  exact tail ⟨⟨by omega,by omega⟩,P,inv,low,bad⟩ e

def Demand (d : ℕ) :=
  Keep d ∧ d%(9*2^87)≠7570 ∧ ¬Lifted d ∧
  (∀ c, Keep c → Match d c → d≤c) ∧
  (∃ h, d=parent h ∧ Guard h ∧ ¬Row314PaidCrossed.PaidCrossed rank h) ∧
  ∃! b, PowerFiveHundredTwelfthRank.Demand b ∧ rep b=d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    refine ⟨keep a,tail a,no_lift a,fun _=>minimal a,?_,?_⟩
    · obtain ⟨h,rfl,g⟩:=ownOne_admissible d (own a)
      obtain ⟨_,P,inv,l,bad⟩:=a
      exact ⟨h,rfl,g,fun q => bad (Row314PaidCrossed.pay inv q l)⟩
    obtain ⟨b,o,rfl,e,_⟩:=sponsor a
    refine ⟨b,⟨PowerFiveHundredTwelfthRank.exact_demand.mp o,rfl⟩,?_⟩
    rintro c ⟨m,h⟩
    have w:=PowerFiveHundredTwelfthRank.exact_demand.mpr m
    have t : rank (rep c)=2*prior c := (region.lift_active w).2
    rw [h] at t
    apply PowerFiveHundredTwelfthRank.stage.level.sep w o
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (t.symm.trans e)
  rintro ⟨_,_,_,_,_,b,⟨p,rfl⟩,_⟩
  exact (region.lift_active (PowerFiveHundredTwelfthRank.exact_demand.mpr p)).1

noncomputable def stage : Stage where
  level := ⟨rank, region.distinct PowerFiveHundredTwelfthRank.stage.level.sep, fun _ => shape⟩
  period := 294912
  residue := 7570
  demand := Demand
  at_residue := fun _ a => (keep a).1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

#print axioms sponsor
#print axioms shape
#print axioms top
#print axioms minimal
#print axioms paired
#print axioms no_lift
#print axioms pay_lifted
#print axioms completed
#print axioms inner
#print axioms tail
#print axioms pay_tail
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerOrbitTail
