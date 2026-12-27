import Collatz.Ledger.PowerSignedBudget
import Collatz.Ledger.PowerFamilyOrder

/-!
# Actual lower comparisons and change of centre for all three door families
-/
namespace CollatzConjecture.PowerDoorOrder
open PowerDoorTree (grade Cut Primitive primitive)
open PowerCofactorPaths (Door Supply Paired)
open PowerCofactorRank (Eligible Poles line X Y)
open PowerSignedLifts (Entry)
open PowerSignedBudget (Native)
open PowerFamilyOrder (Plan)
open PowerHeightFloor (Back)
open Row314CriticalTransfer (Active Inv Valid)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 1500000
set_option maxRecDepth 54000
set_option exponentiation.threshold 8192

variable {v d t x y u m H : ℕ} {P : ℕ → Prop}
noncomputable abbrev old := PowerDoorRank.rank

theorem valid (a : Door d) : Valid d := by
  have h:=(PowerCofactorRank.target a).1
  unfold Valid
  omega

noncomputable def plan : Plan where
  prior := PowerDoorRank.stage
  family := Door
  grade := grade
  valid := by
    intro d a
    have h:=(PowerCofactorRank.target a).1
    change OwnOne d ∧ d%294912=7570
    unfold OwnOne
    omega
  band := by intro d; unfold PowerDoorTree.grade; split <;> omega
  unique := by
    intro x y h k e
    change x%294912=7570 at h
    change y%294912=7570 at k
    unfold PowerDoorTree.grade at e
    split_ifs at e <;> omega

noncomputable abbrev rank := plan.rank

theorem all_lower (a : Active rank v) (h : Door v) (l : Below rank P v)
    (b : Door d) (less : grade d<grade v) : Q P d :=
  Plan.all_lower (S:=plan) a h l ⟨b,less⟩ (valid b)

theorem half (a : Active rank v) (h : Door v) (l : Below rank P v) :
    Supply (v/2^46) P := by
  intro d b
  have room:=b.2
  apply all_lower a h l b.1
  unfold PowerDoorTree.grade
  split_ifs <;> omega

theorem back : Back rank old 1 := by
  intro d a P low
  rcases plan.chosen d with e|⟨v,o,e⟩
  · exact ⟨d,Plan.stay (S:=plan) a e,
      Plan.previous (S:=plan) (v:=d) (by omega) low,by omega⟩
  have b : grade d < grade v := o.2.2.2
  refine ⟨v,o.1,Plan.previous (S:=plan) (v:=v) e.ge low,?_⟩
  unfold PowerDoorTree.grade at b
  split_ifs at b <;> omega

theorem top : Back rank PowerOwnerRelease.price 785 :=
  PowerHeightFloor.join back PowerDoorRank.top

theorem physical {N : ℕ} (inv : Inv P) (a : Active rank d) (low : Below rank P d)
    (room : 2^4899*N ≤ d) (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  obtain ⟨v,act,p,h⟩:=back a low
  exact PowerDoorRank.physical inv act p (by omega) xp xb yp yb

theorem original (a : Active rank d) (o : ¬Door d) (low : Below rank P d) :
    PowerDoorRank.Demand d ∧ Below old P d := by
  rcases plan.chosen d with e|⟨_,s,_⟩
  · exact ⟨PowerDoorRank.exact_demand.mp (Plan.stay (S:=plan) a e),
      Plan.previous (S:=plan) (v:=d) (by omega) low⟩
  exact (o s.2.2.1).elim

theorem retain (c : PowerCofactorRank.Cut d) (ok : Valid d) (i : Inv P)
    (l : Below rank P d) : Q P d := by
  by_contra bad
  have prior:=(original ⟨ok,P,i,l,bad⟩ c.1.2 l).2
  exact bad (PowerDoorRank.retain c ok i prior)

theorem pay_tree (c : Cut d) (i : Inv P) (l : Below rank P d) : Q P d := by
  by_contra bad
  obtain ⟨x,y,z,b⟩:=c
  obtain ⟨v,h,k,m⟩:=b.doors
  have f : ∀ {e}, Door e → grade e < grade d → Q P e :=
    fun {_} => all_lower (P:=P) (v:=d) ⟨valid v,P,i,l,bad⟩ v l
  obtain ⟨e,g,r⟩:=b.smaller
  exact bad (b.pay i (f h e) (f k g) (f m r))

theorem change_center (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (hit : 2^H ∣ X t+m) (other : ¬Native t m) (i : Inv P)
    (l : Below rank P (line t)) : Q P (line t) := by
  by_cases door : Door (line t)
  · have big:=PowerSignedBudget.large door f hit other
    obtain ⟨u,e⟩:=hit
    have up : 0<u := by
      by_contra! no
      rw [show u=0 by omega,mul_zero] at e
      omega
    obtain ⟨b,c⟩:=PowerSignedBudget.both f g up e big
    by_contra bad
    have a : Active rank (line t) := ⟨valid door,P,i,l,bad⟩
    exact bad ((PowerFiveHundredTwelfthRank.normalize i t).mpr
      (PowerCofactorRank.align i (half a door l) up b c))
  exact retain (PowerSignedLifts.uniform f g door hit)
    (by unfold Valid line; constructor <;> omega) i l

theorem remaining (a : Active rank d) : PowerHubRank.Remaining d := by
  rcases Plan.source (S:=plan) a with h|⟨v,s,_⟩
  · exact PowerDoorRank.remaining h
  obtain ⟨w,t⟩:=PowerHubRank.target (PowerCofactorRank.target s.1.2.2.1)
  exact ⟨0,1,w,t,by decide⟩

theorem still_paid (a : Active rank d) : ¬PowerCofactorRank.Cut d ∧ ¬Cut d := by
  obtain ⟨ok,_,i,l,bad⟩:=a
  exact ⟨fun c => bad (retain c ok i l),fun c => bad (pay_tree c i l)⟩

def Isolated (t : ℕ) := ∀ m H, Entry m 0 H → Entry (3*m+2) 1 H →
  2^H ∣ X t+m → Native t m

theorem isolated (a : Active rank (line t)) : Isolated t := by
  obtain ⟨_,P,i,l,bad⟩:=a
  intro m H f g hit
  by_contra no
  exact bad (change_center f g hit no i l)

def Demand (d : ℕ) :=
  PowerHubRank.Remaining d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (∀ t, d=line t → ¬Poles t ∧ Isolated t) ∧ (Eligible d → ¬Paired d) ∧
  ¬PowerCofactorRank.Cut d ∧ ¬Cut d ∧ (Door d → Primitive d) ∧
  (Door d → ∀ e, Door e → grade e < grade d → rank e < rank d) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    obtain ⟨_,_,_,c,_⟩:=remaining a
    have b:=PowerSignedBoundary.keep c
    obtain ⟨f,g⟩:=still_paid a
    refine ⟨remaining a,b.1,b.2,?_,fun e x => f (PowerCofactorRank.paired e x),
      f,g,fun h => primitive h g,fun h _ q t => Plan.cheaper (S:=plan) a h ⟨q,t⟩,
      Plan.exact_demand.mp a⟩
    intro t e
    have r : Active rank (line t) := e ▸ a
    exact ⟨fun p => (still_paid r).1 (PowerCofactorRank.poles p),isolated r⟩
  exact fun h => Plan.exact_demand.mpr h.2.2.2.2.2.2.2.2.2

noncomputable def stage : PowerRayState.Stage where
  level := plan.stage.level
  period := 294912
  residue := 7570
  demand := Demand
  at_residue := fun _ a => (exact_demand.mp a).2.1.1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

#print axioms all_lower
#print axioms half
#print axioms top
#print axioms physical
#print axioms retain
#print axioms pay_tree
#print axioms change_center
#print axioms isolated
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerDoorOrder
