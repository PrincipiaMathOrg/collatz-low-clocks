import Collatz.Ledger.PowerHubPaths
import Collatz.Ledger.PowerSignedBoundary

/-!
# A linear price transfer across the signed H1 centres

We replace the boundary bid at the same PowerOrbitTail input. Every
depth settled by PowerSignedBoundary remains settled. Obligations that
move relative to the input price can now land only at five specific
signed progressions, all with j=0 and k=1. Retain the physical interval
and recheck guards at the new price. Payments on the residual are open.
-/
namespace CollatzConjecture.PowerHubRank
open PowerHubPaths (route Target)
open PowerSignedBoundary (Coordinates coordinates keep)
open PowerSignedDepth (addr)
open PowerBoundaryRank (Plan)
open PowerHeightFloor (Back)
open Row314CriticalTransfer (Active Inv Valid)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {b c d v j k w : ℕ} {P : ℕ → Prop}

def Cut (d : ℕ) := ∃ j k w, Coordinates d j k w ∧ (route j).level≤k

def Call (v d : ℕ) := ∃ j k w, Coordinates v j k w ∧ (route j).level≤k ∧
  PowerHubPaths.Call j v d

def Remaining (d : ℕ) := ∃ j k w, Coordinates d j k w ∧ k<(route j).level

theorem refines (c : PowerSignedBoundary.Cut d) : Cut d := by
  obtain ⟨j,k,w,t,l⟩:=c
  exact ⟨j,k,w,t,(PowerHubPaths.earlier t.1).trans l⟩

theorem interior (r : Remaining d) : PowerSignedBoundary.Interior d := by
  obtain ⟨j,k,w,t,l⟩:=r
  exact ⟨j,k,w,t,l.trans_le (PowerHubPaths.earlier t.1)⟩

theorem target (t : Target d) : ∃ w, Coordinates d 0 1 w := by
  have row:=t.1
  refine ⟨2*(d/1179648)+1,by decide,by decide,by omega,?_⟩
  unfold addr
  have m:=Nat.mod_add_div d 1179648
  omega

theorem clear (t : Target d) : ¬Cut d := by
  obtain ⟨w,_,_,o,e⟩:=target t
  rintro ⟨j,k,u,⟨_,p,r,g⟩,l⟩
  obtain ⟨rfl,rfl,_⟩:=PowerSignedDepth.unique p r (by decide : 0<1) o (g.symm.trans e)
  exact (show 1<(route 0).level by decide).not_ge l

theorem cost (a : Call v d) : Target d ∧ d<65536*v := by
  obtain ⟨_,_,_,c,_,t⟩:=a
  exact PowerHubPaths.bound c.1 t

theorem close (c : Cut v) (i : Inv P) (all : ∀ d, Call v d → Q P d) : Q P v := by
  obtain ⟨j,k,w,⟨h,p,o,rfl⟩,l⟩:=c
  exact PowerHubPaths.solve h l o i (fun d t => all d ⟨j,k,w,⟨h,p,o,rfl⟩,l,t⟩)

private theorem size (c : Call v d) : d≤(2*v)^2 := by
  have s:=(cost c).2
  obtain ⟨_,_,_,a,_⟩:=c
  obtain ⟨⟨r,_⟩,t⟩:=keep a
  have l : 65536≤4*v := by omega
  exact s.le.trans ((Nat.mul_le_mul_right v l).trans (by rw [show 4*v*v=(2*v)^2 by ring]))

noncomputable def plan : Plan where
  prior := PowerOrbitTail.stage
  cut := Cut
  leaf := Call
  terminal := by
    intro v d t
    have a:=(cost t).1
    have row:=a.1
    refine ⟨clear a,by unfold OwnOne; omega,?_,size t⟩
    change d%294912=7570
    omega
  solve := fun _ c _ _ i _ t => close c i t

noncomputable abbrev rank := plan.rank
noncomputable abbrev old := PowerOrbitTail.rank

theorem pay (c : Cut d) (i : Inv P) (low : Below rank P d) : Q P d := by
  have h:=c
  obtain ⟨_,_,_,t,_⟩:=h
  have row:=(keep t).1.1
  exact Plan.pay (S:=plan) c ⟨by omega,by omega⟩ i low

theorem preserved (c : PowerSignedBoundary.Cut d) (i : Inv P) (low : Below rank P d) :
    Q P d := pay (refines c) i low

theorem uniform (h : j<72) (big : 389≤k) (o : w%2=1)
    (i : Inv P) (low : Below rank P (addr j k w)) : Q P (addr j k w) :=
  pay ⟨j,k,w,⟨h,by omega,o,rfl⟩,(PowerHubPaths.checked j h).2.2.1.trans big⟩ i low

theorem back : Back rank old 16 := by
  intro d a P low
  rcases plan.chosen d with e|⟨v,o,e⟩
  · have stay:=Plan.stay (S:=plan) a e
    exact ⟨d,stay,Plan.previous (S:=plan) (v:=d) (by omega) low,by omega⟩
  have price:=(cost o.2.2).2
  exact ⟨v,o.1,Plan.previous (S:=plan) (v:=v) e.ge low,price.le⟩

theorem top : Back rank PowerOwnerRelease.price 738 :=
  PowerHeightFloor.join back PowerOrbitTail.top

theorem physical {N x y : ℕ} (inv : Inv P) (a : Active rank d) (low : Below rank P d)
    (room : 2^4852*N ≤ d) (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  obtain ⟨v,act,p,h⟩:=top a low
  have enough : 2^4096*(196609*N) ≤ PowerOwnerRelease.price v := by
    apply le_trans _ (PowerDirectBid.band act).1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^738 by decide)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N (show 2^738*2^4096*196609 ≤ (2:ℕ)^4852 by decide +kernel)).trans
      (room.trans h)
  exact Row314GlobalLinearPrice.compare inv (fun _ => PowerHeightFloor.bound _) (by decide) enough p xp xb yp yb

def Moved (d v : ℕ) := plan.Sponsor d v ∧ PowerOrbitTail.Demand v ∧ Cut v ∧
    Target d ∧ (∃ w, Coordinates d 0 1 w) ∧ d<65536*v

theorem origin (a : Active rank d) : PowerOrbitTail.Demand d ∨ ∃! v, Moved d v := by
  rcases Plan.source (S:=plan) a with old|⟨v,s,u⟩
  · exact .inl (PowerOrbitTail.exact_demand.mp old)
  obtain ⟨t,l⟩:=cost s.1.2.2
  exact .inr ⟨v,⟨s,PowerOrbitTail.exact_demand.mp s.1.1,s.1.2.1,t,target t,l⟩,
    fun z p => u z p.1⟩

theorem original (a : Active rank d) (f : ¬Target d) (low : Below rank P d) :
    PowerOrbitTail.Demand d ∧ Below old P d := by
  rcases plan.chosen d with e|⟨_,o,_⟩
  · exact ⟨PowerOrbitTail.exact_demand.mp (Plan.stay (S:=plan) a e),
      Plan.previous (S:=plan) (v:=d) (by omega) low⟩
  exact (f (cost o.2.2).1).elim

theorem remaining (a : Active rank d) : Remaining d := by
  have z : ¬Cut d := Plan.outside (S:=plan) a
  rcases origin a with old|⟨_,m,_⟩
  · obtain ⟨j,k,w,t⟩:=coordinates old.1.1 old.2.1
    exact ⟨j,k,w,t,lt_of_not_ge (fun l => z ⟨j,k,w,t,l⟩)⟩
  obtain ⟨w,g⟩:=m.2.2.2.2.1
  exact ⟨0,1,w,g,by decide⟩

def Demand (d : ℕ) := Remaining d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (PowerOrbitTail.Demand d ∨ ∃! v, Moved d v) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    obtain ⟨_,_,_,c,_⟩:=remaining a
    exact ⟨remaining a,(keep c).1,(keep c).2,origin a,Plan.exact_demand.mp a⟩
  exact fun h => Plan.exact_demand.mpr h.2.2.2.2

noncomputable def stage : PowerRayState.Stage where
  level := plan.stage.level
  period := 294912
  residue := 7570
  demand := Demand
  at_residue := fun _ a => (exact_demand.mp a).2.1.1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

#print axioms refines
#print axioms cost
#print axioms close
#print axioms preserved
#print axioms uniform
#print axioms back
#print axioms top
#print axioms physical
#print axioms origin
#print axioms original
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerHubRank
