import Collatz.Ledger.PowerWalkRank

/-!
# An exact joint criterion with the previous H1 price

The match uses a single label at both strict prefixes. In particular
the numerical interval of the old proof is available at the old
buyer. No monotonicity in the physical sizes of matched buyers is
assumed.
-/
namespace CollatzConjecture.PowerWalkRank.Plan
open PowerCofactorPaths (Door)
open PowerDoorTree (grade)
open Row314CriticalTransfer (Inv Active Link)
open Row314CommonRank (Guard parent Below)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 8192

variable (S : Plan) {P : ℕ → Prop} {d b x y N : ℕ}

abbrev old := PowerDoorOrder.rank

def Match (d b : ℕ) :=
  Link S.rank d old b ∧ PowerDoorOrder.Demand b

def Guarded (d : ℕ) := ∃ h, d=parent h ∧ Guard h ∧ ¬Row314PaidCrossed.PaidCrossed S.rank h

def Demand (d : ℕ) :=
  S.family d ∧ S.Guarded d ∧ grade d ≤ PowerLeftWalk.price S.k d (9*d-1) ∧
    ∃! b, S.Match d b

theorem matched (a : Active S.rank d) : ∃! b, S.Match d b := by
  obtain ⟨b,e,u⟩:=Row314CriticalTransfer.exists_link a PowerDoorOrder.stage.level.sep
  exact ⟨b,⟨e,PowerDoorOrder.exact_demand.mp e.flip.active⟩,fun c f => u c f.1⟩

theorem guarded (a : Active S.rank d) : S.Guarded d := by
  obtain ⟨h,rfl,g⟩:=ownOne_admissible d (S.address (S.member a)).1
  obtain ⟨_,P,i,l,bad⟩:=a
  exact ⟨h,rfl,g,fun q => bad (Row314PaidCrossed.pay i q l)⟩

theorem exact_demand : Active S.rank d ↔ S.Demand d := by
  refine ⟨fun a => ⟨S.member a,S.guarded a,S.reserve a,S.matched a⟩,?_⟩
  rintro ⟨_,_,_,_,m,_⟩
  exact m.1.active

def stage : PowerRayState.Stage where
  level := ⟨S.rank,S.distinct,fun d a => ⟨(S.address (S.member a)).1,S.size d⟩⟩
  period := 294912
  residue := 7570
  demand := S.Demand
  at_residue := fun _ a => (S.address (S.member a)).2
  exact_demand := fun _ => S.exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, S.Demand d → Below S.rank ReachesOne d → Q ReachesOne d := S.stage.open_steps_iff

theorem interval (m : S.Match d b) (i : Inv P) (l : Below old P b)
    (room : 2^4899*N ≤ b) (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y :=
  PowerDoorOrder.physical i m.1.flip.active l room xp xb yp yb

theorem witness (m : S.Match d b) :
    ∃ P : ℕ → Prop, Inv P ∧ S.Prior P d ∧ Below old P b ∧ ¬Q P d ∧ ¬Q P b := by
  obtain ⟨P,i,l,r,no⟩:=m.1.separated
  exact ⟨P,i,S.lower (S.member m.1.active) l,r,no,fun q => no ((m.1.agreement i l r).mpr q)⟩

def Joint := ∀ d b, S.Demand d → S.Match d b →
  ∀ P : ℕ → Prop, Inv P → S.Prior P d → Below old P b → Q P d

theorem full (ok : NoNontrivialCycle ∧ NoDivergentOrbit)
    (i : Inv P) (p : 0 < x) (r : 0 < y) : P x ↔ P y := by
  have all:=collatz_of_open_steps ok.1 ok.2
  have one (z : ℕ) (a : 0 < z) : P z ↔ P 1 := by
    obtain ⟨k,h⟩:=all z a
    simpa only [h] using PowerSignedHart.forward i k z
  exact (one x p).trans (one y r).symm

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ S.Joint := by
  constructor
  · intro ok d b a _ P i _ _
    have p:=(S.good a.1).1
    exact full ok i p (by omega)
  intro close
  apply S.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,m,_⟩:=a.2.2.2
  obtain ⟨P,i,l,r,no,_⟩:=S.witness m
  exact (no (close d b a m P i l r)).elim

#print axioms guarded
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms interval
#print axioms witness
#print axioms joint_iff
end
end CollatzConjecture.PowerWalkRank.Plan
