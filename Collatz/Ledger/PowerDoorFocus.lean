import Collatz.Ledger.PowerWalkMatch

/-!
# Only primitive cofactors can still demand proof

Taking all three doors as the chosen family preserves the
smaller-grade transfers, signed changes of centre and arbitrary
clock certificates. Every valid input outside the doors is paid.
-/
namespace CollatzConjecture.PowerDoorFocus
open PowerCofactorJoins (left)
open PowerDoorTree (grade Cut Primitive primitive)
open PowerCofactorPaths (Door Supply)
open PowerCofactorRank (line X Y Poles)
open PowerSignedLifts (Entry)
open PowerSignedBudget (Native)
open PowerClockBudget (Join cap on_door)
open PowerTernaryBudget (Hit)
open PowerDoorOrder (valid Isolated)
open PowerWalkRank (Plan)
open Row314CriticalTransfer (Inv Valid Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192

def plan : Plan where
  family := Door
  k := 0
  includes := by
    intro u p
    exact ⟨3^0*u,by positivity,.inl rfl⟩
  inside := fun _ h => h

abbrev rank := plan.rank
variable {P : ℕ → Prop} {d t v m H : ℕ}

theorem paid (o : ¬Door d) (ok : Valid d) (i : Inv P) (l : Below rank P d) : Q P d :=
  plan.paid o ok i l

theorem member (a : Active rank d) : Door d := plan.member a

theorem lower (h : Door v) (l : Below rank P v) (b : Door d)
    (less : grade d < grade v) : Q P d := plan.lower h l d b less

theorem half (h : Door v) (l : Below rank P v) : Supply (v/2^46) P := by
  intro d b
  have room:=b.2
  apply lower h l b.1
  unfold PowerDoorTree.grade
  split_ifs <;> omega

theorem pay_tree (c : Cut d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨x,y,z,b⟩:=c
  obtain ⟨v,h,k,m⟩:=b.doors
  obtain ⟨e,g,r⟩:=b.smaller
  exact b.pay i (lower v l h e) (lower v l k g) (lower v l m r)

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
    exact (PowerFiveHundredTwelfthRank.normalize i t).mpr
      (PowerCofactorRank.align i (half door l) up b c)
  exact paid door (by unfold Valid line; constructor <;> omega) i l

theorem sponsored (ok : Valid d)
    (imp : ∀ P : ℕ → Prop, Inv P → Supply (cap d) P → Q P d)
    (i : Inv P) (l : Below rank P d) : Q P d := by
  by_cases h : Door d
  · rw [on_door h] at imp
    exact imp P i (half h l)
  exact paid h ok i l

theorem pay_clock (j : Join t) (i : Inv P) (l : Below rank P (line t)) : Q P (line t) := by
  apply sponsored (by unfold Valid line; constructor <;> omega) _ i l
  obtain ⟨u,p,⟨x,a,f⟩,⟨y,b,g⟩⟩:=j
  intro P inv all
  exact (PowerFiveHundredTwelfthRank.normalize inv t).mpr
    ((meet_labels inv a).trans ((PowerCofactorRank.align inv all p f g).trans
      (meet_labels inv b).symm))

theorem ternary (h : Hit 3592 t) : Join t := by
  obtain ⟨u,e⟩ : ∃ u, 2^23*t+215725=3^50*(3^(14*253)*u) ∨
      2^23*t+215717=3^50*(3^(14*253)*u) := by
    rw [show (3592:ℕ)=50+14*253 by decide] at h
    unfold Hit at h
    rw [pow_add] at h
    rcases h with ⟨u,e⟩|⟨u,e⟩
    · exact ⟨u,.inl (e.trans (Nat.mul_assoc _ _ _))⟩
    exact ⟨u,.inr (e.trans (Nat.mul_assoc _ _ _))⟩
  obtain ⟨p,q,b⟩:=PowerTernaryContacts.pair e
  have pos : 0<u := Nat.pos_of_mul_pos_left q
  obtain ⟨a,c⟩:=PowerTernaryBudget.basic p b
  exact PowerTernaryBudget.uniform pos a c

theorem residual (a : Active rank (line t)) :
    ¬Poles t ∧ Isolated t ∧ ¬Join t ∧ ¬Hit 3592 t := by
  have door:=member a
  obtain ⟨_,P,i,l,bad⟩:=a
  have notJoin : ¬Join t := fun j => bad (pay_clock j i l)
  refine ⟨fun p => (PowerCofactorRank.poles p).1.2 door,?_,notJoin,fun h => notJoin (ternary h)⟩
  intro m H f g hit
  exact Classical.byContradiction (fun o => bad (change_center f g hit o i l))

def Demand (d : ℕ) :=
  Door d ∧ Primitive d ∧ ¬Cut d ∧ ¬PowerCofactorRank.Cut d ∧
  PowerHubRank.Remaining d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (∀ t, d=line t → ¬Poles t ∧ Isolated t ∧ ¬Join t ∧ ¬Hit 3592 t) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    have h:=member a
    have k : ¬Cut d := by
      obtain ⟨_,_,i,l,no⟩:=a
      exact fun c => no (pay_tree c i l)
    obtain ⟨w,t⟩:=PowerHubRank.target (PowerCofactorRank.target h)
    have b:=PowerSignedBoundary.keep t
    exact ⟨h,primitive h k,k,fun c => c.1.2 h,⟨0,1,w,t,by decide⟩,b.1,b.2,
      fun _ e => residual (e ▸ a),plan.exact_demand.mp a⟩
  exact fun h => plan.exact_demand.mpr h.2.2.2.2.2.2.2.2

def stage : PowerRayState.Stage where
  level := plan.stage.level
  period := 1179648
  residue := 302482
  demand := Demand
  at_residue := fun _ a => (PowerCofactorRank.target (member a)).1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → plan.Match d b →
      ∀ P : ℕ → Prop, Inv P → plan.Prior P d → Below PowerDoorOrder.rank P b → Q P d := by
  rw [plan.joint_iff]
  exact ⟨fun a d b h => a d b h.2.2.2.2.2.2.2.2,
    fun a d b h => a d b (exact_demand.mp (plan.exact_demand.mpr h))⟩

#print axioms paid
#print axioms lower
#print axioms pay_tree
#print axioms change_center
#print axioms pay_clock
#print axioms ternary
#print axioms residual
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
end
end CollatzConjecture.PowerDoorFocus
