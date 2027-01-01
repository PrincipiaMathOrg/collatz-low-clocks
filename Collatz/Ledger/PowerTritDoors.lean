import Collatz.Ledger.PowerTritFirst

/-!
# A forward positive comparison at most one fifth the size of the caller

The two candidates are small as integers. Their cost in the actual
order can be large. The failed comparison and the trit transition
must both require a left walk costing at least the current rank.
-/
namespace CollatzConjecture.PowerTritDoors
open PowerTritFirst (Gap Prior Choice witness choose)
open PowerCofactorJoins (A B C left right turn first_iff second_iff third_iff)
open PowerCofactorPaths (Door)
open PowerSixBand (First)
open PowerTradedRank (rank)
open PowerTriplingReturn (Forward)
open PowerTriplingWindow (Joint Test)
open PowerLeftWalk (price)
open PowerPhaseBoundary (Demand)
open PowerTradedStage (Source)
open PowerShortBoundary (Place)
open PowerShortWitness (Missing)
open Row314CriticalTransfer (Inv Active)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5600000
set_option maxRecDepth 68000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {d b m x c t u r v w z : ℕ}

structure Small (d x : ℕ) : Prop where
  all : 5*(1+72*x)<d
  left : ∀ t, 0<t → d=PowerCofactorJoins.left t → 80*(1+72*x)<d
  turn : ∀ t, 0<t → d=PowerCofactorJoins.turn t → 90*(1+72*x)<d

theorem at_left (i : Inv P) (h : First P m) (a : x ≤ 203*m)
    (p : 0<t) (f : ¬Q P (left t)) : 80*(1+72*x)<left t := by
  have s : m ≤ B t := by
    by_contra! e
    apply f
    apply (first_iff i p).mpr
    unfold A B at *
    exact iff_of_true (h.earlier _ (by omega) e) (h.earlier _ (by omega) (by omega))
  unfold B at s
  unfold left
  omega

theorem at_right (i : Inv P) (h : First P m) (a : x ≤ 203*m)
    (p : 0<t) (f : ¬Q P (right t)) : 5*(1+72*x)<right t := by
  have s : m ≤ C t := by
    by_contra! e
    apply f
    apply (second_iff i p).mpr
    unfold B C at *
    exact iff_of_true (h.earlier _ (by omega) e) (h.earlier _ (by omega) (by omega))
  unfold C at s
  unfold right
  omega

theorem at_turn (i : Inv P) (h : First P m) (a : x ≤ 203*m)
    (p : 0<t) (f : ¬Q P (turn t)) : 90*(1+72*x)<turn t := by
  have s : m ≤ B (2*t) := by
    by_contra! e
    apply f
    apply (third_iff i p).mpr
    unfold A B at *
    exact iff_of_true (h.earlier _ (by omega) e) (h.earlier _ (by omega) (by omega))
  unfold B at s
  unfold turn
  omega

theorem small (g : Door d) (i : Inv P) (h : First P m) (a : x ≤ 203*m)
    (f : ¬Q P d) : Small d x := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,p,e|e|e⟩:=g <;> subst d
    · have s:=at_left i h a p f;omega
    · exact at_right i h a p f
    have s:=at_turn i h a p f;omega
  · rintro t p rfl
    exact at_left i h a p f
  rintro t p rfl
  exact at_turn i h a p f

theorem reduce (g : Door d) (i : Inv P) (one : P 1) (f : ¬Q P d) :
    ∃ x c, Small d x ∧ Choice x c ∧ 5*c<d ∧ Forward P c ∧ Gap P x ∧ Prior P x := by
  obtain ⟨m,h⟩:=PowerTriplingWindow.ordinary one (PowerDoorOrder.valid g).1 f
  obtain ⟨x,_,a,q,l⟩:=witness i h
  obtain ⟨c,k,y⟩:=choose i q
  have s:=small g i h a f
  have e:=s.all
  have r:=k.indices
  exact ⟨x,c,s,k,by omega,y,q,l⟩

/-- The hypothesis only needs the forward directions, at the two specified prices. -/
theorem pay (g : Door d) (i : Inv P) (one : P 1)
    (l : ∀ x c, x%2=1 → Small d x → Choice x c → P c → P (9*c-1)) : Q P d := by
  by_contra f
  obtain ⟨x,c,s,k,_,h,q,_⟩:=reduce g i one f
  exact h.2 (l x c q.1 s k h.1)

structure Bill (d b m x c : ℕ) : Prop where
  odd : x%2=1
  lower : m ≤ 27*x
  upper : x ≤ 203*m
  small : Small d x
  choice : Choice x c
  size : 5*c<d
  buyer : rank d ≤ rank c
  source : PowerDoorOrder.rank b ≤ PowerDoorOrder.rank c
  physical : rank d ≤ price 0 c (9*c-1)
  trit : rank d ≤ price 0 (9*x) (27*x)

theorem bill (g : Door d) (j : Test P d b m u r v w) (f : ¬Q P d) :
    ∃ x c, Bill d b m x c ∧ Forward P c ∧ Gap P x ∧ Prior P x := by
  obtain ⟨x,b₁,b₂,q,l⟩:=witness j.inv j.ordinary
  obtain ⟨c,k,h⟩:=choose j.inv q
  have s:=small g j.inv j.ordinary b₂ f
  have a:=s.all
  have e:=k.indices
  have p:=k.valid.1
  have o:=q.1
  have z : ¬Q P c := fun y => h.2 (y.mp h.1)
  have r':=PowerTriplingWindow.price j.left j.right z k.valid
  refine ⟨x,c,⟨o,b₁,b₂,s,k,by omega,r'.1,r'.2,?_,?_⟩,h,q,l⟩
  · exact le_of_not_gt (fun w => z (PowerTradedRank.compare j.inv j.left p (by omega) w))
  exact le_of_not_gt (fun w => q.2.2 ((PowerTradedRank.compare j.inv j.left
    (by omega : 0<9*x) (by omega : 0<27*x) w).mp q.2.1))

theorem at_active (a : Active rank d) :
    ∃ b m u r v w z x c, Source d b ∧ Joint d b m u r v w ∧ Place d b m u z ∧
      Bill d b m x c ∧ ∃ P, Test P d b m u r v w ∧ Missing P z ∧ Forward P c ∧
        Gap P x ∧ Prior P x ∧ ¬Q P d := by
  obtain ⟨b,m,u,r,v,w,z,s,h,p,P,j,y,f⟩:=PowerShortBoundary.at_active a
  obtain ⟨x,c,t,k,q,l⟩:=bill (PowerTradedRank.member a) j f
  exact ⟨b,m,u,r,v,w,z,x,c,s,h,p,t,P,j,y,k,q,l,f⟩

/-- No failure at the current trit transition or buyer is used as a premise here. -/
theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b m u r v w z x c, Demand d → Source d b → Joint d b m u r v w →
      Place d b m u z → Bill d b m x c →
      ∀ P, Test P d b m u r v w → Missing P z → Prior P x → P (9*x) → P (27*x) := by
  constructor
  · intro ok d b m u r v w z x c _ _ _ _ s P j _ _ y
    have o:=s.odd
    exact (PowerWalkRank.Plan.full ok j.inv (by omega : 0<9*x) (by omega : 0<27*x)).mp y
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,m,u,r,v,w,z,x,c,s,h,p,t,P,j,y,_,q,l,_⟩:=at_active
    (PowerPhaseBoundary.exact_demand.mpr a)
  exact (q.2.2 (solve d b m u r v w z x c a s h p t P j y l q.2.1)).elim

#print axioms at_left
#print axioms at_right
#print axioms at_turn
#print axioms small
#print axioms reduce
#print axioms pay
#print axioms bill
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerTritDoors
