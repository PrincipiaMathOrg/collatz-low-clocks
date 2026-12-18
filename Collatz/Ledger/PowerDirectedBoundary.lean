import Collatz.Ledger.PowerDirectedBridge

/-!
# A single directed obligation at the actual H1 buyer

One of the two orientations has positive price. Its least price is the
least missing trit step for a specific label in the two physical prefixes.
The same label gives all the earlier minimum and price filters.
-/
namespace CollatzConjecture.PowerDirectedPrice
open PowerTritFirst (Gap Prior)
open PowerTritDoors (Bill bill)
open PowerShortBoundary (Place)
open PowerShortWitness (Missing)
open PowerTriplingReturn (Forward)
open PowerTriplingWindow (norm normalize prior label Joint Test for_label)
open PowerTradedStage (Source)
open PowerTradedRank (rank)
open PowerPhaseBoundary (Demand)
open Row314CriticalTransfer (Inv Active Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {d b a x y t c k : ℕ} {P : ℕ → Prop}

def Arms (d a y : ℕ) :=
  (a=d ∧ y=9*d-1) ∨ (a=9*d-1 ∧ y=d)

theorem Arms.positive (e : Arms d a y) (p : 0 < d) : 0 < y := by
  unfold Arms at e
  omega

theorem Arms.fail (e : Arms d a y) (f : P a) (g : ¬P y) : ¬Q P d := by
  rintro h
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g (h.mp f)
  exact g (h.mpr f)

theorem oriented (s : Source d b) :
    ∃ a y, Arms d a y ∧ 0 < cost d b a y := by
  obtain ⟨R,i₀,l₀,r₀,z₀⟩:=s.1.separated
  let P:=norm R
  have i : Inv P := normalize i₀
  have l : Below rank P d := prior l₀
  have r : Below PowerDoorOrder.rank P b := prior r₀
  have z : ¬Q P d := fun q => z₀ ((label _ _).mp q)
  have o : P 1 := Iff.rfl
  have h:=s.1.first.1
  by_cases f : P d
  · exact ⟨d,9*d-1,.inl ⟨rfl,rfl⟩,
      positive i o l r f (by omega) (fun g => z (iff_of_true f g))⟩
  have g : P (9*d-1) := by
    by_contra e
    exact z (iff_of_false f e)
  exact ⟨9*d-1,d,.inr ⟨rfl,rfl⟩,positive i o l r g h f⟩

theorem positive_active (v : Valid d) (e : Arms d a y) (p : 0 < cost d b a y) :
    Active rank d := by
  have g:=closed d b a 0
  exact ⟨v,_,g.inv,g.left,e.fail .seed (fun h => (not_le_of_gt p) (minimal h))⟩

theorem active_iff (v : Valid d) :
    Active rank d ↔ ∃ b a y, Arms d a y ∧ 0 < cost d b a y := by
  constructor
  · intro h
    obtain ⟨b,s,_⟩:=PowerTradedStage.source h
    exact ⟨b,oriented s⟩
  rintro ⟨_,_,_,e,p⟩
  exact positive_active v e p

theorem unique_gap (g : Gap P x) (l : Prior P x) (h : Gap P t) (r : Prior P t) :
    x=t := by
  rcases lt_trichotomy x t with f|f|f
  · exact (g.2.2 (r x f g.1 g.2.1)).elim
  · exact f
  exact (h.2.2 (l t f h.1 h.2.1)).elim

theorem records (s : Source d b) (e : Arms d a y) (h : Bridge d b a y x) :
    ∃ m u r v w z c, Joint d b m u r v w ∧ Place d b m u z ∧ Bill d b m x c ∧
      Test (Reach d b a (x-1)) d b m u r v w ∧ Missing (Reach d b a (x-1)) z ∧
      Forward (Reach d b a (x-1)) c := by
  have g:=closed d b a (x-1)
  have f:=e.fail .seed h.out
  obtain ⟨m,u,r,v,w,j,t₀⟩:=for_label s g.one g.inv g.left g.right f
  obtain ⟨z,p,y₀⟩:=PowerShortBoundary.select j t₀
  obtain ⟨t,c,b₀,q,i,l⟩:=bill (PowerTradedRank.member s.1.active) t₀ f
  have w₀:=unique_gap h.gap.1 h.gap.2 i l
  subst t
  exact ⟨m,u,r,v,w,z,c,j,p,b₀,t₀,y₀,q⟩

theorem at_active (u₀ : Active rank d) :
    ∃ b a y x m u r v w z c, Source d b ∧ Arms d a y ∧ Bridge d b a y x ∧
      Joint d b m u r v w ∧ Place d b m u z ∧ Bill d b m x c ∧
      Test (Reach d b a (x-1)) d b m u r v w ∧ Missing (Reach d b a (x-1)) z ∧
      Forward (Reach d b a (x-1)) c := by
  obtain ⟨b,s,_⟩:=PowerTradedStage.source u₀
  obtain ⟨a,y,e,g⟩:=oriented s
  have h:=bridge (e.positive u₀.1.1) rfl g
  obtain ⟨m,u,r,v,w,z,c,j,p,t,ls,n,f⟩:=records s e h
  exact ⟨b,a,y,_,m,u,r,v,w,z,c,s,e,h,j,p,t,ls,n,f⟩

/-- The hypothesis needs only a path between the two middle endpoints.
Both outer paths are supplied. Neither a failing test at x nor a
positive price of the original pair is among the local premises. -/
theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x m u r v w z c, Demand d → Source d b → Arms d a y →
      Joint d b m u r v w → Place d b m u z → Bill d b m x c →
      Test (Reach d b a (x-1)) d b m u r v w → Missing (Reach d b a (x-1)) z →
      Reach d b a (x-1) (9*x) → Reach d b (27*x) (x-1) y →
      Reach d b (9*x) (x-1) (27*x) := by
  constructor
  · intro ok d b a y x m u r v w z c _ _ _ _ _ f _ _ _ _
    have o:=f.odd
    have g:=closed d b (9*x) (x-1)
    exact (PowerWalkRank.Plan.full ok g.inv (by omega : 0<9*x) (by omega : 0<27*x)).mp .seed
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d f _
  obtain ⟨b,a,y,x,m,u,r,v,w,z,c,s,e,h,j,p,t,ls,n,_⟩:=
    at_active (PowerPhaseBoundary.exact_demand.mpr f)
  have k:=e.positive s.1.first.1
  obtain ⟨q₁,q₂⟩:=h.before k
  exact (h.no_alternative k (solve d b a y x m u r v w z c f s e j p t ls n q₁ q₂)).elim

#print axioms Arms.positive
#print axioms Arms.fail
#print axioms oriented
#print axioms positive_active
#print axioms active_iff
#print axioms unique_gap
#print axioms records
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerDirectedPrice
