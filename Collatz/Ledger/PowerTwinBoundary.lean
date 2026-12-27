import Collatz.Ledger.PowerTwinFee

/-!
# A single crossing at the two actual H1 thresholds

The label is fixed by the two physical prefixes, the seed and the
two strict cutoffs. Either of the four transfers, a patch of the
first missing forward height, or reaching the small reverse
endpoint suffices. No failure at either current trit is assumed
in the local rule.
-/
namespace CollatzConjecture.PowerTwinPrice
open PowerDirectedPrice (Arms oriented)
open PowerShiftWindow (Ordinary Patch)
open PowerShiftBoundary (PlaceAt position)
open PowerShiftPrefix (Start)
open PowerTriplingWindow (Joint Test for_label)
open PowerShortBoundary (Place)
open PowerShortWitness (Missing)
open PowerTradedStage (Source)
open PowerPhaseBoundary (Demand)
open PowerTritDoors (Bill)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {d b a y x z h t k l j : ℕ}

/-- All the positive local data, with the earlier first-failure restrictions. -/
structure Site (d b a y x z h t k l j : ℕ) : Prop where
  source : Source d b
  arms : Arms d a y
  legs : Legs d b a y x z
  cheaper_up : x<z → Reach d b a (x-1) (x-1) (9*x) ∧ Reach d b (27*x) (x-1) (x-1) y
  cheaper_down : z<x → Reach d b a (z-1) (z-1) (27*z) ∧ Reach d b (9*z) (z-1) (z-1) y
  paid : Label d b a x z (2^k*t)
  previous : PowerShiftWindow.Prior (Label d b a x z) t k
  upper : Label d b a x z (3^l*j-1)
  filters : ∃ m u r v w n c e, Joint d b m u r v w ∧ Place d b m u n ∧ Bill d b m x c ∧
    Fee d b m z e ∧ Pair m x z c e ∧ Test (Label d b a x z) d b m u r v w ∧
    Missing (Label d b a x z) n ∧ Ordinary m ∧ PlaceAt m x h t k ∧ End m z l j

def Buy (d b a x z t k j : ℕ) :=
  Cross d b x z ∨ Patch (Label d b a x z) t k ∨ Label d b a x z j

theorem site (s : Source d b) (e : Arms d a y) (g : Corner d b a y x z) :
    ∃ h t k l j, Site d b a y x z h t k l j ∧ ¬Buy d b a x z t k j := by
  have c₀:=closed d b a (x-1) (z-1)
  have f:=e.fail .seed g.out
  obtain ⟨m,u,r,v,w,j,t₀⟩:=for_label s c₀.one c₀.inv c₀.left c₀.right f
  obtain ⟨n,p,y₀⟩:=PowerShortBoundary.select j t₀
  have door:=PowerTradedRank.member s.1.active
  obtain ⟨i,c,b₀,_,q,o⟩:=PowerTritDoors.bill door t₀ f
  have w₀:=PowerDirectedPrice.unique_gap g.up.1 g.up.2 q o
  subst i
  obtain ⟨i,e₁,b₁,_,q₁,o₁⟩:=fee door t₀ f
  have w₁:=unique_down g.down.1 g.down.2 q₁ o₁
  subst i
  have a₀:=pair c₀.inv t₀.ordinary q o q₁ o₁ b₀.upper b₀.choice b₁.choice
  have st : Start (Label d b a x z) x := ⟨c₀.inv,.one,o,q.1,q.2.1⟩
  obtain ⟨h,t,k,b₂,pr,w₂,no⟩:=position st t₀.ordinary q.2.2
  obtain ⟨l,r₁,b₃,out,top⟩:=endpoint c₀.inv t₀.ordinary q₁ b₁.upper
  refine ⟨h,t,k,l,r₁,⟨s,e,g.legs,g.early_up,g.early_down,w₂,pr,top,
    m,u,r,v,w,n,c,e₁,j,p,b₀,b₁,a₀,t₀,y₀,
    PowerShiftWindow.ordinary c₀.inv t₀.ordinary,b₂,b₃⟩,?_⟩
  rintro (u|u|u)
  · exact g.blocked u
  · exact no u
  exact out u

theorem at_active (g : Active rank d) :
    ∃ b a y x z h t k l j, Site d b a y x z h t k l j ∧ ¬Buy d b a x z t k j := by
  obtain ⟨b,s,_⟩:=PowerTradedStage.source g
  obtain ⟨a,y,e,p⟩:=oriented s
  obtain ⟨x,z,t⟩:=corner (e.positive g.1.1) (start p)
  exact ⟨b,a,y,x,z,site s e t⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h t k l j, Demand d → Site d b a y x z h t k l j → Buy d b a x z t k j := by
  constructor
  · intro ok d b a y x z h t k l j _ f
    have o:=f.legs.up_odd
    have i:=closed d b (9*x) (x-1) (z-1)
    exact .inl (.inl ((PowerWalkRank.Plan.full ok i.inv
      (by omega : 0<9*x) (by omega : 0<27*x)).mp .seed))
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,s,y,x,z,h,t,k,l,j,g,q⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr a)
  exact (q (solve d b s y x z h t k l j a g)).elim

#print axioms site
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerTwinPrice
