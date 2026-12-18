import Collatz.Ledger.PowerShiftWindow
import Collatz.Ledger.PowerDirectedBoundary

/-!
# The shorter trit target at the physical buyer

Use the same reached set for the ordinary minimum and the moving
window. It already contains the physical seed a and 9x. At a
nonzero selected height either member of the pair suffices.
-/
namespace CollatzConjecture.PowerShiftBoundary
open PowerShiftWindow (Window Ordinary Prior Patch first patch ordinary)
open PowerShiftContact (Family Contact)
open PowerShiftPrefix (Start)
open PowerDirectedPrice (Reach Arms closed Bridge)
open PowerTritDoors (Bill)
open PowerShortBoundary (Place)
open PowerShortWitness (Missing)
open PowerTriplingWindow (Joint Test)
open PowerTradedStage (Source)
open PowerPhaseBoundary (Demand)
open PowerSixBand (First)
open Row314TowerZero (minus_line)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {d b a y m x h r k : ℕ}

structure PlaceAt (m x h r k : ℕ) : Prop extends Window x h r k where
  bottom : m ≤ 2^k*r-1
  middle : 2^(h-k)*(2^k*r)=27*x+1
  no_family : ¬Family (27*x)
  no_shorter : ¬Family (2^k*r-1)

theorem position (s : Start P x) (f : First P m) (no : ¬P (27*x)) :
    ∃ h r k, PlaceAt m x h r k ∧ Prior P r k ∧ P (2^k*r) ∧ ¬Patch P r k := by
  obtain ⟨h,r,k,g,l,u⟩:=first s no
  have p : 0 < r := by have := g.odd;omega
  have v:=g.valid
  have t:=g.below
  have w : 2^(h-k)*(2^k*r)=27*x+1 := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel t,g.base]
  have out : ¬P (2^k*r-1) :=
    fun a => u (.inl ((minus_line s.inv k r p).mp a))
  refine ⟨h,r,k,⟨g,?_,w,fun q => no (PowerShiftContact.paid s q),?_⟩,l,s.peel w,u⟩
  · exact le_of_not_gt (fun e => out (f.earlier _ (by omega) e))
  rintro ⟨j,t,z,c,i,e,q,n⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k*r)] at e
  have e₀ : 2^j*t=2^k*r := e
  have b₀ : j ≤ k := by
    by_contra! b₀
    obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le b₀
    have tr : j=k+(a+1) := by omega
    rw [tr,pow_add,mul_assoc] at e₀
    have c₀:=Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) e₀
    rw [pow_succ',mul_assoc] at c₀
    have o:=g.odd
    omega
  have j₀ : 9 ≤ k := by omega
  have t₀ : 1 < 2^(k-9)*r := PowerShiftContact.room (by omega) p
  have e₁ : 2^(j-9)*t=2^(k-9)*r := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^9)
    rwa [←mul_assoc,←mul_assoc,←pow_add,←pow_add,
      Nat.add_sub_of_le (by omega : 9 ≤ j),Nat.add_sub_of_le j₀]
  have paid:=l (k-9) (by omega) t₀
  apply out
  rw [←e₀,(PowerShiftContact.actual q n).agree s.inv (by omega) i,e₁,minus_line s.inv _ _ p]
  exact paid

theorem at_active (a₀ : Active rank d) :
    ∃ b a y x m u r v w z c h t k, Source d b ∧ Arms d a y ∧ Bridge d b a y x ∧
      Joint d b m u r v w ∧ Place d b m u z ∧ Bill d b m x c ∧
      Test (Reach d b a (x-1)) d b m u r v w ∧ Missing (Reach d b a (x-1)) z ∧
      Ordinary m ∧ PlaceAt m x h t k ∧ Prior (Reach d b a (x-1)) t k ∧
      Reach d b a (x-1) (2^k*t) ∧ ¬Patch (Reach d b a (x-1)) t k := by
  obtain ⟨b,a,y,x,m,u,r,v,w,z,c,s,e,g,j,p,b₀,l,n,_⟩:=PowerDirectedPrice.at_active a₀
  obtain ⟨q,r₀⟩:=g.gap
  have st : Start (Reach d b a (x-1)) x := ⟨l.inv,.one,r₀,q.1,q.2.1⟩
  obtain ⟨h,t,k,f,h₀,a₁,o⟩:=position st l.ordinary q.2.2
  exact ⟨b,a,y,x,m,u,r,v,w,z,c,h,t,k,s,e,g,j,p,b₀,l,n,ordinary l.inv l.ordinary,f,h₀,a₁,o⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x m u r v w z c h t k, Demand d → Source d b → Arms d a y →
      Joint d b m u r v w → Place d b m u z → Bill d b m x c →
      Test (Reach d b a (x-1)) d b m u r v w → Missing (Reach d b a (x-1)) z →
      Reach d b a (x-1) (9*x) → Reach d b (27*x) (x-1) y →
      Ordinary m → PlaceAt m x h t k → Prior (Reach d b a (x-1)) t k →
      Reach d b a (x-1) (2^k*t) → Patch (Reach d b a (x-1)) t k := by
  constructor
  · intro ok d b a y x m u r v w z c h t k _ _ _ _ _ _ f _ _ _ _ p _ _
    have l : 0 < t := by have := p.odd;omega
    have g:=(PowerShiftWindow.scale k l).mp p.valid
    exact .inl ((PowerWalkRank.Plan.full ok f.inv (by decide : 0<1)
      (by omega : 0 < 3^k*t-1)).mp .one)
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d f _
  obtain ⟨b,a,y,x,m,u,r,v,w,z,c,h,t,k,s,e,g,j,p,b₀,l,n,ord,win,h₀,a₁,o⟩:=
    at_active (PowerPhaseBoundary.exact_demand.mpr f)
  obtain ⟨q₁,q₂⟩:=g.before (e.positive s.1.first.1)
  exact (o (solve d b a y x m u r v w z c h t k f s e j p b₀ l n q₁ q₂ ord win h₀ a₁)).elim

#print axioms position
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerShiftBoundary
