import Collatz.Ledger.PowerAdjacentBalance

/-!
# A strict transfer between any two of the simultaneous comparisons

The directions can be chosen independently at the two ends. Keep
the previous cutoff tests and every earlier way of settling the case.
The remaining local claim uses only positive connection data.
-/
namespace CollatzConjecture.PowerAdjacentRoom
open PowerJointCut (Sep Maps)
open PowerAdjacentRules (Slot src dst)
open PowerTwinPrice (Legs Site Buy Corner site corner start)
open PowerDirectedPrice (oriented)
open PowerSquareFirst (Limit)
open PowerPhaseBoundary (Demand)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)
set_option maxHeartbeats 5300000
set_option maxRecDepth 65000

def Input (x z m : ℕ) (t : Slot → ℕ) (i : ℕ) :=
  (0 < i ∧ i < m) ∨ i=9*x ∨ i=27*z ∨ i=2*m-1 ∨ i=3*m-1 ∨ i=3*m ∨ i=3*m+3 ∨
    ∃ r, i=src r (t r)

def Output (x z m : ℕ) (t : Slot → ℕ) (j : ℕ) :=
  j=27*x ∨ j=9*z ∨ j=m ∨ j=2*m+1 ∨ j=3*m+1 ∨ j=3*m+2 ∨ ∃ r, j=dst r (t r)

def Bridge (d b x z m : ℕ) (t : Slot → ℕ) :=
  ∃ i j, Input x z m t i ∧ Output x z m t j ∧ Walk d b x z t i j

variable {d b a y x z m h v k l j i : ℕ} {t : Slot → ℕ}

theorem Anchor.input (f : Anchor d b a y x z t m) (g : Legs d b a y x z)
    (p : Input x z m t i) : Path d b x z t a i := by
  rcases p with ⟨u,w⟩|rfl|rfl|rfl|rfl|rfl|rfl|⟨r,rfl⟩
  · exact f.earlier _ u w
  · exact fun _ p e => g.up_in.sound p.1 e
  · exact fun _ p e => g.down_in.sound p.1 e
  · exact f.lower
  · exact f.prev
  · exact f.paid
  · exact f.last
  exact (f.legs r).input

theorem Anchor.output (f : Anchor d b a y x z t m) (g : Legs d b a y x z)
    (q : Output x z m t j) : Path d b x z t j y := by
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|⟨r,rfl⟩
  · exact fun _ p e => g.up_out.sound p.1 e
  · exact fun _ p e => g.down_out.sound p.1 e
  · exact f.main
  · exact f.upper
  · exact f.first
  · exact f.second
  exact (f.legs r).home

theorem Anchor.cross (f : Anchor d b a y x z t m) (g : Legs d b a y x z)
    (p : Bridge d b x z m t) : Walk d b x z t a y := by
  obtain ⟨i,j,w,u,r⟩:=p
  exact path_iff.mp (((f.input g w).trans r.sound).trans (f.output g u))

theorem at_active (g : Active rank d) :
    ∃ b a y x z h v k l j t m, Site d b a y x z h v k l j ∧
      Limit d b a x z h v k l ∧ Anchor d b a y x z t m ∧ Balance d b a x z m t ∧
      ¬(Buy d b a x z v k j ∨ Bridge d b x z m t) := by
  obtain ⟨b,s,_⟩:=PowerTradedStage.source g
  obtain ⟨a,y,e,p⟩:=oriented s
  have w:=e.positive g.1.1
  obtain ⟨x,z,c⟩:=corner w (start p)
  obtain ⟨h,v,k,l,j,r,no⟩:=site s e c
  obtain ⟨t,q,f⟩:=joint_six c w
  obtain ⟨m,u,n⟩:=anchor f q w
  have out : ¬Walk d b x z t a y := fun j => j.sound.blocked q
  have base : Walk d b x z t a a := .base .seed
  have b₀:=balance r.legs (PowerTradedRank.member g) u.legs (certify _ _ _ _ _ _)
    base out n (e.fail base out)
  refine ⟨b,a,y,x,z,h,v,k,l,j,t,m,r,PowerSquareFirst.limit c r no,u,b₀,?_⟩
  exact fun sol => sol.elim no (fun j => out (u.cross r.legs j))

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Buy d b a x z v k j ∨ Bridge d b x z m t := by
  constructor
  · intro ok d b a y x z h v k l j t m w s r _ _
    exact .inl (PowerSquareFirst.joint_iff.mp ok d b a y x z h v k l j w s r)
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,s,y,x,z,h,v,k,l,j,t,m,r,g,u,c,f⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr a)
  exact (f (solve d b s y x z h v k l j t m a r g u c)).elim

#print axioms Anchor.input
#print axioms Anchor.output
#print axioms Anchor.cross
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerAdjacentRoom
