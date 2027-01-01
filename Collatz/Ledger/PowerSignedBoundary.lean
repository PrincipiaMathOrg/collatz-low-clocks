import Collatz.Ledger.PowerBoundaryRank
import Collatz.Ledger.PowerSignedWindows
import Collatz.Ledger.PowerOrbitTail

/-!
# One price for the signed cones of the surviving H1 progression

At the price of PowerOrbitTail, the line remaining has the unique
parametrisation addr j k w with j<72, 0<k and w odd. We remove the
unbounded part k ≥ (rule j).limit uniformly. A reassigned comparison
is an actual terminal call at the same j, charged at the cheapest
sponsoring caller. The comparisons left in the statement are open.
-/
namespace CollatzConjecture.PowerSignedBoundary
open PowerSignedDepth (addr Rule Leaf)
open PowerSignedWindows (rule checked)
open PowerBoundaryRank (Plan)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open Row314CriticalTransfer (Active Valid Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 8000000
set_option maxRecDepth 56000
set_option exponentiation.threshold 8192

variable {j k w b v d : ℕ} {P : ℕ → Prop}

private theorem split (n : ℕ) (p : 0<n) : ∃ a w, w%2=1 ∧ n=2^a*w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,odd,by simp⟩
    obtain ⟨a,w,o,h⟩:=ih (n/2) (by omega) (by omega)
    refine ⟨a+1,w,o,?_⟩
    rw [pow_succ,Nat.mul_right_comm]
    omega

private theorem shallow {t : ℕ} (o : t%2=1) (h : j<72) :
    (7570+294912*(2^j*t))%(9*2^87)≠7570 := by
  intro e
  let n:=7570+294912*(2^j*t)
  have l : n%(9*2^87)=7570 := e
  have m := Nat.mod_add_div n (9*2^87)
  have eq : 2^j*t=2^72*(n/(9*2^87)) := by unfold n at *; omega
  obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le (show j+1≤72 from h)
  have high : 2^72=2^j*2*2^a := by rw [ha,pow_add,pow_succ]
  rw [high,mul_assoc,mul_assoc] at eq
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) eq
  omega

def Coordinates (d j k w : ℕ) := j<72 ∧ 0<k ∧ w%2=1 ∧ d=addr j k w

theorem coordinates (row : d%294912=7570) (tail : d%(9*2^87)≠7570) :
    ∃ j k w, Coordinates d j k w := by
  have mod := Nat.mod_add_div d 294912
  let t:=d/294912
  have eq : d=7570+294912*t := by unfold t; omega
  have p : 0<t := by
    by_contra bad
    have x : d=7570 := by omega
    exact tail (by rw [x]; decide)
  obtain ⟨j,z,o,e⟩:=split t p
  have l : j<72 := by
    by_contra bad
    obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le (le_of_not_gt bad)
    rw [ha,pow_add,mul_assoc] at e
    apply tail
    rw [eq,e]
    omega
  obtain ⟨k,w,s,u⟩:=split (z+1) (by omega)
  have kpos : 0<k := by
    by_contra bad
    have f : k=0 := by omega
    rw [f,pow_zero,one_mul] at u
    omega
  refine ⟨j,k,w,l,kpos,s,?_⟩
  unfold addr
  rw [eq,e,←u,Nat.add_sub_cancel]

theorem keep (c : Coordinates d j k w) :
    PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 := by
  obtain ⟨l,p,o,rfl⟩:=c
  have row:=PowerSignedDepth.residue j k w
  refine ⟨⟨row,?_⟩,shallow (PowerSignedDepth.displacement p o) l⟩
  apply PowerQuarterRank.clear (s:=⟨0,294912,7570,2⟩) (v:=addr j k w)
  · unfold PowerRayTable.Allowed
    dsimp
    refine ⟨row,?_⟩
    omega
  omega

def Cut (d : ℕ) := ∃ j k w, Coordinates d j k w ∧ (rule j).limit≤k

def Call (v d : ℕ) := ∃ j k w, Coordinates v j k w ∧ (rule j).limit≤k ∧
    Leaf (rule j) j k w d

def Boundary (d j : ℕ) :=
  ∃ k w, Coordinates d j k w ∧ (rule j).h≤k ∧ k<(rule j).limit

def Interior (d : ℕ) := ∃ j k w, Coordinates d j k w ∧ k<(rule j).limit

theorem off (c : Coordinates d j k w) (l : k<(rule j).limit) : ¬Cut d := by
  rintro ⟨j',k',w',⟨_,p',o',e'⟩,le⟩
  obtain ⟨_,p,o,e⟩:=c
  obtain ⟨rfl,rfl,_⟩:=PowerSignedDepth.unique p o p' o' (e.symm.trans e')
  exact l.not_ge le

theorem actual (t : Call v d) :
    (∃ j k w, Coordinates v j k w ∧ (rule j).limit≤k ∧ Boundary d j) ∧ d≤(2*v)^2 := by
  obtain ⟨j,k,w,c,l,walk⟩:=t
  obtain ⟨b,p,o,rfl⟩:=c
  have g := (checked j b).1
  have h : (rule j).h≤k := by unfold Rule.limit at l; omega
  obtain ⟨z,y,a,m,r,e,_⟩:=PowerSignedDepth.terminal g walk h o
  exact ⟨⟨j,k,w,⟨b,p,o,rfl⟩,l,z,y,⟨b,g.1.trans_le a,r,e⟩,a,m⟩,
    PowerSignedDepth.size g walk h o⟩

theorem close (c : Cut v) (i : Inv P) (t : ∀ d, Call v d → Q P d) : Q P v := by
  obtain ⟨j,k,w,⟨b,p,o,rfl⟩,l⟩:=c
  exact PowerSignedDepth.solve (checked j b).1 i o (fun d h => t d ⟨j,k,w,⟨b,p,o,rfl⟩,l,h⟩)

noncomputable def plan : Plan where
  prior := PowerOrbitTail.stage
  cut := Cut
  leaf := Call
  terminal := by
    intro v d t
    obtain ⟨⟨j,_,_,_,_,_,_,c,_,l⟩,size⟩:=actual t
    have row := (keep c).1.1
    exact ⟨off c l,by unfold OwnOne; omega,row,size⟩
  solve := fun _ c _ _ i _ t => close c i t

noncomputable abbrev rank := plan.rank
noncomputable abbrev old := PowerOrbitTail.rank

theorem pay (c : Coordinates d j k w) (l : (rule j).limit≤k)
    (i : Inv P) (low : Below rank P d) : Q P d := by
  have row := (keep c).1.1
  exact Plan.pay (S:=plan) (show Cut d from ⟨j,k,w,c,l⟩) ⟨by omega,by omega⟩ i low

theorem uniform (h : j<72) (big : 401≤k) (o : w%2=1)
    (i : Inv P) (low : Below rank P (addr j k w)) : Q P (addr j k w) :=
  pay ⟨h,by omega,o,rfl⟩ ((checked j h).2.1.trans big) i low

theorem first (big : 55≤k) (o : w%2=1)
    (i : Inv P) (low : Below rank P (addr 0 k w)) : Q P (addr 0 k w) :=
  pay (j:=0) (k:=k) (w:=w) ⟨by decide,by omega,o,rfl⟩ big i low

theorem retained (a : Active rank d) : Interior d := by
  have z : ¬Cut d := Plan.outside (S:=plan) a
  rcases Plan.source (S:=plan) a with active|⟨v,s,_⟩
  · have o : Active old d := active
    obtain ⟨j,k,w,c⟩:=coordinates (PowerOrbitTail.keep o).1 (PowerOrbitTail.tail o)
    exact ⟨j,k,w,c,lt_of_not_ge (fun l => z ⟨j,k,w,c,l⟩)⟩
  obtain ⟨⟨j,_,_,_,_,k,w,c,_,l⟩,_⟩:=actual s.1.2.2
  exact ⟨j,k,w,c,l⟩

theorem below_original (s : plan.Sponsor d v) (low : Below rank P d) :
    Below old P v := s.below low

def Moved (d v : ℕ) := plan.Sponsor d v ∧ PowerOrbitTail.Demand v ∧
    (∃ j k w, Coordinates v j k w ∧ (rule j).limit≤k ∧ Boundary d j) ∧ d≤(2*v)^2

theorem origin (a : Active rank d) : PowerOrbitTail.Demand d ∨ ∃! v, Moved d v := by
  rcases Plan.source (S:=plan) a with active|⟨v,s,u⟩
  · exact .inl (PowerOrbitTail.exact_demand.mp active)
  exact .inr ⟨v,⟨s,PowerOrbitTail.exact_demand.mp s.1.1,actual s.1.2.2⟩,fun z p => u z p.1⟩

def Demand (d : ℕ) := Interior d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (PowerOrbitTail.Demand d ∨ ∃! v, Moved d v) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    obtain ⟨_,_,_,c,_⟩:=retained a
    exact ⟨retained a,(keep c).1,(keep c).2,origin a,Plan.exact_demand.mp a⟩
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

#print axioms coordinates
#print axioms actual
#print axioms close
#print axioms uniform
#print axioms first
#print axioms below_original
#print axioms origin
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerSignedBoundary
