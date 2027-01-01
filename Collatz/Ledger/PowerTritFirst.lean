import Collatz.Ledger.PowerTritData
import Collatz.Ledger.PowerShortBoundary

/-!
# The first upward transition from 9x to 27x

Even with a completely arbitrary shortcut invariant, one direction
on odd x suffices. Any nonconstant normalized invariant has a least
failed trit transition of bounded size. The corresponding forward
comparison has one of two specified valid indices.
-/
namespace CollatzConjecture.PowerTritFirst
open PowerTritWalk (License)
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTriplingReturn (Forward top)
open PowerRayUniversal (two)
open PowerRayTernary (oddStep)
open PowerTriplingMinimum (Good)
open Row314CriticalTransfer (Valid)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m x n c : ℕ}

def Gap (P : ℕ → Prop) (x : ℕ) := x%2=1 ∧ P (9*x) ∧ ¬P (27*x)
def Prior (P : ℕ → Prop) (x : ℕ) :=
  ∀ t, t<x → t%2=1 → P (9*t) → P (27*t)
def Complete (P : ℕ → Prop) := ∀ x, x%2=1 → P (9*x) → P (27*x)

structure Choice (x c : ℕ) : Prop where
  indices : c=1+36*x ∨ c=1+72*x
  valid : Valid c

theorem eliminate (i : Inv P) (h : First P m) (l : License 9 203 P m) : False := by
  have f:=(PowerTriplingBand.at_first i h)
  have r:=f.trit
  have e:=f.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a|a|a|a
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact PowerTritData.Row7.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact PowerTritData.Row15.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact PowerTritData.Row27.solved P i j h l
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact PowerTritData.Row91.solved P i j h l

theorem witness (i : Inv P) (h : First P m) :
    ∃ x, m ≤ 27*x ∧ x ≤ 203*m ∧ Gap P x ∧ Prior P x := by
  classical
  have e : ∃ t, t ≤ 203*m ∧ Gap P t := by
    by_contra f
    apply eliminate i h
    intro u o b p
    by_contra z
    exact f ⟨u,b,o,p,z⟩
  obtain ⟨a,g⟩:=Nat.find_spec e
  have o:=g.1
  refine ⟨Nat.find e,?_,a,g,?_⟩
  · exact le_of_not_gt (fun f => g.2.2 (h.earlier _ (by omega) f))
  intro t b r p
  by_contra z
  exact Nat.find_min e b ⟨by omega,r,p,z⟩

theorem interval (i : Inv P) (o : P 1) (p : Prior P x) (u : 0<n)
    (b : 203*n < x) : P n := by
  by_contra g
  obtain ⟨m,t,h⟩:=PowerSixBand.first o u g
  exact eliminate i h (fun v r k => p v (by omega) r)

theorem first_arm (i : Inv P) (o : x%2=1) : P (1+36*x) ↔ P (9*x) := by
  rw [show 1+36*x=1+4*(9*x) by omega,two i]
  exact (oddStep i (by omega)).symm

theorem middle (i : Inv P) (x : ℕ) : P (9*(1+36*x)-1) ↔ P (1+72*x) := by
  rw [show 1+36*x=1+4*(9*x) by omega,top i,
    show 1+72*x=1+4*(18*x) by omega,two i,show 6*(9*x)=3*(18*x) by omega]

theorem last_arm (i : Inv P) (o : x%2=1) : P (9*(1+72*x)-1) ↔ P (27*x) := by
  rw [show 1+72*x=1+4*(18*x) by omega,top i,
    show 6*(18*x)=4*(27*x) by omega,two i]
  exact (oddStep i (by omega)).symm

theorem pair (i : Inv P) (g : Gap P x) :
    (Forward P (1+36*x) ∧ Q P (1+72*x)) ∨
    (Q P (1+36*x) ∧ Forward P (1+72*x)) := by
  have a:=(first_arm i g.1).mpr g.2.1
  have b:=middle i x
  have c:=fun h => g.2.2 ((last_arm i g.1).mp h)
  by_cases y : P (1+72*x)
  · exact .inr ⟨iff_of_true a (b.mpr y),y,c⟩
  exact .inl ⟨⟨a,fun f => y (b.mp f)⟩,iff_of_false y c⟩

theorem choose (i : Inv P) (g : Gap P x) : ∃ c, Choice x c ∧ Forward P c := by
  rcases pair i g with h|h
  · exact ⟨1+36*x,⟨.inl rfl,by unfold Valid;omega⟩,h.1⟩
  exact ⟨1+72*x,⟨.inr rfl,by unfold Valid;omega⟩,h.2⟩

theorem complete (i : Inv P) (o : P 1) (l : Complete P) : ∀ n, 0<n → P n := by
  intro n p
  exact interval (x:=203*n+1) i o (fun t _ => l t) p (by omega)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Complete ReachesOne := by
  constructor
  · exact fun ok _ o _ => collatz_of_open_steps ok.1 ok.2 _ (by omega)
  intro c
  by_contra g
  obtain ⟨n,h⟩:=PowerSixBand.force g
  exact h.missing (complete invariant ⟨0,rfl⟩ c n (by have := h.high;omega))

theorem by_fate (K : Prop → Prop) : ¬PowerShortBoundary.Remaining K ↔ Complete (Good K) := by
  rw [PowerShortBoundary.by_fate]
  have i:=PowerTriplingMinimum.inv K
  have o:=PowerTriplingMinimum.one K
  constructor
  · exact fun h _ r _ => PowerShortWitness.complete i o h _ (by omega)
  exact fun h _ _ _ _ => complete i o h _ (by omega)

theorem cycle_test : NoNontrivialCycle ↔ Complete (Good (fun b => b)) :=
  PowerShortBoundary.cycles.trans (by_fate _)

theorem escape_test : NoDivergentOrbit ↔ Complete (Good (fun b => ¬b)) :=
  PowerShortBoundary.escape.trans (by_fate _)

#print axioms eliminate
#print axioms witness
#print axioms interval
#print axioms first_arm
#print axioms middle
#print axioms last_arm
#print axioms pair
#print axioms choose
#print axioms complete
#print axioms open_steps_iff
#print axioms by_fate
#print axioms cycle_test
#print axioms escape_test
end CollatzConjecture.PowerTritFirst
