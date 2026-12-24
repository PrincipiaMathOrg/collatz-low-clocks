import Collatz.Ledger.PowerReverseData

/-!
# Every first failure also forces an opposite trit gap

The two implications are separately sufficient. For the reverse
gap the odd part of 27x+1 is missing, so its height is bounded.
If that gap comes first the ternary valuation is bounded too.
-/
namespace CollatzConjecture.PowerReverseFirst
open PowerReverseWalk (License)
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTriplingReturn (Reverse)
open PowerTritFirst (Choice first_arm middle last_arm)
open PowerRayTernary (oddStep)
open PowerTriplingMinimum (Good)
open Row314CriticalTransfer (Valid)
open Row314TowerZero (zero_line minus_line)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 4700000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m x n c z h r : ℕ}

def Gap (P : ℕ → Prop) (x : ℕ) := x%2=1 ∧ P (27*x) ∧ ¬P (9*x)
def Prior (P : ℕ → Prop) (x : ℕ) :=
  ∀ t, t<x → t%2=1 → P (27*t) → P (9*t)
def Complete (P : ℕ → Prop) := ∀ x, x%2=1 → P (27*x) → P (9*x)

theorem eliminate (i : Inv P) (h : First P m) (l : License 9 769 P m) : False := by
  have f:=(PowerTriplingBand.at_first i h)
  have r:=f.trit
  have e:=f.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a|a|a|a
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact PowerReverseData.Row7.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact PowerReverseData.Row15.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact PowerReverseData.Row27.solved P i j h l
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact PowerReverseData.Row91.solved P i j h l

theorem witness (i : Inv P) (h : First P m) :
    ∃ x, m ≤ 9*x ∧ x ≤ 769*m ∧ Gap P x ∧ Prior P x := by
  classical
  have e : ∃ t, t ≤ 769*m ∧ Gap P t := by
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
    (b : 769*n < x) : P n := by
  by_contra g
  obtain ⟨m,t,h⟩:=PowerSixBand.first o u g
  exact eliminate i h (fun v r k => p v (by omega) r)

theorem bounded (i : Inv P) (f : First P m) (g : Gap P x) (u : x ≤ 769*m)
    (p : 0 < r) (e : 2^h*r=27*x+1) :
    m ≤ r ∧ h ≤ 14 ∧ ¬P r ∧ P (3^h*r-1) := by
  have o:=g.1
  have no : ¬P r := by
    intro w
    apply g.2.2
    apply (oddStep i (by omega)).mpr
    rw [show 1+3*(9*x)=27*x+1 by omega,←e]
    exact (zero_line i _ _).mpr w
  have t : m ≤ r := le_of_not_gt (fun h => no (f.earlier _ p h))
  refine ⟨t,?_,no,?_⟩
  · by_contra! b
    have a:=Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 15 ≤ h))
    rw [e] at a
    omega
  rw [←minus_line i h r p,e,Nat.add_sub_cancel]
  exact g.2.1

theorem before_forward (f : First P m) (g : Gap P z) (u : x ≤ 203*m)
    (l : PowerTritFirst.Prior P x) (w : z < x) : ¬3^7 ∣ z := by
  rintro ⟨q,b⟩
  have o:=g.1
  have paid : ∀ i, i ≤ 7 → P (9*(3^i*q)) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact fun _ => f.earlier _ (by omega) (by omega)
    | succ i ih =>
      intro v
      have le:=Nat.mul_le_mul_right q
        (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : i ≤ 7))
      have a:=l (3^i*q) (by omega) (PowerRayUnit.odd _ _ (by omega)) (ih (by omega))
      rwa [show 9*(3^(i+1)*q)=27*(3^i*q) by ring]
  exact g.2.2 (by rw [b];exact paid 7 le_rfl)

theorem distinct (g : Gap P z) (a : PowerTritFirst.Gap P x) : x≠z :=
  fun e => g.2.2 (e ▸ a.2.1)

theorem pair (i : Inv P) (g : Gap P x) :
    (Reverse P (1+36*x) ∧ Q P (1+72*x)) ∨
    (Q P (1+36*x) ∧ Reverse P (1+72*x)) := by
  have a:=fun h => g.2.2 ((first_arm i g.1).mp h)
  have b:=middle i x
  have c:=(last_arm i g.1).mpr g.2.1
  by_cases y : P (1+72*x)
  · exact .inl ⟨⟨a,b.mpr y⟩,iff_of_true y c⟩
  exact .inr ⟨iff_of_false a (fun h => y (b.mp h)),y,c⟩

theorem choose (i : Inv P) (g : Gap P x) : ∃ c, Choice x c ∧ Reverse P c := by
  rcases pair i g with h|h
  · exact ⟨1+36*x,⟨.inl rfl,by unfold Valid;omega⟩,h.1⟩
  exact ⟨1+72*x,⟨.inr rfl,by unfold Valid;omega⟩,h.2⟩

theorem complete (i : Inv P) (o : P 1) (l : Complete P) : ∀ n, 0<n → P n := by
  intro n p
  exact interval (x:=769*n+1) i o (fun t _ => l t) p (by omega)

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
#print axioms bounded
#print axioms before_forward
#print axioms distinct
#print axioms pair
#print axioms choose
#print axioms complete
#print axioms open_steps_iff
#print axioms by_fate
#print axioms cycle_test
#print axioms escape_test
end CollatzConjecture.PowerReverseFirst
