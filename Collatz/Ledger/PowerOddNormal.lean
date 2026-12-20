import Collatz.Ledger.PowerPositivePool

/-!
# A decreasing reduction to an odd sixfold index

The result is a single odd index y. Its label at 6y+1 is the
label of the input, simultaneously for every invariant predicate.
The bound on 1 modulo 3 lets even output indices be used without
any additional premise.
-/
namespace CollatzConjecture.PowerOddNormal
open PowerPairTransfer (Inv)
open PowerFirstCover (at_one)
open PowerSixOrbit (head middle)
open PowerBoundaryQuartet (halves)
set_option maxRecDepth 78000
set_option maxHeartbeats 130000000

variable {n x y v m : ℕ} {P : ℕ → Prop}

def normal (n : ℕ) : ℕ :=
  if n≤1 then 1
  else if n%2=0 then normal (n/2)
  else if n%3=2 then normal ((2*n-1)/3)
  else if n%4=1 then normal ((3*n+1)/4)
  else if n%3=1 then (n-1)/6
  else if head (middle (n/3))%4=1 then n/3
  else normal (n/2)
termination_by n
decreasing_by all_goals omega

def Size (n y : ℕ) :=
  y=1 ∨ (6*y+1≤2*n+1 ∧ (n%3=1 → 6*y+1≤n) ∧ (n%3=2 → 3*(6*y+1)≤4*n+1))

def Spec (n y : ℕ) :=
  y%2=1 ∧ Size n y ∧ ∀ P, PowerPairTransfer.Inv P → (P n ↔ P (6*y+1))

theorem seven : ReachesOne 7 := (reachesOne_iff_shortcut _).mpr ⟨11,by decide +kernel⟩

theorem normal_spec (p : 0<n) : Spec n (normal n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [normal]
    split
    · have h : n=1 := by omega
      subst n
      exact ⟨rfl,.inl rfl,fun _ inv => (at_one inv seven).symm⟩
    split
    · obtain ⟨o,s,l⟩:=ih (n/2) (by omega) (by omega)
      refine ⟨o,by unfold Size at *;omega,?_⟩
      intro P inv
      have e:=halves inv (n/2)
      rw [show 2*(n/2)=n by omega] at e
      exact e.trans (l P inv)
    split
    · obtain ⟨o,s,l⟩:=ih ((2*n-1)/3) (by omega) (by omega)
      exact ⟨o,by unfold Size at *;omega,
        fun P inv => (PowerSixFunds.back inv (by omega)).trans (l P inv)⟩
    split
    · obtain ⟨o,s,l⟩:=ih ((3*n+1)/4) (by omega) (by omega)
      have u : n%3=1 → (3*n+1)/4%3=1 := by omega
      exact ⟨o,by unfold Size at *;omega,
        fun P inv => (PowerSixFunds.quarter inv (by omega)).trans (l P inv)⟩
    split
    · refine ⟨by omega,by unfold Size;omega,?_⟩
      intro P _
      rw [show 6*((n-1)/6)+1=n by omega]
    have f : 3*(n/3)=n := by omega
    split
    · refine ⟨by omega,by unfold Size;omega,?_⟩
      intro P inv
      have l:=PowerSixOrbit.right inv (v:=n/3) (by omega) (by assumption)
      rwa [f] at l
    obtain ⟨o,s,l⟩:=ih (n/2) (by omega) (by omega)
    refine ⟨o,by unfold Size at *;omega,?_⟩
    intro P inv
    have e:=PowerSixOrbit.left inv (v:=n/3) (by omega) (by assumption)
    rw [f,show middle (n/3)-1=n/2 by unfold middle;omega] at e
    exact e.trans (l P inv)

theorem odd (p : 0<n) : normal n%2=1 := (normal_spec p).1

theorem same (inv : Inv P) (p : 0<n) : P n ↔ P (6*normal n+1) :=
  (normal_spec p).2.2 P inv

theorem small (g : 1<v) (p : 0<n)
    (s : n<3*v ∨ (n%3=1 ∧ n<6*v+1) ∨ (n%3=2 ∧ 2*n<9*v+1)) :
    normal n<v := by
  have l:=(normal_spec p).2.1
  unfold Size at l
  omega

theorem target (p : 0<y) : normal (6*y+1) ≤ y := by
  have r:=(normal_spec (show 0<6*y+1 by omega)).2.1
  unfold Size at r
  omega

theorem fixed (o : y%2=1) : normal (6*y+1)=y := by
  rw [normal]
  split_ifs <;> omega

#print axioms seven
#print axioms normal_spec
#print axioms odd
#print axioms same
#print axioms small
#print axioms target
#print axioms fixed
end CollatzConjecture.PowerOddNormal
