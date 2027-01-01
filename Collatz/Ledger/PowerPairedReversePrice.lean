import Collatz.Ledger.PowerPairedReverseData

/-!
# Selecting the least reverse gap and a listed comparison

The lower estimate holds at every reverse gap. The witness at an
explicit affine price need not be the first. Use both on one label.
-/
namespace CollatzConjecture.PowerPairedReverse
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerRayUniversal (transport two)
open PowerRayTernary (oddStep)
open PowerSixTriple (triple hit)
open PowerPairedHeight (Early)
open PowerShortWitness (Missing)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65000

def Choices := merge choices_8_7 choices_32_27
abbrev Other (P : ℕ → Prop) := fun x => ¬P x

variable {P : ℕ → Prop} {m v r t j u : ℕ}

theorem other (i : Inv P) : Inv (Other P) :=
  fun n => not_congr (i n)

theorem Gap.flip (g : Gap P v) : Missing (Other P) v :=
  ⟨g.odd,g.start,fun b => b g.middle,g.last⟩

theorem listed (i : Inv P) (h : First P m) :
    ∃ v, Choices m v ∧ 2*m<v ∧ v≤144*m ∧ Gap P v := by
  rcases (PowerTriplingBand.at_first i h).bits with b|b
  · obtain ⟨j,rfl⟩ : ∃ j, m=8*j+7 := ⟨m/8,by omega⟩
    obtain ⟨v,c,t⟩:=p8_7 j P i h
    exact ⟨v,.inl c,t⟩
  obtain ⟨j,rfl⟩ : ∃ j, m=32*j+27 := ⟨m/32,by omega⟩
  obtain ⟨v,c,t⟩:=p32_27 j P i h
  exact ⟨v,.inr c,t⟩

theorem Gap.below (g : Gap P v) (i : Inv P) : ¬P (3*v-1) := by
  have o:=g.odd
  intro p
  apply g.last
  rcases triple i (m:=3*v) (by omega) with f|f
  · apply f.mpr
    exact (halves i _).mp (by rwa [show 2*(3*v/2)=3*v-1 by omega])
  apply f.mpr
  rw [show 2*(3*v)+1=6*v+1 by omega]
  exact g.middle

theorem Gap.low (g : Gap P v) (i : Inv P) (o : v%4=3) : ¬P (v/2) := by
  intro p
  apply g.below i
  apply (hit i o).mp
  rwa [show v-1=2*(v/2) by omega,halves i]

theorem Gap.pair (g : Gap P (4*t+1)) (i : Inv P) : ¬P (1+3*t) ∧ ¬P (1+6*t) := by
  constructor
  · intro p
    apply g.start
    rw [Nat.add_comm,two i]
    exact p
  intro p
  apply g.below i
  rw [show 3*(4*t+1)-1=2*(1+6*t) by omega,halves i]
  exact p

theorem missing_factor (i : Inv P) (p : ¬P (1+4^j*(3*u))) (o : u%2=1) :
    ¬P (3^j*u) := by
  intro a
  apply p
  rw [transport i,show 3^j*(3*u)=3*(3^j*u) by ring]
  exact (oddStep i (PowerPairedHeight.odd_three o j)).mp a

theorem factors (p : 0<t) :
    ∃ j u, u%2=1 ∧ (t=4^j*u ∨ t=2*(4^j*u)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases a : t%2=1
    · exact ⟨0,t,a,.inl (by simp)⟩
    by_cases b : t%4=2
    · exact ⟨0,t/2,by omega,.inr (by simp;omega)⟩
    obtain ⟨k,n,o,c⟩:=ih (t/4) (by omega) (by omega)
    exact ⟨k+1,n,o,by rw [pow_succ',Nat.mul_assoc];omega⟩

theorem Gap.descent (g : Gap P (4*t+1)) (i : Inv P) (h : First P m) :
    ∃ j u, u%2=1 ∧
      ((t=4^j*u ∧ m≤3^j*u ∧ ¬P (3^j*u)) ∨
       (t=2*(4^j*u) ∧ m≤3^(j+1)*u ∧ ¬P (3^(j+1)*u))) := by
  have a:=le_of_not_gt (fun e => g.start (h.earlier _ (by omega) e))
  have high:=h.high
  obtain ⟨j,u,o,c⟩:=factors (t:=t) (by omega)
  obtain ⟨x,y⟩:=g.pair i
  have pos : 0<u := by omega
  refine ⟨j,u,o,?_⟩
  rcases c with c|c
  · have n:=missing_factor (j:=j) i (by rwa [show 4^j*(3*u)=3*t by rw [c];ring]) o
    exact .inl ⟨c,le_of_not_gt (fun e => n (h.earlier _ (by positivity) e)),n⟩
  have n:=missing_factor (j:=j+1) i (by rwa [show 4^(j+1)*(3*u)=6*t by rw [c];ring]) o
  exact .inr ⟨c,le_of_not_gt (fun e => n (h.earlier _ (by positivity) e)),n⟩

theorem Gap.large (g : Gap P v) (i : Inv P) (h : First P m) :
    2*m<v ∧ (v%4=1 → 8*m+3≤3*v) ∧ (v%8=5 → 4*m<v) := by
  have o:=g.odd
  have a:=le_of_not_gt (fun e => g.start (h.earlier _ (by omega) e))
  have high:=h.high
  by_cases b : v%4=3
  · have j:=le_of_not_gt (fun e => g.low i b (h.earlier _ (by omega) e))
    omega
  obtain ⟨t,rfl⟩ : ∃ t, v=4*t+1 := ⟨v/4,by omega⟩
  obtain ⟨j,u,c,l⟩:=g.descent i h
  have e:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show 3≤4 by decide) j)
  rcases l with ⟨p,x,_⟩|⟨p,x,_⟩
  · omega
  rw [pow_succ',Nat.mul_assoc] at x
  omega

structure Prices (m v u : ℕ) : Prop where
  listed : Choices m u
  first : 2*m<v
  order : v≤u
  bound : u≤144*m
  residue : v%4=1 → 8*m+3≤3*v
  five : v%8=5 → 4*m<v

structure Signs (P : ℕ → Prop) (v u : ℕ) : Prop where
  first : Gap P v
  listed : Gap P u
  prior : Early (Other P) v

theorem select (i : Inv P) (h : First P m) :
    ∃ v u, Prices m v u ∧ Signs P v u := by
  classical
  obtain ⟨u,c,_,e,g⟩:=listed i h
  have ex : ∃ v, Gap P v:=⟨u,g⟩
  let v:=Nat.find ex
  have a : Gap P v:=Nat.find_spec ex
  have l : v≤u:=Nat.find_min' ex g
  obtain ⟨y,t,z⟩:=a.large i h
  refine ⟨v,u,⟨c,y,l,e,t,z⟩,a,g,?_⟩
  intro r o p b d s
  exact p.not_ge (Nat.find_min' ex ⟨o,b,d,s⟩)

#print axioms listed
#print axioms Gap.below
#print axioms Gap.low
#print axioms Gap.pair
#print axioms missing_factor
#print axioms factors
#print axioms Gap.descent
#print axioms Gap.large
#print axioms select
end CollatzConjecture.PowerPairedReverse
