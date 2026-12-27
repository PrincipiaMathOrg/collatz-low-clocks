import Collatz.Ledger.PowerHeightAnchor
import Collatz.Ledger.PowerHeightReduction

/-!
# A uniform family of natural-price payments

At a completed centre c the two numerical orbits may arrive at
different times. The budget is charged at the original index.
At c ≥ 3 no extra laps are needed if the two exponents have reached
ten. Ten extra laps always suffice, even at the smallest centre.
-/
namespace CollatzConjecture.PowerHeightCenters
open Function
open PowerHeightAnchor (Address Low Contact M)
open PowerCycleLifts (Ready stable orbit)
open PowerOneHeight (After)
open Row314CriticalTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 145000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

variable {N c d k i j s a w z : ℕ} {P : ℕ → Prop}

def Room (c k s j : ℕ) :=
  10 ≤ shortcutOddCount k c+s+j ∧
  2*(M+3)*3^(s+j) ≤ 3^10*(4^s*c)

theorem margin (_done : Ready c k) (room : Room c k s j)
    (e : shortcutOddCount k c+s+j=10+a) :
    2*(M+3)*3^a ≤ 4^s*2^k*shortcutStep^[k] c := by
  have eq : shortcutSlope k c*3^(s+j)=3^10*3^a := by
    rw [shortcutSlope_eq_three_pow,←pow_add,←pow_add,←Nat.add_assoc,e]
  have slope:=shortcutSlope_mul_le_shortcutIterate k c
  apply Nat.le_of_mul_le_mul_left _ (show 0<(3:ℕ)^10 by decide)
  calc
    3^10*(2*(M+3)*3^a)=2*(M+3)*(3^10*3^a) := by ac_rfl
    _ = 2*(M+3)*(shortcutSlope k c*3^(s+j)) := by rw [eq]
    _ = 2*(M+3)*3^(s+j)*shortcutSlope k c := by ac_rfl
    _ ≤ 3^10*(4^s*c)*shortcutSlope k c := Nat.mul_le_mul_right _ room.2
    _ = 3^10*(4^s*(shortcutSlope k c*c)) := by ac_rfl
    _ ≤ 3^10*(4^s*(2^k*shortcutStep^[k] c)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ slope)
    _ = 3^10*(4^s*2^k*shortcutStep^[k] c) := by ac_rfl

theorem cost (phase : z=1 ∨ z=2) (wp : 0<w)
    (e : 2*(M+3)*3^a ≤ 4^s*2^k*z) :
    2+M*(3-z)*(3^a*w) < 2^k*(4^s*w) := by
  have room : (M+3)*(3-z)*3^a ≤ 4^s*2^k := by
    unfold M at *
    rcases phase with rfl|rfl <;> omega
  have l:=Nat.mul_le_mul_right w room
  rw [Nat.mul_assoc ((M+3)*(3-z)),Nat.mul_comm (4^s),Nat.mul_assoc (2^k)] at l
  have pos : 0<3^a*w := by positivity
  unfold M at *
  rcases phase with rfl|rfl <;> omega

theorem landing (wp : 0<w) (done : Ready c k) (room : Room c k s j)
    (le : 2^k*(4^s*w) ≤ N) :
    Address N w (c+2^k*(4^s*(729*(3^j*w)))) := by
  obtain ⟨r,h⟩ : ∃ r, shortcutOddCount k c+s+j=10+r :=
    ⟨shortcutOddCount k c+s+j-10,by have p:=room.1;omega⟩
  have paid:=cost (z:=shortcutStep^[k] c) done wp (margin done room h)
  refine ⟨2*s+k,r,_,done,?_,paid.trans_le le⟩
  rw [orbit done,shortcutSlope_eq_three_pow]
  have eq : 3^(shortcutOddCount k c)*3^s*3^j=3^10*3^r := by
    rw [←pow_add,←pow_add,h,pow_add]
  rw [show (3:ℕ)^16=729*3^10 by decide]
  calc
    _ = shortcutStep^[k] c+729*(3^(shortcutOddCount k c)*3^s*3^j)*w := by ac_rfl
    _ = _ := by rw [eq];ac_rfl

def ReadyPair (d k : ℕ) := Ready (638+729*d) k ∧ Ready (5744+6561*d) k

def Fits (d k s : ℕ) := Room (638+729*d) k s 0 ∧ Room (5744+6561*d) k s 2

def Lift (N : ℕ) := ∃ d k s w, 0<w ∧ N=d+2^k*(4^s*w) ∧ ReadyPair d k ∧ Fits d k s

theorem center (wp : 0<w) (e : N=d+2^k*(4^s*w)) (done : ReadyPair d k)
    (ok : Fits d k s) : Contact N := by
  have le : 2^k*(4^s*w) ≤ N := by omega
  have l:=landing wp done.1 ok.1 le
  have r:=landing wp done.2 ok.2 le
  have el : 638+729*N=638+729*d+2^k*(4^s*(729*(3^0*w))) := by rw [e];ring
  have er : 5744+6561*N=5744+6561*d+2^k*(4^s*(729*(3^2*w))) := by rw [e];ring
  rw [←el] at l
  rw [←er] at r
  exact ⟨w,wp,l,r⟩

theorem no_extra (d3 : 3≤d)
    (l : 10 ≤ shortcutOddCount k (638+729*d)) (r : 8 ≤ shortcutOddCount k (5744+6561*d)) :
    Fits d k 0 := by
  unfold Fits Room M
  omega

theorem ten (d k : ℕ) : Fits d k 10 := by
  unfold Fits Room M
  omega

theorem pay (inv : Inv P) (low : Low P N) (hit : Lift N) : After P N := by
  obtain ⟨d,k,s,v,p,e,b,f⟩:=hit
  exact PowerHeightAnchor.paid inv low (center p e b f)

theorem at_clocks (inv : Inv P) (low : Low P N)
    (e : N=d+2^(max i j+20)*w) (wp : 0<w)
    (l : Ready (638+729*d) i) (r : Ready (5744+6561*d) j) : After P N := by
  apply pay inv low
  refine ⟨d,max i j,10,w,wp,?_,⟨stable l (le_max_left ..),stable r (le_max_right ..)⟩,ten ..⟩
  rw [e,pow_add,Nat.mul_assoc,show (2:ℕ)^20=4^10 by decide]

def Remaining (P : ℕ → Prop) :=
  ∀ n, 0<n → ¬Contact n → Low P n → After P n

theorem all (inv : Inv P) (ok : Remaining P) : ∀ n, 0<n → After P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos
    have l : Low P n := fun t tp lt => ih t lt tp
    by_cases hit : Contact n
    · exact PowerHeightAnchor.paid inv l hit
    exact ok n pos hit l

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro ok n p _ _
    exact PowerHeightReduction.line_iff.mp ok n p
  exact fun h => PowerHeightReduction.line_iff.mpr (all invariant h)

#print axioms margin
#print axioms cost
#print axioms landing
#print axioms center
#print axioms no_extra
#print axioms ten
#print axioms pay
#print axioms at_clocks
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.PowerHeightCenters
