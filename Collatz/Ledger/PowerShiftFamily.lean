import Collatz.Ledger.PowerShiftContact

/-!
# A concrete nine-height saving with three unbounded clocks

The common initial scale h need not be bounded. The short path
arrives at z+1 instead of z. Two further runs in Neighbors can
both be arbitrarily long.
-/
namespace CollatzConjecture.PowerShiftContact
open PowerPairTransfer (Inv)
open PowerShiftPrefix (Start)
open PowerTritFirst (Gap Prior)
open PowerSixBand (First)
open Row314TowerZero (zero_line)
open PowerRayTernary (oddStep)
open private shortcutIterate_shortExit_halve from Collatz.Ledger.GapTwoRationalRestart
set_option maxHeartbeats 6400000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {x h z r t n : ℕ}

theorem exit (e : 3*r=1+4*t) : shortcutStep^[2] (r-1)=t := by
  rw [Function.iterate_succ_apply,Function.iterate_one]
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem law (e : 3^(h+1)*r=1+2^29*z) : Match h r 9 z 1 := by
  have v : 3*(3^h*r)=1+4*(2^27*z) := by
    calc
      _=3^(h+1)*r := by ring
      _=1+2^29*z := e
      _=_ := by ring
  refine ⟨29,1,-1,?_,?_,?_⟩
  · rw [show 29=27+2 by rfl,Function.iterate_add_apply,exit v,
      shortcutIterate_shortExit_halve]
  · have w:=congrArg (fun u : ℕ => (u:ℤ)) e
    push_cast at w
    rw [w]
    ring
  decide +kernel

theorem actual (e : 3^(h+1)*r=1+2^29*z) (p : Neighbors z) : Contact h r 9 :=
  ⟨z,.inr ⟨law e,p⟩⟩

def Family (n : ℕ) :=
  ∃ h r z, 10 ≤ h ∧ 0 < r ∧ 2^h*r=n+1 ∧ 3^(h+1)*r=1+2^29*z ∧ Neighbors z

theorem room (e : 10 ≤ h) (p : 0 < r) : 1 < 2^(h-9)*r := by
  have b:=Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : 0 < h-9)
  have g:=Nat.mul_le_mul_left (2^(h-9)) p
  omega

theorem excluded (i : Inv P) (f : First P n) : ¬Family n := by
  rintro ⟨h,r,z,u,p,g,e,b⟩
  exact (actual e b).smaller i p (by decide) (by omega) (room u p) (by rwa [g,Nat.add_sub_cancel])

theorem paid (s : Start P x) (f : Family (27*x)) : P (27*x) := by
  obtain ⟨h,r,z,u,p,g,e,b⟩:=f
  exact (actual e b).pay s g p le_rfl (by omega) (room u p)

/-- The adjacent progression from the short-return branch
v=32n+23 is precisely the intervening shift by ten. -/
theorem adjacent_rule (i : Inv P) (o : P 1)
    (l : Prior P (2048*n+1517)) (p : P (54*n+40)) : P (54*n+39) := by
  have e : 1024*(54*n+40)=27*(2048*n+1517)+1 := by ring
  have k : P (9*(2048*n+1517)) := by
    apply (oddStep i (by omega)).mpr
    rw [show 1+3*(9*(2048*n+1517))=2^10*(54*n+40) by ring]
    exact (zero_line i _ _).mpr p
  have s : Start P (2048*n+1517) := ⟨i,o,l,by omega,k⟩
  have y:=s.ten e
  rwa [show 54*n+40-1=54*n+39 by omega] at y

theorem earlier_gap (i : Inv P) (o : P 1)
    (u : P (54*n+40)) (v : ¬P (54*n+39)) : ∃ x < 2048*n+1517, Gap P x := by
  by_contra w
  apply v
  exact adjacent_rule i o (fun x g p a => by
    by_contra z
    exact w ⟨x,g,p,a,z⟩) u

#print axioms exit
#print axioms law
#print axioms actual
#print axioms room
#print axioms excluded
#print axioms paid
#print axioms adjacent_rule
#print axioms earlier_gap
end CollatzConjecture.PowerShiftContact
