import Collatz.Ledger.PowerPairedFiveOddStrict

/-!
# No return to the same cofactor on any phase of the first failed panel

At 2i=h or 2i+1=h the sign in the power comparison can be reversed.
The only small offsets on that side are 1, 5, 11 and 17.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


namespace FiveDifference
variable {p : ℕ}

theorem sign (l : 0< h) (c : 2*i≤ h) :
    3^(i+1)< 2^h ∨ (3^(i+1)-2^h=1 ∨ 3^(i+1)-2^h=5 ∨
      3^(i+1)-2^h=11 ∨ 3^(i+1)-2^h=17) := by
  by_cases big : 4≤ i
  · left
    have a : 3^(i+1)< 4^i := by
      clear c
      induction i, big using Nat.le_induction with
      | base => decide
      | succ i b ih =>
        rw [pow_succ 3 (i+1),pow_succ 4]
        omega
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at a
    exact a.trans_le (Nat.pow_le_pow_right (by decide) c)
  by_cases x : 7≤ h
  · have d:=Nat.pow_le_pow_right (by decide : 0< 3) (by omega : i+1≤ 4)
    have e:=Nat.pow_le_pow_right (by decide : 0< 2) x
    omega
  have ih : i≤ 3 := by omega
  have hh : h≤ 6 := by omega
  interval_cases i <;> interval_cases h <;> decide

/-- General form of the positive sign argument in PowerPairedLog.near_return. -/
private theorem positive (b : 6≤ n) (c : n≤ p) (o : 0< v) (a : 0< r)
    (e : 2^h*v+1=3^n*r) (f : 3^(i+1)*v+1=2^p*r)
    (z : 3^(i+1)< 2^h) : False := by
  let A:=h+p
  let D:=n+(i+1)
  have y : 2^A*r + 3^(i+1) = 3^D*r + 2^h := by
    unfold A D
    rw [pow_add 2 h,mul_assoc,←f,pow_add 3 n,mul_comm (3^n),mul_assoc (3^(i+1)) (3^n),←e]
    ring
  have u : 3^D < 2^A := Nat.lt_of_mul_lt_mul_right (show 3^D*r < 2^A*r by omega)
  have t : (2^A-3^D)*v + 2^p = 3^n := by
    have m : 2^A*v+2^p=3^D*v+3^n := by
      calc
        _ = 2^p*(2^h*v+1) := by unfold A;rw [pow_add];ring
        _ = 3^n*(3^(i+1)*v+1) := by rw [e,f];ring
        _ = _ := by unfold D;rw [pow_add];ring
    rw [Nat.sub_mul]
    have q:=Nat.mul_le_mul_right v u.le
    omega
  have w : 2^(D/2) ≤ 3^(i+1)*v := by
    by_cases j : D/2≤ i+1
    · exact (Nat.pow_le_pow_right (by decide : 0< 2) j).trans
        ((Nat.pow_le_pow_left (by decide : 2≤ 3) _).trans (Nat.le_mul_of_pos_right _ o))
    have k₀ : D/2< p := by unfold D at *;omega
    have h₂ := (Nat.pow_lt_pow_right (by decide : 1< 2) k₀).trans_le
      (Nat.le_mul_of_pos_right _ a)
    omega
  have g : 2^(D/2)*(2^A-3^D)< 3^D := by
    have small : (2^A-3^D)*v< 3^n := by
      have : 0< 2^p:=by positivity
      omega
    calc
      _ ≤ 3^(i+1)*v*(2^A-3^D) := Nat.mul_le_mul_right _ w
      _ = 3^(i+1)*((2^A-3^D)*v) := by ac_rfl
      _ < 3^(i+1)*3^n := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = _ := by rw [mul_comm,←pow_add]
  have no:=PowerPairedLog.separation u g
  unfold D at no
  omega

theorem no_return (b : 6≤ n) (c : n≤ p) (o : 0< v) (a : 0< r)
    (l : 0< h) (m : 2*i≤ h)
    (e : 2^h*v+1=3^n*r) (f : 3^(i+1)*v+1=2^p*r) : False := by
  rcases sign l m with u|u
  · exact positive b c o a e f u
  have w : 2^(h+p)*r + 3^(i+1) = 3^(n+(i+1))*r + 2^h := by
    rw [pow_add 2 h,mul_assoc,←f,pow_add 3 n,mul_comm (3^n),mul_assoc (3^(i+1)) (3^n),←e]
    ring
  exact lower (a:=h+p) (b:=n+(i+1)) (r:=r) (by omega) u (by omega)

end FiveDifference

#print axioms FiveDifference.sign
#print axioms FiveDifference.no_return
end CollatzConjecture.PowerPairedPropagation
