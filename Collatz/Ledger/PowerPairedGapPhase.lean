import Collatz.Ledger.PowerPairedGapSite
import Collatz.Ledger.PowerLeftDifference
import Collatz.Ledger.PowerPairedColumn
import Collatz.Ledger.PowerPositivePair
import Collatz.Ledger.PowerSixTriple

/-!
# Paid comparisons at every available B clock of a pinned buyer

Write q = 8^i b. At clock 63+3i on the rejected arm, the coefficient
is 9^i b. The previous price for the seven arm is 6·8^(i-1) b if
i>0. The one arm starts below the first failure at 2^41·4^i b - 1.
-/
namespace CollatzConjecture.PowerPairedGaps
open PowerCofactorJoins (A B left right turn)
open PowerPairedContact (Frame Located Remaining Contact)
open PowerPairedThird (Tree inv early minfail)
open PowerPairedLists (Prices Cross Goal)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerLeftRay (iterate)
open PowerTradedPrice (factor)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 6500000
set_option maxRecDepth 64000

open PowerPairedContact (replace_nines)
open PowerNormalizedDoors (beta)
open Row314TowerZero (minus_line)
open PowerLeftDifference (two)

variable {s : Data} {i b q X : ℕ}

structure Phase (s : Data) (i b X : ℕ) : Prop where
  start : s.P (X-1)
  bad : ¬s.P (9*X-5)
  seven : 3 ∣ 9^i*b → s.P (9*X-7)
  one : 2^41*4^i*b ≤ s.m → s.P (3*X-1)
  budget : 2^40*8^i*b ≤ s.m

theorem Phase.one_later (a : Phase s i b X) (o : 0 < i) : s.P (3*X-1) := by
  apply a.one
  refine le_trans ?_ a.budget
  have h : 2 ≤ 2^i := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i from o))
  rw [show 8^i=(2^i)*(4^i) by rw [← mul_pow]; norm_num]
  exact Nat.mul_le_mul_right _ (by
    rw [← mul_assoc (2^40)]
    exact Nat.mul_le_mul_right _ (by omega))

theorem Phase.seven_later (a : Phase s i b X) (o : 0 < i) : s.P (9*X-7) := by
  apply a.seven
  cases i with
  | zero => omega
  | succ k => rw [pow_succ',mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _

theorem Pinned.seven (r : Pinned s (8^i*b)) (u : U s) (h : 3 ∣ 9^i*b) :
    s.P (3^42*(9^i*b)-7) := by
  have g:=r.price.pos
  have o : 0<b := Nat.pos_of_mul_pos_left g
  have z:=u.frame.inv
  cases i with
  | zero =>
    simp only [pow_zero,one_mul] at h r ⊢
    obtain ⟨v,rfl⟩:=h
    rw [show 3^42*(3*v)=3^43*v by omega]
    exact (two z (by omega : 0<v)).mp (r.located.before _ (by omega) (by omega))
  | succ j =>
    have k : 0<9^j*b := by positivity
    have t:=r.located.before (8^j*(6*b)) (by positivity)
      (by rw [pow_succ,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
    have y:=(replace_nines z (by omega : 0<6*b) j).mpr t
    rw [show 9^j*(6*b)=2*(3*(9^j*b)) by ring] at y
    have c:=(two z (by omega : 0<3*(9^j*b))).mp y
    rwa [show 3^42*(9^(j+1)*b)=3^43*(3*(9^j*b)) by ring]

theorem U.minus (u : U s) (o : 0<b) (hi : 0 < i) (l : 2^i*b ≤ s.m) : s.P (3^i*b-1) := by
  have h : 2≤2^i := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i from hi))
  have t:=Nat.mul_le_mul_left (2^i) (show 1≤b by omega)
  rw [mul_one] at t
  exact (minus_line u.frame.inv i b o).mp (u.frame.first.earlier _ (by omega) (by omega))

theorem Pinned.phase (r : Pinned s q) (u : U s) (e : q=8^i*b) :
    Phase s i b (3^40*(9^i*b)) := by
  subst q
  have g:=r.price.pos
  have o : 0<b := Nat.pos_of_mul_pos_left g
  have z:=u.frame.inv
  have k:=r.price.small
  have h : 2^40*8^i*b ≤ s.m := by rwa [mul_assoc]
  have n : 2^40*4^i*b ≤ s.m :=
    le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) i))) h
  refine ⟨?_,?_,?_,?_,h⟩
  · rw [show 3^40*(9^i*b)=3^(40+2*i)*b by rw [pow_add,pow_mul]; ring]
    exact u.minus o (by omega) (by rw [pow_add,pow_mul]; exact n)
  · rw [show 9*(3^40*(9^i*b))=3^42*(9^i*b) by ring]
    exact fun a => r.located.bad ((replace_nines z o i).mp
      ((beta z (by positivity : 0<9^i*b)).mpr a))
  · rw [show 9*(3^40*(9^i*b))=3^42*(9^i*b) by ring]
    exact r.seven u
  intro a
  rw [show 3*(3^40*(9^i*b))=3^(41+2*i)*b by rw [pow_add,pow_mul]; ring]
  exact u.minus o (by omega) (by rw [pow_add,pow_mul]; exact a)

#print axioms Phase.one_later
#print axioms Phase.seven_later
#print axioms Pinned.seven
#print axioms U.minus
#print axioms Pinned.phase
end CollatzConjecture.PowerPairedGaps
