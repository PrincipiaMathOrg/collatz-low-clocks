import Collatz.Community.Ledger.Row314SignRate
import Collatz.Community.Ledger.Row314SignInterval

namespace CollatzConjecture.Row314SignBudget
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CriticalHead (Head head_iff)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin assigned)
open Row314PositiveFloor (Pool)
open Row314SignInterval (Offer Window)
open Row314UnitCore (First minimum lift_to_unit)
open Row314Physical224 (Supply)
open Row314OrbitSource (Orbit)
set_option maxRecDepth 78000
set_option maxHeartbeats 39000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R b n w u : ℕ}

abbrev fee := Row314SignRate.fee

theorem price : 2^1027 < fee ∧ fee ≤ 2^1028 ∧ fee = L*2^669 := by decide +kernel

theorem give : Offer fee := by
  intro P R w i s p l
  exact Row314SignRate.reduce i s p l

theorem necessary (q : Origin old b n) :
    7*old b < 6*(fee*n) := Row314SignInterval.necessary give q

theorem unmarked (q : Origin old b n) (eq : old b=L*b) :
    7*b < 6*(2^669*n) := Row314SignInterval.unmarked give price.2.2 q eq

theorem interval (inv : Inv P) (pool : Pool P R) (p : 0 < u) (unit : u%3≠0)
    (cap : 6*(fee*u) ≤ 7*R) : P u ↔ P 1 :=
  Row314SignInterval.interval give inv pool p unit cap

theorem all_inputs (inv : Inv P) (pool : Pool P R) (p : 0 < u)
    (cap : 3*(fee*(3*u+1)) ≤ 7*R) : P u ↔ P 1 :=
  Row314SignInterval.all_inputs give inv pool p cap

/-- A single power-of-two coefficient suffices also for multiples of 3.
All comparisons are charged to the original caller. -/
theorem small (inv : Inv P) (pool : Pool P R) (p : 0 < u) (cap : 2^1029*u ≤ R) :
    P u ↔ P 1 := by
  apply all_inputs inv pool p
  have cash : 2^1028*(4*u) ≤ 2*(2^1029*u) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have h : fee*(3*u+1) ≤ 2*(2^1029*u) :=
    (Nat.mul_le_mul price.2.1 (by omega)).trans cash
  have low := h.trans (Nat.mul_le_mul_left 2 cap)
  refine (Nat.mul_le_mul_left 3 low).trans ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right R (by decide)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h n w, Head h → Origin old (parent h) n → Window fee (parent h) n w → False) :=
  Row314SignInterval.open_steps_iff give

#print axioms price
#print axioms small
#print axioms give
#print axioms necessary
#print axioms unmarked
#print axioms interval
#print axioms all_inputs
#print axioms open_steps_iff
end CollatzConjecture.Row314SignBudget
