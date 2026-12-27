import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers

namespace CollatzConjecture.OneFamilySparseIndependentPortPeriods
open OneFamilySparseVariableClockBuyers TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

structure Rail where
  base : ℕ
  twos : ℕ
  threes : ℕ
  arm : Arm

def step (r : Rail) : ℕ := 2^r.twos * 3^r.threes
def lowerOK (r : Rail) : Bool := armOK r.base (step r) r.base (step r) r.arm
def upperOK (r : Rail) : Bool := decide (0 < r.base ∧
  armOK r.base (step r) (9*r.base-1) (9*step r) r.arm = true)

theorem lower (r : Rail) (ok : lowerOK r = true) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b r.base (step r)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : P b ↔ P 1 := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b r.base r.twos r.threes).mp hit
  exact OneFamilySparseVariableClockBuyers.label _ _ _ _ _ ok j inv below

theorem upper (r : Rail) (ok : upperOK r = true) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b r.base (step r)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : P (9*b-1) ↔ P 1 := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b r.base r.twos r.threes).mp hit
  obtain ⟨pos,valid⟩ := of_decide_eq_true ok
  change P (9*(r.base+step r*j)-1) ↔ P 1
  rw [show 9*(r.base+step r*j)-1=(9*r.base-1)+(9*step r)*j by
        rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
  exact OneFamilySparseVariableClockBuyers.label _ _ _ _ _ valid j inv below

/-- Each charge can use its own period. Both use the actual rank at the same buyer. -/
theorem original (l u : Rail) (lo : lowerOK l = true) (hi : upperOK u = true) (b : ℕ)
    (left : HeightOneSparseJacobiOriginal.Accepts b l.base (step l))
    (right : HeightOneSparseJacobiOriginal.Accepts b u.base (step u)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) : Q P b :=
  (lower l lo b left inv below).trans (upper u hi b right inv below).symm

#print axioms lower
#print axioms upper
#print axioms original
end CollatzConjecture.OneFamilySparseIndependentPortPeriods
