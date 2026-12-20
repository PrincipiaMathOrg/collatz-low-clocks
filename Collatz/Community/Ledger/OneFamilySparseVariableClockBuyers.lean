import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

namespace CollatzConjecture.OneFamilySparseVariableClockBuyers
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

structure Arm where
  buyerClock : ℕ
  senderClock : ℕ
  sender : ℕ
  stride : ℕ
  meeting : ℕ
  meetingStride : ℕ

structure Chart where
  base : ℕ
  twos : ℕ
  threes : ℕ
  lower : Arm
  upper : Arm

def period (c : Chart) := 2^c.twos * 3^c.threes

def armOK (b d a s : ℕ) (p : Arm) : Bool := decide
  (0 < p.sender ∧ 196609*p.sender ≤ b ∧ 196609*p.stride ≤ d ∧
   replay p.buyerClock a s = some (p.meeting,p.meetingStride) ∧
   replay p.senderClock p.sender p.stride = some (p.meeting,p.meetingStride))

def good (c : Chart) : Bool := decide
  (0 < c.base ∧ armOK c.base (period c) c.base (period c) c.lower = true ∧
   armOK c.base (period c) (9*c.base-1) (9*period c) c.upper = true)

theorem label (b d a s : ℕ) (p : Arm) (valid : armOK b d a s p = true)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : P (a+s*j) ↔ P 1 := by
  obtain ⟨pos,fee,rate,left,right⟩ := of_decide_eq_true valid
  have budget : 196609*(p.sender+p.stride*j) ≤ b+d*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add fee (Nat.mul_le_mul_right j rate)
  have edge := (result _ _ _ _ _ j left).trans (result _ _ _ _ _ j right).symm
  exact (move inv edge).trans (price inv below (Nat.add_pos_left pos _) budget)

theorem original (c : Chart) (ok : good c = true) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (c.base+period c*j)) : Q P (c.base+period c*j) := by
  obtain ⟨pos,lo,hi⟩ := of_decide_eq_true ok
  have front := label _ _ _ _ _ lo j inv below
  have back := label _ _ _ _ _ hi j inv below
  change P (c.base+period c*j) ↔ P (9*(c.base+period c*j)-1)
  rw [show 9*(c.base+period c*j)-1 = (9*c.base-1)+(9*period c)*j by
        rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
  exact front.trans back.symm

theorem selected_original (c : Chart) (ok : good c = true) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b c.base (period c)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b c.base c.twos c.threes).mp hit
  exact original c ok j inv below

#print axioms original
#print axioms selected_original
end CollatzConjecture.OneFamilySparseVariableClockBuyers
