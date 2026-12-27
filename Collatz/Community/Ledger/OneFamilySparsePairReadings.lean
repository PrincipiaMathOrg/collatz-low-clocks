import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint

namespace CollatzConjecture.OneFamilySparsePairReadings
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilySparsePairTwoPoint (Checks)
open TriplingOneFamilySparseRequests (Q)

inductive Example | q6148 | q6150 | q6152 | q11421 | q11425 | q15374 | q17446 | q18449 | q18715 | q18717 | q18808

structure Address where
  base : ℕ
  twos : ℕ
  threes : ℕ
  bits : ℕ
  residue : ℕ

def chart : Example → Address
  | .q6148 => ⟨256318570, 23, 3, 29, 419367154⟩
  | .q6150 => ⟨331816042, 23, 3, 29, 240410183⟩
  | .q6152 => ⟨407313514, 23, 3, 29, 61453212⟩
  | .q11421 => ⟨714662794, 24, 3, 30, 896419747⟩
  | .q11425 => ⟨865657738, 24, 3, 30, 180591864⟩
  | .q15374 => ⟨1464278122, 25, 3, 30, 694568725⟩
  | .q17446 => ⟨121489411978, 20, 10, 6, 47⟩
  | .q18449 => ⟨655137164170, 36, 2, 17, 110967⟩
  | .q18715 => ⟨34527865765258, 41, 2, 12, 3125⟩
  | .q18717 => ⟨22412235390346, 30, 9, 5, 28⟩
  | .q18808 => ⟨326743752981898, 32, 10, 6, 10⟩

def stride (p : Address) := 2^p.twos * 3^p.threes
def charge (p : Address) := p.base + stride p * p.residue
def period (p : Address) := 2^(p.twos+p.bits) * 3^p.threes

theorem certified (row : Example) :
    Checks (charge (chart row)) (period (chart row)) ((chart row).twos+(chart row).bits) := by
  cases row <;> unfold Checks <;> decide +kernel

theorem paid (row : Example) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (B t : ℕ) (buyer : B = (chart row).base + stride (chart row)*t)
    (readout : Accepts B (charge (chart row)) (period (chart row))) : Q P B := by
  have pos : 0 < (chart row).base := by cases row <;> decide
  exact OneFamilySparsePairTwoPoint.paid_by_reading inv buyer pos readout (certified row)

#print axioms certified
#print axioms paid
end CollatzConjecture.OneFamilySparsePairReadings
