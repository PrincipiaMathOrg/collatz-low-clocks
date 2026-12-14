import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314Floor127PromotionAudit

/-! Rational paired payments carried by b81_68 and b243_200
(kelvinleung n-5c7db2f24f, reference n-6cdd25cb74).

Exact replay (verify.py, z = 0,1,2): with X = 2^1110 * M,
d = 1584*X - 4310, both records below give integral caller/helper
forms, C % 288 = 82, h % 8 = 7, A < C, and lower/upper contacts
through d.  Parity words are constant in z.

This draft formalizes the Paid assembly from the paired contacts and
the weight inequality.  The contacts themselves, the selector
exclusion of the carry source, and weight A = A < C <= weight C
(Floor127 helper via b729_54[16]) are explicit hypotheses here;
they are exact-verified but not yet Lean-proved.  No callback is
discharged by this file alone. -/

namespace CollatzConjecture.Row314RationalPairedB81B243
open Row314SmallerTransfers (Meets)

set_option exponentiation.threshold 4096

/-- b243_200 record: M = 3452742415 + 3486784401 z. -/
def M243 (z : ℕ) : ℕ := 3452742415 + 3486784401 * z
def X243 (z : ℕ) : ℕ := 2 ^ 1110 * M243 z
/-- Caller form (-15980620078, 29, -4). -/
def C243 (z : ℕ) : ℕ := (11 * 2 ^ 29 * X243 z - 15980620078) / 81
/-- Helper form (-250563466, 23, -5). -/
def A243 (z : ℕ) : ℕ := (11 * 2 ^ 23 * X243 z - 250563466) / 243

/-- b81_68 record: M = 336719926 + 3486784401 z. -/
def M81 (z : ℕ) : ℕ := 336719926 + 3486784401 * z
def X81 (z : ℕ) : ℕ := 2 ^ 1110 * M81 z
/-- Caller form (-2056514700170, 36, -5). -/
def C81 (z : ℕ) : ℕ := (11 * 2 ^ 36 * X81 z - 2056514700170) / 243
/-- Helper form (-514128712586, 34, -5). -/
def A81 (z : ℕ) : ℕ := (11 * 2 ^ 34 * X81 z - 514128712586) / 243

/-- Generic assembly: paired meetings with a cheaper helper at the
unchanged Middle weight give Row314CommonRank.Paid for the caller
parent.  Contacts for b243_200 are (9,34,64,89)/(16,35,48,67) and
for b81_68 are (2,34,64,96)/(2,32,35,65), through d = 1584 X - 4310,
hence Meets C A and Meets (9C-1) (9A-1). -/
theorem paid_of_contacts {L h C A : ℕ}
    (hC : Row314CommonRank.parent h = C)
    (hA : 0 < A) (hA9 : A % 9 = 1)
    (hlt : Row314MiddleFootprints.weight L A
      < Row314MiddleFootprints.weight L C)
    (lower : Meets C A) (upper : Meets (9 * C - 1) (9 * A - 1)) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h := by
  refine Or.inr (Or.inr (Or.inl ⟨A, hA, hA9, ?_, ?_, ?_⟩))
  · rw [hC]; exact hlt
  · rw [hC]; exact lower
  · rw [hC]; exact upper

#print axioms paid_of_contacts
end CollatzConjecture.Row314RationalPairedB81B243
