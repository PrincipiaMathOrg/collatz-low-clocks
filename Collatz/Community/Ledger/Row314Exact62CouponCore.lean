import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314SmallerTransfers

namespace CollatzConjecture.Row314Exact62CouponCore

open Row314SmallerTransfers (Meets)

abbrev source (t : ℕ) : ℕ :=
  675946192951985873460479794 + 1115404073787878720894140416 * t

abbrev lower (t : ℕ) : ℕ :=
  596781164695203066965 + 984770902183611232881 * t

abbrev upper (t : ℕ) : ℕ :=
  1305160407188409107451365 + 2153693963075557766310747 * t

noncomputable abbrev stock :=
  Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

inductive Mode where
  | direct
  | contracted
  | expanded
  deriving DecidableEq

def receiver (mode : Mode) (t : ℕ) : ℕ :=
  match mode with
  | .direct => upper t
  | .contracted => (upper t + 1) / 3 - 1
  | .expanded => 3 * (upper t + 1) - 1

def orientation (x y d : ℕ) : Prop :=
  (Meets x d ∧ Meets y (9 * d - 1)) ∨
  (Meets x (9 * d - 1) ∧ Meets y d)

/-- A single genuine donor at the original issuer tariff on every natural lift. -/
def Grant (r m : ℕ) (mode : Mode) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ d % 9 = 1 ∧
    stock d < 2 ^ 65 * source (r + m * k) ∧
    orientation (lower (r + m * k)) (receiver mode (r + m * k)) d

theorem restrict {r m a b : ℕ} {j : Mode} (p : Grant r m j) :
    Grant (r + m * a) (m * b) j := by
  intro k
  simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using p (a + b * k)

end CollatzConjecture.Row314Exact62CouponCore
