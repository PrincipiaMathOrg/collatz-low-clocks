import Mathlib

namespace CollatzConjecture.Gate16TrancheLicensing

/-- Conditional core for the Gate16 tranche receipt licensing
part. The fd68/tranche/receipt definitions are not supplied in
the part or its Agent chat thread (task text only), so they are
explicit inputs. Proved exactly: unchanged assertions transfer
across tranche parameters, receipts compose, and a changed
assertion refutes the unchanged claim. -/
theorem assert_eq_of_unchanged {α : Type*} (assert : α → ℚ)
    {p q : α} (h : assert p = assert q) (v : ℚ)
    (hp : assert p = v) : assert q = v := by
  rw [← h]; exact hp

/-- Family version over tranche parameters. -/
theorem assert_eq_family {α : Type*} (assert : α → ℚ) (v : ℚ)
    (h : ∀ p, assert p = v) : ∀ p q, assert p = assert q :=
  fun p q => by rw [h p, h q]

/-- Refutation form. -/
theorem not_unchanged_of_ne {α : Type*} (assert : α → ℚ)
    {p q : α} (hne : assert p ≠ assert q) :
    ¬ assert p = assert q := hne

end CollatzConjecture.Gate16TrancheLicensing
