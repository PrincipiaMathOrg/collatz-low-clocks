import Mathlib
import Collatz.Community.Ledger.FastPeriod

/-!
# Chunked cycle certificates

`check2 p` split into residue ranges, so each kernel `decide` stays within limits.
`check2_of` assembles chunk certificates; this file certifies the first half of period 17.
-/

namespace CollatzConjecture.FastPeriodChunk


open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriod

def body (p r : ℕ) : Bool :=
  let q := run p r
  let K := q.2
  let c := 2 ^ p * q.1 - 3 ^ K * r
  let D := 2 ^ p - 3 ^ K
  if 3 ^ K < 2 ^ p ∧ c % D = 0 ∧ (c / D) % 2 ^ p = r then decide (c / D ≤ 2) else true

theorem check2_eq_all (p : ℕ) : check2 p = (List.range (2 ^ p)).all (body p) := rfl

theorem of_chunk {p a n : ℕ} (h : (List.range' a n).all (body p) = true) {r : ℕ}
    (h1 : a ≤ r) (h2 : r < a + n) : body p r = true := by
  rw [List.all_eq_true] at h
  exact h r (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem check2_of {p : ℕ} (h : ∀ r < 2 ^ p, body p r = true) : check2 p = true := by
  rw [check2_eq_all, List.all_eq_true]
  intro r hr
  exact h r (List.mem_range.mp hr)

theorem c17_0 : (List.range' 0 32768).all (body 17) = true := by decide +kernel

theorem c17_1 : (List.range' 32768 32768).all (body 17) = true := by decide +kernel

end CollatzConjecture.FastPeriodChunk
