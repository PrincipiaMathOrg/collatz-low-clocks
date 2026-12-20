import Mathlib

namespace CollatzConjecture.SmallExitWeightEstimate

/-- Conditional core for the small exit weight uniform analytic
estimate part. The ExitCandidate, cutoff and weight definitions are
not supplied in the part or its Agent chat thread (task text only),
so they are explicit inputs. Proved exactly: a uniform eventually
positive weight bound is preserved under monotone cutoffs, and a
nonpositive weight at a large cutoff refutes eventual positivity.
No identification with actual exit candidates is claimed. -/
theorem eventually_pos_of_uniform {weight : ℕ → ℚ} {c : ℚ} {S : ℕ}
    (hc : 0 < c) (h : ∀ n ≥ S, c ≤ weight n) :
    ∀ n ≥ S, 0 < weight n :=
  fun n hn => lt_of_lt_of_le hc (h n hn)

/-- Monotone cutoff transfer: if weights are monotone and positive
at `S`, they stay positive past `S`. -/
theorem pos_of_monotone {weight : ℕ → ℚ} {S : ℕ}
    (hmono : Monotone weight) (hS : 0 < weight S) :
    ∀ n ≥ S, 0 < weight n :=
  fun n hn => lt_of_lt_of_le hS (hmono hn)

/-- Refutation form. -/
theorem not_eventually_pos {weight : ℕ → ℚ} {S n : ℕ}
    (hn : S ≤ n) (hle : weight n ≤ 0) :
    ¬ ∀ m ≥ S, 0 < weight m := by
  intro h
  exact absurd (h n hn) (not_lt.mpr hle)

end CollatzConjecture.SmallExitWeightEstimate
