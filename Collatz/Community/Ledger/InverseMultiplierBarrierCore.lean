import Collatz.Community.Ledger.EndpointPortfolioCore

-- Inverse multiplier barrier before the -41 switch (abstract
-- core). Barrier inequality interface, bound arithmetic,
-- unbounded doublings, 33-state periodicity interface.
-- T iteration, E = 3^A*w - C, integer-shadow correction and
-- odd-departure counting identification are explicit caller
-- hypotheses, NOT claimed. Both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.InverseMultiplierBarrierCore

/-- Barrier interface: under the caller meeting hypothesis, odd
departures exceed A + h2 + 5, with no bound on the clock. -/
theorem barrier {Meeting : Prop} {A h2 oddDeps : ℕ}
    (h : Meeting → A + h2 + 5 < oddDeps) (hm : Meeting) :
    A + h2 + 5 < oddDeps :=
  h hm

/-- The barrier is strict: odd departures are at least
A + h2 + 6. -/
theorem barrier_succ {A h2 oddDeps : ℕ}
    (h : A + h2 + 5 < oddDeps) : A + h2 + 6 ≤ oddDeps := h

/-- Bound arithmetic: 196609 * z ≤ 10 + 144 * k with z positive
forces k large; exact factorisation 196609 = 7 * 28087. -/
theorem bound_arithmetic {z k : ℕ} (hz : 0 < z)
    (h : 196609 * z ≤ 10 + 144 * k) :
    196609 ≤ 10 + 144 * k ∧ 196609 = 7 * 28087 := by
  constructor
  · calc 196609 = 196609 * 1 := by ring
      _ ≤ 196609 * z := by exact Nat.mul_le_mul_left 196609 hz
      _ ≤ 10 + 144 * k := h
  · norm_num

/-- Arbitrary many doublings: doubling counts are unbounded. -/
theorem doublings_unbounded (N : ℕ) : ∃ l, N < 2 ^ l := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt N (show 1 < 2 by norm_num)
  exact ⟨l, hl⟩

/-- 33-state periodicity interface: a state function with
period 33 repeats after any multiple of 33 steps. -/
theorem period33 {State : ℕ → ℕ} (hper : ∀ n, State (n + 33) = State n)
    (n m : ℕ) : State (n + 33 * m) = State n := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h : n + 33 * (m + 1) = (n + 33 * m) + 33 := by ring
      rw [h, hper, ih]

/-- Height unbounded: for every height bound there is a taller
admissible height, donor clock growing with it. -/
theorem height_unbounded (H : ℕ) : ∃ A, H < A := ⟨H + 1, by omega⟩

end CollatzConjecture.InverseMultiplierBarrierCore
