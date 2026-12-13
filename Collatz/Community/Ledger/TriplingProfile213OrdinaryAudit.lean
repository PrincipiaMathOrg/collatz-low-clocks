import Collatz.Ledger.MixedResiduesMore

/-! In @mali's 507-row relative certificate for (2;1,3) (findings n-7da4bddf7e),
the two gate-free rows have words OOOOHHO / OHHHHHODD and OOOOHHHOOH / OHHHOHHHOD.
The second row is printed at k = 1751 mod 2304. Its ordinary comparison extends
to k = 215 mod 256. The underlying mergers are instances of the project's
ConsecutivePairMergers results. This file verifies both clocks and endpoints
directly with the existing shortcutIterate_add_pow theorem. -/

namespace CollatzConjecture.TriplingProfile213OrdinaryAudit

open Function

private theorem extend_clock (k r t a s : ℕ) (ha : shortcutStep^[k] r = a)
    (hs : shortcutSlope k r = s) : shortcutStep^[k] (r + 2^k*t) = a+s*t := by
  rw [shortcutIterate_add_pow k r t, ha, hs]

theorem parents_158 (t : ℕ) :
    shortcutStep^[10] (158 + 1024*t) = 38 + 243*t ∧
    shortcutStep^[10] (9*(158 + 1024*t)-1) = 38 + 243*t := by
  constructor
  · exact extend_clock 10 158 t 38 243 (by decide) (by decide)
  · rw [show 9*(158 + 1024*t)-1 = 1421 + 2^10*(9*t) by omega,
        extend_clock 10 1421 (9*t) 38 27 (by decide) (by decide)]
    omega

theorem parents_2334 (t : ℕ) :
    shortcutStep^[12] (2334 + 4096*t) = 416 + 729*t ∧
    shortcutStep^[12] (9*(2334 + 4096*t)-1) = 416 + 729*t := by
  constructor
  · exact extend_clock 12 2334 t 416 729 (by decide) (by decide)
  · rw [show 9*(2334 + 4096*t)-1 = 21005 + 2^12*(9*t) by omega,
        extend_clock 12 21005 (9*t) 416 81 (by decide) (by decide)]
    omega

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n > 0, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    apply ih.trans
    by_cases h : shortcutStep^[k] n = 0
    · simp [h, shortcutStep]
    · exact hp _ (Nat.pos_of_ne_zero h)

/-- The two families pay the physical parent comparison for every invariant
predicate, from ordinary forward steps alone. -/
theorem parent_comparison {P : ℕ → Prop} (hp : ∀ n > 0, P n ↔ P (shortcutStep n))
    (k : ℕ) (hk : k % 64 = 15 ∨ k % 256 = 215) :
    P (46 + 144*k) ↔ P (9*(46 + 144*k)-1) := by
  have at_meeting {b n m : ℕ} (h : shortcutStep^[n] b = m ∧ shortcutStep^[n] (9*b-1) = m) :
      P b ↔ P (9*b-1) := by
    exact (iterate_label hp n b).trans ((h.1.trans h.2.symm) ▸ (iterate_label hp n (9*b-1)).symm)
  rcases hk with h | h
  · rw [show 46 + 144*k = 158 + 1024*(2 + 9*(k/64)) by omega]
    exact at_meeting (parents_158 _)
  · rw [show 46 + 144*k = 2334 + 4096*(7 + 9*(k/256)) by omega]
    exact at_meeting (parents_2334 _)

/-- Comparison of the two starting values of the certificate words. -/
theorem arm_comparison {P : ℕ → Prop} (hp : ∀ n > 0, P n ↔ P (shortcutStep n))
    (k : ℕ) (hk : k % 64 = 15 ∨ k % 256 = 215) :
    P (23+72*k) ↔ P (155+486*k) := by
  have l : shortcutStep^[1] (46+144*k) = 23+72*k := by
    rw [show 46+144*k = 46+2^1*(72*k) by omega,
        extend_clock 1 46 (72*k) 23 1 (by decide) (by decide), one_mul]
  have u : shortcutStep^[3] (9*(46+144*k)-1) = 155+486*k := by
    rw [show 9*(46+144*k)-1 = 413+2^3*(162*k) by omega,
        extend_clock 3 413 (162*k) 155 3 (by decide) (by decide)]
    omega
  have lower := iterate_label hp 1 (46+144*k)
  have upper := iterate_label hp 3 (9*(46+144*k)-1)
  rw [l] at lower
  rw [u] at upper
  exact lower.symm.trans ((parent_comparison hp k hk).trans upper)

#print axioms parents_158
#print axioms parents_2334
#print axioms parent_comparison
#print axioms arm_comparison

end CollatzConjecture.TriplingProfile213OrdinaryAudit
