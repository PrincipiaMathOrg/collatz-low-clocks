import Collatz.Community.Ledger.WindowPairTable
import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
# Expanding paired map from the three bottom progressions

The paired map makes its first crossing of any requested bound while preserving the
comparison of the two endpoints for every predicate invariant under the shortcut.
-/

namespace CollatzConjecture.WindowPairCoverage

set_option maxRecDepth 8192 in
/-- All three published bottom progressions lie in the eligible mask. -/
theorem bottom_in_mask (B : ℕ) (hB : 0 < B)
    (hBottom : TriplingNineStackedThree.Bottom B) : InMask B := by
  have finite : ∀ r : Fin 576, TriplingNineStackedThree.Bottom r.val →
      r.val % 9 = 1 ∧ Nat.testBit 0xF9DF6A72FBF5FF76 (r.val % 64) = true :=
    by decide +kernel
  have hit : TriplingNineStackedThree.Bottom B →
      B % 9 = 1 ∧ Nat.testBit 0xF9DF6A72FBF5FF76 (B % 64) = true := by
    simpa only [TriplingNineStackedThree.Bottom,
      Nat.mod_mod_of_dvd B (by decide : 288 ∣ 576),
      Nat.mod_mod_of_dvd B (by decide : 144 ∣ 576),
      Nat.mod_mod_of_dvd B (by decide : 9 ∣ 576),
      Nat.mod_mod_of_dvd B (by decide : 64 ∣ 576)] using
      finite ⟨B % 576, Nat.mod_lt _ (by decide)⟩
  exact ⟨hB, hit hBottom⟩

/-- From any positive bottom buyer, choose a paired copy at the first crossing of `H`.
The choice of `x` works for every shortcut-invariant predicate. -/
theorem bottom_window (B H : ℕ) (hB : 0 < B)
    (hBottom : TriplingNineStackedThree.Bottom B) (hBH : B ≤ H) :
    ∃ x : ℕ, 0 < x ∧ x % 9 = 1 ∧ H ≤ x ∧ x ≤ 2 ^ 28 * H ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) :=
  window_of_grow one_child B H (bottom_in_mask B hB hBottom) hBH

end CollatzConjecture.WindowPairCoverage

#print axioms CollatzConjecture.WindowPairCoverage.bottom_in_mask
#print axioms CollatzConjecture.WindowPairCoverage.bottom_window
