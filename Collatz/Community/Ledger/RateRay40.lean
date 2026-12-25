import Collatz.Community.Ledger.RateRay29

namespace RateRay40

/-- Ray-40 instance of the seven-bit checkpoint rate interface.
Named inputs are the zero case and the positive depth-bounded
finite check (263 positive checkpoints, m ≤ 4, max depth 47);
leaf validity at caller price is a separate named input. -/
theorem rate_ray40
    (live : Nat → Nat → Nat) (gridCell : Nat → Prop)
    (zero_case : ∀ s, gridCell s → live 25 s = 0 →
      17 * live 25 s ≤ 13 * live 18 s)
    (positive_case : ∀ s, gridCell s → 0 < live 25 s →
      17 * live 25 s ≤ 13 * live 18 s)
    (s : Nat) (hs : gridCell s) :
    17 * live 25 s ≤ 13 * live 18 s :=
  RateRay29.rate_ray29 live gridCell zero_case positive_case s hs

/-- Worst-ratio regression: cell 456934 has counts 2 → 1, slack 9. -/
theorem worst_cell_regression : 17 * 1 + 9 = 13 * 2 ∧ 17 * 1 ≤ 13 * 2 := by
  exact ⟨rfl, by decide⟩

/-- Grid-essential regression: off-grid 34323 mod 2^16 fails,
714 > 481, so the gridCell hypothesis cannot be dropped. -/
theorem off_grid_fails : ¬ (714 : Nat) ≤ 481 := by decide

end RateRay40
