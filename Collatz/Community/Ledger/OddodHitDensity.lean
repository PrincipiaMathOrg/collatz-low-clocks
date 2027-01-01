import Collatz.Community.Ledger.OddodResidueSpacing

/-! Companion (lean-e):
density form of the single-creation criterion class B = 433 mod 729:
hits are exactly `433 + 729 * t`, the next hit after any `B` is within
`729`, and any span of `729 * k` consecutive values contains `k`
distinct hits, each satisfying ODDOD then 6 O steps below `4B - 1`.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodHitDensity

open CollatzConjecture.OddodPattern CollatzConjecture.OddodResidueClass
  CollatzConjecture.OddodResidueSpacing

/-- Hits are exactly the arithmetic progression `433 + 729 * t`. -/
theorem hit_iff_exists (B : ℕ) :
    B % 729 = 433 ↔ ∃ t, B = 433 + 729 * t := by
  constructor
  · intro h
    exact ⟨B / 729, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

/-- The next hit strictly after `B` lies within `729`. -/
theorem exists_next_hit (B : ℕ) :
    ∃ B', B < B' ∧ B' ≤ B + 729 ∧ B' % 729 = 433 := by
  obtain ⟨B', h1, h2, h3⟩ := exists_residue_in_block (B + 1)
  exact ⟨B', by omega, by omega, h3⟩

/-- Density: any span of `729 * k` consecutive values contains `k`
distinct hits, each with the below bound. -/
theorem k_below_hits_in_span (a k : ℕ) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧
      ∀ i, a ≤ f i ∧ f i < a + 729 * k ∧
        oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * f i - 1)))))) <
          4 * f i - 1 := by
  refine ⟨fun i => a + (433 + 729 - a % 729) % 729 + 729 * i, ?_, ?_⟩
  · intro i j hij
    simp only at hij
    have : (i : ℕ) = j := by omega
    exact Fin.ext this
  · intro i
    have hi : (i : ℕ) < k := i.isLt
    have hoff : (433 + 729 - a % 729) % 729 < 729 := Nat.mod_lt _ (by norm_num)
    have hres : (a + (433 + 729 - a % 729) % 729 + 729 * i) % 729 = 433 := by
      omega
    refine ⟨?_, ?_, residue_below hres⟩ <;> simp only [] <;> omega

end CollatzConjecture.OddodHitDensity
