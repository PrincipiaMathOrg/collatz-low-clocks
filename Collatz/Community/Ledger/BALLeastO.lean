import Mathlib
import Collatz.Community.Ledger.BALTwoSided

/-!
# BAL least-`o` existence: unconditional survivor positivity/sandwich
(lean-b statement hygiene follow-up to lean-98690d5a4310)

Every landed BAL statement (`W_lower`, `W_upper`, `W_two_sided`,
`inv_W_bounds`) is conditional on a supplied least `o` with
`2^H < 3^o`. Consumers should not have to re-prove that such an
`o` exists. This file records it, importing landed files only:

(a) `exists_least_o`: for every `H` there is a least `o` with
    `2^H < 3^o` (witness `o = H + 1` for existence, then
    well-ordering).
(b) `exists_W_pos`: for every `H ≥ 1` there is a least such `o`
    with `0 < W H o` (via landed `W_pos`).
(c) `exists_W_sandwich`: the `W_two_sided` constants work with
    an existentially supplied least `o` for each `H ≥ 1`.

Not claimed: sharp constants, cycle-lemma factor `H` removed,
S cover / StepOnS, pointwise Q(B), callbacks, ChartAsk.
-/

namespace CollatzConjecture.BALLeastO

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors
  CollatzConjecture.BALSurvivorBound CollatzConjecture.BALTwoSided

/-- (a) A least `o` with `2^H < 3^o` exists for every `H`. -/
theorem exists_least_o (H : ℕ) :
    ∃ o : ℕ, 2 ^ H < 3 ^ o ∧ ∀ m < o, ¬ 2 ^ H < 3 ^ m := by
  have hex : ∃ o : ℕ, 2 ^ H < 3 ^ o := by
    refine ⟨H + 1, ?_⟩
    calc 2 ^ H ≤ 3 ^ H := Nat.pow_le_pow_left (by norm_num) H
      _ < 3 ^ (H + 1) := by
          rw [pow_succ]
          have hpos : 0 < 3 ^ H := pow_pos (by norm_num) H
          omega
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun m hm => Nat.find_min hex hm⟩

/-- (b) Unconditional survivor positivity: some least `o` has
`0 < W H o`, for every `H ≥ 1`. -/
theorem exists_W_pos {H : ℕ} (hH : H ≥ 1) :
    ∃ o : ℕ, 2 ^ H < 3 ^ o ∧ (∀ m < o, ¬ 2 ^ H < 3 ^ m) ∧
      0 < W H o := by
  obtain ⟨o, hlt, hmin⟩ := exists_least_o H
  exact ⟨o, hlt, hmin, W_pos hH hlt hmin⟩

/-- (c) The two-sided sandwich with the least `o` supplied
existentially, for every `H ≥ 1`. -/
theorem exists_W_sandwich :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, H ≥ 1 →
      ∃ o : ℕ, 2 ^ H < 3 ^ o ∧ (∀ m < o, ¬ 2 ^ H < 3 ^ m) ∧
        c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
            (H * Real.sqrt H) ≤ (W H o : ℝ) ∧
        (W H o : ℝ) ≤ C * (2 : ℝ) ^
            (Real.binEntropy pLog / Real.log 2 * H) / Real.sqrt H := by
  obtain ⟨c, C, hc0, hC0, h⟩ := W_two_sided
  refine ⟨c, C, hc0, hC0, fun H hH => ?_⟩
  obtain ⟨o, hlt, hmin⟩ := exists_least_o H
  exact ⟨o, hlt, hmin, h H hH o hlt hmin⟩

#print axioms exists_least_o
#print axioms exists_W_pos
#print axioms exists_W_sandwich

end CollatzConjecture.BALLeastO
