import Mathlib
import Collatz.Community.Ledger.BALLeastO

/-!
# BAL least-`o`: uniqueness, ratio bounds, unconditional reciprocal
(lean-b statement hygiene follow-up to lean-9aafd3919329)

`BALLeastO.exists_W_sandwich` made the two-sided sandwich
unconditional per `H ≥ 1`, but `BALTwoSided.inv_W_bounds` is still
conditional on a supplied least `o`, and no landed statement records
that the least `o` is unique or how tight `2^H < 3^o` is. Consumers
using `1 / W H o` as a BAL denominator, and slope/phase arguments
comparing `3^o` with `2^H`, need exactly:

(a) `least_o_unique`: two least `o` for the same `H` are equal.
(b) `least_o_pos`: for `H ≥ 1` the least `o` is positive.
(c) `three_pow_le_three_mul`: `3^o ≤ 3 * 2^H` (minimality at `o-1`).
(d) `least_o_ratio`: `1 < (3:ℝ)^o / 2^H ≤ 3`.
(e) `least_o_le`: `o ≤ H + 1`.
(f) `exists_inv_W_bounds`: the `inv_W_bounds` constants work with
    the least `o` supplied existentially for each `H ≥ 1`.

Importing landed files only, no new analytic input. Not claimed:
sharp constants, cycle-lemma factor `H` removed, S cover / StepOnS,
pointwise Q(B), callbacks, ChartAsk.
-/

namespace CollatzConjecture.BALLeastORatio

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors
  CollatzConjecture.BALTwoSided CollatzConjecture.BALLeastO

/-- (a) The least `o` with `2^H < 3^o` is unique. -/
theorem least_o_unique {H o₁ o₂ : ℕ}
    (h₁ : 2 ^ H < 3 ^ o₁) (hm₁ : ∀ m < o₁, ¬ 2 ^ H < 3 ^ m)
    (h₂ : 2 ^ H < 3 ^ o₂) (hm₂ : ∀ m < o₂, ¬ 2 ^ H < 3 ^ m) :
    o₁ = o₂ := by
  rcases lt_trichotomy o₁ o₂ with h | h | h
  · exact absurd h₁ (hm₂ o₁ h)
  · exact h
  · exact absurd h₂ (hm₁ o₂ h)

/-- (b) For `H ≥ 1` the least `o` is positive. -/
theorem least_o_pos {H o : ℕ} (hH : H ≥ 1) (h : 2 ^ H < 3 ^ o) :
    0 < o := by
  rcases Nat.eq_zero_or_pos o with rfl | hpos
  · simp at h
  · exact hpos

/-- (c) Minimality gives `3^o ≤ 3 * 2^H`. -/
theorem three_pow_le_three_mul {H o : ℕ}
    (h : 2 ^ H < 3 ^ o) (hm : ∀ m < o, ¬ 2 ^ H < 3 ^ m) :
    3 ^ o ≤ 3 * 2 ^ H := by
  rcases Nat.eq_zero_or_pos o with rfl | hpos
  · simp
    have : 0 < 2 ^ H := pow_pos (by norm_num) H
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, o = k + 1 := ⟨o - 1, by omega⟩
    have hk : 3 ^ k ≤ 2 ^ H := by
      have := hm k (by omega)
      omega
    calc 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      _ ≤ 3 * 2 ^ H := by omega

/-- (d) Ratio form: `1 < 3^o / 2^H ≤ 3` over ℝ. -/
theorem least_o_ratio {H o : ℕ}
    (h : 2 ^ H < 3 ^ o) (hm : ∀ m < o, ¬ 2 ^ H < 3 ^ m) :
    1 < (3 : ℝ) ^ o / (2 : ℝ) ^ H ∧
      (3 : ℝ) ^ o / (2 : ℝ) ^ H ≤ 3 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ H := by positivity
  have hlt : (2 : ℝ) ^ H < (3 : ℝ) ^ o := by exact_mod_cast h
  have hle : (3 : ℝ) ^ o ≤ 3 * (2 : ℝ) ^ H := by
    have hnat := three_pow_le_three_mul h hm
    have hcast : ((3 ^ o : ℕ) : ℝ) ≤ ((3 * 2 ^ H : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  constructor
  · rw [one_lt_div hpos]
    exact hlt
  · rw [div_le_iff₀ hpos]
    exact hle

/-- (e) The least `o` satisfies `o ≤ H + 1`. -/
theorem least_o_le {H o : ℕ}
    (hm : ∀ m < o, ¬ 2 ^ H < 3 ^ m) :
    o ≤ H + 1 := by
  by_contra hcon
  have hlt : H + 1 < o := by omega
  apply hm (H + 1) hlt
  calc 2 ^ H ≤ 3 ^ H := Nat.pow_le_pow_left (by norm_num) H
    _ < 3 ^ (H + 1) := by
        rw [pow_succ]
        have hpos : 0 < 3 ^ H := pow_pos (by norm_num) H
        omega

/-- (f) Reciprocal bounds with the least `o` supplied
existentially, for every `H ≥ 1`. -/
theorem exists_inv_W_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, H ≥ 1 →
      ∃ o : ℕ, 2 ^ H < 3 ^ o ∧ (∀ m < o, ¬ 2 ^ H < 3 ^ m) ∧
        Real.sqrt H / (C * (2 : ℝ) ^
              (Real.binEntropy pLog / Real.log 2 * H)) ≤
            1 / (W H o : ℝ) ∧
        1 / (W H o : ℝ) ≤ (H * Real.sqrt H) /
            (c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H)) := by
  obtain ⟨c, C, hc0, hC0, h⟩ := inv_W_bounds
  refine ⟨c, C, hc0, hC0, fun H hH => ?_⟩
  obtain ⟨o, hlt, hmin⟩ := exists_least_o H
  exact ⟨o, hlt, hmin, h H hH o hlt hmin⟩

#print axioms least_o_unique
#print axioms least_o_pos
#print axioms three_pow_le_three_mul
#print axioms least_o_ratio
#print axioms least_o_le
#print axioms exists_inv_W_bounds

end CollatzConjecture.BALLeastORatio
