import Mathlib
import Collatz.Community.Ledger.BALLeastORatio

/-!
# BAL least-`o`: monotonicity/step and combined sandwich+reciprocal
(lean-b statement hygiene follow-up to lean-46ce6aa47fa3)

Restart/block assembly compares the BAL least `o` at successive
`H`, and cites the sandwich and reciprocal bounds together.
`exists_W_sandwich` and `exists_inv_W_bounds` each supply their own
`o` and constants; combining them needs `least_o_unique` and a
min/max choice of constants. This file records:

(a) `least_o_mono`: `H ≤ H'` implies least `o ≤ o'`.
(b) `least_o_step`: least `o` at `H+1` satisfies `o ≤ o' ≤ o+1`.
(c) `exists_W_sandwich_and_inv`: one pair of constants and, per
    `H ≥ 1`, one least `o` carrying both the two-sided sandwich
    and the reciprocal `1 / W H o` bounds.

Importing landed files only, no new analytic input. Not claimed:
sharp constants, cycle-lemma factor `H` removed, S cover / StepOnS,
pointwise Q(B), callbacks, ChartAsk.
-/

namespace CollatzConjecture.BALLeastOStep

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors
  CollatzConjecture.BALLeastO CollatzConjecture.BALLeastORatio

/-- (a) Least `o` is monotone in `H`. -/
theorem least_o_mono {H H' o o' : ℕ} (hHH : H ≤ H')
    (hm : ∀ m < o, ¬ 2 ^ H < 3 ^ m)
    (h' : 2 ^ H' < 3 ^ o') :
    o ≤ o' := by
  by_contra hcon
  push Not at hcon
  apply hm o' hcon
  calc 2 ^ H ≤ 2 ^ H' := Nat.pow_le_pow_right (by norm_num) hHH
    _ < 3 ^ o' := h'

/-- (b) Least `o` grows by at most one when `H` grows by one. -/
theorem least_o_step {H o o' : ℕ}
    (h : 2 ^ H < 3 ^ o) (hm : ∀ m < o, ¬ 2 ^ H < 3 ^ m)
    (h' : 2 ^ (H + 1) < 3 ^ o')
    (hm' : ∀ m < o', ¬ 2 ^ (H + 1) < 3 ^ m) :
    o ≤ o' ∧ o' ≤ o + 1 := by
  constructor
  · exact least_o_mono (by omega) hm h'
  · by_contra hcon
    push Not at hcon
    apply hm' (o + 1) hcon
    rw [pow_succ, pow_succ]
    have hpos : 0 < 3 ^ o := pow_pos (by norm_num) o
    nlinarith [h, hpos]

/-- (c) Sandwich and reciprocal bounds with one pair of constants
and one least `o` per `H ≥ 1`. -/
theorem exists_W_sandwich_and_inv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, H ≥ 1 →
      ∃ o : ℕ, 2 ^ H < 3 ^ o ∧ (∀ m < o, ¬ 2 ^ H < 3 ^ m) ∧
        c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
            (H * Real.sqrt H) ≤ (W H o : ℝ) ∧
        (W H o : ℝ) ≤ C * (2 : ℝ) ^
            (Real.binEntropy pLog / Real.log 2 * H) / Real.sqrt H ∧
        Real.sqrt H / (C * (2 : ℝ) ^
              (Real.binEntropy pLog / Real.log 2 * H)) ≤
            1 / (W H o : ℝ) ∧
        1 / (W H o : ℝ) ≤ (H * Real.sqrt H) /
            (c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hs⟩ := exists_W_sandwich
  obtain ⟨c₂, C₂, hc₂, hC₂, hi⟩ := exists_inv_W_bounds
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂,
    lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), fun H hH => ?_⟩
  obtain ⟨o, hlt, hmin, hlo, hhi⟩ := hs H hH
  obtain ⟨o', hlt', hmin', hilo, hihi⟩ := hi H hH
  have hoo : o = o' := least_o_unique hlt hmin hlt' hmin'
  subst hoo
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsqrt : (0 : ℝ) < Real.sqrt H := Real.sqrt_pos.mpr hHpos
  have hpow : (0 : ℝ) <
      (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) := by positivity
  refine ⟨o, hlt, hmin, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hlo
    gcongr
    exact min_le_left c₁ c₂
  · refine le_trans hhi ?_
    gcongr
    exact le_max_left C₁ C₂
  · refine le_trans ?_ hilo
    gcongr
    exact le_max_right C₁ C₂
  · refine le_trans hihi ?_
    gcongr
    exact min_le_right c₁ c₂

#print axioms least_o_mono
#print axioms least_o_step
#print axioms exists_W_sandwich_and_inv

end CollatzConjecture.BALLeastOStep
