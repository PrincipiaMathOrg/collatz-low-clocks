import Mathlib
import Collatz.Community.Ledger.CycleWordShortExclusion

/-! # The division count of a nontrivial integral cycle word is forced

With `m = 2^27 + 1`, `(1 + 1/(3m))^l ≤ exp(l/(3m)) < exp(log 2) = 2` for `l ≤ 2^28` (`pow_lt`).
So the window `3^l < 2^s`, `2^s m^l ≤ (3m+1)^l` of `CycleWordShortExclusion.window` gives
`3^l < 2^s < 2 · 3^l` (`sum_lt`): `s` is the least exponent with `3^l < 2^s`.
`integralCycleWordExclusion_of_forced` adds this to the reduction. -/

namespace CollatzConjecture.CycleWordSumForced

open CollatzConjecture

theorem pow_lt {l : ℕ} (hl : l ≤ 268435456) :
    (3 * 134217729 + 1) ^ l < 2 * 3 ^ l * 134217729 ^ l := by
  have key : ((3 * 134217729 + 1 : ℕ) : ℝ) ^ l < 2 * (3 : ℝ) ^ l * (134217729 : ℝ) ^ l := by
    have h1 : ((3 * 134217729 + 1 : ℕ) : ℝ) =
        (3 : ℝ) * 134217729 * (1 + 1 / (3 * 134217729)) := by
      push_cast
      norm_num
    rw [h1, mul_pow, mul_pow]
    have hl' : (l : ℝ) ≤ 268435456 := by exact_mod_cast hl
    have h2 : (1 + 1 / (3 * 134217729 : ℝ)) ^ l < 2 := by
      calc (1 + 1 / (3 * 134217729 : ℝ)) ^ l ≤ (Real.exp (1 / (3 * 134217729))) ^ l :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / (3 * 134217729 : ℝ))]) l
        _ = Real.exp (l * (1 / (3 * 134217729))) := (Real.exp_nat_mul _ l).symm
        _ < Real.exp (Real.log 2) := by
          apply Real.exp_lt_exp.2
          have := Real.log_two_gt_d9
          nlinarith
        _ = 2 := Real.exp_log (by norm_num)
    have hp : (0 : ℝ) < (3 : ℝ) ^ l * 134217729 ^ l := by positivity
    calc (3 : ℝ) ^ l * 134217729 ^ l * (1 + 1 / (3 * 134217729)) ^ l
        < (3 : ℝ) ^ l * 134217729 ^ l * 2 := mul_lt_mul_of_pos_left h2 hp
      _ = 2 * 3 ^ l * 134217729 ^ l := by ring
  exact_mod_cast key

theorem sum_lt {w : List ℕ} (hl : w.length ≤ 268435456) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    2 ^ w.sum < 2 * 3 ^ w.length := by
  have hwin := CycleWordShortExclusion.window ha hd hi hroot
  have h : 2 ^ w.sum * 134217729 ^ w.length < 2 * 3 ^ w.length * 134217729 ^ w.length :=
    lt_of_le_of_lt hwin (pow_lt hl)
  exact Nat.lt_of_mul_lt_mul_right h

/-- `IntegralCycleWordExclusion` reduces to words with at least `15601` odd steps whose
division count is forced: `3^length < 2^sum < 2 · 3^length` when `length ≤ 2^28`. -/
theorem integralCycleWordExclusion_of_forced
    (hlong : ∀ w : List ℕ, 15601 ≤ w.length → 24727 ≤ w.sum → (∀ a ∈ w, 0 < a) →
      3 ^ w.length < 2 ^ w.sum → (w.length ≤ 268435456 → 2 ^ w.sum < 2 * 3 ^ w.length) →
      2 ^ w.sum * 134217729 ^ w.length ≤ (3 * 134217729 + 1) ^ w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion :=
  CycleWordShortExclusion.integralCycleWordExclusion_of_window
    fun w hl hs ha h3 hwin hd hi => by
      by_contra hroot
      exact hroot (hlong w hl hs ha h3 (fun h => sum_lt h ha hd hi hroot) hwin hd hi)

end CollatzConjecture.CycleWordSumForced
