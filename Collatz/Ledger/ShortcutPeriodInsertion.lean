import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.OddMergerObstruction

/-! # Backward period insertion at a ternary checkpoint -/

namespace CollatzConjecture

open Function

/-- If the displacement from a signed period has enough ternary precision,
one can insert the period before a checkpoint and replay the earlier prefix
from a smaller positive start. -/
theorem shortcut_smallerStart_of_period_insertion {a L p g c : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hsize : c < 2 ^ p) (hg : 2 ^ p < g)
    (hperiod : ∀ u : ℕ, 0 < u → shortcutStep^[p] (2 ^ p * u - c) = g * u - c)
    (hreserve : g * shortcutSlope L a ∣ shortcutStep^[L] a + c) :
    ∃ b, 0 < b ∧ b < a ∧ shortcutStep^[L + p] b = shortcutStep^[L] a := by
  let x := shortcutStep^[L] a
  let D := shortcutSlope L a
  obtain ⟨w, hw⟩ := hreserve
  change x + c = g * D * w at hw
  have hwpos : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega, mul_zero] at hw
    omega
  let u := D * w
  let d := (g - 2 ^ p) * w
  have hu : 0 < u := Nat.mul_pos (shortcutSlope_pos L a) hwpos
  have hd : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hg) hwpos
  have hpos : c < 2 ^ p * u := hsize.trans_le (by
    simpa using Nat.mul_le_mul_left (2 ^ p) (show 1 ≤ u by omega))
  have hsplit : x + c = 2 ^ p * u + D * d := by
    calc
      x + c = g * D * w := hw
      _ = ((g - 2 ^ p) + 2 ^ p) * u := by
        rw [Nat.sub_add_cancel hg.le]
        dsimp [u]
        ring
      _ = 2 ^ p * u + D * d := by dsimp [d, u]; ring
  have hdiff : x - D * d = 2 ^ p * u - c := by omega
  have hle : D * d ≤ x := by omega
  obtain ⟨_, hhit⟩ := shortcutIterate_sub_pow_block L a d hle
  let b := a - 2 ^ L * d
  change shortcutStep^[L] b = x - D * d at hhit
  rw [hdiff] at hhit
  have hb : 0 < b := by
    by_contra! h
    have hzero (j : ℕ) : shortcutStep^[j] 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply, show shortcutStep 0 = 0 by decide, ih]
    rw [show b = 0 by omega, hzero L] at hhit
    omega
  refine ⟨b, hb, Nat.sub_lt ha (by positivity), ?_⟩
  rw [Nat.add_comm L p, iterate_add_apply, hhit, hperiod u hu]
  change g * u - c = x
  rw [show g * u = g * D * w by dsimp [u]; ring]
  omega

/-- After any actual prefix with `K` odd inputs, a checkpoint congruent
to minus seventeen modulo `3^(K+7)` supplies a smaller positive origin. -/
theorem meetsSmaller_of_minusSeventeen_checkpoint {a L : ℕ}
    (ha : 0 < a) (hreserve : 3 ^ (shortcutOddCount L a + 7) ∣ shortcutStep^[L] a + 17) :
    MeetsSmaller a := by
  have hperiod (u : ℕ) (hu : 0 < u) :
      shortcutStep^[11] (2 ^ 11 * u - 17) = 2187 * u - 17 := by
    simpa using shortcutIterate_minusSeventeenBlocks 1 u hu
  have hdiv : 2187 * shortcutSlope L a ∣ shortcutStep^[L] a + 17 := by
    rw [shortcutSlope_eq_three_pow, Nat.mul_comm 2187, ← show (3 : ℕ) ^ 7 = 2187 by decide,
      ← pow_add]
    exact hreserve
  obtain ⟨b, hb, hba, hhit⟩ := shortcut_smallerStart_of_period_insertion
    ha (by decide) (by decide) (by decide) hperiod hdiv
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate L a
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (L + 11) b
  exact ⟨b, i, j, hb, hba, hi.trans (hhit.symm.trans hj.symm)⟩

#print axioms shortcut_smallerStart_of_period_insertion
#print axioms meetsSmaller_of_minusSeventeen_checkpoint

end CollatzConjecture
