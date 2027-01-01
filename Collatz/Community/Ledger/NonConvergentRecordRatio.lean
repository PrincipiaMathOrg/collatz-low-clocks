import Mathlib
import Collatz.Community.Ledger.OpenStepsAboveTenMillion
import Collatz.Community.Ledger.CycleProductBound

/-! # Odd-step ratio at the records of a non-convergent orbit

`seg_le`: along a shortcut orbit whose points are all `≥ m`, after `k` steps with `e` odd steps,
`2^k · T^k n · m^e ≤ (3m+1)^e · n` (telescoping `CycleProductBound.prod_le`).

For a non-convergent `n` every shortcut point exceeds `10^7` (`shortcut_gt`), so at every record
time (`n < T^k n`) the odd-step count satisfies `2^k · 10000001^e < 30000004^e` (`record_ratio`):
the orbit can only climb above its start when `e / k > log 2 / log (3 + 1/10000001)`. -/

namespace CollatzConjecture.NonConvergentRecordRatio


open CollatzConjecture Finset

theorem seg_le {n m : ℕ} (hn : 0 < n) (hm : ∀ i, m ≤ shortcutStep^[i] n) (k : ℕ) :
    2 ^ k * shortcutStep^[k] n * m ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) ≤
      (3 * m + 1) ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) * n := by
  have h := CycleProductBound.prod_le n m hm k
  have hP : 0 < ∏ i ∈ range k, shortcutStep^[i] n :=
    prod_pos fun i _ => CycleOddFraction.iterate_pos hn i
  have htel : (∏ i ∈ range k, shortcutStep^[i + 1] n) * n =
      (∏ i ∈ range k, shortcutStep^[i] n) * shortcutStep^[k] n := by
    have h1 := prod_range_succ (fun i => shortcutStep^[i] n) k
    have h2 := prod_range_succ' (fun i => shortcutStep^[i] n) k
    simp only [Function.iterate_zero, id] at h2
    rw [← h1, h2]
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at h ⊢
  have h' := Nat.mul_le_mul_right n h
  have e1 : 2 ^ k * (∏ i ∈ range k, shortcutStep^[i + 1] n) * m ^ e * n =
      (2 ^ k * shortcutStep^[k] n * m ^ e) * ∏ i ∈ range k, shortcutStep^[i] n := by
    calc _ = 2 ^ k * m ^ e * ((∏ i ∈ range k, shortcutStep^[i + 1] n) * n) := by ring
      _ = _ := by rw [htel]; ring
  have e2 : (3 * m + 1) ^ e * (∏ i ∈ range k, shortcutStep^[i] n) * n =
      ((3 * m + 1) ^ e * n) * ∏ i ∈ range k, shortcutStep^[i] n := by ring
  rw [e1, e2] at h'
  exact Nat.le_of_mul_le_mul_right h' hP

theorem shortcut_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    10000000 < shortcutStep^[i] n := by
  obtain ⟨j, hj⟩ := NoShortCollatzCycle.shortcut_in_orbit n i
  rw [hj]
  exact OpenStepsAboveTenMillion.collatz_gt hn hbad j

theorem record_ratio {n k : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n)
    (hrec : n < shortcutStep^[k] n) :
    2 ^ k * 10000001 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) <
      30000004 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  have h := seg_le (m := 10000001) hn (fun i => shortcut_gt hn hbad i) k
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at h ⊢
  have hpos : 0 < (3 * 10000001 + 1) ^ e := by positivity
  have h2 : (3 * 10000001 + 1) ^ e * n < (3 * 10000001 + 1) ^ e * shortcutStep^[k] n :=
    Nat.mul_lt_mul_of_pos_left hrec hpos
  have h3 : 2 ^ k * 10000001 ^ e * shortcutStep^[k] n <
      30000004 ^ e * shortcutStep^[k] n := by
    calc 2 ^ k * 10000001 ^ e * shortcutStep^[k] n
        = 2 ^ k * shortcutStep^[k] n * 10000001 ^ e := by ring
      _ ≤ (3 * 10000001 + 1) ^ e * n := h
      _ < (3 * 10000001 + 1) ^ e * shortcutStep^[k] n := h2
      _ = 30000004 ^ e * shortcutStep^[k] n := by norm_num
  exact Nat.lt_of_mul_lt_mul_right h3

end CollatzConjecture.NonConvergentRecordRatio
