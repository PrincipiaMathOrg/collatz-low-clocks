import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # The (2;2,4) v arm: the 38-interval pays lines `n ≤ h - 7`

Setting of note n-c423fa2f66 §1: `27 u + 1 = 2^(h+2) m`, `7 ≤ h`, the comparison base is
`B = 4 u` and the v arm is `v = 3·2^h·m - 1`. Line `n` is `3^n m - 1`.

* `interval_fee`: `38 (2^n m - 1) < 4 u` for `n ≤ h - 7`.
* `iterate_line`: `shortcutStep^[n] (2^n m - 1) = 3^n m - 1`.
* `iterate_v`: `shortcutStep^[h] (3·2^h·m - 1) = 3^(h+1) m - 1`.
* `line_iff_one`: for shortcut-invariant `P` with the 38-interval at `4 u`, line `n` agrees with
  `1` when `n ≤ h - 7` and `2 ≤ 3^n m` (the side condition excludes only `n = 0, m = 1`,
  where line `0` is the number `0`; `side_condition_needed` shows it cannot be dropped).
* `v_iff_one_of_link`: a link from line `h + 1` to one such line gives `P v ↔ P 1`. -/

namespace CollatzConjecture.TwoTwoFourVArmInterval
open Function

theorem interval_fee {h m u n : ℕ} (hu : 27 * u + 1 = 2 ^ (h + 2) * m) (h7 : 7 ≤ h)
    (hn : n ≤ h - 7) : 38 * (2 ^ n * m - 1) < 4 * u := by
  obtain ⟨k, rfl⟩ : ∃ k, h = n + 7 + k := ⟨h - 7 - n, by omega⟩
  have e : 2 ^ (n + 7 + k + 2) * m = 512 * (2 ^ k * (2 ^ n * m)) := by ring
  have le : 2 ^ n * m ≤ 2 ^ k * (2 ^ n * m) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem step_odd (A : ℕ) (hA : 0 < A) : shortcutStep (2 * A - 1) = 3 * A - 1 := by
  have ht : ¬ (2 * A - 1) % 2 = 0 := by omega
  simp only [shortcutStep, Nat.even_iff, if_neg ht]
  omega

theorem iterate_line (n m : ℕ) : shortcutStep^[n] (2 ^ n * m - 1) = 3 ^ n * m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, Nat.zero_sub]
    exact iterate_fixed (by decide) n
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have e1 : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
    have e2 : 3 * (2 ^ n * m) = 2 ^ n * (3 * m) := by ring
    rw [iterate_succ_apply, e1, step_odd _ (by positivity), e2, ih _ (by omega)]
    ring_nf

theorem iterate_v (h m : ℕ) :
    shortcutStep^[h] (3 * 2 ^ h * m - 1) = 3 ^ (h + 1) * m - 1 := by
  have e1 : 3 * 2 ^ h * m = 2 ^ h * (3 * m) := by ring
  have e2 : 3 ^ (h + 1) * m = 3 ^ h * (3 * m) := by ring
  rw [e1, e2, iterate_line]

theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem line_iff_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h m u : ℕ} (hu : 27 * u + 1 = 2 ^ (h + 2) * m) (h7 : 7 ≤ h)
    (hint : ∀ n, 0 < n → 38 * n < 4 * u → (P n ↔ P 1))
    {n : ℕ} (hn : n ≤ h - 7) (hside : 2 ≤ 3 ^ n * m) : P (3 ^ n * m - 1) ↔ P 1 := by
  have h2 : 2 ≤ 2 ^ n * m := by
    rcases Nat.eq_zero_or_pos n with rfl | pn
    · simpa using hside
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hside)
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    nlinarith
  rw [← iterate_line, ← label_iterate hp]
  exact hint _ (by omega) (interval_fee hu h7 hn)

theorem v_iff_line {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h m : ℕ) :
    P (3 * 2 ^ h * m - 1) ↔ P (3 ^ (h + 1) * m - 1) := by
  rw [← iterate_v, ← label_iterate hp]

theorem v_iff_one_of_link {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h m u : ℕ} (hu : 27 * u + 1 = 2 ^ (h + 2) * m) (h7 : 7 ≤ h)
    (hint : ∀ n, 0 < n → 38 * n < 4 * u → (P n ↔ P 1))
    {n : ℕ} (hn : n ≤ h - 7) (hside : 2 ≤ 3 ^ n * m)
    (link : P (3 ^ (h + 1) * m - 1) ↔ P (3 ^ n * m - 1)) : P (3 * 2 ^ h * m - 1) ↔ P 1 :=
  (v_iff_line hp h m).trans (link.trans (line_iff_one hp hu h7 hint hn hside))

/-- The side condition of `line_iff_one` cannot be dropped: at `h = 16, m = 1, u = 9709`
(`27 u + 1 = 2^18`) the predicate `x ≠ 0` is shortcut-invariant and meets the interval
hypothesis, but line `0` is `0`. -/
theorem side_condition_needed :
    ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧
      27 * 9709 + 1 = 2 ^ (16 + 2) * 1 ∧
      (∀ n, 0 < n → 38 * n < 4 * 9709 → (P n ↔ P 1)) ∧ ¬ (P (3 ^ 0 * 1 - 1) ↔ P 1) := by
  refine ⟨fun x => x ≠ 0, fun n => ?_, by norm_num, fun n hn _ => by simp; omega, by simp⟩
  by_cases he : n % 2 = 0
  · simp only [shortcutStep, Nat.even_iff, if_pos he]; omega
  · simp only [shortcutStep, Nat.even_iff, if_neg he]; omega

end CollatzConjecture.TwoTwoFourVArmInterval

#print axioms CollatzConjecture.TwoTwoFourVArmInterval.interval_fee
#print axioms CollatzConjecture.TwoTwoFourVArmInterval.iterate_line
#print axioms CollatzConjecture.TwoTwoFourVArmInterval.iterate_v
#print axioms CollatzConjecture.TwoTwoFourVArmInterval.line_iff_one
#print axioms CollatzConjecture.TwoTwoFourVArmInterval.v_iff_one_of_link
#print axioms CollatzConjecture.TwoTwoFourVArmInterval.side_condition_needed
