import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The exact clock between the Collatz map and the shortcut map

One shortcut step is one Collatz step at an even number and two Collatz steps at an odd number.
So after `k` shortcut steps exactly `k + shortcutOddCount k n` Collatz steps have passed:

  `collatzStep^[k + shortcutOddCount k n] n = shortcutStep^[k] n`   (`collatzIterate_clock`).

The ledger had this only as an existence statement (`exists_collatzIterate_eq_shortcutIterate`).
The file also describes every Collatz time (`exists_clock`): time `i` is either a clock time
`k + shortcutOddCount k n`, with value `shortcutStep^[k] n`, or one more than a clock time at an
odd `shortcutStep^[k] n`, with value `3 * shortcutStep^[k] n + 1`. Consequences: first passage
times transfer through the clock (`first_hit_of_downward`), so the first Collatz time at `1` is
the clock of the first shortcut time at `1` (`collatz_first_hit`) and likewise for the first
time below a bound, in particular the stopping time (`collatz_first_below`); and a
bound `B` on the shortcut orbit bounds the Collatz orbit by `3 * B + 1`
(`collatzIterate_le_of_shortcut_bound`).
-/

open Function

namespace CollatzConjecture.CollatzShortcutClock

/-- At an even number the Collatz step is the shortcut step. -/
theorem collatzStep_of_mod_two_eq_zero {x : ℕ} (h : x % 2 = 0) :
    collatzStep x = shortcutStep x := by
  have e : collatzStep x = x / 2 := by
    unfold collatzStep
    exact if_pos (Nat.even_iff.mpr h)
  rw [e, shortcutStep_of_mod_two_eq_zero h]

/-- At an odd number the Collatz step is `3 * x + 1`. -/
theorem collatzStep_of_mod_two_eq_one {x : ℕ} (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  have hodd : ¬Even x := by
    rw [Nat.even_iff]
    omega
  unfold collatzStep
  exact if_neg hodd

/-- At an odd number two Collatz steps are one shortcut step. -/
theorem collatzStep_collatzStep_of_mod_two_eq_one {x : ℕ} (h : x % 2 = 1) :
    collatzStep (collatzStep x) = shortcutStep x := by
  have h2 : (3 * x + 1) % 2 = 0 := by omega
  rw [collatzStep_of_mod_two_eq_one h, collatzStep_of_mod_two_eq_zero h2,
    shortcutStep_of_mod_two_eq_zero h2, shortcutStep_of_mod_two_eq_one h]

/-- **The exact clock**: `k` shortcut steps are `k + shortcutOddCount k n` Collatz steps. -/
theorem collatzIterate_clock (k n : ℕ) :
    collatzStep^[k + shortcutOddCount k n] n = shortcutStep^[k] n := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [shortcutOddCount_succ_last k n, iterate_succ_apply' shortcutStep k n]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] n) with h | h
    · have e : k + 1 + (shortcutOddCount k n + shortcutStep^[k] n % 2) =
          1 + (k + shortcutOddCount k n) := by omega
      rw [e, iterate_add_apply collatzStep 1 (k + shortcutOddCount k n) n, ih, iterate_one]
      exact collatzStep_of_mod_two_eq_zero h
    · have e : k + 1 + (shortcutOddCount k n + shortcutStep^[k] n % 2) =
          2 + (k + shortcutOddCount k n) := by omega
      rw [e, iterate_add_apply collatzStep 2 (k + shortcutOddCount k n) n, ih]
      exact collatzStep_collatzStep_of_mod_two_eq_one h

/-- The clock is monotone. -/
theorem clock_mono {j k : ℕ} (h : j ≤ k) (n : ℕ) :
    j + shortcutOddCount j n ≤ k + shortcutOddCount k n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := shortcutOddCount_iterate_add j d n
  omega

/-- The clock runs at most twice as fast as the shortcut map. -/
theorem clock_le_two_mul (k n : ℕ) : k + shortcutOddCount k n ≤ 2 * k := by
  have h := shortcutOddCount_le k n
  omega

/-- Every Collatz time is a clock time, with a shortcut value, or one more than a clock time at an
odd shortcut value `x`, with value `3 * x + 1`. -/
theorem exists_clock (n i : ℕ) : ∃ k : ℕ,
    (i = k + shortcutOddCount k n ∧ collatzStep^[i] n = shortcutStep^[k] n) ∨
    (i = k + shortcutOddCount k n + 1 ∧ shortcutStep^[k] n % 2 = 1 ∧
      collatzStep^[i] n = 3 * shortcutStep^[k] n + 1) := by
  induction i with
  | zero => exact ⟨0, Or.inl ⟨by simp [shortcutOddCount], rfl⟩⟩
  | succ i ih =>
    obtain ⟨k, h | h⟩ := ih
    · obtain ⟨hi, hv⟩ := h
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] n) with hp | hp
      · refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
        · have e := shortcutOddCount_succ_last k n
          omega
        · rw [iterate_succ_apply' collatzStep i n, hv, iterate_succ_apply' shortcutStep k n]
          exact collatzStep_of_mod_two_eq_zero hp
      · refine ⟨k, Or.inr ⟨by omega, hp, ?_⟩⟩
        rw [iterate_succ_apply' collatzStep i n, hv]
        exact collatzStep_of_mod_two_eq_one hp
    · obtain ⟨hi, hp, hv⟩ := h
      refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
      · have e := shortcutOddCount_succ_last k n
        omega
      · rw [iterate_succ_apply' collatzStep i n, hv, iterate_succ_apply' shortcutStep k n]
        have e := collatzStep_collatzStep_of_mod_two_eq_one hp
        rw [collatzStep_of_mod_two_eq_one hp] at e
        exact e

/-- **First passage.** If a property passes from `3 * x + 1` down to odd `x`, the first Collatz
time with the property is the clock of the first shortcut time with it. -/
theorem first_hit_of_downward {P : ℕ → Prop} (hP : ∀ x, x % 2 = 1 → P (3 * x + 1) → P x)
    {n k : ℕ} (hk : P (shortcutStep^[k] n)) (hmin : ∀ j < k, ¬P (shortcutStep^[j] n)) :
    P (collatzStep^[k + shortcutOddCount k n] n) ∧
      ∀ i < k + shortcutOddCount k n, ¬P (collatzStep^[i] n) := by
  refine ⟨?_, fun i hi h1 => ?_⟩
  · rw [collatzIterate_clock k n]
    exact hk
  · obtain ⟨k', h | h⟩ := exists_clock n i
    · obtain ⟨hi', hv⟩ := h
      rw [hv] at h1
      have hk' : k ≤ k' := by
        by_contra hcon
        exact hmin k' (by omega) h1
      have hm := clock_mono hk' n
      omega
    · obtain ⟨hi', hp, hv⟩ := h
      rw [hv] at h1
      have hk' : k ≤ k' := by
        by_contra hcon
        exact hmin k' (by omega) (hP _ hp h1)
      have hm := clock_mono hk' n
      omega

/-- The first Collatz time at `1` is the clock of the first shortcut time at `1`. -/
theorem collatz_first_hit {n k : ℕ} (hk : shortcutStep^[k] n = 1)
    (hmin : ∀ j < k, shortcutStep^[j] n ≠ 1) :
    collatzStep^[k + shortcutOddCount k n] n = 1 ∧
      ∀ i < k + shortcutOddCount k n, collatzStep^[i] n ≠ 1 :=
  first_hit_of_downward (P := fun x => x = 1)
    (fun x hx h => by
      have h' : 3 * x + 1 = 1 := h
      exfalso
      omega) hk hmin

/-- The first Collatz time below `B` is the clock of the first shortcut time below `B`. With
`B = n` this is the stopping time: the Collatz stopping time is the shortcut stopping time plus
the number of odd steps before it. -/
theorem collatz_first_below {n k B : ℕ} (hk : shortcutStep^[k] n < B)
    (hmin : ∀ j < k, B ≤ shortcutStep^[j] n) :
    collatzStep^[k + shortcutOddCount k n] n < B ∧
      ∀ i < k + shortcutOddCount k n, B ≤ collatzStep^[i] n := by
  have h := first_hit_of_downward (P := fun x => x < B)
    (fun x _ hx => by
      have hx' : 3 * x + 1 < B := hx
      show x < B
      omega) hk (fun j hj => Nat.not_lt.2 (hmin j hj))
  exact ⟨h.1, fun i hi => Nat.not_lt.1 (h.2 i hi)⟩

/-- A bound `B` on the shortcut orbit bounds the Collatz orbit by `3 * B + 1`. -/
theorem collatzIterate_le_of_shortcut_bound {n B : ℕ} (h : ∀ k, shortcutStep^[k] n ≤ B) (i : ℕ) :
    collatzStep^[i] n ≤ 3 * B + 1 := by
  obtain ⟨k, hc | hc⟩ := exists_clock n i
  · rw [hc.2]
    have hb := h k
    omega
  · rw [hc.2.2]
    have hb := h k
    omega

end CollatzConjecture.CollatzShortcutClock
