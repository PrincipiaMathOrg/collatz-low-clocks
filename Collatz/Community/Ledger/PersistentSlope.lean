import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.CoefficientStoppingTime
import Collatz.Community.Ledger.ShortcutCycleBridge
import Collatz.Community.Ledger.PeriodicPointCount
import Collatz.Community.Ledger.EscapingStart

/-! # A coefficient that stays above `1` forces an unbounded orbit

`T = shortcutStep`, `e_k = shortcutOddCount k n`; the coefficient of the first `k` steps of `n`
is `3^(e_k) / 2^k`.

* `unbounded_of_slope`: if `2^k < 3^(e_k)` for every `k > 0`, the orbit of `n > 0` is unbounded.
  Proof: a bounded orbit is eventually periodic, each period multiplies the coefficient by
  `3^e' / 2^p < 1` (`CoefficientStopping.coefficient_lt_of_cycle`), and a ratio below `1` has
  arbitrarily small powers (`exists_mul_pow_le`).
* `exists_coefficient_lt_of_noDivergentOrbit`: hence the open step `NoDivergentOrbit` implies
  that every positive `n` has a finite coefficient stopping time: `3^(e_k) < 2^k` for some
  `k > 0`.
* `not_noDivergentOrbit_of_slope`: a start whose coefficient stays above `1` refutes
  `NoDivergentOrbit`.

Under the coefficient stopping time conjecture `H` of `CoefficientStoppingTime` (open):

* `noDivergentOrbit_iff_of_conjecture`: `NoDivergentOrbit` holds exactly when every `n ≥ 2` has
  `3^(e_k) < 2^k` for some `k`, a statement about parity words alone;
* `not_noDivergentOrbit_iff_escaping`: `NoDivergentOrbit` fails exactly when an escaping start
  (`EscapingStart`) exists.

Nothing here proves `NoDivergentOrbit` or the conjecture `H`. -/

namespace CollatzConjecture.PersistentSlope

open CollatzConjecture

/-- Bernoulli's inequality in `ℕ`: `b^j (b + j) ≤ b (b + 1)^j`. -/
theorem pow_mul_add_le (b : ℕ) : ∀ j : ℕ, b ^ j * (b + j) ≤ b * (b + 1) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : b ^ (j + 1) ≤ b ^ j * (b + j) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right b j)
    calc b ^ (j + 1) * (b + (j + 1)) = b * (b ^ j * (b + j)) + b ^ (j + 1) := by ring
      _ ≤ b * (b ^ j * (b + j)) + b ^ j * (b + j) := Nat.add_le_add_left h1 _
      _ = (b + 1) * (b ^ j * (b + j)) := by ring
      _ ≤ (b + 1) * (b * (b + 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = b * (b + 1) ^ (j + 1) := by ring

/-- Powers of a ratio `b / a < 1` become arbitrarily small: for every `C` there is `j > 0` with
`C b^j ≤ a^j`. -/
theorem exists_mul_pow_le {a b : ℕ} (hb : 0 < b) (hab : b < a) (C : ℕ) :
    ∃ j, 0 < j ∧ C * b ^ j ≤ a ^ j := by
  refine ⟨C * b + 1, Nat.succ_pos _, ?_⟩
  have h1 := pow_mul_add_le b (C * b)
  have h2 : (b + 1) ^ (C * b) ≤ a ^ (C * b) := Nat.pow_le_pow_left (Nat.succ_le_of_lt hab) _
  have e : b ^ (C * b) * (b + C * b) = b * (C * b ^ (C * b)) + b ^ (C * b) * b := by ring
  have h3 : b * (C * b ^ (C * b)) ≤ b * (b + 1) ^ (C * b) := by
    refine le_trans ?_ h1
    rw [e]
    exact Nat.le_add_right _ _
  have h4 : C * b ^ (C * b) ≤ a ^ (C * b) := le_trans (Nat.le_of_mul_le_mul_left h3 hb) h2
  calc C * b ^ (C * b + 1) = C * b ^ (C * b) * b := by ring
    _ ≤ a ^ (C * b) * a := Nat.mul_le_mul h4 hab.le
    _ = a ^ (C * b + 1) := by ring

/-- Around a cycle the number of odd steps is additive. -/
theorem oddCount_mul_of_cycle {y p : ℕ} (hc : shortcutStep^[p] y = y) (j : ℕ) :
    shortcutOddCount (j * p) y = j * shortcutOddCount p y := by
  induction j with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have e : (j + 1) * p = p + j * p := by ring
    rw [e, shortcutOddCount_iterate_add p (j * p) y, hc, ih]
    ring

/-- **A coefficient above `1` at all times forces an unbounded orbit.** -/
theorem unbounded_of_slope {n : ℕ} (hn : 0 < n)
    (h : ∀ k, 0 < k → 2 ^ k < 3 ^ shortcutOddCount k n) (B : ℕ) :
    ∃ k, B < shortcutStep^[k] n := by
  by_contra hcon
  have hB : ∀ m, shortcutStep^[m] n ≤ B := fun m => not_lt.1 fun hlt => hcon ⟨m, hlt⟩
  obtain ⟨i, p, hp, hper⟩ :=
    ShortcutCycleBridge.exists_periodic_of_bounded_iterate shortcutStep hB
  have hcyc := CoefficientStopping.coefficient_lt_of_cycle hp hper
  obtain ⟨j, hj0, hj⟩ := exists_mul_pow_le
    (pow_pos (by norm_num : (0 : ℕ) < 3) (shortcutOddCount p (shortcutStep^[i] n))) hcyc
    (3 ^ shortcutOddCount i n)
  have hk0 : 0 < i + j * p := lt_of_lt_of_le (Nat.mul_pos hj0 hp) (Nat.le_add_left _ _)
  have h1 := h (i + j * p) hk0
  rw [shortcutOddCount_iterate_add i (j * p) n, oddCount_mul_of_cycle hper j] at h1
  have h2 : 3 ^ (shortcutOddCount i n + j * shortcutOddCount p (shortcutStep^[i] n)) =
      3 ^ shortcutOddCount i n * (3 ^ shortcutOddCount p (shortcutStep^[i] n)) ^ j := by
    rw [pow_add, pow_mul']
  have h3 : (2 ^ p) ^ j ≤ 2 ^ (i + j * p) := by
    rw [← pow_mul']
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have h4 : 3 ^ (shortcutOddCount i n + j * shortcutOddCount p (shortcutStep^[i] n)) ≤
      2 ^ (i + j * p) := by
    rw [h2]
    exact le_trans hj h3
  exact absurd (lt_of_lt_of_le h1 h4) (lt_irrefl _)

/-- A start whose coefficient stays above `1` refutes `NoDivergentOrbit`. -/
theorem not_noDivergentOrbit_of_slope {n : ℕ} (hn : 0 < n)
    (h : ∀ k, 0 < k → 2 ^ k < 3 ^ shortcutOddCount k n) : ¬NoDivergentOrbit := by
  intro hd
  obtain ⟨B, hB⟩ := hd n hn
  obtain ⟨k, hk⟩ := unbounded_of_slope hn h B
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  have h1 := hB i
  omega

/-- **No divergence gives finite coefficient stopping times.** Under `NoDivergentOrbit` every
positive `n` has `3^(e_k) < 2^k` for some `k > 0`. -/
theorem exists_coefficient_lt_of_noDivergentOrbit (hd : NoDivergentOrbit) {n : ℕ}
    (hn : 0 < n) : ∃ k, 0 < k ∧ 3 ^ shortcutOddCount k n < 2 ^ k := by
  by_contra hcon
  refine not_noDivergentOrbit_of_slope hn (fun k hk => ?_) hd
  by_contra hlt
  have hne := PeriodicPointCount.three_pow_ne_two_pow hk (shortcutOddCount k n)
  exact hcon ⟨k, hk, by omega⟩

/-- Under the coefficient stopping time conjecture, `NoDivergentOrbit` is the statement that
every `n ≥ 2` has a finite coefficient stopping time. -/
theorem noDivergentOrbit_iff_of_conjecture
    (H : CoefficientStopping.CoefficientStoppingConjecture) :
    NoDivergentOrbit ↔ ∀ n : ℕ, 2 ≤ n → ∃ k, 3 ^ shortcutOddCount k n < 2 ^ k := by
  constructor
  · intro hd n hn
    obtain ⟨k, -, hk⟩ := exists_coefficient_lt_of_noDivergentOrbit hd (n := n) (by omega)
    exact ⟨k, hk⟩
  · intro hall
    apply ShortcutCycleBridge.noDivergentOrbit_of_weak_stopping
    intro n hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1 : n = 1 := by omega
      refine ⟨2, by norm_num, ?_⟩
      have e : shortcutStep (shortcutStep n) = n := by
        rw [hn1, shortcutStep_one, shortcutStep_two]
      exact le_of_eq e
    · obtain ⟨k, hk⟩ := hall n h2
      obtain ⟨j, -, hlt⟩ := H n k h2 hk
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [hj0] at hlt
        exact absurd hlt (lt_irrefl n)
      · exact ⟨j, hj0, hlt.le⟩

/-- Under the coefficient stopping time conjecture, an escaping start has an unbounded orbit, so
`NoDivergentOrbit` fails exactly when an escaping start exists. -/
theorem not_noDivergentOrbit_iff_escaping
    (H : CoefficientStopping.CoefficientStoppingConjecture) :
    ¬NoDivergentOrbit ↔ ∃ n, EscapingStart.Escaping n := by
  constructor
  · exact EscapingStart.exists_escaping
  · rintro ⟨n, hn⟩
    exact not_noDivergentOrbit_of_slope hn.pos
      fun _ hk => EscapingStart.Escaping.slope_gt_of_conjecture H hn hk

end CollatzConjecture.PersistentSlope
