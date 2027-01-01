import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity
import Collatz.Community.Ledger.ParityWordBounds
import Collatz.Community.Ledger.LeastFailureSieve

/-! # The coefficient stopping time conjecture

For the shortcut map `T`, the *stopping time* of `n` is the first `k` with `T^k n < n`, and the
*coefficient stopping time* is the first `k` with `3^e < 2^k`, where `e` is the number of odd
steps among the first `k` (R. Terras, *A stopping time problem on the positive integers*, Acta
Arith. 30 (1976)).

* `coefficient_lt_of_iterate_lt`: `T^k n < n` forces `3^e < 2^k`, so the stopping time is at
  least the coefficient stopping time;
* `iterate_lt_of_coefficient_lt`: for `n ≥ 3^k` the converse holds at time `k`
  (from `StoppingTimeDensity.le_iterate_iff`).

Terras conjectured that the two times agree for every `n ≥ 2`. `CoefficientStoppingConjecture`
states this as: whenever `3^e < 2^k` at time `k`, the orbit of `n` has been below `n` by time `k`
(`iterate_lt_of_first_coefficient` and `iterate_lt_iff_of_conjecture` relate this to the first
times). The conjecture is open.

What it would give (J. C. Lagarias, *The 3x+1 problem and its generalizations*, Amer. Math.
Monthly 92 (1985), §2.5):

* `reaches_one_of_cycle`, `eq_one_or_two_of_cycle`: no cycle of positive integers other than
  `1 → 2 → 1`. The proof applies the conjecture at the least point `m` of a cycle of length `k`:
  a cycle has `3^e < 2^k` (`coefficient_lt_of_cycle`), so `m` would have a smaller iterate;
* `reachesOne_of_conjecture`: together with finiteness of every coefficient stopping time, every
  positive integer reaches `1`; conversely `exists_coefficient_lt_of_reachesOne`.

Sharp thresholds (from `ParityWordBounds.shortcut_upper` and `shortcut_lower`):

* `bound_of_le_iterate`: if `n ≤ T^k n`, then `2^e 2^k (n + 1) ≤ 3^e (2^e n + 2^k)`; when
  `3^e < 2^k` this reads `n ≤ 2^(k-e) (3^e - 2^e) / (2^k - 3^e)`;
* `iterate_lt_of_threshold`: so the conjecture holds at `(n, k)` for every `n` above that bound;
  the bound is attained by `T^k`-fixed points whose odd steps come last;
* `bound_of_iterate_le`: if `T^k n ≤ n`, then `3^e (n + 1) ≤ 2^k n + 2^e`;
* `cycle_bounds`: both inequalities hold at every point of a cycle of length `k`;
* `leastFailure_bound`: the first holds for every `k` at a least failure of a label invariant
  under `T` (`LeastFailureSieve`).

Nothing here proves the conjecture or any case of it beyond these thresholds. -/

namespace CollatzConjecture.CoefficientStopping

open CollatzConjecture

/-- Terras's coefficient stopping time conjecture: if `3^e < 2^k` for the first `k` steps of
`n ≥ 2`, then some iterate `T^j n` with `j ≤ k` is below `n`. -/
def CoefficientStoppingConjecture : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ shortcutOddCount k n < 2 ^ k → ∃ j ≤ k, shortcutStep^[j] n < n

/-! ## The unconditional relations -/

/-- If `T^k n < n`, then `3^e < 2^k`. -/
theorem coefficient_lt_of_iterate_lt {k n : ℕ} (h : shortcutStep^[k] n < n) :
    3 ^ shortcutOddCount k n < 2 ^ k := by
  have h1 := shortcutSlope_mul_le_shortcutIterate k n
  rw [shortcutSlope_eq_three_pow] at h1
  have hp : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ k * shortcutStep^[k] n < 2 ^ k * n := mul_lt_mul_of_pos_left h hp
  by_contra hcon
  have h3 : 2 ^ k * n ≤ 3 ^ shortcutOddCount k n * n := Nat.mul_le_mul_right n (by omega)
  omega

/-- For `n ≥ 3^k`: if `3^e < 2^k`, then `T^k n < n`. -/
theorem iterate_lt_of_coefficient_lt {k n : ℕ} (hn : 3 ^ k ≤ n)
    (h : 3 ^ shortcutOddCount k n < 2 ^ k) : shortcutStep^[k] n < n := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have h00 : shortcutOddCount 0 n ≤ 0 := shortcutOddCount_le 0 n
      have h01 : shortcutOddCount 0 n = 0 := by omega
      rw [h01] at h
      norm_num at h
    · exact h0
  by_contra hcon
  have h2 := (StoppingTimeDensity.le_iterate_iff hk hn).1 (by omega)
  omega

/-- A point of period `k ≥ 1` has `3^e < 2^k`. -/
theorem coefficient_lt_of_cycle {k m : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] m = m) :
    3 ^ shortcutOddCount k m < 2 ^ k := by
  have h1 := (shortcutIterate_add_one_bounds k m).1
  rw [shortcutSlope_eq_three_pow, hc] at h1
  have h2 : 3 ^ shortcutOddCount k m ≤ 2 ^ k := Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos m)
  have h3 : 3 ^ shortcutOddCount k m % 2 = 1 := by
    first
      | exact Nat.odd_iff.mp (Odd.pow (by decide))
      | (rw [Nat.pow_mod]; norm_num)
  have h4 : 2 ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk.ne')
  omega

/-- If a positive integer `n ≥ 2` reaches `1`, its coefficient stopping time is finite. -/
theorem exists_coefficient_lt_of_reachesOne {n : ℕ} (hn : 2 ≤ n) (h : ReachesOne n) :
    ∃ k, 3 ^ shortcutOddCount k n < 2 ^ k := by
  obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut n).1 h
  exact ⟨k, coefficient_lt_of_iterate_lt (by omega)⟩

/-! ## The conjecture at the first times -/

/-- Under the conjecture, the orbit is below its start at the first time `k` with `3^e < 2^k`. -/
theorem iterate_lt_of_first_coefficient (H : CoefficientStoppingConjecture) {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ^ shortcutOddCount k n < 2 ^ k)
    (hfirst : ∀ j < k, 2 ^ j ≤ 3 ^ shortcutOddCount j n) : shortcutStep^[k] n < n := by
  obtain ⟨j, hj, hlt⟩ := H n k hn hk
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have h1 := coefficient_lt_of_iterate_lt hlt
    have h2 := hfirst j hjk
    omega
  · obtain rfl : j = k := by omega
    exact hlt

/-- Under the conjecture, before the stopping time: `T^k n < n` exactly when `3^e < 2^k`. -/
theorem iterate_lt_iff_of_conjecture (H : CoefficientStoppingConjecture) {n k : ℕ}
    (hn : 2 ≤ n) (hbefore : ∀ j < k, n ≤ shortcutStep^[j] n) :
    shortcutStep^[k] n < n ↔ 3 ^ shortcutOddCount k n < 2 ^ k := by
  constructor
  · exact coefficient_lt_of_iterate_lt
  · intro hk
    obtain ⟨j, hj, hlt⟩ := H n k hn hk
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have h2 := hbefore j hjk
      omega
    · obtain rfl : j = k := by omega
      exact hlt

/-! ## Cycles -/

/-- An orbit of a map on `ℕ` has a least point. -/
theorem exists_min_iterate (f : ℕ → ℕ) (n : ℕ) : ∃ i, ∀ j, f^[i] n ≤ f^[j] n := by
  classical
  have hex : ∃ m, ∃ j, f^[j] n = m := ⟨n, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨i, fun j => ?_⟩
  rw [hi]
  exact Nat.find_min' hex ⟨j, rfl⟩

theorem iterate_mul_of_cycle {f : ℕ → ℕ} {n k : ℕ} (hc : f^[k] n = n) (i : ℕ) :
    f^[i * k] n = n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_mul, Nat.one_mul, Function.iterate_add_apply f (i * k) k n, hc, ih]

theorem step_one : shortcutStep 1 = 2 := by
  first | decide | rfl | norm_num [shortcutStep] | simp [shortcutStep]

theorem step_two : shortcutStep 2 = 1 := by
  first | decide | rfl | norm_num [shortcutStep] | simp [shortcutStep]

theorem iterate_one (m : ℕ) : shortcutStep^[m] 1 = 1 ∨ shortcutStep^[m] 1 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' shortcutStep m 1]
    rcases ih with h | h
    · rw [h]
      exact Or.inr step_one
    · rw [h]
      exact Or.inl step_two

/-- Under the conjecture, every cycle of positive integers passes through `1`. -/
theorem reaches_one_of_cycle (H : CoefficientStoppingConjecture) {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hc : shortcutStep^[k] n = n) : ∃ i, shortcutStep^[i] n = 1 := by
  obtain ⟨i, hi⟩ := exists_min_iterate shortcutStep n
  refine ⟨i, ?_⟩
  have hpos := shortcutIterate_pos hn i
  by_contra h1
  have hper : shortcutStep^[k] (shortcutStep^[i] n) = shortcutStep^[i] n := by
    rw [← Function.iterate_add_apply shortcutStep k i n, Nat.add_comm k i,
      Function.iterate_add_apply shortcutStep i k n, hc]
  obtain ⟨j, -, hlt⟩ :=
    H (shortcutStep^[i] n) k (by omega) (coefficient_lt_of_cycle hk hper)
  have hmin := hi (j + i)
  rw [Function.iterate_add_apply shortcutStep j i n] at hmin
  omega

/-- Under the conjecture, the only cycle of positive integers is `1 → 2 → 1`. -/
theorem eq_one_or_two_of_cycle (H : CoefficientStoppingConjecture) {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hc : shortcutStep^[k] n = n) : n = 1 ∨ n = 2 := by
  obtain ⟨i, hi⟩ := reaches_one_of_cycle H hn hk hc
  have h1 := iterate_mul_of_cycle hc i
  have hle : i ≤ i * k := by
    first | exact Nat.le_mul_of_pos_right i hk | nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_comm i d, Function.iterate_add_apply shortcutStep d i n, hi] at h1
  rw [← h1]
  exact iterate_one d

/-! ## The conditional reduction -/

/-- Under the conjecture, if every `n ≥ 2` has a finite coefficient stopping time, then every
positive integer reaches `1`. -/
theorem reachesOne_of_conjecture (H : CoefficientStoppingConjecture)
    (hfin : ∀ n, 2 ≤ n → ∃ k, 3 ^ shortcutOddCount k n < 2 ^ k) :
    ∀ n, 0 < n → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact reachesOne_one
    · obtain ⟨k, hk⟩ := hfin n h
      obtain ⟨j, -, hlt⟩ := H n k h hk
      have hr := ih _ hlt (shortcutIterate_pos hn j)
      exact (invariantLabel_iterate (f := shortcutStep) (P := ReachesOne)
        reachesOne_shortcutStep j n).2 hr

/-! ## Sharp thresholds -/

/-- If the orbit of `n` is not below `n` at time `k`, then
`2^e 2^k (n + 1) ≤ 3^e (2^e n + 2^k)`. -/
theorem bound_of_le_iterate {k n : ℕ} (h : n ≤ shortcutStep^[k] n) :
    2 ^ shortcutOddCount k n * (2 ^ k * (n + 1)) ≤
      3 ^ shortcutOddCount k n * (2 ^ shortcutOddCount k n * n + 2 ^ k) := by
  have h1 := ParityWordBounds.shortcut_upper k n
  have h2 : 2 ^ shortcutOddCount k n * (2 ^ k * (n + 1)) ≤
      2 ^ shortcutOddCount k n * (2 ^ k * (shortcutStep^[k] n + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  exact h2.trans h1

/-- The conjecture holds at `(n, k)` above the sharp threshold: if
`3^e (2^e n + 2^k) < 2^e 2^k (n + 1)`, then `T^k n < n`. -/
theorem iterate_lt_of_threshold {k n : ℕ}
    (h : 3 ^ shortcutOddCount k n * (2 ^ shortcutOddCount k n * n + 2 ^ k) <
      2 ^ shortcutOddCount k n * (2 ^ k * (n + 1))) : shortcutStep^[k] n < n := by
  by_contra hcon
  have h1 := bound_of_le_iterate (k := k) (n := n) (by omega)
  exact lt_irrefl _ (lt_of_le_of_lt h1 h)

/-- If the orbit of `n` is not above `n` at time `k`, then `3^e (n + 1) ≤ 2^k n + 2^e`. -/
theorem bound_of_iterate_le {k n : ℕ} (h : shortcutStep^[k] n ≤ n) :
    3 ^ shortcutOddCount k n * (n + 1) ≤ 2 ^ k * n + 2 ^ shortcutOddCount k n := by
  have h1 := ParityWordBounds.shortcut_lower k n
  have h2 : 2 ^ k * shortcutStep^[k] n ≤ 2 ^ k * n := Nat.mul_le_mul_left _ h
  omega

/-- Every point of a cycle of length `k` with `e` odd steps lies between
`(3^e - 2^e) / (2^k - 3^e)` and `2^(k-e) (3^e - 2^e) / (2^k - 3^e)`. -/
theorem cycle_bounds {k n : ℕ} (hc : shortcutStep^[k] n = n) :
    3 ^ shortcutOddCount k n * (n + 1) ≤ 2 ^ k * n + 2 ^ shortcutOddCount k n ∧
      2 ^ shortcutOddCount k n * (2 ^ k * (n + 1)) ≤
        3 ^ shortcutOddCount k n * (2 ^ shortcutOddCount k n * n + 2 ^ k) :=
  ⟨bound_of_iterate_le hc.le, bound_of_le_iterate hc.ge⟩

/-- At a least failure of a label invariant under `T`, the coefficient of every prefix obeys
`2^e 2^k (n + 1) ≤ 3^e (2^e n + 2^k)`. -/
theorem leastFailure_bound {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailureSieve.LeastFailure P n) (k : ℕ) :
    2 ^ shortcutOddCount k n * (2 ^ k * (n + 1)) ≤
      3 ^ shortcutOddCount k n * (2 ^ shortcutOddCount k n * n + 2 ^ k) :=
  bound_of_le_iterate (h.le_iterate hP k)

end CollatzConjecture.CoefficientStopping
