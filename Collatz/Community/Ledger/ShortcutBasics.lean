import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.BasinDensityBridge

/-!
# Shortcut basics: the step, its iterates, invariant labels and meetings

One public, dependency-light home for the elementary facts about the shortcut map

  `shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2`

that a ledger-wide survey (December 2026) found re-proved file by file: the step on `2 * n` and
`2 * n + 1` in both parity spellings (`Even` and `% 2`), its preimages, halvings
`T^[k] (2 ^ k * n) = n`, odd runs `T^[k] (2 ^ k * n - 1) = 3 ^ k * n - 1`, the cycle `1 → 2 → 1`,
positivity and size bounds of iterates, the affine shift in odd-count form and along any stride
divisible by `2 ^ k`, and above all the transport of an *invariant label*
(`∀ n, P n ↔ P (T n)`) along iterates, progressions and meetings.

Nothing here is new mathematics. The point is that these statements now have one name each,
derived from the statement, over the core definitions `shortcutStep`, `shortcutSlope`,
`shortcutOddCount` and `ReachesOne`, with nine small project modules in the import closure.

## Using it from a file that has its own copy of the map

A local `def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2` is identified with
the core map in one line, `eq_shortcutStep_of_mod_two fun _ => rfl`, after which every lemma
below (and every core lemma) applies. `eq_shortcutStep_of_two_mul` does the same from the two
equations `T (2 * n) = n`, `T (2 * n + 1) = 3 * n + 2`, `eq_shortcutOddCount_of_rec`
identifies a local odd counter, `eq_iterate_of_succ` a local `iter k n`, and
`natCast_shortcutStep_of_mod_two` an integer copy on natural arguments. The label lemmas
`invariantLabel_*` are stated for an arbitrary map `f : α → α`, so they need no bridge at all.

Search keywords: step_even, step_odd, step_double, halves, halvings, odd_run, tower, label,
label_iterate, iter_label, along, strip, reaches_invariant, iterate_shift, iterate_pos, meets.
-/

namespace CollatzConjecture

open Function

/-! ## The step -/

/-- The shortcut step written with `% 2`, the form most ledger files use for a local copy. -/
theorem shortcutStep_eq_ite_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]

theorem shortcutStep_of_mod_two_eq_zero {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs
  omega

theorem shortcutStep_of_mod_two_eq_one {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

theorem shortcutStep_of_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 :=
  shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp h)

theorem shortcutStep_of_not_even {n : ℕ} (h : ¬Even n) : shortcutStep n = (3 * n + 1) / 2 :=
  shortcutStep_of_mod_two_eq_one (Nat.not_even_iff.mp h)

theorem shortcutStep_of_odd {n : ℕ} (h : Odd n) : shortcutStep n = (3 * n + 1) / 2 :=
  shortcutStep_of_mod_two_eq_one (Nat.odd_iff.mp h)

/-- The shortcut step halves an even number. -/
theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  rw [shortcutStep_of_mod_two_eq_zero (by omega)]
  omega

/-- The shortcut step on an odd number. -/
theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

theorem shortcutStep_zero : shortcutStep 0 = 0 :=
  shortcutStep_two_mul 0

theorem shortcutStep_one : shortcutStep 1 = 2 :=
  shortcutStep_two_mul_add_one 0

theorem shortcutStep_two : shortcutStep 2 = 1 :=
  shortcutStep_two_mul 1

theorem shortcutStep_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- One step loses at most a factor two. -/
theorem le_two_mul_shortcutStep (n : ℕ) : n ≤ 2 * shortcutStep n := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- One step gains at most the odd-step factor. -/
theorem two_mul_shortcutStep_le (n : ℕ) : 2 * shortcutStep n ≤ 3 * n + 1 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- Twice the step, without division. With this as a hypothesis `omega` treats `shortcutStep n`
as an atom, which is how the next few lemmas are proved. -/
theorem two_mul_shortcutStep (n : ℕ) :
    2 * shortcutStep n = if n % 2 = 0 then n else 3 * n + 1 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

theorem two_mul_shortcutStep_of_mod_two_eq_zero {n : ℕ} (h : n % 2 = 0) :
    2 * shortcutStep n = n := by
  rw [shortcutStep_of_mod_two_eq_zero h]
  omega

theorem two_mul_shortcutStep_of_mod_two_eq_one {n : ℕ} (h : n % 2 = 1) :
    2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep_of_mod_two_eq_one h]
  omega

/-- One step gains at most a factor two. -/
theorem shortcutStep_le_two_mul (n : ℕ) : shortcutStep n ≤ 2 * n := by
  have h := two_mul_shortcutStep n
  split_ifs at h <;> omega

/-- A step commutes with adding an even number. The core proof of this fact is private; it is
the induction step of `shortcutIterate_add_pow`. -/
theorem shortcutStep_add_two_mul (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if r % 2 = 0 then 1 else 3) * t := by
  rw [shortcutStep_eq_ite_mod (r + 2 * t), shortcutStep_eq_ite_mod r]
  split_ifs <;> omega

/-- When the step takes a given value, as two linear equations. -/
theorem shortcutStep_eq_iff {n m : ℕ} :
    shortcutStep n = m ↔ (n % 2 = 0 ∧ n = 2 * m) ∨ (n % 2 = 1 ∧ 3 * n + 1 = 2 * m) := by
  have h := two_mul_shortcutStep n
  split_ifs at h <;> omega

/-- The two possible parents of a value: its double, and `(2 * m - 1) / 3` when `m % 3 = 2`. -/
theorem shortcutStep_eq_iff_parents {n m : ℕ} :
    shortcutStep n = m ↔ n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
  have h := two_mul_shortcutStep n
  split_ifs at h <;> omega

/-- The step never creates a factor three. -/
theorem shortcutStep_mod_three_ne_zero {n : ℕ} (h : n % 3 ≠ 0) : shortcutStep n % 3 ≠ 0 := by
  have h2 := two_mul_shortcutStep n
  split_ifs at h2 <;> omega

/-! ## Identifying a local copy with the core definitions -/

/-- A function given by the `% 2 = 0` formula is the shortcut step. For a local definition
`def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2` use
`eq_shortcutStep_of_mod_two fun _ => rfl`. -/
theorem eq_shortcutStep_of_mod_two {f : ℕ → ℕ}
    (h : ∀ n, f n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) : f = shortcutStep :=
  funext fun n => (h n).trans (shortcutStep_eq_ite_mod n).symm

/-- A function given by the `% 2 = 1` formula is the shortcut step. -/
theorem eq_shortcutStep_of_mod_two_eq_one {f : ℕ → ℕ}
    (h : ∀ n, f n = if n % 2 = 1 then (3 * n + 1) / 2 else n / 2) : f = shortcutStep := by
  funext n
  rw [h n, shortcutStep_eq_ite_mod]
  split_ifs <;> first | rfl | omega

/-- A function that halves `2 * n` and sends `2 * n + 1` to `3 * n + 2` is the shortcut step. -/
theorem eq_shortcutStep_of_two_mul {f : ℕ → ℕ} (h0 : ∀ n, f (2 * n) = n)
    (h1 : ∀ n, f (2 * n + 1) = 3 * n + 2) : f = shortcutStep := by
  funext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [h0, shortcutStep_two_mul]
  · rw [h1, shortcutStep_two_mul_add_one]

/-- An integer function given by the `% 2 = 0` formula agrees with the shortcut step on natural
numbers. For `def Tz (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2` use
`natCast_shortcutStep_of_mod_two fun _ => rfl`. Only natural arguments are covered: on negative
integers the formula is a different dynamical system (`-1` is a fixed point). -/
theorem natCast_shortcutStep_of_mod_two {g : ℤ → ℤ}
    (h : ∀ z, g z = if z % 2 = 0 then z / 2 else (3 * z + 1) / 2) (n : ℕ) :
    g n = (shortcutStep n : ℕ) := by
  rw [h, shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- The same from the two equations `g (2 * z) = z` and `g (2 * z + 1) = 3 * z + 2`. -/
theorem natCast_shortcutStep_of_two_mul {g : ℤ → ℤ} (h0 : ∀ z, g (2 * z) = z)
    (h1 : ∀ z, g (2 * z + 1) = 3 * z + 2) (n : ℕ) : g n = (shortcutStep n : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [shortcutStep_two_mul]
    push_cast
    exact h0 m
  · rw [shortcutStep_two_mul_add_one]
    push_cast
    exact h1 m

/-- An integer function that agrees with the shortcut step on natural numbers has the same
iterates there. -/
theorem natCast_shortcutIterate {g : ℤ → ℤ} (h : ∀ n : ℕ, g n = (shortcutStep n : ℕ))
    (k n : ℕ) : g^[k] n = (shortcutStep^[k] n : ℕ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, h, ih]

/-! ## Iterates -/

/-- `k` halvings: the statement re-proved as `halves`, `halve`, `halvings`, `halve_run`. -/
theorem shortcutIterate_two_pow_mul (k n : ℕ) : shortcutStep^[k] (2 ^ k * n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, show 2 ^ k * 2 * n = 2 * (2 ^ k * n) by ring,
      shortcutStep_two_mul, ih]

theorem shortcutIterate_two_pow (k : ℕ) : shortcutStep^[k] (2 ^ k) = 1 := by
  simpa using shortcutIterate_two_pow_mul k 1

/-- Halving part of the way down. -/
theorem shortcutIterate_two_pow_add_mul (k j n : ℕ) :
    shortcutStep^[k] (2 ^ (k + j) * n) = 2 ^ j * n := by
  rw [pow_add, Nat.mul_assoc, shortcutIterate_two_pow_mul]

theorem shortcutIterate_zero (k : ℕ) : shortcutStep^[k] 0 = 0 :=
  iterate_fixed shortcutStep_zero k

/-- An odd run of length `k`: the statement re-proved as `odd_run`, `oddRun`, `run`, `tower`.
No positivity hypothesis is needed: at `n = 0` both sides are `0`. -/
theorem shortcutIterate_two_pow_mul_sub_one (k n : ℕ) :
    shortcutStep^[k] (2 ^ k * n - 1) = 3 ^ k * n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_sub, shortcutIterate_zero]
  · induction k generalizing n with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < 2 ^ k * n := Nat.mul_pos (Nat.pow_pos (by norm_num)) hn
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ k * n = m + 1 := ⟨2 ^ k * n - 1, by omega⟩
      have e1 : 2 ^ (k + 1) * n - 1 = 2 * m + 1 := by
        have : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
        omega
      have e2 : 3 * m + 2 = 2 ^ k * (3 * n) - 1 := by
        have : 2 ^ k * (3 * n) = 3 * (2 ^ k * n) := by ring
        omega
      rw [iterate_succ_apply, e1, shortcutStep_two_mul_add_one, e2, ih (3 * n) (by omega),
        show 3 ^ k * (3 * n) = 3 ^ (k + 1) * n by ring]

/-- The odd run without truncated subtraction. -/
theorem shortcutIterate_two_pow_mul_sub_one_add_one (k : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutStep^[k] (2 ^ k * n - 1) + 1 = 3 ^ k * n := by
  have hpos : 0 < 3 ^ k * n := Nat.mul_pos (Nat.pow_pos (by norm_num)) hn
  rw [shortcutIterate_two_pow_mul_sub_one]
  omega

/-- The odd step in subtraction form; again no positivity is needed. -/
theorem shortcutStep_two_mul_sub_one (n : ℕ) : shortcutStep (2 * n - 1) = 3 * n - 1 := by
  simpa using shortcutIterate_two_pow_mul_sub_one 1 n

theorem shortcutIterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < shortcutStep^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [iterate_succ_apply']
    exact shortcutStep_pos ih

/-- `k` steps lose at most a factor `2 ^ k`. -/
theorem le_two_pow_mul_shortcutIterate (k n : ℕ) : n ≤ 2 ^ k * shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ]
    calc n ≤ 2 * shortcutStep n := le_two_mul_shortcutStep n
      _ ≤ 2 * (2 ^ k * shortcutStep^[k] (shortcutStep n)) := Nat.mul_le_mul_left _ (ih _)
      _ = 2 ^ k * 2 * shortcutStep^[k] (shortcutStep n) := by ring

/-- A start that reaches `1` in `k` steps is at most `2 ^ k`. -/
theorem le_two_pow_of_shortcutIterate_eq_one {k n : ℕ} (h : shortcutStep^[k] n = 1) :
    n ≤ 2 ^ k := by
  have h2 := le_two_pow_mul_shortcutIterate k n
  rwa [h, Nat.mul_one] at h2

/-- `k` steps gain at most a factor `2 ^ k`. -/
theorem shortcutIterate_le_two_pow_mul (k n : ℕ) : shortcutStep^[k] n ≤ 2 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ]
    calc shortcutStep (shortcutStep^[k] n) ≤ 2 * shortcutStep^[k] n := shortcutStep_le_two_mul _
      _ ≤ 2 * (2 ^ k * n) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ k * 2 * n := by ring

/-- The orbit of a number prime to three stays prime to three. -/
theorem shortcutIterate_mod_three_ne_zero {n : ℕ} (h : n % 3 ≠ 0) (k : ℕ) :
    shortcutStep^[k] n % 3 ≠ 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iterate_succ_apply']
    exact shortcutStep_mod_three_ne_zero ih

theorem not_three_dvd_shortcutIterate {n : ℕ} (h : ¬3 ∣ n) (k : ℕ) :
    ¬3 ∣ shortcutStep^[k] n := by
  have h2 := shortcutIterate_mod_three_ne_zero (n := n) (by omega) k
  omega

/-- `k` steps gain at most a factor `(3 / 2) ^ k` on `n + 1`. -/
theorem two_pow_mul_shortcutIterate_add_one_le (k n : ℕ) :
    2 ^ k * (shortcutStep^[k] n + 1) ≤ 3 ^ k * (n + 1) := by
  have h := (shortcutIterate_add_one_bounds k n).2
  have hs := Nat.mul_le_mul_right n (shortcutSlope_le_three_pow k n)
  calc 2 ^ k * (shortcutStep^[k] n + 1) ≤ shortcutSlope k n * n + 3 ^ k := h
    _ ≤ 3 ^ k * n + 3 ^ k := Nat.add_le_add_right hs _
    _ = 3 ^ k * (n + 1) := by ring

/-- The ladder over the cycle `1 → 2 → 1`: the statement re-proved as `ladder`, `pairs`,
`cycle_iterate`. -/
theorem shortcutIterate_one_add_four_pow_mul (k n : ℕ) :
    shortcutStep^[2 * k] (1 + 4 ^ k * n) = 1 + 3 ^ k * n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have e : 1 + 4 ^ (k + 1) * n = 2 * (2 * (4 ^ k * n)) + 1 := by ring
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply, e,
      shortcutStep_two_mul_add_one,
      show 3 * (2 * (4 ^ k * n)) + 2 = 2 * (1 + 4 ^ k * (3 * n)) by ring,
      shortcutStep_two_mul, ih, show 3 ^ k * (3 * n) = 3 ^ (k + 1) * n by ring]

/-- The ladder with an even power of two. -/
theorem shortcutIterate_one_add_two_pow_mul (k n : ℕ) :
    shortcutStep^[2 * k] (1 + 2 ^ (2 * k) * n) = 1 + 3 ^ k * n := by
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  exact shortcutIterate_one_add_four_pow_mul k n

/-- The ladder with an odd power of two. -/
theorem shortcutIterate_one_add_two_pow_succ_mul (k n : ℕ) :
    shortcutStep^[2 * k + 1] (1 + 2 ^ (2 * k + 1) * n) = 2 + 3 ^ (k + 1) * n := by
  rw [iterate_succ_apply', show 1 + 2 ^ (2 * k + 1) * n = 1 + 2 ^ (2 * k) * (2 * n) by ring,
    shortcutIterate_one_add_two_pow_mul,
    show 1 + 3 ^ k * (2 * n) = 2 * (3 ^ k * n) + 1 by ring, shortcutStep_two_mul_add_one]
  ring

theorem shortcutIterate_two_mul_one (k : ℕ) : shortcutStep^[2 * k] 1 = 1 := by
  simpa using shortcutIterate_one_add_four_pow_mul k 0

/-- The orbit of `1` is the cycle `1 → 2 → 1`. -/
theorem shortcutIterate_one (k : ℕ) : shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    split_ifs <;> first | exact shortcutStep_one | exact shortcutStep_two | omega

theorem shortcutIterate_two (k : ℕ) : shortcutStep^[k] 2 = if k % 2 = 0 then 2 else 1 := by
  have h := shortcutIterate_one (k + 1)
  rw [iterate_succ_apply, shortcutStep_one] at h
  rw [h]
  split_ifs <;> omega

theorem shortcutIterate_one_eq_one_or_two (k : ℕ) :
    shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
  rw [shortcutIterate_one]
  split_ifs <;> omega

theorem shortcutIterate_one_ne_shortcutIterate_two (k : ℕ) :
    shortcutStep^[k] 1 ≠ shortcutStep^[k] 2 := by
  rw [shortcutIterate_one, shortcutIterate_two]
  split_ifs <;> omega

/-! ## Identifying a local iterator

Many files carry their own `run k n`, `walk k n`, `iter k n`. Either recursion identifies it
with `f^[k]`, for any map `f`. -/

/-- A function that steps first is the iterate. -/
theorem eq_iterate_of_succ {α : Type*} {f : α → α} {g : ℕ → α → α} (h0 : ∀ x, g 0 x = x)
    (hs : ∀ k x, g (k + 1) x = g k (f x)) (k : ℕ) (x : α) : g k x = f^[k] x := by
  induction k generalizing x with
  | zero => exact h0 x
  | succ k ih => rw [hs, ih, iterate_succ_apply]

/-- A function that steps last is the iterate. -/
theorem eq_iterate_of_succ' {α : Type*} {f : α → α} {g : ℕ → α → α} (h0 : ∀ x, g 0 x = x)
    (hs : ∀ k x, g (k + 1) x = f (g k x)) (k : ℕ) (x : α) : g k x = f^[k] x := by
  induction k with
  | zero => exact h0 x
  | succ k ih => rw [hs, ih, iterate_succ_apply']

/-! ## The odd count -/

/-- Unfolding the odd count at the first step, with `% 2`. -/
theorem shortcutOddCount_succ_mod (k n : ℕ) :
    shortcutOddCount (k + 1) n = shortcutOddCount k (shortcutStep n) + n % 2 := by
  have h : shortcutOddCount (k + 1) n =
      shortcutOddCount k (shortcutStep n) + if Even n then 0 else 1 := rfl
  have h2 : (if Even n then 0 else 1) = n % 2 := by
    split_ifs with he
    · exact (Nat.even_iff.mp he).symm
    · exact (Nat.not_even_iff.mp he).symm
  rw [h, h2]

/-- Unfolding the odd count at the last step. -/
theorem shortcutOddCount_succ_last (k n : ℕ) :
    shortcutOddCount (k + 1) n = shortcutOddCount k n + shortcutStep^[k] n % 2 := by
  induction k generalizing n with
  | zero =>
    rw [shortcutOddCount_succ_mod 0 n]
    simp [shortcutOddCount]
  | succ k ih =>
    rw [shortcutOddCount_succ_mod (k + 1) n, ih (shortcutStep n), shortcutOddCount_succ_mod k n,
      iterate_succ_apply]
    omega

/-- The odd count is additive along the orbit. -/
theorem shortcutOddCount_iterate_add (i j n : ℕ) :
    shortcutOddCount (i + j) n = shortcutOddCount i n + shortcutOddCount j (shortcutStep^[i] n) := by
  have h := shortcutSlope_add i j n
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow,
    ← pow_add] at h
  exact Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h

/-- No odd step occurs along `k` halvings. -/
theorem shortcutOddCount_two_pow_mul (k n : ℕ) : shortcutOddCount k (2 ^ k * n) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shortcutOddCount_succ_mod, pow_succ, show 2 ^ k * 2 * n = 2 * (2 ^ k * n) by ring,
      shortcutStep_two_mul, ih]
    omega

/-- Every step of an odd run is odd. -/
theorem shortcutOddCount_two_pow_mul_sub_one (k : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutOddCount k (2 ^ k * n - 1) = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < 2 ^ k * n := Nat.mul_pos (Nat.pow_pos (by norm_num)) hn
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k * n = m + 1 := ⟨2 ^ k * n - 1, by omega⟩
    have e1 : 2 ^ (k + 1) * n - 1 = 2 * m + 1 := by
      have : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      omega
    have e2 : 3 * m + 2 = 2 ^ k * (3 * n) - 1 := by
      have : 2 ^ k * (3 * n) = 3 * (2 ^ k * n) := by ring
      omega
    rw [shortcutOddCount_succ_mod, e1, shortcutStep_two_mul_add_one, e2,
      @ih (3 * n) (by omega)]
    omega

/-- The slope is a power of three, so it is odd. -/
theorem shortcutSlope_odd (k n : ℕ) : Odd (shortcutSlope k n) := by
  rw [shortcutSlope_eq_three_pow]
  exact Odd.pow (by decide)

theorem shortcutSlope_mod_two (k n : ℕ) : shortcutSlope k n % 2 = 1 :=
  Nat.odd_iff.mp (shortcutSlope_odd k n)

/-- A counter with the odd-count recursion is the odd count. Identifies a local `oddCount`,
`odds`, … once the local step has been identified with `shortcutStep`. The parity bit is
written `n % 2`; `ite_even_eq_mod_two` and its three companions convert the other spellings. -/
theorem eq_shortcutOddCount_of_rec {c : ℕ → ℕ → ℕ} (h0 : ∀ n, c 0 n = 0)
    (hs : ∀ k n, c (k + 1) n = c k (shortcutStep n) + n % 2) : c = shortcutOddCount := by
  funext k
  induction k with
  | zero => funext n; rw [h0]; rfl
  | succ k ih => funext n; rw [hs, ih, shortcutOddCount_succ_mod]

/-- The same with the parity bit written first. -/
theorem eq_shortcutOddCount_of_rec' {c : ℕ → ℕ → ℕ} (h0 : ∀ n, c 0 n = 0)
    (hs : ∀ k n, c (k + 1) n = n % 2 + c k (shortcutStep n)) : c = shortcutOddCount :=
  eq_shortcutOddCount_of_rec h0 fun k n => by rw [hs, Nat.add_comm]

theorem ite_even_eq_mod_two (n : ℕ) : (if Even n then 0 else 1) = n % 2 := by
  split_ifs with h
  · exact (Nat.even_iff.mp h).symm
  · exact (Nat.not_even_iff.mp h).symm

theorem ite_odd_eq_mod_two (n : ℕ) : (if Odd n then 1 else 0) = n % 2 := by
  split_ifs with h
  · exact (Nat.odd_iff.mp h).symm
  · exact (Nat.not_odd_iff.mp h).symm

theorem ite_mod_two_eq_one_eq_mod_two (n : ℕ) : (if n % 2 = 1 then 1 else 0) = n % 2 := by
  split_ifs <;> omega

theorem ite_mod_two_eq_zero_eq_mod_two (n : ℕ) : (if n % 2 = 0 then 0 else 1) = n % 2 := by
  split_ifs <;> omega

/-- The affine shift with the slope written as a power of three: the statement re-proved as
`iterate_shift`, `iter_shift`, `shift`. -/
theorem shortcutIterate_add_two_pow_mul (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) = shortcutStep^[k] r + 3 ^ shortcutOddCount k r * t := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]

/-- The affine shift along a stride given as a multiple of `2 ^ k`. -/
theorem shortcutIterate_add_mul_of_eq {k b c : ℕ} (hb : b = 2 ^ k * c) (a t : ℕ) :
    shortcutStep^[k] (a + b * t) = shortcutStep^[k] a + shortcutSlope k a * c * t := by
  subst hb
  rw [Nat.mul_assoc (2 ^ k) c t, shortcutIterate_add_pow, Nat.mul_assoc]

/-- The affine shift along a stride divisible by `2 ^ k`: the statement re-proved as
`iterate_on_ray`, `iter_affine`. -/
theorem shortcutIterate_add_mul_of_dvd {k b : ℕ} (h : 2 ^ k ∣ b) (a t : ℕ) :
    shortcutStep^[k] (a + b * t) = shortcutStep^[k] a + shortcutSlope k a * (b / 2 ^ k) * t :=
  shortcutIterate_add_mul_of_eq (Nat.mul_div_cancel' h).symm a t

/-! ## Invariant labels

A *label* is a predicate that is constant along a map: `∀ x, P x ↔ P (f x)`. Reaching `1`,
bounded orbit, and every `Q`-type agreement predicate of the ledger are labels of the shortcut
step. The three lemmas below are stated for an arbitrary map, so they apply verbatim to a
file-local copy of the step. -/

/-- A label is constant along iterates. Re-proved in the ledger as `label`, `label_iterate`,
`iter_label`, `along`, `labels`. -/
theorem invariantLabel_iterate {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) (k : ℕ) (x : α) : P x ↔ P (f^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (hP x).trans (ih (f x))

/-- A label agrees at the two ends of an iterate identity. -/
theorem invariantLabel_of_iterate_eq {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) {k : ℕ} {a b : α} (h : f^[k] a = b) : P a ↔ P b := by
  subst h
  exact invariantLabel_iterate hP k a

/-- A label agrees on two points whose orbits meet. -/
theorem invariantLabel_of_meet {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) {i j : ℕ} {a b : α} (h : f^[i] a = f^[j] b) : P a ↔ P b :=
  (invariantLabel_of_iterate_eq hP h).trans (invariantLabel_iterate hP j b).symm

/-- A shortcut label ignores factors of two. Re-proved as `strip`, `halves`, `stripHalvings`. -/
theorem shortcutLabel_two_pow_mul {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P (2 ^ k * n) ↔ P n :=
  invariantLabel_of_iterate_eq hP (shortcutIterate_two_pow_mul k n)

theorem shortcutLabel_two_mul {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2 * n) ↔ P n := by
  have h := hP (2 * n)
  rwa [shortcutStep_two_mul] at h

theorem shortcutLabel_two_mul_add_one {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (n : ℕ) : P (2 * n + 1) ↔ P (3 * n + 2) := by
  have h := hP (2 * n + 1)
  rwa [shortcutStep_two_mul_add_one] at h

/-- A shortcut label along an odd run. -/
theorem shortcutLabel_two_pow_mul_sub_one {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P (2 ^ k * n - 1) ↔ P (3 ^ k * n - 1) :=
  invariantLabel_of_iterate_eq hP (shortcutIterate_two_pow_mul_sub_one k n)

/-- A shortcut label on a full residue class modulo `2 ^ k`: it agrees at `r + 2 ^ k * t` and at
the affine image of `t`. -/
theorem shortcutLabel_add_two_pow_mul {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (k r t : ℕ) :
    P (r + 2 ^ k * t) ↔ P (shortcutStep^[k] r + 3 ^ shortcutOddCount k r * t) :=
  invariantLabel_of_iterate_eq hP (shortcutIterate_add_two_pow_mul k r t)

/-- Label transport on a progression with every quantity named, the form a certificate row
supplies: the iterate `y`, the odd count `c`, the stride `β = 2 ^ k * u` and the image stride
`γ = 3 ^ c * u`. Re-proved as `form_run`, `arm`, `up`, `lower`. -/
theorem shortcutLabel_add_mul_of_eq {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {k r y c β γ u : ℕ} (hy : shortcutStep^[k] r = y) (hc : shortcutOddCount k r = c)
    (hβ : β = 2 ^ k * u) (hγ : γ = 3 ^ c * u) (t : ℕ) : P (r + β * t) ↔ P (y + γ * t) := by
  subst hy hc hβ hγ
  rw [Nat.mul_assoc (2 ^ k) u t, Nat.mul_assoc (3 ^ shortcutOddCount k r) u t]
  exact shortcutLabel_add_two_pow_mul hP k r (u * t)

/-- A shortcut label along one odd step written without division. -/
theorem shortcutLabel_of_two_mul_eq {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (h : 2 * b = 3 * a + 1) : P a ↔ P b := by
  have hb : shortcutStep a = b := shortcutStep_eq_iff.mpr (Or.inr ⟨by omega, by omega⟩)
  subst hb
  exact hP a

/-- A shortcut label at an odd number and at its `3 * n + 1` image. -/
theorem shortcutLabel_three_mul_add_one {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (ha : a % 2 = 1) : P a ↔ P (3 * a + 1) := by
  have h1 := hP a
  have h2 := hP (3 * a + 1)
  rw [shortcutStep_of_mod_two_eq_one ha] at h1
  rw [shortcutStep_of_mod_two_eq_zero (by omega)] at h2
  exact h1.trans h2.symm

/-- A shortcut label on the ladder over `1`, even exponent. Re-proved as `lab_even`. -/
theorem shortcutLabel_one_add_two_pow_mul {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P (1 + 2 ^ (2 * k) * n) ↔ P (1 + 3 ^ k * n) :=
  invariantLabel_of_iterate_eq hP (shortcutIterate_one_add_two_pow_mul k n)

/-- A shortcut label on the ladder over `1`, odd exponent. Re-proved as `lab_odd`. -/
theorem shortcutLabel_one_add_two_pow_succ_mul {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P (1 + 2 ^ (2 * k + 1) * n) ↔ P (2 + 3 ^ (k + 1) * n) :=
  invariantLabel_of_iterate_eq hP (shortcutIterate_one_add_two_pow_succ_mul k n)

/-! ## Reaching one -/

/-- Reaching `1` is a shortcut label. Re-proved as `reaches_invariant`, `reach_inv`. -/
theorem reachesOne_shortcutStep (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
  rw [iterate_one] at hi
  rw [← hi]
  exact (reachesOne_iff_iterate i n).symm

theorem reachesOne_shortcutIterate (k n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep^[k] n) :=
  invariantLabel_iterate reachesOne_shortcutStep k n

theorem reachesOne_one : ReachesOne 1 :=
  (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-! ## Meetings -/

/-- Two starts *meet* when two of their shortcut iterates coincide. -/
def ShortcutMeets (a b : ℕ) : Prop :=
  ∃ i j, shortcutStep^[i] a = shortcutStep^[j] b

theorem ShortcutMeets.refl (a : ℕ) : ShortcutMeets a a :=
  ⟨0, 0, rfl⟩

theorem ShortcutMeets.symm {a b : ℕ} (h : ShortcutMeets a b) : ShortcutMeets b a := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

theorem ShortcutMeets.trans {a b c : ℕ} (h₁ : ShortcutMeets a b) (h₂ : ShortcutMeets b c) :
    ShortcutMeets a c := by
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨k, l, hkl⟩ := h₂
  refine ⟨k + i, j + l, ?_⟩
  rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.add_comm k j, iterate_add_apply, hkl,
    ← iterate_add_apply]

theorem shortcutMeets_iterate (k a : ℕ) : ShortcutMeets a (shortcutStep^[k] a) :=
  ⟨k, 0, rfl⟩

theorem shortcutMeets_step (a : ℕ) : ShortcutMeets a (shortcutStep a) :=
  ⟨1, 0, rfl⟩

theorem shortcutMeets_step_right {a b : ℕ} :
    ShortcutMeets a (shortcutStep b) ↔ ShortcutMeets a b :=
  ⟨fun h => h.trans (shortcutMeets_step b).symm, fun h => h.trans (shortcutMeets_step b)⟩

theorem shortcutMeets_step_left {a b : ℕ} :
    ShortcutMeets (shortcutStep a) b ↔ ShortcutMeets a b :=
  ⟨fun h => (shortcutMeets_step a).trans h, fun h => (shortcutMeets_step a).symm.trans h⟩

/-- Two starts that both reach `1` meet. -/
theorem shortcutMeets_of_reachesOne {a b : ℕ} (ha : ReachesOne a) (hb : ReachesOne b) :
    ShortcutMeets a b := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut a).mp ha
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut b).mp hb
  exact ⟨i, j, hi.trans hj.symm⟩

/-- Every shortcut label agrees on two starts that meet. -/
theorem ShortcutMeets.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (h : ShortcutMeets a b) : P a ↔ P b := by
  obtain ⟨i, j, hij⟩ := h
  exact invariantLabel_of_meet hP hij

theorem ShortcutMeets.reachesOne {a b : ℕ} (h : ShortcutMeets a b) :
    ReachesOne a ↔ ReachesOne b :=
  h.label reachesOne_shortcutStep

/-- Reaching `1` is meeting `1`. -/
theorem shortcutMeets_one_iff (a : ℕ) : ShortcutMeets a 1 ↔ ReachesOne a :=
  ⟨fun h => h.reachesOne.mpr reachesOne_one,
    fun h => shortcutMeets_of_reachesOne h reachesOne_one⟩

/-- Meeting on a pair of residue classes: if the two base points land on the same value with
matching slopes, the whole progressions meet term by term. -/
theorem shortcutMeets_add_two_pow_mul {k l r s u v : ℕ}
    (hbase : shortcutStep^[k] r = shortcutStep^[l] s)
    (hslope : 3 ^ shortcutOddCount k r * u = 3 ^ shortcutOddCount l s * v) (t : ℕ) :
    ShortcutMeets (r + 2 ^ k * (u * t)) (s + 2 ^ l * (v * t)) := by
  refine ⟨k, l, ?_⟩
  rw [shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul, hbase, ← Nat.mul_assoc,
    ← Nat.mul_assoc, hslope]

/-! ## Progressions

Residues of `a + b * t` and the tripling image `9 * (a + b * t) - 1`, the two pieces of
arithmetic that accompany the lemmas above in almost every row file. -/

/-- A stride divisible by the modulus does not move the residue. Re-proved as `mod_fact`,
`residue_of_multiple`. -/
theorem add_mul_mod_of_mod_eq_zero {b m : ℕ} (hb : b % m = 0) (a t : ℕ) :
    (a + b * t) % m = a % m := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Re-proved as `chart_mod`, `test_mod`, `form_mod`. -/
theorem add_mul_mod_eq_of_mod_eq_zero {a b m r : ℕ} (ha : a % m = r) (hb : b % m = 0) (t : ℕ) :
    (a + b * t) % m = r := by
  rw [add_mul_mod_of_mod_eq_zero hb, ha]

/-- A residue excluded modulo a divisor is excluded modulo the multiple. Re-proved as `reject`,
`avoid`, `liftModNe`. -/
theorem mod_ne_of_dvd_of_mod_ne {n m k a : ℕ} (hk : k ∣ m) (h : n % k ≠ a % k) : n % m ≠ a :=
  fun e => h (by rw [← e, Nat.mod_mod_of_dvd n hk])

/-- The tripling image of a progression is a progression. Re-proved as `upper_chart`, `lin`,
`upper_affine`, `nine`. -/
theorem nine_mul_add_mul_sub_one {a : ℕ} (ha : 0 < a) (b t : ℕ) :
    9 * (a + b * t) - 1 = 9 * a - 1 + 9 * b * t := by
  have h : 9 * (a + b * t) = 9 * a + 9 * b * t := by ring
  omega

/-- The two forced steps into the tripling image: `T^[2] (4 * B - 1) = 9 * B - 1`. -/
theorem shortcutIterate_two_four_mul_sub_one (B : ℕ) :
    shortcutStep^[2] (4 * B - 1) = 9 * B - 1 := by
  simpa using shortcutIterate_two_pow_mul_sub_one 2 B

#print axioms shortcutStep_eq_ite_mod
#print axioms shortcutStep_two_mul
#print axioms shortcutStep_two_mul_add_one
#print axioms shortcutStep_zero
#print axioms shortcutStep_one
#print axioms shortcutStep_two
#print axioms shortcutStep_pos
#print axioms le_two_mul_shortcutStep
#print axioms two_mul_shortcutStep_le
#print axioms eq_shortcutStep_of_mod_two
#print axioms eq_shortcutStep_of_mod_two_eq_one
#print axioms eq_shortcutStep_of_two_mul
#print axioms shortcutIterate_two_pow_mul
#print axioms shortcutIterate_zero
#print axioms shortcutIterate_two_pow_mul_sub_one
#print axioms shortcutIterate_two_pow_mul_sub_one_add_one
#print axioms shortcutIterate_pos
#print axioms shortcutIterate_one_add_four_pow_mul
#print axioms shortcutIterate_one_add_two_pow_mul
#print axioms shortcutIterate_one_add_two_pow_succ_mul
#print axioms shortcutIterate_two_mul_one
#print axioms eq_iterate_of_succ
#print axioms eq_iterate_of_succ'
#print axioms le_two_pow_mul_shortcutIterate
#print axioms two_pow_mul_shortcutIterate_add_one_le
#print axioms shortcutOddCount_succ_mod
#print axioms shortcutOddCount_succ_last
#print axioms shortcutOddCount_iterate_add
#print axioms eq_shortcutOddCount_of_rec
#print axioms eq_shortcutOddCount_of_rec'
#print axioms ite_even_eq_mod_two
#print axioms ite_odd_eq_mod_two
#print axioms ite_mod_two_eq_one_eq_mod_two
#print axioms ite_mod_two_eq_zero_eq_mod_two
#print axioms shortcutIterate_add_two_pow_mul
#print axioms invariantLabel_iterate
#print axioms invariantLabel_of_iterate_eq
#print axioms invariantLabel_of_meet
#print axioms shortcutLabel_two_pow_mul
#print axioms shortcutLabel_two_mul
#print axioms shortcutLabel_two_mul_add_one
#print axioms shortcutLabel_two_pow_mul_sub_one
#print axioms shortcutLabel_add_two_pow_mul
#print axioms shortcutLabel_one_add_two_pow_mul
#print axioms shortcutLabel_one_add_two_pow_succ_mul
#print axioms reachesOne_shortcutStep
#print axioms reachesOne_shortcutIterate
#print axioms ShortcutMeets.trans
#print axioms ShortcutMeets.label
#print axioms ShortcutMeets.reachesOne
#print axioms shortcutMeets_add_two_pow_mul
#print axioms add_mul_mod_of_mod_eq_zero
#print axioms add_mul_mod_eq_of_mod_eq_zero
#print axioms mod_ne_of_dvd_of_mod_ne
#print axioms nine_mul_add_mul_sub_one
#print axioms shortcutIterate_two_four_mul_sub_one
#print axioms two_mul_shortcutStep
#print axioms two_mul_shortcutStep_of_mod_two_eq_zero
#print axioms two_mul_shortcutStep_of_mod_two_eq_one
#print axioms shortcutStep_le_two_mul
#print axioms shortcutStep_add_two_mul
#print axioms shortcutStep_eq_iff
#print axioms shortcutStep_eq_iff_parents
#print axioms shortcutStep_mod_three_ne_zero
#print axioms natCast_shortcutStep_of_mod_two
#print axioms natCast_shortcutStep_of_two_mul
#print axioms natCast_shortcutIterate
#print axioms shortcutIterate_two_pow
#print axioms shortcutIterate_two_pow_add_mul
#print axioms shortcutStep_two_mul_sub_one
#print axioms le_two_pow_of_shortcutIterate_eq_one
#print axioms shortcutIterate_le_two_pow_mul
#print axioms shortcutIterate_mod_three_ne_zero
#print axioms not_three_dvd_shortcutIterate
#print axioms shortcutIterate_one
#print axioms shortcutIterate_two
#print axioms shortcutIterate_one_eq_one_or_two
#print axioms shortcutIterate_one_ne_shortcutIterate_two
#print axioms shortcutOddCount_two_pow_mul
#print axioms shortcutOddCount_two_pow_mul_sub_one
#print axioms shortcutSlope_odd
#print axioms shortcutSlope_mod_two
#print axioms shortcutIterate_add_mul_of_eq
#print axioms shortcutIterate_add_mul_of_dvd
#print axioms shortcutLabel_add_mul_of_eq
#print axioms shortcutLabel_of_two_mul_eq
#print axioms shortcutLabel_three_mul_add_one
#print axioms reachesOne_one
#print axioms shortcutMeets_step
#print axioms shortcutMeets_step_right
#print axioms shortcutMeets_step_left
#print axioms shortcutMeets_of_reachesOne
#print axioms shortcutMeets_one_iff

end CollatzConjecture
