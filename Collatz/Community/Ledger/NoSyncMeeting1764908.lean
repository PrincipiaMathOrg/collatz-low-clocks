import Collatz.Ledger.MixedResiduesMore

/-!
# No synchronous meeting of `3^8*269 - 1` and `269 - 1`

Kernel form of Proposition 4 (findings page 284, asked for by @mali on part lean-9ee0a20e270f).
Row instance of the tripling callback row (2;2,4): u = 5101, v = 103295, 81*5101 = 1 + 4*103295,
1764908 = 3^8*269 - 1 = T^[7] 103295, 268 = 269 - 1.

For the shortcut map T n = if n % 2 = 0 then n/2 else (3n+1)/2 we prove
T^[t] 1764908 ≠ T^[t] 268 for every t.  Proof: T^[86] 1764908 = 1 and T^[21] 268 = 1,
86 and 21 have different parity, and from 1 the orbit alternates 1, 2.  The range t < 86 is
checked by the kernel.  The same statement is proved for the project's `shortcutStep`.

Scope: this rules out only a *synchronous* meeting (equal clocks) of these two orbits.  It says
nothing about meetings at different clocks (both orbits do reach 1), nor about class merges onto
other targets (compare `ShortcutClassMerge.classMerge_twoTwoFour`, which serves v = 103295 by a
target off the lines 2^n*m - 1).  It closes no comparison.
-/

namespace CollatzConjecture.NoSyncMeeting1764908

open Function

set_option maxRecDepth 100000

/-- The shortcut Collatz map, exactly as in the task statement. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Any map swapping 1 and 2 alternates on the orbit of 1. -/
theorem iterate_one_of_swap {f : ℕ → ℕ} (h1 : f 1 = 2) (h2 : f 2 = 1) (m : ℕ) :
    f^[m] 1 = if m % 2 = 0 then 1 else 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_pos h, if_neg (by omega)]
      exact h1
    · rw [if_neg (by omega), if_pos (by omega)]
      exact h2

/-- Generic form: two orbits that reach 1 at clocks of different parity (86 and 21), and do not
agree before clock 86, never agree at equal clocks. -/
theorem no_sync_of {f : ℕ → ℕ} (h1 : f 1 = 2) (h2 : f 2 = 1) {a b : ℕ}
    (ha : f^[86] a = 1) (hb : f^[21] b = 1)
    (low : ∀ t, t < 86 → f^[t] a ≠ f^[t] b) (t : ℕ) : f^[t] a ≠ f^[t] b := by
  by_cases ht : t < 86
  · exact low t ht
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 86 := ⟨t - 86, by omega⟩
    have e1 : f^[m + 86] a = f^[m] 1 := by
      rw [iterate_add_apply, ha]
    have e2 : f^[m + 86] b = f^[m + 65] 1 := by
      rw [show m + 86 = (m + 65) + 21 by omega, iterate_add_apply, hb]
    rw [e1, e2, iterate_one_of_swap h1 h2, iterate_one_of_swap h1 h2]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_pos h, if_neg (by omega)]
      decide
    · rw [if_neg (by omega), if_pos (by omega)]
      decide

theorem T_one : T 1 = 2 := by decide
theorem T_two : T 2 = 1 := by decide
theorem T_big : T^[86] 1764908 = 1 := by decide
theorem T_small : T^[21] 268 = 1 := by decide
theorem T_low : ∀ t, t < 86 → T^[t] 1764908 ≠ T^[t] 268 := by decide +kernel

/-- The task statement. -/
theorem no_sync (t : ℕ) : T^[t] 1764908 ≠ T^[t] 268 :=
  no_sync_of T_one T_two T_big T_small T_low t

theorem shortcut_big : shortcutStep^[86] 1764908 = 1 := by decide
theorem shortcut_small : shortcutStep^[21] 268 = 1 := by decide
theorem shortcut_low : ∀ t, t < 86 → shortcutStep^[t] 1764908 ≠ shortcutStep^[t] 268 := by
  decide +kernel

/-- The same statement for the project's `shortcutStep`. -/
theorem no_sync_shortcut (t : ℕ) : shortcutStep^[t] 1764908 ≠ shortcutStep^[t] 268 :=
  no_sync_of (by decide) (by decide) shortcut_big shortcut_small shortcut_low t

/-- The row-instance arithmetic: 81*5101 = 1 + 4*103295, 1764908 = 3^8*269 - 1 = T^[7] 103295. -/
theorem instance_arith : 81 * 5101 = 1 + 4 * 103295 ∧ 1764908 = 3 ^ 8 * 269 - 1 ∧
    T^[7] 103295 = 1764908 ∧ shortcutStep^[7] 103295 = 1764908 := by
  refine ⟨by norm_num, by norm_num, by decide, by decide⟩

end CollatzConjecture.NoSyncMeeting1764908

#print axioms CollatzConjecture.NoSyncMeeting1764908.no_sync
#print axioms CollatzConjecture.NoSyncMeeting1764908.no_sync_shortcut
#print axioms CollatzConjecture.NoSyncMeeting1764908.instance_arith
