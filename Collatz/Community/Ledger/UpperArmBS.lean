import Collatz.Community.Ledger.ShortcutBasics

/-!
# The upper arm of the `B_S` family, exactly

Part lean-cd03c8d77e95, item "upper phase1" of n-c37ef1327b (@tcejvan19): for `S = 3s` the
family has `9 B_S - 1 = (2^S - 215)/9`, and the upper arm reaches `2·9^(s-2) - 7` after
`S - 1` shortcut steps.

With `s = j + 3` the start `n = 9 B_S - 1` satisfies `9 n + 215 = 8^(j+3)`.

* `head`: the first eight steps follow the parity word `10101100` and end at
  `18·8^j - 7`. They pass through `2^(3j+5) - 13`.
* `ladder`: the remaining `3j` steps are blocks `8m - 7 ↦ 9m - 7` around the 2-adic cycle
  `-7 → -10 → -5 → -7`, so `8^j k - 7 ↦ 9^j k - 7`.
* `upper`: `shortcutStep^[3j+8] n = 18·9^j - 7`, and `upper_of_B` states it for `B_S`.

`three_steps` and `ladder` restate `MinusSevenLadder.three_steps` and `MinusSevenLadder.ladder`
(Community ledger). That module has a dependency closure of 762 modules, while this file needs only
`ShortcutBasics` (closure 10), whose `shortcutStep_eq_ite_mod` evaluates one step.
-/

namespace CollatzConjecture.UpperArmBS

open Function

/-- One turn of the cycle `-7 → -10 → -5 → -7`: `8m - 7 ↦ 9m - 7`. -/
theorem three_steps (m : ℕ) (hm : 1 ≤ m) : shortcutStep^[3] (8 * m - 7) = 9 * m - 7 := by
  have s1 : shortcutStep (8 * m - 7) = 12 * m - 10 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s2 : shortcutStep (12 * m - 10) = 6 * m - 5 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s3 : shortcutStep (6 * m - 5) = 9 * m - 7 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3]

/-- The ladder on the `-7` line: `8^j k - 7 ↦ 9^j k - 7` in `3j` steps. -/
theorem ladder (j : ℕ) : ∀ k : ℕ, 1 ≤ k →
    shortcutStep^[3 * j] (8 ^ j * k - 7) = 9 ^ j * k - 7 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 1 ≤ 8 ^ j * k := Nat.mul_pos (by positivity) hk
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply,
      show 8 ^ (j + 1) * k = 8 * (8 ^ j * k) by ring, three_steps _ pos,
      show 9 * (8 ^ j * k) = 8 ^ j * (9 * k) by ring, ih (9 * k) (by omega)]
    congr 1
    ring

/-- The first eight steps of the upper arm: parity word `10101100`. -/
theorem head (j n : ℕ) (h : 9 * n + 215 = 8 ^ (j + 3)) :
    shortcutStep^[8] n = 18 * 8 ^ j - 7 := by
  have hM : 8 ^ (j + 3) = 512 * 8 ^ j := by rw [pow_add]; ring
  have one : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
  generalize 8 ^ j = M at hM one ⊢
  rw [hM] at h
  have s1 : shortcutStep n = (3 * n + 1) / 2 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s2 : shortcutStep ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s3 : shortcutStep ((3 * n + 1) / 4) = (9 * n + 7) / 8 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s4 : shortcutStep ((9 * n + 7) / 8) = 32 * M - 13 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s5 : shortcutStep (32 * M - 13) = 48 * M - 19 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s6 : shortcutStep (48 * M - 19) = 72 * M - 28 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s7 : shortcutStep (72 * M - 28) = 36 * M - 14 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have s8 : shortcutStep (36 * M - 14) = 18 * M - 7 := by
    rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

/-- The upper arm: `9 n + 215 = 8^(j+3)` gives `shortcutStep^[3j+8] n = 18·9^j - 7`. -/
theorem upper (j n : ℕ) (h : 9 * n + 215 = 8 ^ (j + 3)) :
    shortcutStep^[3 * j + 8] n = 18 * 9 ^ j - 7 := by
  rw [iterate_add_apply, head j n h, show 18 * 8 ^ j = 8 ^ j * 18 by ring,
    ladder j 18 (by norm_num)]
  congr 1
  ring

/-- The same with `S = 3s`: `shortcutStep^[S-1] n = 2·9^(s-2) - 7`. -/
theorem upper_of_s (s n : ℕ) (hs : 3 ≤ s) (h : 9 * n + 215 = 8 ^ s) :
    shortcutStep^[3 * s - 1] n = 2 * 9 ^ (s - 2) - 7 := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 3 := ⟨s - 3, by omega⟩
  rw [show 3 * (j + 3) - 1 = 3 * j + 8 by omega, upper j n h,
    show j + 3 - 2 = j + 1 by omega, pow_succ]
  congr 1
  ring

/-- Stated for `B_S`: `81 B + 206 = 8^s` gives `shortcutStep^[3s-1] (9B - 1) = 2·9^(s-2) - 7`. -/
theorem upper_of_B (s B : ℕ) (hs : 3 ≤ s) (h : 81 * B + 206 = 8 ^ s) :
    shortcutStep^[3 * s - 1] (9 * B - 1) = 2 * 9 ^ (s - 2) - 7 := by
  have hB : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | p
    · have : 8 ^ 3 ≤ 8 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega
    · exact p
  exact upper_of_s s (9 * B - 1) hs (by omega)

/-- Any shortcut-invariant label is the same at `9 B_S - 1` and at `2·9^(s-2) - 7`. -/
theorem upper_label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (s B : ℕ) (hs : 3 ≤ s) (h : 81 * B + 206 = 8 ^ s) :
    P (9 * B - 1) ↔ P (2 * 9 ^ (s - 2) - 7) := by
  rw [← upper_of_B s B hs h]
  generalize 3 * s - 1 = r
  induction r with
  | zero => rfl
  | succ r ih => rw [ih, iterate_succ_apply', inv]

end CollatzConjecture.UpperArmBS

#print axioms CollatzConjecture.UpperArmBS.ladder
#print axioms CollatzConjecture.UpperArmBS.head
#print axioms CollatzConjecture.UpperArmBS.upper
#print axioms CollatzConjecture.UpperArmBS.upper_of_s
#print axioms CollatzConjecture.UpperArmBS.upper_of_B
#print axioms CollatzConjecture.UpperArmBS.upper_label
