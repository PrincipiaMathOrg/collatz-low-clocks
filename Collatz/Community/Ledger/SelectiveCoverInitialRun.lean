import Collatz.Ledger.MixedResiduesMore

/-! Arithmetic core of the selective-cover initial-run obstruction.
The `Queried`/`Qlist` definitions (sibling part lean-4b16b008c0cc,
`stop_selective`) are not landed yet, so the list identity
`Qlist (T^i U) = [B] ++ Qlist B` cannot be stated without drift.
What is formalized here is the exact descent data it rests on:
`B = 154 + 144j`, `n = 615 + 576j = 4B - 1`, `U = 9B - 1`,
`T n = 6B - 1`, `T^2 n = U`, and the leaf/gate-form congruences
by `j % 9`. -/
namespace CollatzConjecture.SelectiveCoverInitialRun

def B (j : ℕ) : ℕ := 154 + 144 * j
def n (j : ℕ) : ℕ := 615 + 576 * j
def U (j : ℕ) : ℕ := 9 * B j - 1

theorem n_eq (j : ℕ) : n j = 4 * B j - 1 := by unfold n B; omega
theorem U_eq (j : ℕ) : U j = 1385 + 1296 * j := by unfold U B; omega
theorem B_mod9 (j : ℕ) : B j % 9 = 1 := by unfold B; omega
theorem B_even (j : ℕ) : Even (B j) := ⟨77 + 72 * j, by unfold B; ring⟩

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

/-- First forward step of the initial run: `T n = 6B - 1`. -/
theorem step_n (j : ℕ) : shortcutStep (n j) = 6 * B j - 1 := by
  have h : n j = 2 * (307 + 288 * j) + 1 := by unfold n; ring
  rw [h, step_two_mul_add_one]
  unfold B; omega

/-- Second forward step: `T^2 n = U = 9B - 1`.  Hence the reverse
descent from `U` reaches `n = 4B - 1`, where the word `[2,2,5]`
gate queries `c = B` itself. -/
theorem step2_n (j : ℕ) : shortcutStep^[2] (n j) = U j := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
    Function.iterate_one, step_n]
  have h : 6 * B j - 1 = 2 * (461 + 432 * j) + 1 := by unfold B; omega
  rw [h, step_two_mul_add_one]
  unfold U B; omega

/-- Leaf/gate-form congruences by `j % 9`: classes `{0,3,6}` hit leaf
`(615,1728)` / gate form `(154,432)`; `1` hits `(1191,5184)`/`(298,1296)`;
`7` hits `(4647,5184)`/`(1162,1296)`; `8` hits `(39,5184)`/`(10,1296)`.
Classes `{2,4,5}` hit none of these four leaves/forms. -/
theorem leaf_cases (j : ℕ) :
    (j % 9 = 0 ∨ j % 9 = 3 ∨ j % 9 = 6 →
      n j % 1728 = 615 ∧ B j % 432 = 154) ∧
    (j % 9 = 1 → n j % 5184 = 1191 ∧ B j % 1296 = 298) ∧
    (j % 9 = 7 → n j % 5184 = 4647 ∧ B j % 1296 = 1162) ∧
    (j % 9 = 8 → n j % 5184 = 39 ∧ B j % 1296 = 10) ∧
    (j % 9 = 2 ∨ j % 9 = 4 ∨ j % 9 = 5 →
      n j % 1728 ≠ 615 ∧ n j % 5184 ≠ 1191 ∧ n j % 5184 ≠ 4647 ∧
      n j % 5184 ≠ 39) := by
  unfold n B
  omega

#print axioms step2_n
#print axioms leaf_cases

end CollatzConjecture.SelectiveCoverInitialRun
