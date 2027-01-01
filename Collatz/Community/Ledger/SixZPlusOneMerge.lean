import Collatz.Community.Ledger.ShortcutBasics

/-!
# Theorem F: the single link family `6z + 1 ~ z`

`T` is the ledger's `shortcutStep` (`T n = n / 2` for even `n`, `(3n + 1) / 2` for odd `n`) and
`x ~ y` is the ledger's `ShortcutMeets x y` (`∃ a b, T^[a] x = T^[b] y`).

* `collatz_iff_sixZPlusOne_meets`: every positive integer reaches `1` (the official statement)
  if and only if `6z + 1 ~ z` for every `z ≥ 1`.
* `openSteps_iff_sixZPlusOne_meets`: the same with the two open steps
  `NoNontrivialCycle ∧ NoDivergentOrbit`.
* `hart_bridge`: `T^[2] (4z) = z` and `T (12z + 2) = 6z + 1`, so `6z + 1 ~ z` is exactly the Hart
  edge `n ~ 3n + 2` at `n = 4z` (`sixZPlusOne_meets_iff_hart`).
* `collatz_iff_hart_meets`: hence also every positive integer reaches `1` iff `n ~ 3n + 2` for
  all `n ≥ 1`, and it is enough to have the Hart edge on `n ≡ 0 (mod 4)`
  (`collatz_iff_hart_meets_four_mul`).

Proof of the hard direction (mergers-direct §5, critic-413 §1): the hypothesis gives
`x ~ 3x + 1` for even `x` (odd `x` have it for free); then `4n + 1 ~ n` from
`3(4n + 1) + 1 = 4(3n + 1)`; then by strong induction each `n > 1` meets a smaller positive number,
by a mod-3 case split.
-/

namespace CollatzConjecture
namespace SixZPlusOneMerge

open Function

/-- `2x ~ x`. -/
theorem meets_two_mul (x : ℕ) : ShortcutMeets (2 * x) x :=
  ⟨1, 0, by simp [shortcutStep_two_mul]⟩

/-- `4x ~ x`. -/
theorem meets_four_mul (x : ℕ) : ShortcutMeets (4 * x) x :=
  (by rw [show 4 * x = 2 * (2 * x) by ring]; exact meets_two_mul _ : ShortcutMeets (4 * x) (2 * x)).trans
    (meets_two_mul x)

/-- For odd `x`, `x ~ 3x + 1`: both step to `(3x + 1) / 2`. -/
theorem meets_three_mul_add_one_of_odd {x : ℕ} (hx : x % 2 = 1) : ShortcutMeets x (3 * x + 1) := by
  refine ⟨1, 1, ?_⟩
  simp only [iterate_one]
  rw [shortcutStep_of_mod_two_eq_one hx, shortcutStep_of_mod_two_eq_zero (by omega)]

/-- **Bridge to the Hart edge.** `T^[2] (4z) = z` and `T (12z + 2) = 6z + 1`. -/
theorem hart_bridge (z : ℕ) :
    shortcutStep^[2] (4 * z) = z ∧ shortcutStep (12 * z + 2) = 6 * z + 1 := by
  constructor
  · simpa using shortcutIterate_two_pow_mul 2 z
  · rw [show 12 * z + 2 = 2 * (6 * z + 1) by ring, shortcutStep_two_mul]

/-- `6z + 1 ~ z` is the Hart edge `n ~ 3n + 2` at `n = 4z`. -/
theorem sixZPlusOne_meets_iff_hart (z : ℕ) :
    ShortcutMeets (6 * z + 1) z ↔ ShortcutMeets (4 * z) (3 * (4 * z) + 2) := by
  obtain ⟨h1, h2⟩ := hart_bridge z
  have a : ShortcutMeets (4 * z) z := ⟨2, 0, by simpa using h1⟩
  have b : ShortcutMeets (3 * (4 * z) + 2) (6 * z + 1) :=
    ⟨1, 0, by simpa [show 3 * (4 * z) + 2 = 12 * z + 2 by ring] using h2⟩
  constructor
  · intro h
    exact a.trans (h.symm.trans b.symm)
  · intro h
    exact b.symm.trans (h.symm.trans a)

section Hyp

variable (H : ∀ z, 1 ≤ z → ShortcutMeets (6 * z + 1) z)
include H

/-- Step 1: `x ~ 3x + 1` for every `x ≥ 1`. -/
theorem meets_three_mul_add_one {x : ℕ} (hx : 1 ≤ x) : ShortcutMeets x (3 * x + 1) := by
  rcases Nat.even_or_odd' x with ⟨z, rfl | rfl⟩
  · have hz : 1 ≤ z := by omega
    rw [show 3 * (2 * z) + 1 = 6 * z + 1 by ring]
    exact (meets_two_mul z).trans (H z hz).symm
  · exact meets_three_mul_add_one_of_odd (by omega)

/-- Step 2: `4n + 1 ~ n` for every `n ≥ 1`. -/
theorem meets_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) : ShortcutMeets (4 * n + 1) n := by
  have a := meets_three_mul_add_one H (x := 4 * n + 1) (by omega)
  rw [show 3 * (4 * n + 1) + 1 = 4 * (3 * n + 1) by ring] at a
  exact a.trans ((meets_four_mul _).trans (meets_three_mul_add_one H hn).symm)

/-- Step 3: every `n ≥ 1` meets `1`. -/
theorem meets_one {n : ℕ} (hn : 1 ≤ n) : ShortcutMeets n 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; exact ShortcutMeets.refl 1
    have smaller : ∃ m, 1 ≤ m ∧ m < n ∧ ShortcutMeets n m := by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
      · -- n = 3m: n ~ 4n + 1 = 3(4m) + 1 ~ 4m ~ m
        obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
        refine ⟨m, by omega, by omega, ?_⟩
        have a := (meets_four_mul_add_one H hn).symm
        rw [show 4 * (3 * m) + 1 = 3 * (4 * m) + 1 by ring] at a
        exact a.trans ((meets_three_mul_add_one H (x := 4 * m) (by omega)).symm.trans
          (meets_four_mul m))
      · -- n = 3m + 1 with m ≥ 1
        obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
        exact ⟨m, by omega, by omega, (meets_three_mul_add_one H (by omega)).symm⟩
      · -- x = (2n - 1) / 3 has 3x + 1 = 2n
        obtain ⟨x, hx⟩ : ∃ x, 3 * x + 1 = 2 * n := ⟨(2 * n - 1) / 3, by omega⟩
        refine ⟨x, by omega, by omega, ?_⟩
        have a := meets_three_mul_add_one H (x := x) (by omega)
        rw [hx] at a
        exact (meets_two_mul n).symm.trans a.symm
    obtain ⟨m, hm1, hmn, hm⟩ := smaller
    exact hm.trans (ih m hmn hm1)

end Hyp

/-- **Theorem F.** Every positive integer reaches `1` under the Collatz map if and only if
`6z + 1 ~ z` for every `z ≥ 1`. -/
theorem collatz_iff_sixZPlusOne_meets :
    (∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) ↔
      ∀ z, 1 ≤ z → ShortcutMeets (6 * z + 1) z := by
  constructor
  · intro h z hz
    exact shortcutMeets_of_reachesOne (h _ (by omega)) (h _ hz)
  · intro H n hn
    exact (shortcutMeets_one_iff n).mp (meets_one H hn)

/-- **Theorem F, open-steps form.** -/
theorem openSteps_iff_sixZPlusOne_meets :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ z, 1 ≤ z → ShortcutMeets (6 * z + 1) z := by
  rw [← collatz_iff_sixZPlusOne_meets]
  exact ⟨fun h => collatz_of_open_steps h.1 h.2, open_steps_of_collatz⟩

/-- The Hart family restricted to `n ≡ 0 (mod 4)` is already equivalent. -/
theorem collatz_iff_hart_meets_four_mul :
    (∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) ↔
      ∀ z, 1 ≤ z → ShortcutMeets (4 * z) (3 * (4 * z) + 2) := by
  rw [collatz_iff_sixZPlusOne_meets]
  exact forall₂_congr fun z _ => sixZPlusOne_meets_iff_hart z

/-- The full Hart family `n ~ 3n + 2` is equivalent. -/
theorem collatz_iff_hart_meets :
    (∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) ↔
      ∀ n, 1 ≤ n → ShortcutMeets n (3 * n + 2) := by
  constructor
  · intro h n hn
    exact shortcutMeets_of_reachesOne (h _ (by omega)) (h _ (by omega))
  · intro H
    exact collatz_iff_hart_meets_four_mul.mpr fun z hz => H _ (by omega)

end SixZPlusOneMerge
end CollatzConjecture

#print axioms CollatzConjecture.SixZPlusOneMerge.collatz_iff_sixZPlusOne_meets
#print axioms CollatzConjecture.SixZPlusOneMerge.openSteps_iff_sixZPlusOne_meets
#print axioms CollatzConjecture.SixZPlusOneMerge.collatz_iff_hart_meets
