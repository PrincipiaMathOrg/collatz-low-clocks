import Collatz.Community.Ledger.CrandallHarmonicCycle

/-!
# Residue constraints on the smallest and largest element of a shortcut cycle

* If `m > 1` never drops below itself in its first steps (in particular, if `m` is the least
  element of a cycle other than `1 → 2 → 1`, or the least number with an orbit that never goes
  below it), then `m` is odd, `m ≡ 3 (mod 4)`, and `m ≡ 7, 11, 15 (mod 16)`.
* The largest element `M` of a positive cycle is `≡ 2 (mod 6)`: it is even (an odd number goes
  up), and its predecessor in the cycle is odd (an even predecessor would be `2M > M`), so
  `2M = 3p + 1`.
-/

namespace CollatzConjecture.CycleMinMaxResidues

open CollatzConjecture.CrandallHarmonicCycle

theorem step_cases (n : ℕ) :
    (n % 2 = 1 ∧ shortcutStep n = (3 * n + 1) / 2) ∨ (n % 2 = 0 ∧ shortcutStep n = n / 2) := by
  unfold shortcutStep
  by_cases h : n % 2 = 1
  · left; exact ⟨h, if_pos h⟩
  · right; exact ⟨by omega, if_neg h⟩

/-- A number `m > 1` that does not drop below itself in one step is odd. -/
theorem odd_of_no_drop {m : ℕ} (h1 : 1 < m) (h : m ≤ shortcutStep m) : m % 2 = 1 := by
  rcases step_cases m with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- A number `m > 1` that does not drop below itself within two steps is `3 mod 4`. -/
theorem mod_four_of_no_drop {m : ℕ} (h1 : 1 < m) (ha : m ≤ shortcutStep m)
    (hb : m ≤ shortcutStep (shortcutStep m)) : m % 4 = 3 := by
  generalize e1 : shortcutStep m = a1 at *
  rcases step_cases m with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases step_cases a1 with ⟨u, v⟩ | ⟨u, v⟩ <;> omega

set_option maxHeartbeats 1000000 in
/-- A number `m > 1` that does not drop below itself within four steps is `7, 11, 15 mod 16`. -/
theorem mod_sixteen_of_no_drop {m : ℕ} (h1 : 1 < m) (h : ∀ j, j ≤ 4 → m ≤ shortcutStep^[j] m) :
    m % 16 = 7 ∨ m % 16 = 11 ∨ m % 16 = 15 := by
  have h1' : m ≤ shortcutStep m := h 1 (by norm_num)
  have h2' : m ≤ shortcutStep (shortcutStep m) := h 2 (by norm_num)
  have h3' : m ≤ shortcutStep (shortcutStep (shortcutStep m)) := h 3 (by norm_num)
  have h4' : m ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep m))) := h 4 (by norm_num)
  clear h
  have c0 := step_cases m
  generalize shortcutStep m = a1 at *
  have c1 := step_cases a1
  generalize shortcutStep a1 = a2 at *
  have c2 := step_cases a2
  generalize shortcutStep a2 = a3 at *
  have c3 := step_cases a3
  generalize shortcutStep a3 = a4 at *
  rcases c0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases c1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases c2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases c3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The least element `m > 1` of a shortcut cycle (or of any orbit that never drops below its
start) is `7, 11` or `15 mod 16`. -/
theorem cycle_min_mod_sixteen {m : ℕ} (h1 : 1 < m) (hmin : ∀ j, m ≤ shortcutStep^[j] m) :
    m % 16 = 7 ∨ m % 16 = 11 ∨ m % 16 = 15 :=
  mod_sixteen_of_no_drop h1 (fun j _ => hmin j)

/-- The largest element of a positive shortcut cycle is even, and `≡ 2 mod 3`, so `≡ 2 mod 6`. -/
theorem cycle_max_mod_six {M k : ℕ} (hM : 0 < M) (hk : 0 < k) (hc : shortcutStep^[k] M = M)
    (hmax : ∀ j, shortcutStep^[j] M ≤ M) : M % 6 = 2 := by
  have hp : shortcutStep (shortcutStep^[k - 1] M) = M := by
    rw [← Function.iterate_succ_apply' shortcutStep, show (k - 1).succ = k by omega, hc]
  have hple : shortcutStep^[k - 1] M ≤ M := hmax (k - 1)
  have hTM : shortcutStep M ≤ M := hmax 1
  generalize shortcutStep^[k - 1] M = p at *
  rcases step_cases p with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases step_cases M with ⟨u, v⟩ | ⟨u, v⟩ <;> omega

example : (1 : ℕ) < 27 ∧ 27 % 16 = 11 := by norm_num

end CollatzConjecture.CycleMinMaxResidues
