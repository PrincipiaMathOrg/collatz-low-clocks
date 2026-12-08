import Collatz.Ledger.AllOddExitSwitch
import Collatz.Community.Ledger.ExitHorizonBounds

/-! Exact ordinary-step clocks for the first exit with division count at least three. -/
namespace CollatzConjecture.ProtectedWindowOrdinary

open Function

theorem ordinary_all_odd_block (j u : ℕ) (hu : 0 < u) :
    collatzStep^[2 * j] (2 ^ j * u - 1) = 3 ^ j * u - 1 := by
  let n := 2 ^ j * u - 1
  have hp : 0 < 2 ^ j * u := by positivity
  have hn : n + 1 = 2 ^ j * u := Nat.sub_add_cancel hp
  have hd : 2 ^ j ∣ n + 1 := by rw [hn]; exact dvd_mul_right _ _
  have hpre := allOddShortcutPrefix_of_dvd_add_one hd
  have hc := shortcutIterate_add_one_of_allOdd hpre
  rw [hn] at hc
  have he : 2 ^ j * (shortcutStep^[j] n + 1) = 2 ^ j * (3 ^ j * u) := by
    calc
      _ = 3 ^ j * (2 ^ j * u) := hc
      _ = _ := by ring
  have he' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ j) he
  change collatzStep^[2 * j] n = _
  rw [ExitHorizonBounds.ordinary_even_time hpre le_rfl]
  omega

/-- The exact ordinary target and visitor clocks differ by one. -/
theorem all_odd_exit_ordinary_clocks {j u : ℕ} (hu : 0 < u)
    (hmod : 3 ^ j * u % 4 = 3) :
    collatzStep^[2 * j + 4] (2 ^ (j + 1) * u - 1) =
      collatzStep^[2 * j + 3] (2 ^ j * u - 1) := by
  let w := 3 ^ j * u
  let q := w / 4
  have hw : w = 4 * q + 3 := by
    change w % 4 = 3 at hmod
    dsimp only [q]
    omega
  have ha : collatzStep^[2 * j] (2 ^ (j + 1) * u - 1) = 8 * q + 5 := by
    have hs : 2 ^ (j + 1) * u = 2 ^ j * (2 * u) := by rw [pow_succ]; ring
    rw [hs, ordinary_all_odd_block j (2 * u) (by omega)]
    have ht : 3 ^ j * (2 * u) = 2 * w := by dsimp only [w]; ring
    rw [ht, hw]
    omega
  have hb : collatzStep^[2 * j] (2 ^ j * u - 1) = 4 * q + 2 := by
    rw [ordinary_all_odd_block j u hu]
    change w - 1 = _
    omega
  have htaila : collatzStep^[4] (8 * q + 5) = 3 * q + 2 := by
    exact iterate_collatzStep_of_odd_affine (k := 3)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have htailb : collatzStep^[3] (4 * q + 2) = 3 * q + 2 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, iterate_add_apply,
      show 4 * q + 2 = 2 ^ 1 * (2 * q + 1) by norm_num; omega,
      iterate_collatzStep_two_pow_mul]
    exact iterate_collatzStep_of_odd_affine (k := 1)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 2 * j + 4 = 4 + 2 * j by omega,
    show 2 * j + 3 = 3 + 2 * j by omega,
    iterate_add_apply, iterate_add_apply, ha, hb, htaila, htailb]

theorem meets_smaller_after_odd_window {j u : ℕ} (hj : 0 < j) (hu : 0 < u)
    (hmod : 3 ^ j * u % 4 = 3) :
    MeetsSmaller (2 ^ (j + 1) * u - 1) := by
  have hjpow : 2 ≤ (2 : ℕ) ^ j := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hproduct : 2 ≤ 2 ^ j * u := by
    calc
      2 ≤ 2 ^ j := hjpow
      _ ≤ 2 ^ j * u := by simpa using Nat.mul_le_mul_left (2 ^ j) hu
  have he : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [pow_succ]; ring
  exact ⟨2 ^ j * u - 1, 2 * j + 4, 2 * j + 3,
    by omega, by rw [he]; omega, all_odd_exit_ordinary_clocks hu hmod⟩

end CollatzConjecture.ProtectedWindowOrdinary
