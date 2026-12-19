import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # The largest and smallest points of a shortcut cycle

Let `T^k n = n` with `k > 0`, `n > 0`, and let `p` be the cycle point before a given point
(`p = T^(a+k-1) n` precedes `T^a n`).
* `max_spec`: at a maximum `M`, `T M ≤ M` forces `M` even, and `p ≤ M` forces `p` odd
  (an even `p` would be `2M`). So `2M = 3p + 1` with `p ≡ 1 [MOD 4]` and `M ≡ 2 [MOD 6]`.
* `min_spec`: at a minimum `m`, `m` is odd and its predecessor is `2m` (an odd predecessor
  `p` would give `m = (3p+1)/2 > p ≥ m`). -/

namespace CollatzConjecture.CycleExtremes



open CollatzConjecture

theorem pred_eq {k n a : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n) :
    shortcutStep (shortcutStep^[a + k - 1] n) = shortcutStep^[a] n := by
  have h : shortcutStep^[a + k - 1 + 1] n = shortcutStep^[a] n := by
    rw [show a + k - 1 + 1 = a + k by omega, Function.iterate_add_apply, hc]
  rwa [Function.iterate_succ_apply'] at h

theorem iter_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < shortcutStep^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih => rw [Function.iterate_succ_apply']; exact shortcutStep_pos ih

theorem max_spec {k n a : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (hmax : ∀ i, shortcutStep^[i] n ≤ shortcutStep^[a] n) :
    shortcutStep^[a + k - 1] n % 4 = 1 ∧
      2 * shortcutStep^[a] n = 3 * shortcutStep^[a + k - 1] n + 1 ∧
      shortcutStep^[a] n % 6 = 2 := by
  have hM : 0 < shortcutStep^[a] n := iter_pos hn a
  have h1 : shortcutStep (shortcutStep^[a] n) ≤ shortcutStep^[a] n := by
    have := hmax (a + 1)
    rwa [Function.iterate_succ_apply'] at this
  have hp := pred_eq (a := a) hk hc
  have h2 := hmax (a + k - 1)
  generalize shortcutStep^[a + k - 1] n = p at hp h2 ⊢
  generalize shortcutStep^[a] n = M at hM h1 hp h2 ⊢
  rw [shortcutStep_eq_ite_mod] at h1 hp
  split_ifs at h1 hp <;> omega

theorem min_spec {k n a : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (hmin : ∀ i, shortcutStep^[a] n ≤ shortcutStep^[i] n) :
    shortcutStep^[a] n % 2 = 1 ∧ shortcutStep^[a + k - 1] n = 2 * shortcutStep^[a] n := by
  have hm : 0 < shortcutStep^[a] n := iter_pos hn a
  have h1 : shortcutStep^[a] n ≤ shortcutStep (shortcutStep^[a] n) := by
    have := hmin (a + 1)
    rwa [Function.iterate_succ_apply'] at this
  have hp := pred_eq (a := a) hk hc
  have h2 := hmin (a + k - 1)
  generalize shortcutStep^[a + k - 1] n = p at hp h2 ⊢
  generalize shortcutStep^[a] n = m at hm h1 hp h2 ⊢
  rw [shortcutStep_eq_ite_mod] at h1 hp
  split_ifs at h1 hp <;> omega

end CollatzConjecture.CycleExtremes
