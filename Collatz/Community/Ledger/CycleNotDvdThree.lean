import Collatz.Community.Ledger.CycleNotReachesOne
import Collatz.Ledger.ProtectedShortcutClocks

/-!
No point of a positive shortcut cycle is divisible by `3`: every cycle has an odd point
(`1`, or a point `≡ 3 mod 4` by `CycleNotReachesOne.mod_four`), and after an odd input no
state is divisible by `3` (`three_not_dvd_shortcutIterate_of_odd_input`).
-/

namespace CollatzConjecture.CycleNotDvdThree


open CollatzConjecture

theorem exists_odd {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n) :
    ∃ i, ¬Even (shortcutStep^[i] n) := by
  by_cases h1 : ∃ b < k, shortcutStep^[b] n = 1
  · obtain ⟨b, -, hb⟩ := h1
    exact ⟨b, by rw [hb]; decide⟩
  · push_neg at h1
    obtain ⟨i, hi⟩ := CycleNotReachesOne.mod_four hk hn hc h1
    exact ⟨i, by rw [Nat.not_even_iff]; omega⟩

theorem not_dvd_three {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (a : ℕ) : ¬3 ∣ shortcutStep^[a] n := by
  obtain ⟨i, hi⟩ := exists_odd hk hn hc
  have hp : Function.IsPeriodicPt shortcutStep k n := hc
  have e : shortcutStep^[a + k * (i + 1)] n = shortcutStep^[a] n := by
    rw [Function.iterate_add_apply, (hp.mul_const (i + 1)).eq]
  rw [← e]
  exact three_not_dvd_shortcutIterate_of_odd_input (by nlinarith) hi

end CollatzConjecture.CycleNotDvdThree
