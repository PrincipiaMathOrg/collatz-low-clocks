import Mathlib
import Collatz.Community.Ledger.TwoLevelShortcut
import Collatz.Community.Ledger.CycleBoundsVerifiedTwoPow68

/-!
# Two-level `shortcutStep` cycles up to `10^2000` odd steps, given verification to `2^68`

`no_two_level_shortcut_cycle_verified`: assume `hB`, that every `0 < x ≤ 2^68` reaches `1`
(the published exhaustive verification range, which enters as an explicit hypothesis). Then no
nontrivial two-level `shortcutStep` cycle has `1 ≤ K ≤ 10^2000` odd steps per lap. The
"two-level" condition is that the odd times `t` satisfy `t i ≤ ⌊iS/K⌋ ≤ t i + 1`. The case
`K < 10^10` follows from Eliahou's bound `K ≥ 72057431991` (`CycleBoundsVerifiedTwoPow68`),
and `10^10 ≤ K` follows from `TwoLevelShortcut`. So `hB` replaces the lower limit on `K`.
-/

namespace CollatzConjecture.TwoLevelShortcutVerified

open Finset

theorem odd_count {n S K : ℕ} (t : ℕ → ℕ)
    (hodd : ∀ m, (shortcutStep^[m] n) % 2 = 1 ↔ ∃ i, t i = m)
    (hmono : StrictMono t) (hper : ∀ i, t (i + K) = t i + S) (ht0 : t 0 = 0) :
    ∑ i ∈ range S, shortcutStep^[i] n % 2 = K := by
  have hS : t K = S := by have := hper 0; simpa [ht0] using this
  have h1 : ∑ i ∈ range S, shortcutStep^[i] n % 2
      = ∑ i ∈ range S, if shortcutStep^[i] n % 2 = 1 then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] n) with h | h <;> simp [h]
  rw [h1, ← card_filter]
  have h2 : (range S).filter (fun i => shortcutStep^[i] n % 2 = 1) = (range K).image t := by
    ext m
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hm, ho⟩
      obtain ⟨i, rfl⟩ := (hodd m).1 ho
      exact ⟨i, hmono.lt_iff_lt.1 (by rw [hS]; exact hm), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by rw [← hS]; exact hmono hi, (hodd _).2 ⟨i, rfl⟩⟩
  rw [h2, card_image_of_injective _ hmono.injective, card_range]

/-- **No nontrivial two-level `shortcutStep` cycle with `1 ≤ K ≤ 10^2000`**, given that every
`0 < x ≤ 2^68` reaches `1`. -/
theorem no_two_level_shortcut_cycle_verified
    (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) {n S K : ℕ} (t : ℕ → ℕ)
    (hn : 0 < n) (h1 : ∀ a < S, shortcutStep^[a] n ≠ 1)
    (hcyc : shortcutStep^[S] n = n)
    (hdist : ∀ a b, a < S → b < S → shortcutStep^[a] n = shortcutStep^[b] n → a = b)
    (hodd : ∀ m, (shortcutStep^[m] n) % 2 = 1 ↔ ∃ i, t i = m)
    (hmono : StrictMono t) (hper : ∀ i, t (i + K) = t i + S)
    (htemp : ∀ i, t i ≤ i * S / K ∧ i * S / K ≤ t i + 1)
    (hK0 : 0 < K) (hK2 : K ≤ 10 ^ 2000) : False := by
  have ht0 : t 0 = 0 := by have := htemp 0; simp at this; omega
  have hS : 0 < S := by
    have a := hmono hK0; have b := hper 0; rw [zero_add] at b; omega
  rcases Nat.lt_or_ge K (10 ^ 10) with hK | hK
  · have := CycleBoundsVerifiedTwoPow68.odd_steps_ge hB hS hn hcyc h1
    rw [odd_count t hodd hmono hper ht0] at this
    omega
  · exact TwoLevelShortcut.no_two_level_shortcut_cycle t hcyc hdist hodd hmono hper htemp hK hK2

end CollatzConjecture.TwoLevelShortcutVerified
