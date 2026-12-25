import Collatz.Community.Ledger.ShortcutBasics

/-!
# Odd starts `7 ≤ x ≤ 27155` reach `1`; no shortcut cycle has its minimum in `[7, 27155]`

Finite step of the reducible-cycle route (n-fbf1aa9fdc, after @anton's n-2c042a003c §5):
every odd `x` with `7 ≤ x ≤ 27155` has `shortcutStep^[t] x = 1` for some `t ≤ 200`
(the longest such orbit needs 194 shortcut steps). The check is kernel evaluation
(`decide +kernel`, no `native_decide`) of a Boolean table, cut into 14 chunks of at most 1000
odd starts, with the local map `stepT` identified with `shortcutStep` through
`eq_shortcutStep_of_mod_two`.

Consequence `not_cycle_min_of_le`: no `x` with `7 ≤ x ≤ 27155` is the minimum of its own forward
shortcut orbit (`∀ t, x ≤ shortcutStep^[t] x`), so in particular no shortcut cycle has its
minimum there. An even `x > 0` is not such a minimum because `shortcutStep x = x / 2 < x`.
-/

namespace CollatzConjecture
namespace OddStartsReachOne27155

/-- The shortcut step written with `% 2`, for kernel evaluation. -/
def stepT (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem stepT_eq : stepT = shortcutStep := eq_shortcutStep_of_mod_two fun _ => rfl

/-- `reach f n`: the orbit of `n` under `stepT` meets `1` within `f` steps. -/
def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reach f (stepT n)

theorem reach_sound : ∀ f n, reach f n = true → ∃ t ≤ f, shortcutStep^[t] n = 1
  | 0, n, h => ⟨0, le_rfl, by simpa [reach] using h⟩
  | f + 1, n, h => by
      simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨0, Nat.zero_le _, h⟩
      · obtain ⟨t, ht, e⟩ := reach_sound f (stepT n) h
        refine ⟨t + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        rw [stepT_eq] at e
        exact e

/-- `checkOdd a len`: `reach 200 (a + 2 i)` for every `i < len`. -/
def checkOdd (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => reach 200 (a + 2 * len) && checkOdd a len

theorem checkOdd_sound (a : ℕ) :
    ∀ len, checkOdd a len = true → ∀ i, i < len → reach 200 (a + 2 * i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | len + 1, h, i, hi => by
      simp only [checkOdd, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact checkOdd_sound a len h.2 i hi
      · subst hi
        exact h.1

theorem of_chunk {a len x : ℕ} (h : checkOdd a len = true) (ha : a ≤ x) (hx : x < a + 2 * len)
    (hpar : x % 2 = a % 2) : reach 200 x = true := by
  have h1 := checkOdd_sound a len h ((x - a) / 2) (by omega)
  have e : a + 2 * ((x - a) / 2) = x := by omega
  rwa [e] at h1

/-! ## The table: 13,575 odd starts `7, 9, …, 27155`, in 14 kernel-checked chunks -/

theorem chunk0 : checkOdd 7 1000 = true := by decide +kernel

theorem chunk1 : checkOdd 2007 1000 = true := by decide +kernel

theorem chunk2 : checkOdd 4007 1000 = true := by decide +kernel

theorem chunk3 : checkOdd 6007 1000 = true := by decide +kernel

theorem chunk4 : checkOdd 8007 1000 = true := by decide +kernel

theorem chunk5 : checkOdd 10007 1000 = true := by decide +kernel

theorem chunk6 : checkOdd 12007 1000 = true := by decide +kernel

theorem chunk7 : checkOdd 14007 1000 = true := by decide +kernel

theorem chunk8 : checkOdd 16007 1000 = true := by decide +kernel

theorem chunk9 : checkOdd 18007 1000 = true := by decide +kernel

theorem chunk10 : checkOdd 20007 1000 = true := by decide +kernel

theorem chunk11 : checkOdd 22007 1000 = true := by decide +kernel

theorem chunk12 : checkOdd 24007 1000 = true := by decide +kernel

theorem chunk13 : checkOdd 26007 575 = true := by decide +kernel

/-- **Every odd `x` with `7 ≤ x ≤ 27155` reaches `1` within 200 shortcut steps.** -/
theorem odd_reaches_one {x : ℕ} (hodd : x % 2 = 1) (h7 : 7 ≤ x) (hx : x ≤ 27155) :
    ∃ t ≤ 200, shortcutStep^[t] x = 1 := by
  apply reach_sound
  by_cases hc0 : x < 2007
  · exact of_chunk chunk0 (by omega) (by omega) (by omega)
  by_cases hc1 : x < 4007
  · exact of_chunk chunk1 (by omega) (by omega) (by omega)
  by_cases hc2 : x < 6007
  · exact of_chunk chunk2 (by omega) (by omega) (by omega)
  by_cases hc3 : x < 8007
  · exact of_chunk chunk3 (by omega) (by omega) (by omega)
  by_cases hc4 : x < 10007
  · exact of_chunk chunk4 (by omega) (by omega) (by omega)
  by_cases hc5 : x < 12007
  · exact of_chunk chunk5 (by omega) (by omega) (by omega)
  by_cases hc6 : x < 14007
  · exact of_chunk chunk6 (by omega) (by omega) (by omega)
  by_cases hc7 : x < 16007
  · exact of_chunk chunk7 (by omega) (by omega) (by omega)
  by_cases hc8 : x < 18007
  · exact of_chunk chunk8 (by omega) (by omega) (by omega)
  by_cases hc9 : x < 20007
  · exact of_chunk chunk9 (by omega) (by omega) (by omega)
  by_cases hc10 : x < 22007
  · exact of_chunk chunk10 (by omega) (by omega) (by omega)
  by_cases hc11 : x < 24007
  · exact of_chunk chunk11 (by omega) (by omega) (by omega)
  by_cases hc12 : x < 26007
  · exact of_chunk chunk12 (by omega) (by omega) (by omega)
  exact of_chunk chunk13 (by omega) (by omega) (by omega)

/-- **No `x` with `7 ≤ x ≤ 27155` is the minimum of its forward shortcut orbit.** An odd such `x`
reaches `1 < x`; an even one has `shortcutStep x = x / 2 < x`. In particular no shortcut cycle
has its minimum in `[7, 27155]`. -/
theorem not_cycle_min_of_le {x : ℕ} (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    (hx : x ≤ 27155) : False := by
  by_cases hpar : x % 2 = 0
  · have h1 := hmin 1
    rw [Function.iterate_one, shortcutStep_of_mod_two_eq_zero hpar] at h1
    omega
  · obtain ⟨t, -, ht⟩ := odd_reaches_one (by omega) h7 hx
    have h1 := hmin t
    omega

/-- The cycle form: a shortcut cycle `shortcutStep^[S] x = x` started at its minimum `x ≥ 7` has
`27155 < x`. -/
theorem cycle_min_gt {x S : ℕ} (_hS : 0 < S) (_hcyc : shortcutStep^[S] x = x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x) : 27155 < x := by
  by_contra h
  exact not_cycle_min_of_le hmin h7 (by omega)

end OddStartsReachOne27155
end CollatzConjecture
