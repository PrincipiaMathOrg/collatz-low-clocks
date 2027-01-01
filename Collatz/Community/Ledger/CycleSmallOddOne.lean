import Mathlib
import Collatz.Community.Ledger.CycleSmallOdd

/-!
# Every cycle with at most 100 odd steps passes through 1

`T = shortcutStep`. A kernel check (six chunks of 600) shows every `0 < n < 3580` reaches `1`
(at most 137 steps). With `CycleSmallOdd.no_small_cycle`: if `T^p a = a` with `0 < a`, `0 < p`,
`a` the minimum of its orbit and `oddCount p a ≤ 100`, then the orbit of `a` reaches `1`,
i.e. the cycle is `{1, 2}`.
-/

namespace CollatzConjecture.CycleSmallOddOne

open Function CollatzConjecture.SignedPrefixGate

/-- Local computable copy of the step. -/
def S (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem S_eq (n : ℕ) : S n = shortcutStep n := by
  unfold S
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h, TenHalvingMerger.step_of_even h]
  · rw [if_neg (by omega), TenHalvingMerger.step_of_odd h]

def reaches : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reaches f (S n)

theorem reaches_spec : ∀ f n, reaches f n = true → ∃ k, shortcutStep^[k] n = 1
  | 0, n, h => ⟨0, by simpa [reaches] using h⟩
  | f + 1, n, h => by
    simp only [reaches, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨k, hk⟩ := reaches_spec f (S n) h
      exact ⟨k + 1, by rw [iterate_succ_apply, ← S_eq]; exact hk⟩

def allR : ℕ → ℕ → Bool
  | _, 0 => true
  | b, c + 1 => reaches 140 (b + c) && allR b c

theorem allR_spec : ∀ c b, allR b c = true → ∀ i < c, reaches 140 (b + i) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | c + 1, b, h, i, hi => by
    simp only [allR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact allR_spec c b h.2 i hi
    · rw [hi]; exact h.1

set_option maxRecDepth 100000 in
theorem c0 : allR 1 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1 : allR 601 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c2 : allR 1201 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3 : allR 1801 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4 : allR 2401 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c5 : allR 3001 600 = true := by decide +kernel

theorem chunk {b : ℕ} (hb : allR b 600 = true) {n : ℕ} (h1 : b ≤ n) (h2 : n < b + 600) :
    reaches 140 n = true := by
  have := allR_spec 600 b hb (n - b) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

theorem small_reach {n : ℕ} (h0 : 0 < n) (h : n < 3580) : ∃ k, shortcutStep^[k] n = 1 := by
  apply reaches_spec 140 n
  by_cases g0 : n < 601
  · exact chunk c0 (by omega) (by omega)
  by_cases g1 : n < 1201
  · exact chunk c1 (by omega) (by omega)
  by_cases g2 : n < 1801
  · exact chunk c2 (by omega) (by omega)
  by_cases g3 : n < 2401
  · exact chunk c3 (by omega) (by omega)
  by_cases g4 : n < 3001
  · exact chunk c4 (by omega) (by omega)
  · exact chunk c5 (by omega) (by omega)

/-- **Cycles with at most 100 odd steps pass through 1.** -/
theorem cycle_small_odd_one {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 100) :
    ∃ k, shortcutStep^[k] a = 1 := by
  by_cases hs : a < 3580
  · exact small_reach ha hs
  · exact (CycleSmallOdd.no_small_cycle (by omega) hp hc hmin hJ).elim

end CollatzConjecture.CycleSmallOddOne
