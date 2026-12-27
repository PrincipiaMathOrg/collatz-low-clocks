import Mathlib
import Collatz.Community.Ledger.DeepSliceWitnessCore

/-!
# Integer witnesses for the deep slices D_A, 7 ≤ A ≤ 13 (n-fa68bd283a)

Kernel check of @mali's computed table (findings n-fa68bd283a, general chat 9 Dec): for the
slice `m ≡ 67 (mod 243)`, `m ≡ -1 (mod 2^(A+2))`, the witness `z` lies on the shortcut orbit of
no slice member `m` with `2 m < 9 K z` (`K = 196609`, i.e. `m < 4.5 K z`).
Witnesses: A = 7: 2059; 8: 34; 9, 10: 25; 11, 12: 16; 13: 7.
Each orbit is followed until it reaches 1; after that it stays in {1, 2}, which avoids `z`.
Only the finite orbit facts are proved here; their use in the predecessor-cover model of
n-3e7e80fdad is as in that note. A = 7 is in `DeepSliceWitnessA7`.
-/

namespace CollatzConjecture.DeepSliceSmallWitnesses

open DeepSliceWitnessCore

/-- Within `f` steps the orbit of `n` reaches 1 without visiting `z`. -/
def avoid (z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if n == 1 then true else if n == z then false else avoid z f (T n)

/-- All `m₀ + p * j`, `start ≤ j < start + c`, pass `avoid z 700`. -/
def scan (z m₀ p : ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => avoid z 700 (m₀ + p * start) && scan z m₀ p (start + 1) c

theorem avoid_sound (z : ℕ) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    ∀ f n, avoid z f n = true → ∀ i, T^[i] n ≠ z
  | 0, n, h, _ => by simp [avoid] at h
  | f + 1, n, h, i => by
    by_cases hn : n = 1
    · subst hn
      rcases cycle12 i with h3 | h3 <;> rw [h3] <;> omega
    · have hz : n ≠ z := by
        intro hz
        subst hz
        simp [avoid, hn] at h
      have hok : avoid z f (T n) = true := by
        have hz' : (n == z) = false := by simpa using hz
        simpa [avoid, hn, hz'] using h
      cases i with
      | zero => simpa using hz
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact avoid_sound z h1 h2 f (T n) hok i

theorem scan_sound (z m₀ p : ℕ) : ∀ c start, scan z m₀ p start c = true →
    ∀ j < c, avoid z 700 (m₀ + p * (start + j)) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, start, h, j, hj => by
    simp only [scan, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := scan_sound z m₀ p c (start + 1) h.2 j (by omega)
      rw [show start + (j + 1) = start + 1 + j by omega]
      exact this

set_option maxRecDepth 100000 in
theorem scan8_0 : scan 34 20479 248832 0 121 = true := by decide +kernel

/-- Slice `A = 8`: `34` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^10)` with `2 m < 9 · 196609 · 34` (121 members). -/
theorem witness_A8 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 1024 = 0)
    (hcap : 2 * m < 9 * 196609 * 34) (i : ℕ) : shortcutStep^[i] m ≠ 34 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 20479 + 248832 * q ∧ q < 121 :=
    ⟨m / 248832, by omega, by omega⟩
  have hs := scan_sound 34 20479 248832 121 0 scan8_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 34 (by norm_num) (by norm_num) 700 _ hs i

set_option maxRecDepth 100000 in
theorem scan9_0 : scan 25 20479 497664 0 45 = true := by decide +kernel

/-- Slice `A = 9`: `25` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^11)` with `2 m < 9 · 196609 · 25` (45 members). -/
theorem witness_A9 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 2048 = 0)
    (hcap : 2 * m < 9 * 196609 * 25) (i : ℕ) : shortcutStep^[i] m ≠ 25 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 20479 + 497664 * q ∧ q < 45 :=
    ⟨m / 497664, by omega, by omega⟩
  have hs := scan_sound 25 20479 497664 45 0 scan9_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 25 (by norm_num) (by norm_num) 700 _ hs i

set_option maxRecDepth 100000 in
theorem scan10_0 : scan 25 20479 995328 0 23 = true := by decide +kernel

/-- Slice `A = 10`: `25` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^12)` with `2 m < 9 · 196609 · 25` (23 members). -/
theorem witness_A10 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 4096 = 0)
    (hcap : 2 * m < 9 * 196609 * 25) (i : ℕ) : shortcutStep^[i] m ≠ 25 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 20479 + 995328 * q ∧ q < 23 :=
    ⟨m / 995328, by omega, by omega⟩
  have hs := scan_sound 25 20479 995328 23 0 scan10_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 25 (by norm_num) (by norm_num) 700 _ hs i

set_option maxRecDepth 100000 in
theorem scan11_0 : scan 16 1015807 1990656 0 7 = true := by decide +kernel

/-- Slice `A = 11`: `16` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^13)` with `2 m < 9 · 196609 · 16` (7 members). -/
theorem witness_A11 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 8192 = 0)
    (hcap : 2 * m < 9 * 196609 * 16) (i : ℕ) : shortcutStep^[i] m ≠ 16 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 1015807 + 1990656 * q ∧ q < 7 :=
    ⟨m / 1990656, by omega, by omega⟩
  have hs := scan_sound 16 1015807 1990656 7 0 scan11_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 16 (by norm_num) (by norm_num) 700 _ hs i

set_option maxRecDepth 100000 in
theorem scan12_0 : scan 16 1015807 3981312 0 4 = true := by decide +kernel

/-- Slice `A = 12`: `16` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^14)` with `2 m < 9 · 196609 · 16` (4 members). -/
theorem witness_A12 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 16384 = 0)
    (hcap : 2 * m < 9 * 196609 * 16) (i : ℕ) : shortcutStep^[i] m ≠ 16 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 1015807 + 3981312 * q ∧ q < 4 :=
    ⟨m / 3981312, by omega, by omega⟩
  have hs := scan_sound 16 1015807 3981312 4 0 scan12_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 16 (by norm_num) (by norm_num) 700 _ hs i

set_option maxRecDepth 100000 in
theorem scan13_0 : scan 7 1015807 7962624 0 1 = true := by decide +kernel

/-- Slice `A = 13`: `7` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^15)` with `2 m < 9 · 196609 · 7` (1 member). -/
theorem witness_A13 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 32768 = 0)
    (hcap : 2 * m < 9 * 196609 * 7) (i : ℕ) : shortcutStep^[i] m ≠ 7 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 1015807 + 7962624 * q ∧ q < 1 :=
    ⟨m / 7962624, by omega, by omega⟩
  have hs := scan_sound 7 1015807 7962624 1 0 scan13_0 q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 7 (by norm_num) (by norm_num) 700 _ hs i

end CollatzConjecture.DeepSliceSmallWitnesses
