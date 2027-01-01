import Mathlib

/-!
# The map `T_71` below 10000: every orbit coprime to 71 enters one of seven cycles

`T_71 n = n / 2` for even `n`, `(3 n + 71) / 2` for odd `n` (the `3x + 71` map, shortcut form).
Its integer cycles correspond to rational cycles `x / 71` of the `3x + 1` map (Lagarias 1990).
Every start `0 < n < 10000` coprime to 71 reaches one of the cycle minima
29, 31, 2585, 2809, 3985, 4121, 4409 (cycle lengths 10, 10, 27, 27, 27, 27, 27)
within 249 steps. Finite check by `decide +kernel`.
-/

namespace CollatzConjecture.ThreeXPlusSeventyOneSmall

/-- The `3x + 71` shortcut map. -/
def Tk (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 71) / 2

/-- Within `f` steps the orbit of `n` reaches a listed cycle minimum. -/
def hits : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => n == 29 || n == 31 || n == 2585 || n == 2809 || n == 3985 || n == 4121 ||
      n == 4409 || hits f (Tk n)

/-- Every `lo + j`, `j < c`, is a multiple of 71 or passes `hits 249`. -/
def scanR (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => (lo % 71 == 0 || hits 249 lo) && scanR (lo + 1) c

theorem hits_sound : ∀ f n, hits f n = true →
    ∃ i ≤ f, Tk^[i] n = 29 ∨ Tk^[i] n = 31 ∨ Tk^[i] n = 2585 ∨ Tk^[i] n = 2809 ∨
      Tk^[i] n = 3985 ∨ Tk^[i] n = 4121 ∨ Tk^[i] n = 4409
  | 0, n, h => by simp [hits] at h
  | f + 1, n, h => by
    by_cases h0 : n = 29 ∨ n = 31 ∨ n = 2585 ∨ n = 2809 ∨ n = 3985 ∨ n = 4121 ∨ n = 4409
    · exact ⟨0, by omega, by simpa using h0⟩
    · have h' : hits f (Tk n) = true := by
        simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
        tauto
      obtain ⟨i, hi, h''⟩ := hits_sound f _ h'
      exact ⟨i + 1, by omega, by simpa only [Function.iterate_succ_apply] using h''⟩

theorem scan_sound : ∀ c lo, scanR lo c = true →
    ∀ j < c, ((lo + j) % 71 = 0) ∨ hits 249 (lo + j) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, lo, h, j, hj => by
    simp only [scanR, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [Bool.or_eq_true, beq_iff_eq] using h.1
    | succ j =>
      have := scan_sound c (lo + 1) h.2 j (by omega)
      rwa [show lo + 1 + j = lo + (j + 1) by omega] at this

theorem scan_cons {lo a b : ℕ} (h1 : scanR lo a = true) (h2 : scanR (lo + a) b = true) :
    scanR lo (a + b) = true := by
  induction a generalizing lo with
  | zero => simpa using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [scanR, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by rw [show lo + 1 + a = lo + (a + 1) by omega]; exact h2)⟩

theorem cycle_29 : Tk^[10] 29 = 29 := by decide +kernel
theorem cycle_31 : Tk^[10] 31 = 31 := by decide +kernel
theorem cycle_2585 : Tk^[27] 2585 = 2585 := by decide +kernel
theorem cycle_2809 : Tk^[27] 2809 = 2809 := by decide +kernel
theorem cycle_3985 : Tk^[27] 3985 = 3985 := by decide +kernel
theorem cycle_4121 : Tk^[27] 4121 = 4121 := by decide +kernel
theorem cycle_4409 : Tk^[27] 4409 = 4409 := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk0 : scanR 1 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk1 : scanR 1001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk2 : scanR 2001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk3 : scanR 3001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk4 : scanR 4001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk5 : scanR 5001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk6 : scanR 6001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk7 : scanR 7001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk8 : scanR 8001 1000 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk9 : scanR 9001 999 = true := by decide +kernel

theorem tail9 : scanR 9001 999 = true := chunk9

theorem tail8 : scanR 8001 1999 = true :=
  scan_cons (a := 1000) (b := 999) chunk8 tail9

theorem tail7 : scanR 7001 2999 = true :=
  scan_cons (a := 1000) (b := 1999) chunk7 tail8

theorem tail6 : scanR 6001 3999 = true :=
  scan_cons (a := 1000) (b := 2999) chunk6 tail7

theorem tail5 : scanR 5001 4999 = true :=
  scan_cons (a := 1000) (b := 3999) chunk5 tail6

theorem tail4 : scanR 4001 5999 = true :=
  scan_cons (a := 1000) (b := 4999) chunk4 tail5

theorem tail3 : scanR 3001 6999 = true :=
  scan_cons (a := 1000) (b := 5999) chunk3 tail4

theorem tail2 : scanR 2001 7999 = true :=
  scan_cons (a := 1000) (b := 6999) chunk2 tail3

theorem tail1 : scanR 1001 8999 = true :=
  scan_cons (a := 1000) (b := 7999) chunk1 tail2

theorem tail0 : scanR 1 9999 = true :=
  scan_cons (a := 1000) (b := 8999) chunk0 tail1

/-- Every start `0 < n < 10000` coprime to 71 reaches a listed cycle minimum within 249 steps. -/
theorem reaches_cycle (n : ℕ) (h0 : 0 < n) (h1 : n < 10000) (hk : ¬ 71 ∣ n) :
    ∃ i ≤ 249, Tk^[i] n = 29 ∨ Tk^[i] n = 31 ∨ Tk^[i] n = 2585 ∨ Tk^[i] n = 2809 ∨
      Tk^[i] n = 3985 ∨ Tk^[i] n = 4121 ∨ Tk^[i] n = 4409 := by
  have hs := scan_sound 9999 1 tail0 (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at hs
  rcases hs with hs | hs
  · exfalso; omega
  · exact hits_sound 249 n hs

end CollatzConjecture.ThreeXPlusSeventyOneSmall
