import Mathlib

/-!
# The map `T_143` below 10000: every orbit coprime to 143 enters one of three cycles

`T_143 n = n / 2` for even `n`, `(3 n + 143) / 2` for odd `n` (the `3x + 143` map, shortcut form).
Its integer cycles correspond to rational cycles `x / 143` of the `3x + 1` map (Lagarias 1990).
Every start `0 < n < 10000` coprime to 143 reaches one of the cycle minima 7, 17, 29
(cycle lengths 140, 16, 16) within 300 steps. Finite check by `decide +kernel`.
-/

namespace CollatzConjecture.ThreeXPlusOneHundredFortyThreeSmall

/-- The `3x + 143` shortcut map. -/
def Tk (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 143) / 2

/-- Within `f` steps the orbit of `n` reaches 7, 17 or 29. -/
def hits : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => n == 7 || n == 17 || n == 29 || hits f (Tk n)

/-- Every `lo + j`, `j < c`, shares a factor with 143 or passes `hits 300`. -/
def scanR (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => (lo % 11 == 0 || lo % 13 == 0 || hits 300 lo) && scanR (lo + 1) c

theorem hits_sound : ∀ f n, hits f n = true →
    ∃ i ≤ f, Tk^[i] n = 7 ∨ Tk^[i] n = 17 ∨ Tk^[i] n = 29
  | 0, n, h => by simp [hits] at h
  | f + 1, n, h => by
    by_cases h0 : n = 7 ∨ n = 17 ∨ n = 29
    · exact ⟨0, by omega, by simpa using h0⟩
    · have h' : hits f (Tk n) = true := by
        simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
        tauto
      obtain ⟨i, hi, h''⟩ := hits_sound f _ h'
      exact ⟨i + 1, by omega, by simpa only [Function.iterate_succ_apply] using h''⟩

theorem scan_sound : ∀ c lo, scanR lo c = true →
    ∀ j < c, ((lo + j) % 11 = 0 ∨ (lo + j) % 13 = 0) ∨ hits 300 (lo + j) = true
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

theorem cycle_7 : Tk^[140] 7 = 7 := by decide +kernel
theorem cycle_17 : Tk^[16] 17 = 17 := by decide +kernel
theorem cycle_29 : Tk^[16] 29 = 29 := by decide +kernel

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

/-- Every start `0 < n < 10000` coprime to 143 reaches 7, 17 or 29 within 300 steps. -/
theorem reaches_cycle (n : ℕ) (h0 : 0 < n) (h1 : n < 10000) (hk : ¬ 11 ∣ n ∧ ¬ 13 ∣ n) :
    ∃ i ≤ 300, Tk^[i] n = 7 ∨ Tk^[i] n = 17 ∨ Tk^[i] n = 29 := by
  have hs := scan_sound 9999 1 tail0 (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at hs
  rcases hs with hs | hs
  · exfalso; omega
  · exact hits_sound 300 n hs

end CollatzConjecture.ThreeXPlusOneHundredFortyThreeSmall
