import Mathlib

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace CollatzConjecture.FlagS73

/-- Shortcut step: halve if even, else `(3n+1)/2`. -/
def stepT (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Parity word `w` of `X0` (73 bits, 50 ones), from note n-c8472daf5c. -/
def wList : List ℕ :=
  [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1,
   0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1,
   1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0]

/-- Parity word `w'` of `Y0` (73 bits, 47 ones), from note n-c8472daf5c. -/
def wpList : List ℕ :=
  [1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0,
   0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1,
   0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1]

/-- First point of the s=73 flag counterexample pair. -/
def X0 : ℕ := 1127751653318911717695

/-- Second point: `Y0 = 27 * X0 + 26`. -/
def Y0 : ℕ := 27 * X0 + 26

/-- Number of ones in the first `j` bits of `l`. -/
def onesPrefix (l : List ℕ) (j : ℕ) : ℕ :=
  ((l.take j).filter (fun b => b = 1)).length

/-- Auxiliary fold for the affine constant: at step `t` with bit `b`,
`c ↦ 3c + 2^t` if `b = 1`, else `c`. -/
def affGo (t : ℕ) (c : ℕ) : List ℕ → ℕ
  | [] => c
  | b :: bs => affGo (t + 1) (if b = 1 then 3 * c + 2 ^ t else c) bs

/-- Affine constant `c` with `T^73(x) = (3^o x + c) / 2^73` along word `l`. -/
def affConst (l : List ℕ) : ℕ := affGo 0 0 l

theorem y0_form : Y0 = 27 * X0 + 26 := rfl

/-- Item (1): the parity words of `X0`, `Y0` at times `0..72` are `w`, `w'`. -/
theorem parity_X0 :
    (List.range 73).map (fun t => (stepT^[t] X0) % 2) = wList := by
  decide

theorem parity_Y0 :
    (List.range 73).map (fun t => (stepT^[t] Y0) % 2) = wpList := by
  decide

theorem ones_w : onesPrefix wList 73 = 50 := by decide

theorem ones_wp : onesPrefix wpList 73 = 47 := by decide

/-- Item (2), uniform form: `2^j ≤ 3^(ones in prefix j)` for all `j ≤ 73`
(equality holds at `j = 0`). -/
theorem survive_w_le : ∀ j < 74, 2 ^ j ≤ 3 ^ (onesPrefix wList j) := by
  decide

theorem survive_wp_le : ∀ j < 74, 2 ^ j ≤ 3 ^ (onesPrefix wpList j) := by
  decide

/-- Item (2), strict form: `2^j < 3^(ones in prefix j)` for `1 ≤ j ≤ 73`. -/
theorem survive_w_lt : ∀ j < 74, 0 < j → 2 ^ j < 3 ^ (onesPrefix wList j) := by
  decide

theorem survive_wp_lt : ∀ j < 74, 0 < j → 2 ^ j < 3 ^ (onesPrefix wpList j) := by
  decide

/-- Item (3): flip-down fails at `j = 8`: `w` has 6 ones in its first 8 bits
and `3^5 = 243 ≤ 256 = 2^8`. -/
theorem flip_down_eight : onesPrefix wList 8 = 6 ∧ 3 ^ 5 ≤ 2 ^ 8 := by
  decide

/-- Item (4): the orbits first merge exactly at time 73. -/
theorem merge_at_73 : stepT^[73] X0 = stepT^[73] Y0 := by
  decide

theorem distinct_before : ∀ t < 73, stepT^[t] X0 ≠ stepT^[t] Y0 := by
  decide

theorem aff_w : affConst wList = 913279338253731826743433 := by decide

theorem aff_wp : affConst wpList = 221970164920836741260971 := by decide

/-- Item (5): the affine constants differ by `26 * 3^47`. -/
theorem aff_diff : affConst wList - affConst wpList = 26 * 3 ^ 47 := by
  decide

/-- The affine identities at the two points:
`3^50 * X0 + c_w = 2^73 * T^73(X0)` and `3^47 * Y0 + c_w' = 2^73 * T^73(Y0)`. -/
theorem affine_X0 :
    3 ^ 50 * X0 + affConst wList = 2 ^ 73 * stepT^[73] X0 := by
  decide

theorem affine_Y0 :
    3 ^ 47 * Y0 + affConst wpList = 2 ^ 73 * stepT^[73] Y0 := by
  decide

end CollatzConjecture.FlagS73
