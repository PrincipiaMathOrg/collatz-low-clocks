import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ClearExcept

/-!
# `J = 10` cycle words: base definitions

Shared preamble for the formal classification of `J = 10` `{1, 2}`-cycle words (see
`Collatz.Community.Ledger.J10CycleWords` for the main theorem): segment lemmas for the
level-function model, the seventeen surviving words, their defect sums, and the bundled context
`Ctx` used by the machine-generated case analysis in the `J10CycleWordsP*` files.
-/

namespace J10CycleWords

set_option maxHeartbeats 1000000

section Model
variable {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ}

theorem per_int (hper : ∀ x, H (x + K) = H x - 1) (n : ℤ) (x : ℤ) :
    H (x + n * K) = H x - n := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
      have := hper (x + m * K)
      rw [show x + (m + 1) * K = x + m * K + K by ring, this, ih]; ring
  | pred m ih =>
      have h1 := hper (x + (-(m:ℤ) - 1) * K)
      rw [show x + (-(m:ℤ) - 1) * K + K = x + -(m:ℤ) * K by ring, ih] at h1
      linarith

theorem seg (hflat : ∀ j < 10, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 10) (m : ℕ) (hm : s j + m < s (j+1)) : H (s j + m) = H (s j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h := hflat j hj (s j + (m+1:ℕ)) (by push_cast; omega) (by omega)
      rw [h, show s j + ((m+1:ℕ):ℤ) - 1 = s j + m by push_cast; ring]
      exact ih (by omega)

theorem loc (hper : ∀ x, H (x + K) = H x - 1)
    (hflat : ∀ j < 10, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 10) (n x : ℤ) (h1 : s j + n * K ≤ x) (h2 : x < s (j+1) + n * K) :
    H x = H (s j) - n := by
  have e := per_int hper n (x - n * K)
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x - n * K = s j + m := ⟨(x - n*K - s j).toNat, by omega⟩
  rw [hm, seg hflat j hj m (by omega)]

end Model

/-- Class E10 `(2,2,3,2; f=1)` (the `|L| = 3` class). -/
def wordE10 : List ℤ := [-3, 2, -1, 1, -2, 2, -2, 1, -1, 2]
/-- Class K10 `(3,2,2,3)`, order a. -/
def wordK10a : List ℤ := [-2, 1, -1, 1, -2, 2, -1, 1, -2, 2]
/-- Class K10 `(3,2,2,3)`, order b. -/
def wordK10b : List ℤ := [-2, 1, -1, 1, -2, 2, -2, 1, -1, 2]
/-- Class K10 `(3,2,2,3)`, order c. -/
def wordK10c : List ℤ := [-2, 1, -2, 2, -1, 1, -2, 1, -1, 2]
/-- Class L10 `(2,5,2,1)`, order a. -/
def wordL10a : List ℤ := [-2, 1, -1, 1, -1, -1, 2, -1, -1, 2]
/-- Class L10 `(2,5,2,1)`, order b. -/
def wordL10b : List ℤ := [-2, 2, -1, -1, 2, -1, -1, 1, -1, 1]
/-- Class N10 `(4,3,1,2)`, order a. -/
def wordN10a : List ℤ := [-2, 1, -1, 1, -1, 1, -1, 1, -2, 2]
/-- Class N10 `(4,3,1,2)`, order b. -/
def wordN10b : List ℤ := [-2, 1, -1, 1, -1, 1, -2, 1, -1, 2]
/-- Class N10 `(4,3,1,2)`, order c. -/
def wordN10c : List ℤ := [-2, 1, -1, 1, -1, 1, -2, 2, -1, 1]
/-- Class N10 `(4,3,1,2)`, order d. -/
def wordN10d : List ℤ := [-2, 1, -1, 1, -2, 1, 1, -1, -1, 2]
/-- Class N10 `(4,3,1,2)`, order e. -/
def wordN10e : List ℤ := [-2, 1, -1, 1, -2, 2, -1, -1, 1, 1]
/-- Class M10 `(5,4,0,1)`, order a. -/
def wordM10a : List ℤ := [-2, 1, -1, 1, -1, 1, -1, -1, 1, 1]
/-- Class M10 `(5,4,0,1)`, order b. -/
def wordM10b : List ℤ := [-2, 1, -1, 1, -1, 1, -1, 1, -1, 1]
/-- Class M10 `(5,4,0,1)`, order c. -/
def wordM10c : List ℤ := [-2, 1, 1, -1, -1, 1, -1, 1, -1, 1]
/-- Class P10 `(3,6,1,0)`, order a. -/
def wordP10a : List ℤ := [-1, -1, 1, -1, 1, -1, -1, 1, -1, 2]
/-- Class P10 `(3,6,1,0)`, order b. -/
def wordP10b : List ℤ := [-1, -1, 1, -1, 1, -1, -1, 2, -1, 1]
/-- Class P10 `(3,6,1,0)`, order c. -/
def wordP10c : List ℤ := [-1, -1, 1, -1, 1, -1, 1, -1, -1, 2]

/-- The seventeen cyclic `J = 10` words that survive under `5q ≥ 2K - 1`, `5q ≠ 2K`. -/
def j10Words : List (List ℤ) :=
  [wordE10, wordK10a, wordK10b, wordK10c, wordL10a, wordL10b, wordN10a, wordN10b, wordN10c, wordN10d, wordN10e, wordM10a, wordM10b, wordM10c, wordP10a, wordP10b, wordP10c]

/-- Partial sums `0, w₀, w₀ + w₁, …` (the height profile read from a basepoint). -/
def levels (w : List ℤ) : List ℤ := w.scanl (· + ·) 0
/-- Heights shifted so that the minimum is `0`. -/
def normLevels (w : List ℤ) : List ℕ :=
  (levels w).map (fun x => (x - (levels w).foldl min 0).toNat)
/-- The normalized defect coefficient sum `C = ∑ |2^{H(r-1)} - 2^{H(r)}|`. -/
def defectSum (w : List ℤ) : ℕ :=
  ((normLevels w).zip (normLevels w).tail |>.map
    (fun p => Int.natAbs ((2 : ℤ) ^ p.1 - 2 ^ p.2))).sum
/-- Minimal defect sum over the `10` basepoints. -/
def minDefect (w : List ℤ) : ℕ := ((List.range 10).map (fun k => defectSum (w.rotate k))).foldl min 1000

/-- Minimal defect sums: `E10 = 28`; `K10 = 22, 20, 22`; `L10 = 17, 18`; `N10 = 16, 16, 18, 18, 18`;
`M10 = 13, 12, 14`; `P10 = 13, 15, 13`. -/
theorem minDefect_table :
    j10Words.map minDefect = [28, 22, 20, 22, 17, 18, 16, 16, 18, 18, 18, 13, 12, 14, 13, 15, 13] := by
  decide

/-- Every surviving word has minimal defect sum at most `28`, attained only by `E10`. -/
theorem minDefect_le : ∀ w ∈ j10Words, minDefect w ≤ 28 := by decide

/-- The classes M10 and P10 have minimal defect sum at most `15`. -/
theorem minDefect_MP_le :
    ∀ w ∈ [wordM10a, wordM10b, wordM10c, wordP10a, wordP10b, wordP10c], minDefect w ≤ 15 := by
  decide

/-- Bundled facts used by the generated case analysis (all derived from the model). -/
structure Ctx (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) : Prop where
  hq1 : 2 * q < K
  hq2 : K < 3 * q
  hA : 2 * K - 1 ≤ 5 * q
  hB : 5 * q ≠ 2 * K
  m0 : s 0 < s 1
  m1 : s 1 < s 2
  m2 : s 2 < s 3
  m3 : s 3 < s 4
  m4 : s 4 < s 5
  m5 : s 5 < s 6
  m6 : s 6 < s 7
  m7 : s 7 < s 8
  m8 : s 8 < s 9
  m9 : s 9 < s 10
  hlast : s 10 = s 0 + K
  j0 : H (s 0) - H (s 0 - 1) = v 0
  j1 : H (s 1) - H (s 1 - 1) = v 1
  j2 : H (s 2) - H (s 2 - 1) = v 2
  j3 : H (s 3) - H (s 3 - 1) = v 3
  j4 : H (s 4) - H (s 4 - 1) = v 4
  j5 : H (s 5) - H (s 5 - 1) = v 5
  j6 : H (s 6) - H (s 6 - 1) = v 6
  j7 : H (s 7) - H (s 7 - 1) = v 7
  j8 : H (s 8) - H (s 8 - 1) = v 8
  j9 : H (s 9) - H (s 9 - 1) = v 9
  n0 : v 0 ≠ 0
  n1 : v 1 ≠ 0
  n2 : v 2 ≠ 0
  n3 : v 3 ≠ 0
  n4 : v 4 ≠ 0
  n5 : v 5 ≠ 0
  n6 : v 6 ≠ 0
  n7 : v 7 ≠ 0
  n8 : v 8 ≠ 0
  n9 : v 9 ≠ 0
  k1 : v 0 ≤ v 1
  k2 : v 0 ≤ v 2
  k3 : v 0 ≤ v 3
  k4 : v 0 ≤ v 4
  k5 : v 0 ≤ v 5
  k6 : v 0 ≤ v 6
  k7 : v 0 ≤ v 7
  k8 : v 0 ≤ v 8
  k9 : v 0 ≤ v 9
  L0 : ∀ n x : ℤ, s 0 + n * K ≤ x → x < s 1 + n * K → H x = H (s 0) - n
  L1 : ∀ n x : ℤ, s 1 + n * K ≤ x → x < s 2 + n * K → H x = H (s 1) - n
  L2 : ∀ n x : ℤ, s 2 + n * K ≤ x → x < s 3 + n * K → H x = H (s 2) - n
  L3 : ∀ n x : ℤ, s 3 + n * K ≤ x → x < s 4 + n * K → H x = H (s 3) - n
  L4 : ∀ n x : ℤ, s 4 + n * K ≤ x → x < s 5 + n * K → H x = H (s 4) - n
  L5 : ∀ n x : ℤ, s 5 + n * K ≤ x → x < s 6 + n * K → H x = H (s 5) - n
  L6 : ∀ n x : ℤ, s 6 + n * K ≤ x → x < s 7 + n * K → H x = H (s 6) - n
  L7 : ∀ n x : ℤ, s 7 + n * K ≤ x → x < s 8 + n * K → H x = H (s 7) - n
  L8 : ∀ n x : ℤ, s 8 + n * K ≤ x → x < s 9 + n * K → H x = H (s 8) - n
  L9 : ∀ n x : ℤ, s 9 + n * K ≤ x → x < (s 0 + K) + n * K → H x = H (s 9) - n
  Wc : ∀ d e : ℤ, d + q = e → -1 ≤ H e - H d ∧ H e - H d ≤ 0
  p0 : H (s 0 - 1) = H (s 9) - (-1)
  p1 : H (s 1 - 1) = H (s 0) - 0
  p2 : H (s 2 - 1) = H (s 1) - 0
  p3 : H (s 3 - 1) = H (s 2) - 0
  p4 : H (s 4 - 1) = H (s 3) - 0
  p5 : H (s 5 - 1) = H (s 4) - 0
  p6 : H (s 6 - 1) = H (s 5) - 0
  p7 : H (s 7 - 1) = H (s 6) - 0
  p8 : H (s 8 - 1) = H (s 7) - 0
  p9 : H (s 9 - 1) = H (s 8) - 0
  loc2t : ∀ x : ℤ, x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))
  loc2u : ∀ x : ℤ, x < s 0 + (-1) * K ∨ s 0 + (1) * K ≤ x ∨ (x = s 0 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 9) - (-2)) ∨ (s 0 + (-1) * K < x ∧ x < s 1 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (x = s 1 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (s 1 + (-1) * K < x ∧ x < s 2 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (x = s 2 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (s 2 + (-1) * K < x ∧ x < s 3 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (x = s 3 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (s 3 + (-1) * K < x ∧ x < s 4 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (x = s 4 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (s 4 + (-1) * K < x ∧ x < s 5 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (x = s 5 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (s 5 + (-1) * K < x ∧ x < s 6 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (x = s 6 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (s 6 + (-1) * K < x ∧ x < s 7 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (x = s 7 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (s 7 + (-1) * K < x ∧ x < s 8 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (x = s 8 + (-1) * K ∧ H x = H (s 8) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (s 8 + (-1) * K < x ∧ x < s 9 + (-1) * K ∧ H x = H (s 8) - (-1) ∧ H (x - 1) = H (s 8) - (-1)) ∨ (x = s 9 + (-1) * K ∧ H x = H (s 9) - (-1) ∧ H (x - 1) = H (s 8) - (-1)) ∨ (s 9 + (-1) * K < x ∧ x < s 0 + (0) * K ∧ H x = H (s 9) - (-1) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0))

theorem T0 : ∃ w ∈ j10Words, [-3, 2, -1, 1, -2, 2, -2, 1, -1, 2] ~r w := ⟨wordE10, by decide, 0, by decide⟩
theorem T1 : ∃ w ∈ j10Words, [-2, 1, -2, 2, -1, 1, -2, 1, -1, 2] ~r w := ⟨wordK10c, by decide, 0, by decide⟩
theorem T2 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -2, 1, 1, -1, -1, 2] ~r w := ⟨wordN10d, by decide, 0, by decide⟩
theorem T3 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -2, 2, -2, 1, -1, 2] ~r w := ⟨wordK10b, by decide, 0, by decide⟩
theorem T4 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -2, 2, -1, -1, 1, 1] ~r w := ⟨wordN10e, by decide, 0, by decide⟩
theorem T5 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -2, 2, -1, 1, -2, 2] ~r w := ⟨wordK10a, by decide, 0, by decide⟩
theorem T6 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, -1, 2, -1, -1, 2] ~r w := ⟨wordL10a, by decide, 0, by decide⟩
theorem T7 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, 1, -2, 1, -1, 2] ~r w := ⟨wordN10b, by decide, 0, by decide⟩
theorem T8 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, 1, -2, 2, -1, 1] ~r w := ⟨wordN10c, by decide, 0, by decide⟩
theorem T9 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, 1, -1, -1, 1, 1] ~r w := ⟨wordM10a, by decide, 0, by decide⟩
theorem T10 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, 1, -1, 1, -2, 2] ~r w := ⟨wordN10a, by decide, 0, by decide⟩
theorem T11 : ∃ w ∈ j10Words, [-2, 1, -1, 1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordM10b, by decide, 0, by decide⟩
theorem T12 : ∃ w ∈ j10Words, [-2, 1, -1, 2, -3, 2, -1, 1, -2, 2] ~r w := ⟨wordE10, by decide, 4, by decide⟩
theorem T13 : ∃ w ∈ j10Words, [-2, 1, -1, 2, -2, 1, -2, 2, -1, 1] ~r w := ⟨wordK10c, by decide, 4, by decide⟩
theorem T14 : ∃ w ∈ j10Words, [-2, 1, -1, 2, -2, 1, -1, 1, -2, 2] ~r w := ⟨wordK10b, by decide, 4, by decide⟩
theorem T15 : ∃ w ∈ j10Words, [-2, 1, -1, 2, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordN10b, by decide, 4, by decide⟩
theorem T16 : ∃ w ∈ j10Words, [-2, 1, 1, -1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordM10c, by decide, 0, by decide⟩
theorem T17 : ∃ w ∈ j10Words, [-2, 1, 1, -1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordN10d, by decide, 6, by decide⟩
theorem T18 : ∃ w ∈ j10Words, [-2, 2, -2, 1, -1, 1, -2, 2, -1, 1] ~r w := ⟨wordK10a, by decide, 2, by decide⟩
theorem T19 : ∃ w ∈ j10Words, [-2, 2, -2, 1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordN10a, by decide, 2, by decide⟩
theorem T20 : ∃ w ∈ j10Words, [-2, 2, -2, 1, -1, 2, -3, 2, -1, 1] ~r w := ⟨wordE10, by decide, 6, by decide⟩
theorem T21 : ∃ w ∈ j10Words, [-2, 2, -2, 1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordK10b, by decide, 6, by decide⟩
theorem T22 : ∃ w ∈ j10Words, [-2, 2, -1, -1, 1, 1, -2, 1, -1, 1] ~r w := ⟨wordN10e, by decide, 6, by decide⟩
theorem T23 : ∃ w ∈ j10Words, [-2, 2, -1, -1, 2, -1, -1, 1, -1, 1] ~r w := ⟨wordL10b, by decide, 0, by decide⟩
theorem T24 : ∃ w ∈ j10Words, [-2, 2, -1, 1, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordN10c, by decide, 4, by decide⟩
theorem T25 : ∃ w ∈ j10Words, [-2, 2, -1, 1, -2, 1, -1, 2, -2, 1] ~r w := ⟨wordK10c, by decide, 8, by decide⟩
theorem T26 : ∃ w ∈ j10Words, [-2, 2, -1, 1, -2, 2, -2, 1, -1, 1] ~r w := ⟨wordK10a, by decide, 6, by decide⟩
theorem T27 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 1, -2, 2, -1, -1, 2] ~r w := ⟨wordL10b, by decide, 5, by decide⟩
theorem T28 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 1, -1, -1, 1, -1, 2] ~r w := ⟨wordP10a, by decide, 0, by decide⟩
theorem T29 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 1, -1, -1, 2, -1, 1] ~r w := ⟨wordP10b, by decide, 0, by decide⟩
theorem T30 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 1, -1, 1, -2, 1, 1] ~r w := ⟨wordM10c, by decide, 7, by decide⟩
theorem T31 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 1, -1, 1, -1, -1, 2] ~r w := ⟨wordP10c, by decide, 0, by decide⟩
theorem T32 : ∃ w ∈ j10Words, [-1, -1, 1, -1, 2, -1, -1, 1, -1, 1] ~r w := ⟨wordP10a, by decide, 5, by decide⟩
theorem T33 : ∃ w ∈ j10Words, [-1, -1, 1, 1, -2, 1, -1, 1, -2, 2] ~r w := ⟨wordN10e, by decide, 4, by decide⟩
theorem T34 : ∃ w ∈ j10Words, [-1, -1, 1, 1, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordM10a, by decide, 4, by decide⟩
theorem T35 : ∃ w ∈ j10Words, [-1, -1, 2, -2, 1, -1, 1, -2, 1, 1] ~r w := ⟨wordN10d, by decide, 3, by decide⟩
theorem T36 : ∃ w ∈ j10Words, [-1, -1, 2, -2, 1, -1, 1, -1, -1, 2] ~r w := ⟨wordL10a, by decide, 3, by decide⟩
theorem T37 : ∃ w ∈ j10Words, [-1, -1, 2, -1, -1, 1, -1, 1, -2, 2] ~r w := ⟨wordL10b, by decide, 8, by decide⟩
theorem T38 : ∃ w ∈ j10Words, [-1, -1, 2, -1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordP10c, by decide, 3, by decide⟩
theorem T39 : ∃ w ∈ j10Words, [-1, -1, 2, -1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordL10a, by decide, 6, by decide⟩
theorem T40 : ∃ w ∈ j10Words, [-1, -1, 2, -1, 1, -1, -1, 1, -1, 1] ~r w := ⟨wordP10b, by decide, 5, by decide⟩
theorem T41 : ∃ w ∈ j10Words, [-1, 1, -2, 1, -1, 1, -1, 1, -2, 2] ~r w := ⟨wordN10c, by decide, 2, by decide⟩
theorem T42 : ∃ w ∈ j10Words, [-1, 1, -2, 1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordM10b, by decide, 2, by decide⟩
theorem T43 : ∃ w ∈ j10Words, [-1, 1, -2, 1, -1, 2, -2, 1, -2, 2] ~r w := ⟨wordK10c, by decide, 6, by decide⟩
theorem T44 : ∃ w ∈ j10Words, [-1, 1, -2, 1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordN10b, by decide, 6, by decide⟩
theorem T45 : ∃ w ∈ j10Words, [-1, 1, -2, 1, 1, -1, -1, 1, -1, 1] ~r w := ⟨wordM10c, by decide, 2, by decide⟩
theorem T46 : ∃ w ∈ j10Words, [-1, 1, -2, 1, 1, -1, -1, 2, -2, 1] ~r w := ⟨wordN10d, by decide, 8, by decide⟩
theorem T47 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -2, 1, -1, 1, -2, 2] ~r w := ⟨wordK10a, by decide, 4, by decide⟩
theorem T48 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordN10a, by decide, 4, by decide⟩
theorem T49 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -2, 1, -1, 2, -3, 2] ~r w := ⟨wordE10, by decide, 8, by decide⟩
theorem T50 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -2, 1, -1, 2, -2, 1] ~r w := ⟨wordK10b, by decide, 8, by decide⟩
theorem T51 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -1, -1, 1, 1, -2, 1] ~r w := ⟨wordN10e, by decide, 8, by decide⟩
theorem T52 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -1, -1, 2, -1, -1, 1] ~r w := ⟨wordL10b, by decide, 2, by decide⟩
theorem T53 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -1, 1, -2, 1, -1, 1] ~r w := ⟨wordN10c, by decide, 6, by decide⟩
theorem T54 : ∃ w ∈ j10Words, [-1, 1, -2, 2, -1, 1, -2, 2, -2, 1] ~r w := ⟨wordK10a, by decide, 8, by decide⟩
theorem T55 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 1, -1, 1, -1, -1, 2] ~r w := ⟨wordP10b, by decide, 2, by decide⟩
theorem T56 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 1, -1, 2, -1, -1, 1] ~r w := ⟨wordP10a, by decide, 7, by decide⟩
theorem T57 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 1, 1, -2, 1, -1, 1] ~r w := ⟨wordM10a, by decide, 6, by decide⟩
theorem T58 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 2, -1, -1, 1, -1, 1] ~r w := ⟨wordP10c, by decide, 5, by decide⟩
theorem T59 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 2, -1, -1, 2, -2, 1] ~r w := ⟨wordL10a, by decide, 8, by decide⟩
theorem T60 : ∃ w ∈ j10Words, [-1, 1, -1, -1, 2, -1, 1, -1, -1, 1] ~r w := ⟨wordP10b, by decide, 7, by decide⟩
theorem T61 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordM10b, by decide, 4, by decide⟩
theorem T62 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 1, -1, 2, -2, 1] ~r w := ⟨wordN10b, by decide, 8, by decide⟩
theorem T63 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 1, 1, -1, -1, 1] ~r w := ⟨wordM10c, by decide, 4, by decide⟩
theorem T64 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 2, -2, 1, -1, 1] ~r w := ⟨wordN10a, by decide, 6, by decide⟩
theorem T65 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 2, -1, -1, 2, -1] ~r w := ⟨wordL10b, by decide, 4, by decide⟩
theorem T66 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -2, 2, -1, 1, -2, 1] ~r w := ⟨wordN10c, by decide, 8, by decide⟩
theorem T67 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, -1, 1, -1, 2, -1] ~r w := ⟨wordP10a, by decide, 9, by decide⟩
theorem T68 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, -1, 1, 1, -2, 1] ~r w := ⟨wordM10a, by decide, 8, by decide⟩
theorem T69 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, -1, 2, -1, -1, 1] ~r w := ⟨wordP10c, by decide, 7, by decide⟩
theorem T70 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, -1, 2, -1, 1, -1] ~r w := ⟨wordP10b, by decide, 9, by decide⟩
theorem T71 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, 1, -2, 1, -1, 1] ~r w := ⟨wordM10b, by decide, 6, by decide⟩
theorem T72 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, 1, -2, 1, 1, -1] ~r w := ⟨wordM10c, by decide, 6, by decide⟩
theorem T73 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, 1, -2, 2, -2, 1] ~r w := ⟨wordN10a, by decide, 8, by decide⟩
theorem T74 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, 1, -1, -1, 2, -1] ~r w := ⟨wordP10c, by decide, 9, by decide⟩
theorem T75 : ∃ w ∈ j10Words, [-1, 1, -1, 1, -1, 1, -1, 1, -2, 1] ~r w := ⟨wordM10b, by decide, 8, by decide⟩
theorem T76 : ∃ w ∈ j10Words, [-1, 1, -1, 2, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordP10a, by decide, 4, by decide⟩
theorem T77 : ∃ w ∈ j10Words, [-1, 1, 1, -2, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordN10e, by decide, 3, by decide⟩
theorem T78 : ∃ w ∈ j10Words, [-1, 1, 1, -2, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordM10a, by decide, 3, by decide⟩
theorem T79 : ∃ w ∈ j10Words, [-1, 2, -3, 2, -1, 1, -2, 2, -2, 1] ~r w := ⟨wordE10, by decide, 2, by decide⟩
theorem T80 : ∃ w ∈ j10Words, [-1, 2, -2, 1, -2, 2, -1, 1, -2, 1] ~r w := ⟨wordK10c, by decide, 2, by decide⟩
theorem T81 : ∃ w ∈ j10Words, [-1, 2, -2, 1, -1, 1, -2, 1, 1, -1] ~r w := ⟨wordN10d, by decide, 2, by decide⟩
theorem T82 : ∃ w ∈ j10Words, [-1, 2, -2, 1, -1, 1, -2, 2, -2, 1] ~r w := ⟨wordK10b, by decide, 2, by decide⟩
theorem T83 : ∃ w ∈ j10Words, [-1, 2, -2, 1, -1, 1, -1, -1, 2, -1] ~r w := ⟨wordL10a, by decide, 2, by decide⟩
theorem T84 : ∃ w ∈ j10Words, [-1, 2, -2, 1, -1, 1, -1, 1, -2, 1] ~r w := ⟨wordN10b, by decide, 2, by decide⟩
theorem T85 : ∃ w ∈ j10Words, [-1, 2, -1, -1, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordL10b, by decide, 7, by decide⟩
theorem T86 : ∃ w ∈ j10Words, [-1, 2, -1, -1, 1, -1, 1, -1, -1, 1] ~r w := ⟨wordP10a, by decide, 2, by decide⟩
theorem T87 : ∃ w ∈ j10Words, [-1, 2, -1, -1, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordP10c, by decide, 2, by decide⟩
theorem T88 : ∃ w ∈ j10Words, [-1, 2, -1, -1, 2, -2, 1, -1, 1, -1] ~r w := ⟨wordL10a, by decide, 5, by decide⟩
theorem T89 : ∃ w ∈ j10Words, [-1, 2, -1, 1, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordP10b, by decide, 4, by decide⟩
theorem T90 : ∃ w ∈ j10Words, [1, -2, 1, -1, 1, -2, 2, -1, -1, 1] ~r w := ⟨wordN10e, by decide, 1, by decide⟩
theorem T91 : ∃ w ∈ j10Words, [1, -2, 1, -1, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordN10c, by decide, 1, by decide⟩
theorem T92 : ∃ w ∈ j10Words, [1, -2, 1, -1, 1, -1, 1, -1, -1, 1] ~r w := ⟨wordM10a, by decide, 1, by decide⟩
theorem T93 : ∃ w ∈ j10Words, [1, -2, 1, -1, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordM10b, by decide, 1, by decide⟩
theorem T94 : ∃ w ∈ j10Words, [1, -2, 1, -1, 2, -2, 1, -2, 2, -1] ~r w := ⟨wordK10c, by decide, 5, by decide⟩
theorem T95 : ∃ w ∈ j10Words, [1, -2, 1, -1, 2, -2, 1, -1, 1, -1] ~r w := ⟨wordN10b, by decide, 5, by decide⟩
theorem T96 : ∃ w ∈ j10Words, [1, -2, 1, 1, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordM10c, by decide, 1, by decide⟩
theorem T97 : ∃ w ∈ j10Words, [1, -2, 1, 1, -1, -1, 2, -2, 1, -1] ~r w := ⟨wordN10d, by decide, 7, by decide⟩
theorem T98 : ∃ w ∈ j10Words, [1, -2, 2, -2, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordK10a, by decide, 3, by decide⟩
theorem T99 : ∃ w ∈ j10Words, [1, -2, 2, -2, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordN10a, by decide, 3, by decide⟩
theorem T100 : ∃ w ∈ j10Words, [1, -2, 2, -2, 1, -1, 2, -3, 2, -1] ~r w := ⟨wordE10, by decide, 7, by decide⟩
theorem T101 : ∃ w ∈ j10Words, [1, -2, 2, -2, 1, -1, 2, -2, 1, -1] ~r w := ⟨wordK10b, by decide, 7, by decide⟩
theorem T102 : ∃ w ∈ j10Words, [1, -2, 2, -1, -1, 1, 1, -2, 1, -1] ~r w := ⟨wordN10e, by decide, 7, by decide⟩
theorem T103 : ∃ w ∈ j10Words, [1, -2, 2, -1, -1, 2, -1, -1, 1, -1] ~r w := ⟨wordL10b, by decide, 1, by decide⟩
theorem T104 : ∃ w ∈ j10Words, [1, -2, 2, -1, 1, -2, 1, -1, 1, -1] ~r w := ⟨wordN10c, by decide, 5, by decide⟩
theorem T105 : ∃ w ∈ j10Words, [1, -2, 2, -1, 1, -2, 1, -1, 2, -2] ~r w := ⟨wordK10c, by decide, 9, by decide⟩
theorem T106 : ∃ w ∈ j10Words, [1, -2, 2, -1, 1, -2, 2, -2, 1, -1] ~r w := ⟨wordK10a, by decide, 7, by decide⟩
theorem T107 : ∃ w ∈ j10Words, [1, -1, -1, 1, -1, 1, -1, -1, 2, -1] ~r w := ⟨wordP10b, by decide, 1, by decide⟩
theorem T108 : ∃ w ∈ j10Words, [1, -1, -1, 1, -1, 1, -1, 1, -2, 1] ~r w := ⟨wordM10c, by decide, 8, by decide⟩
theorem T109 : ∃ w ∈ j10Words, [1, -1, -1, 1, -1, 2, -1, -1, 1, -1] ~r w := ⟨wordP10a, by decide, 6, by decide⟩
theorem T110 : ∃ w ∈ j10Words, [1, -1, -1, 1, 1, -2, 1, -1, 1, -1] ~r w := ⟨wordM10a, by decide, 5, by decide⟩
theorem T111 : ∃ w ∈ j10Words, [1, -1, -1, 2, -2, 1, -1, 1, -2, 1] ~r w := ⟨wordN10d, by decide, 4, by decide⟩
theorem T112 : ∃ w ∈ j10Words, [1, -1, -1, 2, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordP10c, by decide, 4, by decide⟩
theorem T113 : ∃ w ∈ j10Words, [1, -1, -1, 2, -1, -1, 2, -2, 1, -1] ~r w := ⟨wordL10a, by decide, 7, by decide⟩
theorem T114 : ∃ w ∈ j10Words, [1, -1, -1, 2, -1, 1, -1, -1, 1, -1] ~r w := ⟨wordP10b, by decide, 6, by decide⟩
theorem T115 : ∃ w ∈ j10Words, [1, -1, 1, -2, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordM10b, by decide, 3, by decide⟩
theorem T116 : ∃ w ∈ j10Words, [1, -1, 1, -2, 1, -1, 2, -2, 1, -1] ~r w := ⟨wordN10b, by decide, 7, by decide⟩
theorem T117 : ∃ w ∈ j10Words, [1, -1, 1, -2, 1, 1, -1, -1, 1, -1] ~r w := ⟨wordM10c, by decide, 3, by decide⟩
theorem T118 : ∃ w ∈ j10Words, [1, -1, 1, -2, 1, 1, -1, -1, 2, -2] ~r w := ⟨wordN10d, by decide, 9, by decide⟩
theorem T119 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -2, 1, -1, 1, -1] ~r w := ⟨wordN10a, by decide, 5, by decide⟩
theorem T120 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -2, 1, -1, 2, -2] ~r w := ⟨wordK10b, by decide, 9, by decide⟩
theorem T121 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -1, -1, 1, 1, -2] ~r w := ⟨wordN10e, by decide, 9, by decide⟩
theorem T122 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -1, -1, 2, -1, -1] ~r w := ⟨wordL10b, by decide, 3, by decide⟩
theorem T123 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -1, 1, -2, 1, -1] ~r w := ⟨wordN10c, by decide, 7, by decide⟩
theorem T124 : ∃ w ∈ j10Words, [1, -1, 1, -2, 2, -1, 1, -2, 2, -2] ~r w := ⟨wordK10a, by decide, 9, by decide⟩
theorem T125 : ∃ w ∈ j10Words, [1, -1, 1, -1, -1, 1, -1, 2, -1, -1] ~r w := ⟨wordP10a, by decide, 8, by decide⟩
theorem T126 : ∃ w ∈ j10Words, [1, -1, 1, -1, -1, 1, 1, -2, 1, -1] ~r w := ⟨wordM10a, by decide, 7, by decide⟩
theorem T127 : ∃ w ∈ j10Words, [1, -1, 1, -1, -1, 2, -1, -1, 1, -1] ~r w := ⟨wordP10c, by decide, 6, by decide⟩
theorem T128 : ∃ w ∈ j10Words, [1, -1, 1, -1, -1, 2, -1, -1, 2, -2] ~r w := ⟨wordL10a, by decide, 9, by decide⟩
theorem T129 : ∃ w ∈ j10Words, [1, -1, 1, -1, -1, 2, -1, 1, -1, -1] ~r w := ⟨wordP10b, by decide, 8, by decide⟩
theorem T130 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -2, 1, -1, 1, -1] ~r w := ⟨wordM10b, by decide, 5, by decide⟩
theorem T131 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -2, 1, -1, 2, -2] ~r w := ⟨wordN10b, by decide, 9, by decide⟩
theorem T132 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -2, 1, 1, -1, -1] ~r w := ⟨wordM10c, by decide, 5, by decide⟩
theorem T133 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -2, 2, -2, 1, -1] ~r w := ⟨wordN10a, by decide, 7, by decide⟩
theorem T134 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -2, 2, -1, 1, -2] ~r w := ⟨wordN10c, by decide, 9, by decide⟩
theorem T135 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -1, -1, 1, 1, -2] ~r w := ⟨wordM10a, by decide, 9, by decide⟩
theorem T136 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -1, -1, 2, -1, -1] ~r w := ⟨wordP10c, by decide, 8, by decide⟩
theorem T137 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -1, 1, -2, 1, -1] ~r w := ⟨wordM10b, by decide, 7, by decide⟩
theorem T138 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -1, 1, -2, 2, -2] ~r w := ⟨wordN10a, by decide, 9, by decide⟩
theorem T139 : ∃ w ∈ j10Words, [1, -1, 1, -1, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordM10b, by decide, 9, by decide⟩
theorem T140 : ∃ w ∈ j10Words, [1, -1, 2, -3, 2, -1, 1, -2, 2, -2] ~r w := ⟨wordE10, by decide, 3, by decide⟩
theorem T141 : ∃ w ∈ j10Words, [1, -1, 2, -2, 1, -2, 2, -1, 1, -2] ~r w := ⟨wordK10c, by decide, 3, by decide⟩
theorem T142 : ∃ w ∈ j10Words, [1, -1, 2, -2, 1, -1, 1, -2, 2, -2] ~r w := ⟨wordK10b, by decide, 3, by decide⟩
theorem T143 : ∃ w ∈ j10Words, [1, -1, 2, -2, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordN10b, by decide, 3, by decide⟩
theorem T144 : ∃ w ∈ j10Words, [1, -1, 2, -1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordP10a, by decide, 3, by decide⟩
theorem T145 : ∃ w ∈ j10Words, [1, 1, -2, 1, -1, 1, -2, 2, -1, -1] ~r w := ⟨wordN10e, by decide, 2, by decide⟩
theorem T146 : ∃ w ∈ j10Words, [1, 1, -2, 1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordM10a, by decide, 2, by decide⟩
theorem T147 : ∃ w ∈ j10Words, [1, 1, -1, -1, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordM10c, by decide, 9, by decide⟩
theorem T148 : ∃ w ∈ j10Words, [1, 1, -1, -1, 2, -2, 1, -1, 1, -2] ~r w := ⟨wordN10d, by decide, 5, by decide⟩
theorem T149 : ∃ w ∈ j10Words, [2, -3, 2, -1, 1, -2, 2, -2, 1, -1] ~r w := ⟨wordE10, by decide, 1, by decide⟩
theorem T150 : ∃ w ∈ j10Words, [2, -2, 1, -2, 2, -1, 1, -2, 1, -1] ~r w := ⟨wordK10c, by decide, 1, by decide⟩
theorem T151 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -2, 1, 1, -1, -1] ~r w := ⟨wordN10d, by decide, 1, by decide⟩
theorem T152 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -2, 2, -2, 1, -1] ~r w := ⟨wordK10b, by decide, 1, by decide⟩
theorem T153 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -2, 2, -1, 1, -2] ~r w := ⟨wordK10a, by decide, 1, by decide⟩
theorem T154 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -1, -1, 2, -1, -1] ~r w := ⟨wordL10a, by decide, 1, by decide⟩
theorem T155 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -1, 1, -2, 1, -1] ~r w := ⟨wordN10b, by decide, 1, by decide⟩
theorem T156 : ∃ w ∈ j10Words, [2, -2, 1, -1, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordN10a, by decide, 1, by decide⟩
theorem T157 : ∃ w ∈ j10Words, [2, -2, 1, -1, 2, -3, 2, -1, 1, -2] ~r w := ⟨wordE10, by decide, 5, by decide⟩
theorem T158 : ∃ w ∈ j10Words, [2, -2, 1, -1, 2, -2, 1, -1, 1, -2] ~r w := ⟨wordK10b, by decide, 5, by decide⟩
theorem T159 : ∃ w ∈ j10Words, [2, -1, -1, 1, -1, 1, -2, 2, -1, -1] ~r w := ⟨wordL10b, by decide, 6, by decide⟩
theorem T160 : ∃ w ∈ j10Words, [2, -1, -1, 1, -1, 1, -1, -1, 1, -1] ~r w := ⟨wordP10a, by decide, 1, by decide⟩
theorem T161 : ∃ w ∈ j10Words, [2, -1, -1, 1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordP10c, by decide, 1, by decide⟩
theorem T162 : ∃ w ∈ j10Words, [2, -1, -1, 1, 1, -2, 1, -1, 1, -2] ~r w := ⟨wordN10e, by decide, 5, by decide⟩
theorem T163 : ∃ w ∈ j10Words, [2, -1, -1, 2, -2, 1, -1, 1, -1, -1] ~r w := ⟨wordL10a, by decide, 4, by decide⟩
theorem T164 : ∃ w ∈ j10Words, [2, -1, -1, 2, -1, -1, 1, -1, 1, -2] ~r w := ⟨wordL10b, by decide, 9, by decide⟩
theorem T165 : ∃ w ∈ j10Words, [2, -1, 1, -2, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordN10c, by decide, 3, by decide⟩
theorem T166 : ∃ w ∈ j10Words, [2, -1, 1, -2, 1, -1, 2, -2, 1, -2] ~r w := ⟨wordK10c, by decide, 7, by decide⟩
theorem T167 : ∃ w ∈ j10Words, [2, -1, 1, -2, 2, -2, 1, -1, 1, -2] ~r w := ⟨wordK10a, by decide, 5, by decide⟩
theorem T168 : ∃ w ∈ j10Words, [2, -1, 1, -2, 2, -2, 1, -1, 2, -3] ~r w := ⟨wordE10, by decide, 9, by decide⟩
theorem T169 : ∃ w ∈ j10Words, [2, -1, 1, -1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordP10b, by decide, 3, by decide⟩

end J10CycleWords
