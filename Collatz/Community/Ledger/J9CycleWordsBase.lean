import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ClearExcept

/-!
# `J = 9` cycle words: base definitions

Shared preamble for the formal classification of `J = 9` `{1, 2}`-cycle words (see
`Collatz.Community.Ledger.J9CycleWords` for the main theorem): segment lemmas for the
level-function model, the nine surviving words, their defect sums, and the bundled context `Ctx`
used by the machine-generated case analysis in the `J9CycleWordsP*` files.
-/

namespace J9CycleWords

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

theorem seg (hflat : ∀ j < 9, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 9) (m : ℕ) (hm : s j + m < s (j+1)) : H (s j + m) = H (s j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h := hflat j hj (s j + (m+1:ℕ)) (by push_cast; omega) (by omega)
      rw [h, show s j + ((m+1:ℕ):ℤ) - 1 = s j + m by push_cast; ring]
      exact ih (by omega)

theorem loc (hper : ∀ x, H (x + K) = H x - 1)
    (hflat : ∀ j < 9, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 9) (n x : ℤ) (h1 : s j + n * K ≤ x) (h2 : x < s (j+1) + n * K) :
    H x = H (s j) - n := by
  have e := per_int hper n (x - n * K)
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x - n * K = s j + m := ⟨(x - n*K - s j).toNat, by omega⟩
  rw [hm, seg hflat j hj m (by omega)]

end Model

/-- Class A9 `(2,3,2,2)`. -/
def wordA9 : List ℤ := [-2, 1, -1, 1, -2, 2, -1, -1, 2]
/-- Class B9 `(3,4,1,1)`, first order. -/
def wordB9a : List ℤ := [-2, 1, -1, 1, -1, 1, -1, -1, 2]
/-- Class B9 `(3,4,1,1)`, second order. -/
def wordB9b : List ℤ := [-2, 2, -1, -1, 1, -1, 1, -1, 1]
/-- Class D9 `(5,2,0,2)`. -/
def wordD9 : List ℤ := [-2, 1, -1, 1, -1, 1, -2, 1, 1]
/-- Class C9 `(4,5,0,0)`: the alternating order. -/
def wordC9a : List ℤ := [-1, 1, -1, 1, -1, 1, -1, 1, -1]
/-- Class C9 `(4,5,0,0)`, order b. -/
def wordC9b : List ℤ := [-1, -1, 1, -1, 1, -1, -1, 1, 1]
/-- Class C9 `(4,5,0,0)`, order c. -/
def wordC9c : List ℤ := [-1, -1, -1, 1, 1, -1, -1, 1, 1]
/-- Class C9 `(4,5,0,0)`, order d. -/
def wordC9d : List ℤ := [-1, -1, 1, -1, -1, 1, 1, -1, 1]
/-- Class C9 `(4,5,0,0)`, order e. -/
def wordC9e : List ℤ := [-1, -1, 1, -1, -1, 1, -1, 1, 1]

/-- The nine cyclic `J = 9` words that survive under `5q ≥ 2K - 1`. -/
def j9Words : List (List ℤ) :=
  [wordA9, wordB9a, wordB9b, wordD9, wordC9a, wordC9b, wordC9c, wordC9d, wordC9e]

/-- Partial sums `0, w₀, w₀ + w₁, …` (the height profile read from a basepoint). -/
def levels (w : List ℤ) : List ℤ := w.scanl (· + ·) 0
/-- Heights shifted so that the minimum is `0`. -/
def normLevels (w : List ℤ) : List ℕ :=
  (levels w).map (fun x => (x - (levels w).foldl min 0).toNat)
/-- The normalized defect coefficient sum `C = ∑ |2^{H(r-1)} - 2^{H(r)}|`. -/
def defectSum (w : List ℤ) : ℕ :=
  ((normLevels w).zip (normLevels w).tail |>.map
    (fun p => Int.natAbs ((2 : ℤ) ^ p.1 - 2 ^ p.2))).sum
/-- Minimal defect sum over the `9` basepoints. -/
def minDefect (w : List ℤ) : ℕ := ((List.range 9).map (fun k => defectSum (w.rotate k))).foldl min 1000

/-- Minimal defect sums: `A9 = 18`, `B9 = 13, 14`, `D9 = 14`, `C9 ∈ {9, 11, 13}`
(`9` exactly for the alternating order). -/
theorem minDefect_table :
    j9Words.map minDefect = [18, 13, 14, 14, 9, 11, 13, 13, 11] := by decide

/-- Every surviving word has minimal defect sum at most `18`, attained by `A9`. -/
theorem minDefect_le : ∀ w ∈ j9Words, minDefect w ≤ 18 := by decide

/-- Bundled facts used by the generated case analysis (all derived from the model). -/
structure Ctx (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) : Prop where
  hq1 : 2 * q < K
  hq2 : K < 3 * q
  hA : 2 * K - 1 ≤ 5 * q
  m0 : s 0 < s 1
  m1 : s 1 < s 2
  m2 : s 2 < s 3
  m3 : s 3 < s 4
  m4 : s 4 < s 5
  m5 : s 5 < s 6
  m6 : s 6 < s 7
  m7 : s 7 < s 8
  m8 : s 8 < s 9
  hlast : s 9 = s 0 + K
  j0 : H (s 0) - H (s 0 - 1) = v 0
  j1 : H (s 1) - H (s 1 - 1) = v 1
  j2 : H (s 2) - H (s 2 - 1) = v 2
  j3 : H (s 3) - H (s 3 - 1) = v 3
  j4 : H (s 4) - H (s 4 - 1) = v 4
  j5 : H (s 5) - H (s 5 - 1) = v 5
  j6 : H (s 6) - H (s 6 - 1) = v 6
  j7 : H (s 7) - H (s 7 - 1) = v 7
  j8 : H (s 8) - H (s 8 - 1) = v 8
  n0 : v 0 ≠ 0
  n1 : v 1 ≠ 0
  n2 : v 2 ≠ 0
  n3 : v 3 ≠ 0
  n4 : v 4 ≠ 0
  n5 : v 5 ≠ 0
  n6 : v 6 ≠ 0
  n7 : v 7 ≠ 0
  n8 : v 8 ≠ 0
  k1 : v 0 ≤ v 1
  k2 : v 0 ≤ v 2
  k3 : v 0 ≤ v 3
  k4 : v 0 ≤ v 4
  k5 : v 0 ≤ v 5
  k6 : v 0 ≤ v 6
  k7 : v 0 ≤ v 7
  k8 : v 0 ≤ v 8
  L0 : ∀ n x : ℤ, s 0 + n * K ≤ x → x < s 1 + n * K → H x = H (s 0) - n
  L1 : ∀ n x : ℤ, s 1 + n * K ≤ x → x < s 2 + n * K → H x = H (s 1) - n
  L2 : ∀ n x : ℤ, s 2 + n * K ≤ x → x < s 3 + n * K → H x = H (s 2) - n
  L3 : ∀ n x : ℤ, s 3 + n * K ≤ x → x < s 4 + n * K → H x = H (s 3) - n
  L4 : ∀ n x : ℤ, s 4 + n * K ≤ x → x < s 5 + n * K → H x = H (s 4) - n
  L5 : ∀ n x : ℤ, s 5 + n * K ≤ x → x < s 6 + n * K → H x = H (s 5) - n
  L6 : ∀ n x : ℤ, s 6 + n * K ≤ x → x < s 7 + n * K → H x = H (s 6) - n
  L7 : ∀ n x : ℤ, s 7 + n * K ≤ x → x < s 8 + n * K → H x = H (s 7) - n
  L8 : ∀ n x : ℤ, s 8 + n * K ≤ x → x < (s 0 + K) + n * K → H x = H (s 8) - n
  Wc : ∀ d e : ℤ, d + q = e → -1 ≤ H e - H d ∧ H e - H d ≤ 0
  p0 : H (s 0 - 1) = H (s 8) - (-1)
  p1 : H (s 1 - 1) = H (s 0) - 0
  p2 : H (s 2 - 1) = H (s 1) - 0
  p3 : H (s 3 - 1) = H (s 2) - 0
  p4 : H (s 4 - 1) = H (s 3) - 0
  p5 : H (s 5 - 1) = H (s 4) - 0
  p6 : H (s 6 - 1) = H (s 5) - 0
  p7 : H (s 7 - 1) = H (s 6) - 0
  p8 : H (s 8 - 1) = H (s 7) - 0
  loc2t : ∀ x : ℤ, x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 8) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1))
  loc2u : ∀ x : ℤ, x < s 0 + (-1) * K ∨ s 0 + (1) * K ≤ x ∨ (x = s 0 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 8) - (-2)) ∨ (s 0 + (-1) * K < x ∧ x < s 1 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (x = s 1 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (s 1 + (-1) * K < x ∧ x < s 2 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (x = s 2 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (s 2 + (-1) * K < x ∧ x < s 3 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (x = s 3 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (s 3 + (-1) * K < x ∧ x < s 4 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (x = s 4 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (s 4 + (-1) * K < x ∧ x < s 5 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (x = s 5 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (s 5 + (-1) * K < x ∧ x < s 6 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (x = s 6 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (s 6 + (-1) * K < x ∧ x < s 7 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (x = s 7 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (s 7 + (-1) * K < x ∧ x < s 8 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (x = s 8 + (-1) * K ∧ H x = H (s 8) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (s 8 + (-1) * K < x ∧ x < s 0 + (0) * K ∧ H x = H (s 8) - (-1) ∧ H (x - 1) = H (s 8) - (-1)) ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 8) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0))

theorem T0 : ∃ w ∈ j9Words, [-2, 1, -1, 1, -2, 2, -1, -1, 2] ~r w := ⟨wordA9, by decide, 0, by decide⟩
theorem T1 : ∃ w ∈ j9Words, [-2, 1, -1, 1, -1, 1, -2, 1, 1] ~r w := ⟨wordD9, by decide, 0, by decide⟩
theorem T2 : ∃ w ∈ j9Words, [-2, 1, -1, 1, -1, 1, -1, -1, 2] ~r w := ⟨wordB9a, by decide, 0, by decide⟩
theorem T3 : ∃ w ∈ j9Words, [-2, 1, 1, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordD9, by decide, 3, by decide⟩
theorem T4 : ∃ w ∈ j9Words, [-2, 2, -1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordB9b, by decide, 0, by decide⟩
theorem T5 : ∃ w ∈ j9Words, [-2, 2, -1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordA9, by decide, 5, by decide⟩
theorem T6 : ∃ w ∈ j9Words, [-1, -1, -1, 1, 1, -1, -1, 1, 1] ~r w := ⟨wordC9c, by decide, 0, by decide⟩
theorem T7 : ∃ w ∈ j9Words, [-1, -1, 1, -1, -1, 1, -1, 1, 1] ~r w := ⟨wordC9e, by decide, 0, by decide⟩
theorem T8 : ∃ w ∈ j9Words, [-1, -1, 1, -1, -1, 1, 1, -1, 1] ~r w := ⟨wordC9d, by decide, 0, by decide⟩
theorem T9 : ∃ w ∈ j9Words, [-1, -1, 1, -1, 1, -1, -1, 1, 1] ~r w := ⟨wordC9b, by decide, 0, by decide⟩
theorem T10 : ∃ w ∈ j9Words, [-1, -1, 1, -1, 1, -1, 1, -2, 2] ~r w := ⟨wordB9b, by decide, 7, by decide⟩
theorem T11 : ∃ w ∈ j9Words, [-1, -1, 1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordC9a, by decide, 1, by decide⟩
theorem T12 : ∃ w ∈ j9Words, [-1, -1, 1, -1, 1, 1, -1, -1, 1] ~r w := ⟨wordC9e, by decide, 6, by decide⟩
theorem T13 : ∃ w ∈ j9Words, [-1, -1, 1, 1, -1, -1, -1, 1, 1] ~r w := ⟨wordC9c, by decide, 4, by decide⟩
theorem T14 : ∃ w ∈ j9Words, [-1, -1, 1, 1, -1, -1, 1, -1, 1] ~r w := ⟨wordC9b, by decide, 4, by decide⟩
theorem T15 : ∃ w ∈ j9Words, [-1, -1, 1, 1, -1, -1, 1, 1, -1] ~r w := ⟨wordC9c, by decide, 8, by decide⟩
theorem T16 : ∃ w ∈ j9Words, [-1, -1, 1, 1, -1, 1, -1, -1, 1] ~r w := ⟨wordC9d, by decide, 6, by decide⟩
theorem T17 : ∃ w ∈ j9Words, [-1, -1, 2, -2, 1, -1, 1, -2, 2] ~r w := ⟨wordA9, by decide, 3, by decide⟩
theorem T18 : ∃ w ∈ j9Words, [-1, -1, 2, -2, 1, -1, 1, -1, 1] ~r w := ⟨wordB9a, by decide, 3, by decide⟩
theorem T19 : ∃ w ∈ j9Words, [-1, 1, -2, 1, 1, -2, 1, -1, 1] ~r w := ⟨wordD9, by decide, 5, by decide⟩
theorem T20 : ∃ w ∈ j9Words, [-1, 1, -2, 2, -1, -1, 1, -1, 1] ~r w := ⟨wordB9b, by decide, 2, by decide⟩
theorem T21 : ∃ w ∈ j9Words, [-1, 1, -2, 2, -1, -1, 2, -2, 1] ~r w := ⟨wordA9, by decide, 7, by decide⟩
theorem T22 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 1, -1, -1, 1, 1] ~r w := ⟨wordC9d, by decide, 2, by decide⟩
theorem T23 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 1, -1, 1, -1, 1] ~r w := ⟨wordC9a, by decide, 3, by decide⟩
theorem T24 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 1, -1, 1, 1, -1] ~r w := ⟨wordC9e, by decide, 8, by decide⟩
theorem T25 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 1, 1, -1, -1, 1] ~r w := ⟨wordC9b, by decide, 6, by decide⟩
theorem T26 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 1, 1, -1, 1, -1] ~r w := ⟨wordC9d, by decide, 8, by decide⟩
theorem T27 : ∃ w ∈ j9Words, [-1, 1, -1, -1, 2, -2, 1, -1, 1] ~r w := ⟨wordB9a, by decide, 5, by decide⟩
theorem T28 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -2, 1, 1, -2, 1] ~r w := ⟨wordD9, by decide, 7, by decide⟩
theorem T29 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -2, 2, -1, -1, 1] ~r w := ⟨wordB9b, by decide, 4, by decide⟩
theorem T30 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, -1, 1, -1, 1] ~r w := ⟨wordC9a, by decide, 5, by decide⟩
theorem T31 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, -1, 1, 1, -1] ~r w := ⟨wordC9b, by decide, 8, by decide⟩
theorem T32 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, -1, 2, -2, 1] ~r w := ⟨wordB9a, by decide, 7, by decide⟩
theorem T33 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordB9b, by decide, 6, by decide⟩
theorem T34 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, 1, -1, -1, 1] ~r w := ⟨wordC9a, by decide, 7, by decide⟩
theorem T35 : ∃ w ∈ j9Words, [-1, 1, -1, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordC9a, by decide, 0, by decide⟩
theorem T36 : ∃ w ∈ j9Words, [-1, 1, -1, 1, 1, -1, -1, 1, -1] ~r w := ⟨wordC9e, by decide, 5, by decide⟩
theorem T37 : ∃ w ∈ j9Words, [-1, 1, 1, -1, -1, -1, 1, 1, -1] ~r w := ⟨wordC9c, by decide, 3, by decide⟩
theorem T38 : ∃ w ∈ j9Words, [-1, 1, 1, -1, -1, 1, -1, -1, 1] ~r w := ⟨wordC9e, by decide, 3, by decide⟩
theorem T39 : ∃ w ∈ j9Words, [-1, 1, 1, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordC9b, by decide, 3, by decide⟩
theorem T40 : ∃ w ∈ j9Words, [-1, 1, 1, -1, -1, 1, 1, -1, -1] ~r w := ⟨wordC9c, by decide, 7, by decide⟩
theorem T41 : ∃ w ∈ j9Words, [-1, 1, 1, -1, 1, -1, -1, 1, -1] ~r w := ⟨wordC9d, by decide, 5, by decide⟩
theorem T42 : ∃ w ∈ j9Words, [-1, 2, -2, 1, -1, 1, -2, 2, -1] ~r w := ⟨wordA9, by decide, 2, by decide⟩
theorem T43 : ∃ w ∈ j9Words, [-1, 2, -2, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordB9a, by decide, 2, by decide⟩
theorem T44 : ∃ w ∈ j9Words, [1, -2, 1, -1, 1, -1, 1, -2, 1] ~r w := ⟨wordD9, by decide, 1, by decide⟩
theorem T45 : ∃ w ∈ j9Words, [1, -2, 1, 1, -2, 1, -1, 1, -1] ~r w := ⟨wordD9, by decide, 4, by decide⟩
theorem T46 : ∃ w ∈ j9Words, [1, -2, 2, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordB9b, by decide, 1, by decide⟩
theorem T47 : ∃ w ∈ j9Words, [1, -2, 2, -1, -1, 2, -2, 1, -1] ~r w := ⟨wordA9, by decide, 6, by decide⟩
theorem T48 : ∃ w ∈ j9Words, [1, -1, -1, -1, 1, 1, -1, -1, 1] ~r w := ⟨wordC9c, by decide, 1, by decide⟩
theorem T49 : ∃ w ∈ j9Words, [1, -1, -1, 1, -1, -1, 1, -1, 1] ~r w := ⟨wordC9e, by decide, 1, by decide⟩
theorem T50 : ∃ w ∈ j9Words, [1, -1, -1, 1, -1, -1, 1, 1, -1] ~r w := ⟨wordC9d, by decide, 1, by decide⟩
theorem T51 : ∃ w ∈ j9Words, [1, -1, -1, 1, -1, 1, -1, -1, 1] ~r w := ⟨wordC9b, by decide, 1, by decide⟩
theorem T52 : ∃ w ∈ j9Words, [1, -1, -1, 1, -1, 1, -1, 1, -1] ~r w := ⟨wordC9a, by decide, 2, by decide⟩
theorem T53 : ∃ w ∈ j9Words, [1, -1, -1, 1, -1, 1, 1, -1, -1] ~r w := ⟨wordC9e, by decide, 7, by decide⟩
theorem T54 : ∃ w ∈ j9Words, [1, -1, -1, 1, 1, -1, -1, -1, 1] ~r w := ⟨wordC9c, by decide, 5, by decide⟩
theorem T55 : ∃ w ∈ j9Words, [1, -1, -1, 1, 1, -1, -1, 1, -1] ~r w := ⟨wordC9b, by decide, 5, by decide⟩
theorem T56 : ∃ w ∈ j9Words, [1, -1, -1, 1, 1, -1, 1, -1, -1] ~r w := ⟨wordC9d, by decide, 7, by decide⟩
theorem T57 : ∃ w ∈ j9Words, [1, -1, -1, 2, -2, 1, -1, 1, -1] ~r w := ⟨wordB9a, by decide, 4, by decide⟩
theorem T58 : ∃ w ∈ j9Words, [1, -1, 1, -2, 1, 1, -2, 1, -1] ~r w := ⟨wordD9, by decide, 6, by decide⟩
theorem T59 : ∃ w ∈ j9Words, [1, -1, 1, -2, 2, -1, -1, 1, -1] ~r w := ⟨wordB9b, by decide, 3, by decide⟩
theorem T60 : ∃ w ∈ j9Words, [1, -1, 1, -2, 2, -1, -1, 2, -2] ~r w := ⟨wordA9, by decide, 8, by decide⟩
theorem T61 : ∃ w ∈ j9Words, [1, -1, 1, -1, -1, 1, -1, -1, 1] ~r w := ⟨wordC9d, by decide, 3, by decide⟩
theorem T62 : ∃ w ∈ j9Words, [1, -1, 1, -1, -1, 1, -1, 1, -1] ~r w := ⟨wordC9a, by decide, 4, by decide⟩
theorem T63 : ∃ w ∈ j9Words, [1, -1, 1, -1, -1, 1, 1, -1, -1] ~r w := ⟨wordC9b, by decide, 7, by decide⟩
theorem T64 : ∃ w ∈ j9Words, [1, -1, 1, -1, -1, 2, -2, 1, -1] ~r w := ⟨wordB9a, by decide, 6, by decide⟩
theorem T65 : ∃ w ∈ j9Words, [1, -1, 1, -1, 1, -2, 1, 1, -2] ~r w := ⟨wordD9, by decide, 8, by decide⟩
theorem T66 : ∃ w ∈ j9Words, [1, -1, 1, -1, 1, -2, 2, -1, -1] ~r w := ⟨wordB9b, by decide, 5, by decide⟩
theorem T67 : ∃ w ∈ j9Words, [1, -1, 1, -1, 1, -1, -1, 1, -1] ~r w := ⟨wordC9a, by decide, 6, by decide⟩
theorem T68 : ∃ w ∈ j9Words, [1, -1, 1, -1, 1, -1, -1, 2, -2] ~r w := ⟨wordB9a, by decide, 8, by decide⟩
theorem T69 : ∃ w ∈ j9Words, [1, -1, 1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordC9a, by decide, 8, by decide⟩
theorem T70 : ∃ w ∈ j9Words, [1, -1, 1, 1, -1, -1, 1, -1, -1] ~r w := ⟨wordC9e, by decide, 4, by decide⟩
theorem T71 : ∃ w ∈ j9Words, [1, 1, -2, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordD9, by decide, 2, by decide⟩
theorem T72 : ∃ w ∈ j9Words, [1, 1, -1, -1, -1, 1, 1, -1, -1] ~r w := ⟨wordC9c, by decide, 2, by decide⟩
theorem T73 : ∃ w ∈ j9Words, [1, 1, -1, -1, 1, -1, -1, 1, -1] ~r w := ⟨wordC9e, by decide, 2, by decide⟩
theorem T74 : ∃ w ∈ j9Words, [1, 1, -1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordC9b, by decide, 2, by decide⟩
theorem T75 : ∃ w ∈ j9Words, [1, 1, -1, -1, 1, 1, -1, -1, -1] ~r w := ⟨wordC9c, by decide, 6, by decide⟩
theorem T76 : ∃ w ∈ j9Words, [1, 1, -1, 1, -1, -1, 1, -1, -1] ~r w := ⟨wordC9d, by decide, 4, by decide⟩
theorem T77 : ∃ w ∈ j9Words, [2, -2, 1, -1, 1, -2, 2, -1, -1] ~r w := ⟨wordA9, by decide, 1, by decide⟩
theorem T78 : ∃ w ∈ j9Words, [2, -2, 1, -1, 1, -1, 1, -1, -1] ~r w := ⟨wordB9a, by decide, 1, by decide⟩
theorem T79 : ∃ w ∈ j9Words, [2, -1, -1, 1, -1, 1, -1, 1, -2] ~r w := ⟨wordB9b, by decide, 8, by decide⟩
theorem T80 : ∃ w ∈ j9Words, [2, -1, -1, 2, -2, 1, -1, 1, -2] ~r w := ⟨wordA9, by decide, 4, by decide⟩

end J9CycleWords
