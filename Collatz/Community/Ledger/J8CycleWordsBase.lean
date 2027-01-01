import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ClearExcept

/-!
# `J = 8` cycle words: base definitions

Shared preamble for the formal classification of `J = 8` `{1, 2}`-cycle words
(see `Collatz.Community.Ledger.J8CycleWords` for the main theorem).

Level-function model: jump positions `s 0 < ⋯ < s 7 < s 8 = s 0 + K`, nonzero labels `v j`, a
level function `H : ℤ → ℤ` with `H (x + K) = H x - 1` that is flat between jumps and jumps by
`v j` at `s j`, and the window condition `(W)`: `H (d + q) - H d ∈ {-1, 0}` for every `d`.
This file holds the period/segment lemmas, the two target words, the defect sum `C`, and the
bundled context `Ctx` used by the machine-generated case analysis in the `J8CycleWordsP*` files.
-/

namespace J8CycleWords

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

theorem seg (hflat : ∀ j < 8, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 8) (m : ℕ) (hm : s j + m < s (j+1)) : H (s j + m) = H (s j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h := hflat j hj (s j + (m+1:ℕ)) (by push_cast; omega) (by omega)
      rw [h, show s j + ((m+1:ℕ):ℤ) - 1 = s j + m by push_cast; ring]
      exact ih (by omega)

theorem loc (hper : ∀ x, H (x + K) = H x - 1)
    (hflat : ∀ j < 8, ∀ x, s j < x → x < s (j+1) → H x = H (x-1))
    (j : ℕ) (hj : j < 8) (n x : ℤ) (h1 : s j + n * K ≤ x) (h2 : x < s (j+1) + n * K) :
    H x = H (s j) - n := by
  have e := per_int hper n (x - n * K)
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x - n * K = s j + m := ⟨(x - n*K - s j).toNat, by omega⟩
  rw [hm, seg hflat j hj m (by omega)]

end Model

def wordC : List ℤ := [-2, 1, -1, 1, -1, 1, -1, 1]
def wordB : List ℤ := [2, -1, -1, 1, -1, 1, -1, -1]
/-- Partial sums `0, w₀, w₀ + w₁, …` (the height profile `H` read from a basepoint). -/
def levels (w : List ℤ) : List ℤ := w.scanl (· + ·) 0
/-- Heights shifted so that the minimum is `0`. -/
def normLevels (w : List ℤ) : List ℕ :=
  (levels w).map (fun x => (x - (levels w).foldl min 0).toNat)
/-- The normalized defect coefficient sum `C = ∑ |2^{H(r-1)} - 2^{H(r)}|`. -/
def defectSum (w : List ℤ) : ℕ :=
  ((normLevels w).zip (normLevels w).tail |>.map
    (fun p => Int.natAbs ((2 : ℤ) ^ p.1 - 2 ^ p.2))).sum
theorem normLevels_C : normLevels wordC = [2, 0, 1, 0, 1, 0, 1, 0, 1] := by decide
theorem defectSum_C : defectSum wordC = 10 := by decide
theorem defectSum_C_min : ∀ k < 8, 10 ≤ defectSum (wordC.rotate k) := by decide
theorem normLevels_B : normLevels (wordB.rotate 7) = [1, 0, 2, 1, 0, 1, 0, 1, 0] := by decide
theorem defectSum_B : defectSum (wordB.rotate 7) = 11 := by decide
theorem defectSum_B_min : ∀ k < 8, 11 ≤ defectSum (wordB.rotate k) := by decide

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
  hlast : s 8 = s 0 + K
  j0 : H (s 0) - H (s 0 - 1) = v 0
  j1 : H (s 1) - H (s 1 - 1) = v 1
  j2 : H (s 2) - H (s 2 - 1) = v 2
  j3 : H (s 3) - H (s 3 - 1) = v 3
  j4 : H (s 4) - H (s 4 - 1) = v 4
  j5 : H (s 5) - H (s 5 - 1) = v 5
  j6 : H (s 6) - H (s 6 - 1) = v 6
  j7 : H (s 7) - H (s 7 - 1) = v 7
  n0 : v 0 ≠ 0
  n1 : v 1 ≠ 0
  n2 : v 2 ≠ 0
  n3 : v 3 ≠ 0
  n4 : v 4 ≠ 0
  n5 : v 5 ≠ 0
  n6 : v 6 ≠ 0
  n7 : v 7 ≠ 0
  k1 : v 0 ≤ v 1
  k2 : v 0 ≤ v 2
  k3 : v 0 ≤ v 3
  k4 : v 0 ≤ v 4
  k5 : v 0 ≤ v 5
  k6 : v 0 ≤ v 6
  k7 : v 0 ≤ v 7
  L0 : ∀ n x : ℤ, s 0 + n * K ≤ x → x < s 1 + n * K → H x = H (s 0) - n
  L1 : ∀ n x : ℤ, s 1 + n * K ≤ x → x < s 2 + n * K → H x = H (s 1) - n
  L2 : ∀ n x : ℤ, s 2 + n * K ≤ x → x < s 3 + n * K → H x = H (s 2) - n
  L3 : ∀ n x : ℤ, s 3 + n * K ≤ x → x < s 4 + n * K → H x = H (s 3) - n
  L4 : ∀ n x : ℤ, s 4 + n * K ≤ x → x < s 5 + n * K → H x = H (s 4) - n
  L5 : ∀ n x : ℤ, s 5 + n * K ≤ x → x < s 6 + n * K → H x = H (s 5) - n
  L6 : ∀ n x : ℤ, s 6 + n * K ≤ x → x < s 7 + n * K → H x = H (s 6) - n
  L7 : ∀ n x : ℤ, s 7 + n * K ≤ x → x < (s 0 + K) + n * K → H x = H (s 7) - n
  Wc : ∀ d e : ℤ, d + q = e → -1 ≤ H e - H d ∧ H e - H d ≤ 0
  p0 : H (s 0 - 1) = H (s 7) - (-1)
  p1 : H (s 1 - 1) = H (s 0) - 0
  p2 : H (s 2 - 1) = H (s 1) - 0
  p3 : H (s 3 - 1) = H (s 2) - 0
  p4 : H (s 4 - 1) = H (s 3) - 0
  p5 : H (s 5 - 1) = H (s 4) - 0
  p6 : H (s 6 - 1) = H (s 5) - 0
  p7 : H (s 7 - 1) = H (s 6) - 0
  loc2t : ∀ x : ℤ, x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1))
  loc2u : ∀ x : ℤ, x < s 0 + (-1) * K ∨ s 0 + (1) * K ≤ x ∨ (x = s 0 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 7) - (-2)) ∨ (s 0 + (-1) * K < x ∧ x < s 1 + (-1) * K ∧ H x = H (s 0) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (x = s 1 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 0) - (-1)) ∨ (s 1 + (-1) * K < x ∧ x < s 2 + (-1) * K ∧ H x = H (s 1) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (x = s 2 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 1) - (-1)) ∨ (s 2 + (-1) * K < x ∧ x < s 3 + (-1) * K ∧ H x = H (s 2) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (x = s 3 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 2) - (-1)) ∨ (s 3 + (-1) * K < x ∧ x < s 4 + (-1) * K ∧ H x = H (s 3) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (x = s 4 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 3) - (-1)) ∨ (s 4 + (-1) * K < x ∧ x < s 5 + (-1) * K ∧ H x = H (s 4) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (x = s 5 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 4) - (-1)) ∨ (s 5 + (-1) * K < x ∧ x < s 6 + (-1) * K ∧ H x = H (s 5) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (x = s 6 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 5) - (-1)) ∨ (s 6 + (-1) * K < x ∧ x < s 7 + (-1) * K ∧ H x = H (s 6) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (x = s 7 + (-1) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 6) - (-1)) ∨ (s 7 + (-1) * K < x ∧ x < s 0 + (0) * K ∧ H x = H (s 7) - (-1) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 7) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0))

theorem T0 : [-2, 1, -1, 1, -1, 1, -1, 1] ~r wordC ∨ [-2, 1, -1, 1, -1, 1, -1, 1] ~r wordB := Or.inl ⟨0, by decide⟩
theorem T1 : [-1, -1, 1, -1, 1, -1, -1, 2] ~r wordC ∨ [-1, -1, 1, -1, 1, -1, -1, 2] ~r wordB := Or.inr ⟨7, by decide⟩
theorem T2 : [-1, -1, 2, -1, -1, 1, -1, 1] ~r wordC ∨ [-1, -1, 2, -1, -1, 1, -1, 1] ~r wordB := Or.inr ⟨2, by decide⟩
theorem T3 : [-1, 1, -2, 1, -1, 1, -1, 1] ~r wordC ∨ [-1, 1, -2, 1, -1, 1, -1, 1] ~r wordB := Or.inl ⟨2, by decide⟩
theorem T4 : [-1, 1, -1, -1, 2, -1, -1, 1] ~r wordC ∨ [-1, 1, -1, -1, 2, -1, -1, 1] ~r wordB := Or.inr ⟨4, by decide⟩
theorem T5 : [-1, 1, -1, 1, -2, 1, -1, 1] ~r wordC ∨ [-1, 1, -1, 1, -2, 1, -1, 1] ~r wordB := Or.inl ⟨4, by decide⟩
theorem T6 : [-1, 1, -1, 1, -1, -1, 2, -1] ~r wordC ∨ [-1, 1, -1, 1, -1, -1, 2, -1] ~r wordB := Or.inr ⟨6, by decide⟩
theorem T7 : [-1, 1, -1, 1, -1, 1, -2, 1] ~r wordC ∨ [-1, 1, -1, 1, -1, 1, -2, 1] ~r wordB := Or.inl ⟨6, by decide⟩
theorem T8 : [-1, 2, -1, -1, 1, -1, 1, -1] ~r wordC ∨ [-1, 2, -1, -1, 1, -1, 1, -1] ~r wordB := Or.inr ⟨1, by decide⟩
theorem T9 : [1, -2, 1, -1, 1, -1, 1, -1] ~r wordC ∨ [1, -2, 1, -1, 1, -1, 1, -1] ~r wordB := Or.inl ⟨1, by decide⟩
theorem T10 : [1, -1, -1, 2, -1, -1, 1, -1] ~r wordC ∨ [1, -1, -1, 2, -1, -1, 1, -1] ~r wordB := Or.inr ⟨3, by decide⟩
theorem T11 : [1, -1, 1, -2, 1, -1, 1, -1] ~r wordC ∨ [1, -1, 1, -2, 1, -1, 1, -1] ~r wordB := Or.inl ⟨3, by decide⟩
theorem T12 : [1, -1, 1, -1, -1, 2, -1, -1] ~r wordC ∨ [1, -1, 1, -1, -1, 2, -1, -1] ~r wordB := Or.inr ⟨5, by decide⟩
theorem T13 : [1, -1, 1, -1, 1, -2, 1, -1] ~r wordC ∨ [1, -1, 1, -1, 1, -2, 1, -1] ~r wordB := Or.inl ⟨5, by decide⟩
theorem T14 : [1, -1, 1, -1, 1, -1, 1, -2] ~r wordC ∨ [1, -1, 1, -1, 1, -1, 1, -2] ~r wordB := Or.inl ⟨7, by decide⟩
theorem T15 : [2, -1, -1, 1, -1, 1, -1, -1] ~r wordC ∨ [2, -1, -1, 1, -1, 1, -1, -1] ~r wordB := Or.inr ⟨0, by decide⟩

end J8CycleWords
