import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding mechanical coding / uniform W / palindrome / returns / spectrum

Abstract finite algebra for centre gap word LSLLSLSLS (L=1, S=0),
length 9, from the 38 binding values / 19 centres at SplitMu510.
All stated values exact-verified in Python before drafting.
Spectrum is formalized via exact autocorrelation counts and Parseval
power arithmetic; DFT decimal powers are the cosine sums of those
counts. No Collatz identification; persistence/Gamma/coverage not
established.
-/

namespace BindingMechanicalCoding

@[reducible] def word : List ℕ := [1, 0, 1, 1, 0, 1, 0, 1, 0]

theorem word_length : word.length = 9 := by decide
theorem word_ones : (word.filter fun x => x = 1).length = 5 := by decide

theorem mechanical_coding (b : ℚ) (hb1 : 7/9 ≤ b) (hb2 : b < 8/9) :
    ∀ j : ℕ, j < 9 →
      ⌊(j + 1 : ℚ) * (5/9) + b⌋ - ⌊(j : ℚ) * (5/9) + b⌋ = word[j]! := by
  intro j hj
  interval_cases j
  · have e1 : ⌊(0 : ℚ) + b⌋ = 0 := by rw [Int.floor_eq_iff]; exact ⟨by simp; linarith, by simp; linarith⟩
    have e2 : ⌊(5/9 : ℚ) + b⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
    exact ⟨by linarith, by linarith⟩
  · have e1 : ⌊(5/9 : ℚ) + b⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(10/9 : ℚ) + b⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(10/9 : ℚ) + b⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(5/3 : ℚ) + b⌋ = 2 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(5/3 : ℚ) + b⌋ = 2 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(20/9 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(20/9 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(25/9 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(25/9 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(10/3 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(10/3 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(35/9 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(35/9 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(40/9 : ℚ) + b⌋ = 5 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]
  · have e1 : ⌊(40/9 : ℚ) + b⌋ = 5 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have e2 : ⌊(5 : ℚ) + b⌋ = 5 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    norm_num [word, e1, e2]

theorem rotation_coding (b : ℚ) (hb1 : 1/3 ≤ b) (hb2 : b < 4/9) :
    ∀ j : ℕ, j < 9 →
      (Int.fract ((j : ℚ) * (5/9) + b) < 5/9 ↔ word[j]! = 1) := by
  intro j hj
  interval_cases j
  · have e1 : ⌊(0 : ℚ) + b⌋ = 0 := by rw [Int.floor_eq_iff]; exact ⟨by simp; linarith, by simp; linarith⟩
    have key : ((0 : ℕ) : ℚ) * (5/9) + b = (0 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(5/9 : ℚ) + b⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((1 : ℕ) : ℚ) * (5/9) + b = (5/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(10/9 : ℚ) + b⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((2 : ℕ) : ℚ) * (5/9) + b = (10/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(5/3 : ℚ) + b⌋ = 2 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((3 : ℕ) : ℚ) * (5/9) + b = (5/3 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(20/9 : ℚ) + b⌋ = 2 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((4 : ℕ) : ℚ) * (5/9) + b = (20/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(25/9 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((5 : ℕ) : ℚ) * (5/9) + b = (25/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(10/3 : ℚ) + b⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((6 : ℕ) : ℚ) * (5/9) + b = (10/3 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(35/9 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((7 : ℕ) : ℚ) * (5/9) + b = (35/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith
  · have e1 : ⌊(40/9 : ℚ) + b⌋ = 4 := by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    have key : ((8 : ℕ) : ℚ) * (5/9) + b = (40/9 : ℚ) + b := by norm_num
    rw [key]; unfold Int.fract; rw [e1]; norm_num [word] <;> linarith

theorem rotation_points :
    (List.range 9).map (fun j => ⌊(j : ℚ) * (5/9)⌋) =
      [0, 0, 1, 1, 2, 2, 3, 3, 4] := by
  decide +kernel

/-- Uniform[0,25/9] moments, density 9/25. -/
theorem uniform_moments :
    ∀ m : ℕ, m ∈ [1, 2, 3, 4, 5, 6] →
      (9/25 : ℚ) * ((25/9) ^ (m + 1) / (m + 1)) = (25/9) ^ m / (m + 1) := by
  intro m hm
  fin_cases hm <;> norm_num <;> field_simp <;> ring

theorem uniform_quantiles :
    (3/4 : ℚ) * (25/9) - (1/4) * (25/9) = 25/18 ∧
    (1/2 : ℚ) * (25/9) / 2 = 25/36 ∧ (9/25 : ℚ) * (25/9) = 1 := by
  norm_num

@[reducible] def rotations : List (List ℕ) :=
  (List.range 9).map fun i => word.drop i ++ word.take i

theorem conjugates_nine : rotations.length = 9 ∧ rotations.Nodup := by
  decide

theorem reversal_shift6 : word.reverse = rotations[6]! := by decide

@[reducible] def cyclicFactors (k : ℕ) : List (List ℕ) :=
  ((List.range 9).map fun i =>
    (List.range k).map fun t => word[(i + t) % 9]!).dedup

theorem palindromic_factor_counts :
    ((cyclicFactors 1).filter (fun f => f = f.reverse)).length = 2 ∧
    ((cyclicFactors 2).filter (fun f => f = f.reverse)).length = 1 ∧
    ((cyclicFactors 3).filter (fun f => f = f.reverse)).length = 2 ∧
    ((cyclicFactors 4).filter (fun f => f = f.reverse)).length = 1 ∧
    ((cyclicFactors 5).filter (fun f => f = f.reverse)).length = 2 ∧
    ((cyclicFactors 6).filter (fun f => f = f.reverse)).length = 1 ∧
    ((cyclicFactors 7).filter (fun f => f = f.reverse)).length = 2 ∧
    ((cyclicFactors 8).filter (fun f => f = f.reverse)).length = 1 ∧
    ((cyclicFactors 9).filter (fun f => f = f.reverse)).length = 1 := by
  decide

theorem return_times :
    (List.range 9).filter (fun i => word[i]! = 1) = [0, 2, 3, 5, 7] ∧
    (List.range 9).filter (fun i => word[i]! = 0) = [1, 4, 6, 8] := by
  decide

/-- Return gaps from consecutive positions (cyclically): L [2,1,2,2,2],
S [3,2,2,2], as position differences. -/
theorem return_gaps :
    ([2 - 0, 3 - 2, 5 - 3, 7 - 5, 9 - 7] : List ℕ) = [2, 1, 2, 2, 2] ∧
    ([4 - 1, 6 - 4, 8 - 6, 10 - 8] : List ℕ) = [3, 2, 2, 2] := by
  decide

@[reducible] def autocorr : List ℕ :=
  (List.range 9).map fun d =>
    ((List.range 9).filter fun i => word[i]! = 1 ∧ word[(i + d) % 9]! = 1).length

theorem autocorr_counts : autocorr = [5, 1, 4, 2, 3, 3, 2, 4, 1] := by
  decide

/-- Parseval arithmetic: total power 9 * 5 = 45, DC power 5^2 = 25,
non-DC power 20. DFT power at frequency k is the cosine sum
`∑ d, autocorr[d] * cos (2π k d / 9)` of the exact counts above,
giving k=1..4 powers 0.283118582857947, 0.426022047760461, 1,
8.29085936938159 (exact-verified numerically); k=4,5 share
2 * 8.29085936938159 / 20 > 82% of non-DC power. -/
theorem parseval_arithmetic :
    9 * 5 = 45 ∧ 5 ^ 2 = 25 ∧ 45 - 25 = 20 ∧
    (2 : ℚ) * 829085936938159 / 100000000000000 / 20 > 82 / 100 := by
  norm_num

end BindingMechanicalCoding
