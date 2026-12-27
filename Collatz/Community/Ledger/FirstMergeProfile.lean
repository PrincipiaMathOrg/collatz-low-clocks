import Mathlib

/-!
# First-merge partition + profile bounds (abstract core)

Abstract algebra for word pairs with odd-position values
`C(w) = ∑_{j<k} 3^(k-1-j) 2^(p j)`. Truncation class preservation for
equal last letters, the exact neighbouring-`d` iff condition for mixed
last letters, deficit/excess monotonicity from unit position gaps, and
geometric profile (theta) bounds. Word-to-value truncation relations
and profile identifications are explicit hypotheses; no mu claim is
made or cited.
-/

namespace FirstMergeProfile

/-- Odd-position value of a word with `k` odd positions `p j`. -/
def Cval (k : ℕ) (p : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (p j)

/-- (0,0) truncation: values unchanged, class equation preserved. -/
theorem trunc00 (Ca Cb Ca' Cb' oa d : ℕ)
    (hCa : Ca' = Ca) (hCb : Cb' = Cb)
    (hclass : (Cb : ℚ) - Ca = 3 ^ oa * (3 ^ d - 1)) :
    (Cb' : ℚ) - Ca' = 3 ^ oa * (3 ^ d - 1) := by
  rw [hCa, hCb]; exact hclass

/-- (1,1) truncation: `C = 3C' + 2^(L-1)` on both sides and `oa ≥ 1`
gives the truncated class equation with `oa - 1`. -/
theorem trunc11 (Ca Cb Ca' Cb' L oa d : ℕ) (hoa : 1 ≤ oa)
    (hCa : (Ca : ℚ) = 3 * Ca' + 2 ^ (L - 1))
    (hCb : (Cb : ℚ) = 3 * Cb' + 2 ^ (L - 1))
    (hclass : (Cb : ℚ) - Ca = 3 ^ oa * (3 ^ d - 1)) :
    (Cb' : ℚ) - Ca' = 3 ^ (oa - 1) * (3 ^ d - 1) := by
  obtain ⟨oa', rfl⟩ : ∃ oa', oa = oa' + 1 := ⟨oa - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h : 3 * ((Cb' : ℚ) - Ca') = 3 * (3 ^ oa' * (3 ^ d - 1)) := by
    rw [pow_succ] at hclass
    linarith [hclass]
  exact mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h

/-- Mixed last letters (0,1): the truncated pair lies in the
neighbouring `d-1` class iff `Ca' + 2^(L-2) = 3^oa` (exact condition;
impossibility needs the separate C lower bound / first-merge input). -/
theorem mixed01_iff (Ca Cb Ca' Cb' L oa d : ℕ) (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hCa : (Ca : ℚ) = Ca')
    (hCb : (Cb : ℚ) = 3 * Cb' + 2 ^ (L - 1))
    (hclass : (Cb : ℚ) - Ca = 3 ^ oa * (3 ^ d - 1)) :
    ((Cb' : ℚ) - Ca' = 3 ^ oa * (3 ^ (d - 1) - 1)) ↔
      (Ca' : ℚ) + 2 ^ (L - 2) = 3 ^ oa := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (2 : ℚ) ^ (L' + 2 - 1) = 2 * 2 ^ L' := by
    rw [show L' + 2 - 1 = L' + 1 from by omega, pow_succ]; ring
  have h3 : (3 : ℚ) ^ oa * (3 ^ (d' + 1) - 1)
      = 3 * (3 ^ oa * (3 ^ d' - 1)) + 2 * 3 ^ oa := by ring
  constructor <;> intro h <;> linarith [h, hclass, h2, h3]

/-- Deficits `q j = (L - oa + j) - p j` are nonincreasing when odd
positions advance by at least one. -/
theorem deficit_antitone (L oa : ℤ) (p : ℕ → ℤ)
    (hgap : ∀ j, p j + 1 ≤ p (j + 1)) (j : ℕ) :
    (L - oa + (j + 1 : ℕ)) - p (j + 1) ≤ (L - oa + j) - p j := by
  have := hgap j
  push_cast
  linarith

/-- Excesses `e j = r j - j` are nondecreasing when positions advance
by at least one. -/
theorem excess_monotone (r : ℕ → ℤ)
    (hgap : ∀ j, r j + 1 ≤ r (j + 1)) (j : ℕ) :
    r j - j ≤ r (j + 1) - (j + 1 : ℕ) := by
  have := hgap j
  push_cast
  linarith

/-- Geometric profile weights sum to `1 - (2/3)^k`. -/
theorem geom_weights (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j = 1 - (2 / 3) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Theta upper bound: profile average with factors `x j ≤ X` is at
most `X * (1 - (2/3)^k)`. -/
theorem profile_le (k : ℕ) (x : ℕ → ℚ) (X : ℚ) (hX : 0 ≤ X)
    (hx : ∀ j < k, x j ≤ X) :
    ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * x j
      ≤ X * (1 - (2 / 3) ^ k) := by
  calc ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * x j
      ≤ ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * X := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        apply mul_le_mul_of_nonneg_left (hx j hj)
        positivity
    _ = X * (1 - (2 / 3) ^ k) := by
        rw [← Finset.sum_mul, geom_weights]; ring

/-- Profile lower bound: factors `y j ≥ Y ≥ 0` give at least
`Y * (1 - (2/3)^k)` (the `Cb/3^ob ≥ 2^(e 0) (1-(2/3)^ob)` shape). -/
theorem profile_ge (k : ℕ) (y : ℕ → ℚ) (Y : ℚ) (hY : 0 ≤ Y)
    (hy : ∀ j < k, Y ≤ y j) :
    Y * (1 - (2 / 3) ^ k)
      ≤ ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * y j := by
  calc Y * (1 - (2 / 3) ^ k)
      = ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * Y := by
        rw [← Finset.sum_mul, geom_weights]; ring
    _ ≤ ∑ j ∈ Finset.range k, (1 / 3 : ℚ) * (2 / 3) ^ j * y j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        apply mul_le_mul_of_nonneg_left (hy j hj)
        positivity

end FirstMergeProfile
