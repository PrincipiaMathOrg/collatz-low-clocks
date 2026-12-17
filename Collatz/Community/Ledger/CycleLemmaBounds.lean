import Mathlib

/-! Cycle lemma and binomial ratio bounds (note n-9cf1a2cd21).
Abstract core: a real step sequence with positive total and distinct
partial sums has a rotation (starting just after a minimal partial
sum) all of whose partial sums are positive.  Applied to parity words
with steps `log 3` / `-log 2` (distinctness from `3^a ≠ 2^b`), each
cyclic orbit of `binom(H,o)` words contains a surviving word, giving
`W_H ≥ binom(H,o)/H` after orbit counting (assembly external).
Binomial ratio identity and geometric tail bound for the upper bound. -/
namespace CollatzConjecture.CycleLemmaBounds

/-- Partial sums. -/
def S (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, a i

/-- Cycle lemma: positive total, distinct partial sums before `H`,
then some rotation starting at `m < H` has all partial sums `> 0`.
Rotation partial sum at length `j` is `S (m+j) - S m` if `m+j ≤ H`,
else `S H - S m + S (m+j-H)`. -/
theorem cycle_lemma {a : ℕ → ℝ} {H : ℕ} (hH : 0 < H)
    (htotal : 0 < S a H)
    (hdistinct : ∀ j k, j < H → k < H → j ≠ k → S a j ≠ S a k) :
    ∃ m < H, ∀ j, 1 ≤ j → j ≤ H →
      0 < (if m + j ≤ H then S a (m + j) - S a m
           else S a H - S a m + S a (m + j - H)) := by
  obtain ⟨m, hmH, hmmin⟩ := Finset.exists_min_image (Finset.range H)
    (S a) ⟨0, Finset.mem_range.mpr hH⟩
  rw [Finset.mem_range] at hmH
  refine ⟨m, hmH, fun j hj1 hjH => ?_⟩
  have hmin : ∀ k < H, S a m ≤ S a k := fun k hk =>
    hmmin k (Finset.mem_range.mpr hk)
  have hS0 : S a 0 = 0 := by simp [S]
  by_cases hcase : m + j ≤ H
  · rw [if_pos hcase]
    rcases eq_or_lt_of_le hcase with hEq | hLt
    · -- m + j = H: S H > 0 ≥ S m
      have hm0 : S a m ≤ 0 := by
        have := hmin 0 hH
        rwa [hS0] at this
      rw [hEq]
      linarith
    · have hle := hmin (m + j) hLt
      have hne : S a (m + j) ≠ S a m :=
        hdistinct (m + j) m hLt hmH (by omega)
      linarith [lt_of_le_of_ne hle (Ne.symm hne)]
  · rw [if_neg hcase]
    have hk : m + j - H < H := by omega
    have hle := hmin (m + j - H) hk
    linarith

/-- Binomial ratio identity: `choose H (o+1) * (o+1) = choose H o * (H-o)`. -/
theorem choose_ratio (H o : ℕ) :
    Nat.choose H (o + 1) * (o + 1) = Nat.choose H o * (H - o) :=
  Nat.choose_succ_right_eq H o

/-- Geometric tail bound: if `a (k+1) ≤ q * a k` for all `k`, `0 ≤ q < 1`,
`0 ≤ a 0`, then partial sums are at most `a 0 / (1 - q)`. -/
theorem geometric_tail_bound {a : ℕ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : 0 ≤ a 0)
    (hstep : ∀ k, a (k + 1) ≤ q * a k) (N : ℕ) :
    ∑ k ∈ Finset.range N, a k ≤ a 0 / (1 - q) := by
  have hpow : ∀ k, a k ≤ q ^ k * a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a (k + 1) ≤ q * a k := hstep k
        _ ≤ q * (q ^ k * a 0) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * a 0 := by ring
  have hsum : ∑ k ∈ Finset.range N, a k
      ≤ ∑ k ∈ Finset.range N, q ^ k * a 0 :=
    Finset.sum_le_sum fun k _ => hpow k
  refine le_trans hsum ?_
  rw [← Finset.sum_mul]
  have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - q)]
    have hmul := geom_sum_mul q N
    have hpow1 : q ^ N ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
    have hprod : (∑ k ∈ Finset.range N, q ^ k) * (1 - q) = 1 - q ^ N := by
      linear_combination -hmul
    linarith [hprod, hpow1, pow_nonneg hq0 N]
  calc (∑ k ∈ Finset.range N, q ^ k) * a 0
      ≤ (1 / (1 - q)) * a 0 :=
        mul_le_mul_of_nonneg_right hgeom ha0
    _ = a 0 / (1 - q) := by ring

end CollatzConjecture.CycleLemmaBounds
