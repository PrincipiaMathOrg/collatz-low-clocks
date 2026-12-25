import Mathlib

/-!
Abstract word-shape lemma (thinking-c note n-c2b31bb05d, Thm 1):
odd-step positions `pos : ℕ → ℕ` strictly monotone with
`1 ≤ pos j ≤ d` for all `j < d` force `pos j = j + 1`, hence
`c = ∑ j < d, 3^(d-1-j) * 2^(pos j) = 2 * (3^d - 2^d)` and
`B = c - 3^d = 3^d - 2^(d+1)`.  In particular `B < 0` forces
`d ≤ 1` and `B = -1`; for `d ≥ 2`, `B ≥ 1`.
No Step/Q(B) or Collatz dynamics claim.
-/

namespace WordShapeBNeg

open Finset

/-- Strict monotonicity on `ℕ` grows at least linearly. -/
theorem pos_add_le {pos : ℕ → ℕ} (hpos : StrictMono pos) :
    ∀ k j, pos j + k ≤ pos (j + k) := by
  intro k
  induction k with
  | zero => intro j; simp
  | succ k ih =>
      intro j
      have h1 := ih j
      have h2 : pos (j + k) < pos (j + k + 1) :=
        hpos (Nat.lt_succ_self _)
      have he : j + (k + 1) = j + k + 1 := by omega
      rw [he]
      omega

/-- Positions are forced: `pos j = j + 1` for `j < d`. -/
theorem pos_eq {pos : ℕ → ℕ} {d : ℕ} (hpos : StrictMono pos)
    (hlo : ∀ j, j < d → 1 ≤ pos j)
    (hhi : ∀ j, j < d → pos j ≤ d)
    {j : ℕ} (hj : j < d) : pos j = j + 1 := by
  have hlower : j + 1 ≤ pos j := by
    have h := pos_add_le hpos j 0
    simp only [zero_add] at h
    have h0 := hlo 0 (by omega)
    omega
  have hupper : pos j ≤ j + 1 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · omega
    have h := pos_add_le hpos (d - 1 - j) j
    have he : j + (d - 1 - j) = d - 1 := by omega
    rw [he] at h
    have hlast := hhi (d - 1) (by omega)
    omega
  omega

/-- Geometric sum `∑ j < d, 3^(d-1-j) * 2^j = 3^d - 2^d` in `ℤ`. -/
theorem geom_sum : ∀ d : ℕ,
    (∑ j ∈ range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ j) = 3 ^ d - 2 ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      rw [sum_range_succ]
      have hterm : ∀ j ∈ range d,
          (3 : ℤ) ^ (d + 1 - 1 - j) * 2 ^ j
            = 3 * ((3 : ℤ) ^ (d - 1 - j) * 2 ^ j) := by
        intro j hj
        rw [mem_range] at hj
        have he : d + 1 - 1 - j = (d - 1 - j) + 1 := by omega
        rw [he, pow_succ]
        ring
      rw [sum_congr rfl hterm, ← Finset.mul_sum, ih]
      have hlast : (3 : ℤ) ^ (d + 1 - 1 - d) * 2 ^ d = 2 ^ d := by
        have he : d + 1 - 1 - d = 0 := by omega
        rw [he]
        simp
      rw [hlast]
      ring

/-- The intercept formula `B = 3^d - 2^(d+1)`. -/
theorem B_formula {pos : ℕ → ℕ} {d : ℕ} (hpos : StrictMono pos)
    (hlo : ∀ j, j < d → 1 ≤ pos j)
    (hhi : ∀ j, j < d → pos j ≤ d) :
    (∑ j ∈ range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ (pos j)) - 3 ^ d
      = 3 ^ d - 2 ^ (d + 1) := by
  have hterm : ∀ j ∈ range d,
      (3 : ℤ) ^ (d - 1 - j) * 2 ^ (pos j)
        = 2 * ((3 : ℤ) ^ (d - 1 - j) * 2 ^ j) := by
    intro j hj
    rw [mem_range] at hj
    rw [pos_eq hpos hlo hhi hj, pow_succ]
    ring
  rw [sum_congr rfl hterm, ← Finset.mul_sum, geom_sum]
  ring

/-- `3^d - 2^(d+1) ≥ 1` for `d ≥ 2`. -/
theorem B_pos_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ (3 : ℤ) ^ d - 2 ^ (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h : (2 : ℤ) ^ (k + 3) ≤ 3 ^ (k + 2) - 1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        have h3 : (0 : ℤ) ≤ 3 ^ (k + 2) := by positivity
        have h2 : (0 : ℤ) ≤ 2 ^ (k + 3) := by positivity
        have e1 : (3 : ℤ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
        have e2 : (2 : ℤ) ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by ring
        rw [e1, e2]
        nlinarith [ih (by omega), h3, h2]
  have he : k + 2 + 1 = k + 3 := by omega
  rw [he]
  linarith [h]

/-- Main statement: `B < 0` forces `d ≤ 1` and `B = -1`;
equivalently `d ≥ 2` gives `B ≥ 1`. -/
theorem main {pos : ℕ → ℕ} {d : ℕ} (hpos : StrictMono pos)
    (hlo : ∀ j, j < d → 1 ≤ pos j)
    (hhi : ∀ j, j < d → pos j ≤ d) :
    ((∑ j ∈ range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ (pos j)) - 3 ^ d < 0
      → d ≤ 1 ∧
        (∑ j ∈ range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ (pos j)) - 3 ^ d
          = -1) ∧
    (2 ≤ d →
      1 ≤ (∑ j ∈ range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ (pos j)) - 3 ^ d) := by
  have hB := B_formula hpos hlo hhi
  constructor
  · intro hneg
    rw [hB] at hneg ⊢
    have hd : d ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have hpos' := B_pos_of_ge_two hcon
      omega
    refine ⟨hd, ?_⟩
    interval_cases d <;> norm_num
  · intro hd
    rw [hB]
    exact B_pos_of_ge_two hd

end WordShapeBNeg
