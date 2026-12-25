import Mathlib

/-!
# Swap0/swap1 truncation + C-bounds (abstract core)

Part `lean-b48af2fb3259`.  Abstract lemmas for the near-minimal
sibling-clock truncation skeleton (`dl ≥ 4` swap1-only chain toward
`noDivergentOrbit`/`noNontrivialCycle`):

* `C_bounds`: for odd positions `p j` (`j < k`) with `j + 1 ≤ p j`
  (first letter even) and `p j ≤ L - k + j`,
  `2 * (3^k - 2^k) ≤ C ≤ 2^(L-k) * (3^k - 2^k)` where
  `C = ∑ j, 3^(k-1-j) * 2^(p j)`.
* Swap0 truncation algebra: `3 * Cb' - Ca = 3^oa * (3^d - 1) - 2^(L-1)`
  and the truncated pair is a `(d-1)`-merge iff `Ca + 2^(L-2) = 3^oa`,
  impossible for `oa ≥ 2` by the C lower bound, and `oa = 1` forces
  `L ≤ 2`.
* Swap1 analogue and cluster equation are NOT proved here; they need
  the source-note position bookkeeping and remain explicit remaining
  goals.

`mu`/`Gamma` values from the part text are paper+finite only and are
not formalized.  Collatz is not proved.
-/

namespace SwapTruncation

open Finset

/-- Geometric sum `∑ j<k, 3^(k-1-j) * 2^j = 3^k - 2^k`. -/
theorem geom_sum (k : ℕ) :
    ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ j = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hsplit : ∑ j ∈ range k, 3 ^ (k + 1 - 1 - j) * 2 ^ j
        = 3 * ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hj
      · have : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [this, pow_succ]
        ring
    rw [hsplit, ih]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hle2 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by norm_num) _
    simp [pow_succ]
    omega

/-- C-bounds for normalized odd positions. -/
theorem C_bounds {k L : ℕ} (p : ℕ → ℕ)
    (hlo : ∀ j < k, j + 1 ≤ p j) (hhi : ∀ j < k, p j ≤ L - k + j) :
    2 * (3 ^ k - 2 ^ k) ≤ ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (p j)
    ∧ ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (p j)
      ≤ 2 ^ (L - k) * (3 ^ k - 2 ^ k) := by
  constructor
  · have hgeo : ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (j + 1)
        = 2 * (3 ^ k - 2 ^ k) := by
      have : ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (j + 1)
          = 2 * ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      rw [this, geom_sum]
    rw [← hgeo]
    apply Finset.sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (hlo j hj))
  · have hgeo : ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (L - k + j)
        = 2 ^ (L - k) * (3 ^ k - 2 ^ k) := by
      have : ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (L - k + j)
          = 2 ^ (L - k) * ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      rw [this, geom_sum]
    rw [← hgeo]
    apply Finset.sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (hhi j hj))

/-- Swap0 truncation equation: `Cb = 3 * Cb' + 2^(L-1)`,
`Cb - Ca = 3^oa * (3^d - 1)` gives `3 * Cb' - Ca = 3^oa*(3^d-1) - 2^(L-1)`. -/
theorem swap0_equation {Cb Cb' Ca : ℤ} {oa d L : ℕ}
    (hCb : Cb = 3 * Cb' + 2 ^ (L - 1))
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    3 * Cb' - Ca = 3 ^ oa * (3 ^ d - 1) - 2 ^ (L - 1) := by
  linarith

/-- Swap0 truncated pair is a `(d-1)`-merge iff `Ca + 2^(L-2) = 3^oa`
(given `L ≥ 2`, `d ≥ 1`). -/
theorem swap0_merge_iff {Cb' Ca : ℤ} {oa d L : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (htrunc : 3 * Cb' - Ca = 3 ^ oa * (3 ^ d - 1) - 2 ^ (L - 1)) :
    Cb' - Ca = 3 ^ oa * (3 ^ (d - 1) - 1) ↔ Ca + 2 ^ (L - 2) = 3 ^ oa := by
  have hpow : (2 : ℤ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    have hL1 : L - 1 = (L - 2) + 1 := by omega
    rw [hL1, pow_succ']
  have hpow3 : (3 : ℤ) ^ d = 3 * 3 ^ (d - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [show m + 1 - 1 = m from rfl, pow_succ]
    ring
  have e1 : (3 : ℤ) ^ oa * (3 ^ d - 1) = 3 ^ oa * 3 ^ d - 3 ^ oa := by ring
  have e2 : (3 : ℤ) ^ oa * (3 ^ (d - 1) - 1) = 3 ^ oa * 3 ^ (d - 1) - 3 ^ oa := by ring
  have e3 : (3 : ℤ) ^ oa * 3 ^ d = 3 * (3 ^ oa * 3 ^ (d - 1)) := by
    rw [hpow3]; ring
  constructor <;> intro h <;> linarith [htrunc, h, hpow, e1, e2, e3]

/-- `Ca + 2^(L-2) = 3^oa` is impossible for `oa ≥ 2` given the C lower
bound `2 * (3^oa - 2^oa) ≤ Ca` and `oa ≤ L - 1`. -/
theorem swap0_impossible {Ca oa L : ℕ} (hoa : 2 ≤ oa) (hL : oa ≤ L - 1)
    (hbound : 2 * (3 ^ oa - 2 ^ oa) ≤ Ca) :
    Ca + 2 ^ (L - 2) ≠ 3 ^ oa := by
  intro h
  have h1 : 2 ^ (oa - 1) ≤ 2 ^ (L - 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 * 2 ^ (oa - 1) < 3 ^ oa := by
    obtain ⟨m, rfl⟩ : ∃ m, oa = m + 2 := ⟨oa - 2, by omega⟩
    have h3 : (2 : ℕ) ^ (m + 1) < 3 ^ (m + 1) :=
      Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h6 : m + 2 - 1 = m + 1 := by omega
    rw [h6]
    calc 3 * 2 ^ (m + 1) < 3 * 3 ^ (m + 1) := by omega
    _ = 3 ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
  have hle : 2 ^ oa ≤ 3 ^ oa := Nat.pow_le_pow_left (by norm_num) oa
  have h4 : 2 * 2 ^ oa = 4 * 2 ^ (oa - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, oa = m + 1 := ⟨oa - 1, by omega⟩
    simp [pow_succ]
    ring
  have hbound' : 2 * 3 ^ oa ≤ Ca + 2 * 2 ^ oa := by omega
  omega

/-- `oa = 1` case: `Ca + 2^(L-2) = 3` with `2 ≤ Ca` forces `L ≤ 2`. -/
theorem swap0_oa_one {Ca L : ℕ} (hbound : 2 ≤ Ca)
    (h : Ca + 2 ^ (L - 2) = 3) : L ≤ 2 := by
  by_contra hL
  push_neg at hL
  have : 2 ≤ 2 ^ (L - 2) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end SwapTruncation
