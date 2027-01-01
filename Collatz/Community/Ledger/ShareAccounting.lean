import Mathlib

/-! (lean-c) share-accounting
transfer identity for prof (lean-17181d31696b, 54e9 consumer).
Abstract finite algebra only; companion BennetShareGap
lean-2260cf4927c1 not duplicated. -/

namespace ShareAccounting

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Profit of share vector `s` at raw rates `r`. -/
def prof (s r : ι → ℝ) : ℝ := ∑ i, s i * r i

/-- (i) Transferring `δ` of share from `i` to `j` changes profit by
exactly `δ * (r j - r i)`.  The new share vector is specified
pointwise; no nonnegativity is needed for the identity. -/
theorem prof_transfer {s s' r : ι → ℝ} {i j : ι} (hij : i ≠ j) {δ : ℝ}
    (hi : s' i = s i - δ) (hj : s' j = s j + δ)
    (hother : ∀ k, k ≠ i → k ≠ j → s' k = s k) :
    prof s' r = prof s r + δ * (r j - r i) := by
  have hdiff : prof s' r - prof s r
      = ∑ k, (s' k - s k) * r k := by
    rw [prof, prof, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum : ∑ k, (s' k - s k) * r k
      = (s' i - s i) * r i + (s' j - s j) * r j := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
    · rw [Finset.sum_pair hij]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hother k hk.1 hk.2]
      ring
  have h := hdiff.trans hsum
  rw [hi, hj] at h
  ring_nf at h ⊢
  linarith [h]

/-- (ii) Two share vectors (each summing to 1) have profits within
`(max r - min r) / 2 * ∑ |s - s'|` when every `r i ∈ [m, M]`.
Centring at `(m + M) / 2` makes each centred rate at most
`(M - m) / 2` in absolute value. -/
theorem prof_lipschitz {s s' r : ι → ℝ} {m M : ℝ}
    (hs : ∑ i, s i = 1) (hs' : ∑ i, s' i = 1)
    (hr : ∀ i, m ≤ r i ∧ r i ≤ M) :
    |prof s r - prof s' r| ≤ (M - m) / 2 * ∑ i, |s i - s' i| := by
  set c : ℝ := (m + M) / 2 with hc
  have hcentre : prof s r - prof s' r
      = ∑ i, (s i - s' i) * (r i - c) := by
    have hzero : ∑ i, (s i - s' i) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hs, hs']
      ring
    rw [prof, prof, ← Finset.sum_sub_distrib]
    rw [← sub_zero (∑ i, (s i * r i - s' i * r i)), ← hzero,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcentre]
  calc |∑ i, (s i - s' i) * (r i - c)|
      ≤ ∑ i, |(s i - s' i) * (r i - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (M - m) / 2 * |s i - s' i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have hbound : |r i - c| ≤ (M - m) / 2 := by
          rw [abs_le]
          constructor <;> [have := (hr i).1; have := (hr i).2] <;>
            simp only [hc] <;> linarith
        have hnonneg : (0:ℝ) ≤ (M - m) / 2 := by
          have := (hr i).1
          have := (hr i).2
          linarith
        calc |s i - s' i| * |r i - c|
            ≤ |s i - s' i| * ((M - m) / 2) :=
              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
          _ = (M - m) / 2 * |s i - s' i| := by ring
    _ = (M - m) / 2 * ∑ i, |s i - s' i| := by
        rw [Finset.mul_sum]

/-- (iii) Nonnegative shares summing to 1 with rates in `[lo, hi]`
have profit in `[lo, hi]`. -/
theorem prof_mem_Icc {s r : ι → ℝ} {lo hi : ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs : ∑ i, s i = 1)
    (hr : ∀ i, lo ≤ r i ∧ r i ≤ hi) :
    lo ≤ prof s r ∧ prof s r ≤ hi := by
  constructor
  · calc lo = ∑ i, s i * lo := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, s i * r i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hr i).1 (hs_nonneg i)
      _ = prof s r := rfl
  · calc prof s r = ∑ i, s i * r i := rfl
      _ ≤ ∑ i, s i * hi :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hr i).2 (hs_nonneg i)
      _ = hi := by rw [← Finset.sum_mul, hs, one_mul]

end ShareAccounting
