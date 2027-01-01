import Mathlib

/-!
# Signed diagonal split

Abstract finite lemmas for the signed diagonal consumer form
`S_m ≤ ∑ k < m, |c k| + R_m`, the positive/negative profile split, and the
finite sign-constant telescoping identity.  All dynamical input (the diagonal
terms, the centre terms, and the entrywise defect bound) is an explicit
hypothesis; no census values are asserted and persistence is not established.
-/

namespace SignedDiagonalSplit

open Finset

/-- Entrywise defect bound for a dot product: replacing one law by another
changes the pairing by at most the entrywise absolute defect. -/
theorem dot_defect_le {n : ℕ} (a b g : Fin n → ℝ) :
    |(∑ i, a i * g i) - ∑ i, b i * g i| ≤ ∑ i, |a i - b i| * |g i| := by
  have h : (∑ i, a i * g i) - ∑ i, b i * g i = ∑ i, (a i - b i) * g i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul]

/-- Signed diagonal split: if each diagonal term `t j` is within defect
`d j` of the centre term `c (m - 1 - j)`, then
`∑ j < m, |t j| ≤ ∑ k < m, |c k| + ∑ j < m, d j`. -/
theorem signed_diagonal_le {m : ℕ} {t c d : ℕ → ℝ}
    (h : ∀ j < m, |t j - c (m - 1 - j)| ≤ d j) :
    (∑ j ∈ Finset.range m, |t j|)
      ≤ (∑ k ∈ Finset.range m, |c k|) + ∑ j ∈ Finset.range m, d j := by
  have hpoint : ∀ j ∈ Finset.range m, |t j| ≤ |c (m - 1 - j)| + d j := by
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    calc |t j| = |(t j - c (m - 1 - j)) + c (m - 1 - j)| := by ring_nf
      _ ≤ |t j - c (m - 1 - j)| + |c (m - 1 - j)| := abs_add_le _ _
      _ ≤ d j + |c (m - 1 - j)| := by linarith [h j hj']
      _ = |c (m - 1 - j)| + d j := by ring
  calc (∑ j ∈ Finset.range m, |t j|)
      ≤ ∑ j ∈ Finset.range m, (|c (m - 1 - j)| + d j) :=
        Finset.sum_le_sum hpoint
    _ = (∑ j ∈ Finset.range m, |c (m - 1 - j)|)
          + ∑ j ∈ Finset.range m, d j := Finset.sum_add_distrib
    _ = (∑ k ∈ Finset.range m, |c k|) + ∑ j ∈ Finset.range m, d j := by
        congr 1
        exact Finset.sum_range_reflect (fun k => |c k|) m

/-- Positive-part profile bound, one side of the profile split. -/
theorem pos_profile_le {m : ℕ} {t c d : ℕ → ℝ}
    (h : ∀ j < m, |t j - c (m - 1 - j)| ≤ d j) :
    (∑ j ∈ Finset.range m, max (t j) 0)
      ≤ (∑ k ∈ Finset.range m, max (c k) 0) + ∑ j ∈ Finset.range m, d j := by
  have hpoint : ∀ j ∈ Finset.range m,
      max (t j) 0 ≤ max (c (m - 1 - j)) 0 + d j := by
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    have hd : 0 ≤ d j := le_trans (abs_nonneg _) (h j hj')
    have hle : t j - c (m - 1 - j) ≤ d j :=
      le_trans (le_abs_self _) (h j hj')
    have h1 : t j ≤ max (c (m - 1 - j)) 0 + d j := by
      have : c (m - 1 - j) ≤ max (c (m - 1 - j)) 0 := le_max_left _ _
      linarith
    have h2 : (0 : ℝ) ≤ max (c (m - 1 - j)) 0 + d j := by
      have : (0 : ℝ) ≤ max (c (m - 1 - j)) 0 := le_max_right _ _
      linarith
    exact max_le h1 h2
  calc (∑ j ∈ Finset.range m, max (t j) 0)
      ≤ ∑ j ∈ Finset.range m, (max (c (m - 1 - j)) 0 + d j) :=
        Finset.sum_le_sum hpoint
    _ = (∑ j ∈ Finset.range m, max (c (m - 1 - j)) 0)
          + ∑ j ∈ Finset.range m, d j := Finset.sum_add_distrib
    _ = (∑ k ∈ Finset.range m, max (c k) 0)
          + ∑ j ∈ Finset.range m, d j := by
        congr 1
        exact Finset.sum_range_reflect (fun k => max (c k) 0) m

/-- Negative-part profile bound, the other side of the profile split. -/
theorem neg_profile_le {m : ℕ} {t c d : ℕ → ℝ}
    (h : ∀ j < m, |t j - c (m - 1 - j)| ≤ d j) :
    (∑ j ∈ Finset.range m, max (-t j) 0)
      ≤ (∑ k ∈ Finset.range m, max (-c k) 0) + ∑ j ∈ Finset.range m, d j := by
  have hpoint : ∀ j ∈ Finset.range m,
      max (-t j) 0 ≤ max (-c (m - 1 - j)) 0 + d j := by
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    have hd : 0 ≤ d j := le_trans (abs_nonneg _) (h j hj')
    have hle : -(t j - c (m - 1 - j)) ≤ d j :=
      le_trans (neg_le_abs _) (h j hj')
    have h1 : -t j ≤ max (-c (m - 1 - j)) 0 + d j := by
      have : -c (m - 1 - j) ≤ max (-c (m - 1 - j)) 0 := le_max_left _ _
      linarith
    have h2 : (0 : ℝ) ≤ max (-c (m - 1 - j)) 0 + d j := by
      have : (0 : ℝ) ≤ max (-c (m - 1 - j)) 0 := le_max_right _ _
      linarith
    exact max_le h1 h2
  calc (∑ j ∈ Finset.range m, max (-t j) 0)
      ≤ ∑ j ∈ Finset.range m, (max (-c (m - 1 - j)) 0 + d j) :=
        Finset.sum_le_sum hpoint
    _ = (∑ j ∈ Finset.range m, max (-c (m - 1 - j)) 0)
          + ∑ j ∈ Finset.range m, d j := Finset.sum_add_distrib
    _ = (∑ k ∈ Finset.range m, max (-c k) 0)
          + ∑ j ∈ Finset.range m, d j := by
        congr 1
        exact Finset.sum_range_reflect (fun k => max (-c k) 0) m

/-- Profile split: `prof_m ≤ max (∑ max (c k) 0, ∑ max (-c k) 0) + R_m`. -/
theorem prof_le {m : ℕ} {t c d : ℕ → ℝ}
    (h : ∀ j < m, |t j - c (m - 1 - j)| ≤ d j) :
    max (∑ j ∈ Finset.range m, max (t j) 0)
        (∑ j ∈ Finset.range m, max (-t j) 0)
      ≤ max (∑ k ∈ Finset.range m, max (c k) 0)
            (∑ k ∈ Finset.range m, max (-c k) 0)
          + ∑ j ∈ Finset.range m, d j := by
  apply max_le
  · exact le_trans (pos_profile_le h) (by
      have := le_max_left (∑ k ∈ Finset.range m, max (c k) 0)
        (∑ k ∈ Finset.range m, max (-c k) 0)
      linarith)
  · exact le_trans (neg_profile_le h) (by
      have := le_max_right (∑ k ∈ Finset.range m, max (c k) 0)
        (∑ k ∈ Finset.range m, max (-c k) 0)
      linarith)

/-- Finite sign-constant telescoping: if `c k = alpha k - alpha (k+1)` and
`c` does not change sign on `[K, N)`, then
`∑ k ∈ Ico K N, |c k| = |alpha K - alpha N|`. -/
theorem sum_abs_eq_of_sign_constant {K N : ℕ} (hKN : K ≤ N)
    {c alpha : ℕ → ℝ}
    (hc : ∀ k, c k = alpha k - alpha (k + 1))
    (hsign : (∀ k ∈ Finset.Ico K N, 0 ≤ c k)
      ∨ (∀ k ∈ Finset.Ico K N, c k ≤ 0)) :
    (∑ k ∈ Finset.Ico K N, |c k|) = |alpha K - alpha N| := by
  have htele : (∑ k ∈ Finset.Ico K N, c k) = alpha K - alpha N := by
    have h1 : (∑ k ∈ Finset.Ico K N, c k)
        = ∑ k ∈ Finset.Ico K N, (-(alpha (k + 1) - alpha k)) := by
      exact Finset.sum_congr rfl fun k _ => by rw [hc k]; ring
    have htele_range : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (alpha (k + 1) - alpha k))
          = alpha n - alpha 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [h1, Finset.sum_neg_distrib, Finset.sum_Ico_eq_sub _ hKN,
      htele_range N, htele_range K]
    ring
  rcases hsign with hpos | hneg
  · have hsum : (∑ k ∈ Finset.Ico K N, |c k|)
        = ∑ k ∈ Finset.Ico K N, c k :=
      Finset.sum_congr rfl fun k hk => abs_of_nonneg (hpos k hk)
    rw [hsum, htele]
    apply Eq.symm
    apply abs_of_nonneg
    rw [← htele]
    exact Finset.sum_nonneg hpos
  · have hsum : (∑ k ∈ Finset.Ico K N, |c k|)
        = -(∑ k ∈ Finset.Ico K N, c k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk => abs_of_nonpos (hneg k hk)
    rw [hsum, htele]
    have hle : alpha K - alpha N ≤ 0 := by
      rw [← htele]
      exact Finset.sum_nonpos hneg
    rw [abs_of_nonpos hle]

#print axioms dot_defect_le
#print axioms signed_diagonal_le
#print axioms prof_le
#print axioms sum_abs_eq_of_sign_constant

end SignedDiagonalSplit
