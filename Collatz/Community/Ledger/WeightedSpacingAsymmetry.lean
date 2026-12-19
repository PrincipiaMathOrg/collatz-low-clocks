import Mathlib

/-!
Weighted-spacing asymmetry decomposition identity (lean-cb41f04ab175).

Abstract finite algebra: spacings `s`, shifted spacings `s'`, weights
`wMinus`, `wPlus`.  The exact decomposition

  ∑ wPlus * s' - ∑ wMinus * s
    = ∑ wMinus * (s' - s) + ∑ (wPlus - wMinus) * s'

plus sign corollaries.  No Collatz specifics; census/constants are
explicit hypotheses where used.  Companion to ShareAccounting
(lean-17181d31696b), not a duplicate.
-/

namespace WeightedSpacingAsymmetry

open Finset

/-- Exact decomposition identity, for any finite index set. -/
theorem decomposition {ι : Type*} (t : Finset ι)
    (s s' wMinus wPlus : ι → ℝ) :
    (∑ i ∈ t, wPlus i * s' i) - (∑ i ∈ t, wMinus i * s i)
      = (∑ i ∈ t, wMinus i * (s' i - s i))
        + (∑ i ∈ t, (wPlus i - wMinus i) * s' i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- First term is nonpositive when shifted spacings do not exceed the
original spacings pointwise and the old weights are nonnegative. -/
theorem first_term_nonpos {ι : Type*} (t : Finset ι)
    (s s' wMinus : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ wMinus i)
    (hs : ∀ i ∈ t, s' i ≤ s i) :
    (∑ i ∈ t, wMinus i * (s' i - s i)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (by linarith [hs i hi])

/-- Second term is nonnegative under explicit stochastic-order
hypotheses on `Fin n`: both weights are probability weights,
`wPlus` is stochastically below `wMinus` in cumulative form
(partial sums of `wPlus` dominate those of `wMinus` at every
initial segment), and `s'` is antitone.  Proved by summation
by parts (Abel) over `range n`. -/
theorem second_term_nonneg {n : ℕ}
    (s' wMinus wPlus : ℕ → ℝ)
    (hwPlus : ∀ i, 0 ≤ wPlus i)
    (hwMinus : ∀ i, 0 ≤ wMinus i)
    (hsumPlus : ∑ i ∈ Finset.range n, wPlus i = 1)
    (hsumMinus : ∑ i ∈ Finset.range n, wMinus i = 1)
    (hcdf : ∀ k < n,
      ∑ i ∈ Finset.range (k + 1), wMinus i
        ≤ ∑ i ∈ Finset.range (k + 1), wPlus i)
    (hanti : Antitone s') :
    0 ≤ ∑ i ∈ Finset.range n, (wPlus i - wMinus i) * s' i := by
  -- Summation by parts with d i = wPlus i - wMinus i, D k = ∑ i<k, d i.
  set d : ℕ → ℝ := fun i => wPlus i - wMinus i with hd
  have hDtot : ∑ i ∈ Finset.range n, d i = 0 := by
    simp [hd, Finset.sum_sub_distrib, hsumPlus, hsumMinus]
  have hD : ∀ k < n, 0 ≤ ∑ i ∈ Finset.range (k + 1), d i := by
    intro k hk
    have := hcdf k hk
    simp [hd, Finset.sum_sub_distrib]
    linarith
  -- Abel identity: ∑ i<n, d i * s' i
  --   = D n * s' (n-1) + ∑ k<n-1, D (k+1) * (s' k - s' (k+1))  (n ≥ 1)
  -- proved directly by induction on n instead, to avoid index pain.
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp at hsumPlus hsumMinus ⊢
      have h1 : wPlus 0 = 1 := by simpa using hsumPlus
      have h2 : wMinus 0 = 1 := by simpa using hsumMinus
      simp [h1, h2]
    · -- Split off the last term and shift the last spacing value.
      have hsplit :
          ∑ i ∈ Finset.range (n + 1), d i * s' i
            = (∑ i ∈ Finset.range n, d i * (s' i - s' n))
              + (∑ i ∈ Finset.range (n + 1), d i) * s' n := by
        rw [Finset.sum_range_succ]
        have h1 : ∑ i ∈ Finset.range n, d i * (s' i - s' n)
            = (∑ i ∈ Finset.range n, d i * s' i)
              - (∑ i ∈ Finset.range n, d i) * s' n := by
          rw [Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h1, Finset.sum_range_succ]
        ring
      rw [show (∑ i ∈ Finset.range (n + 1), (wPlus i - wMinus i) * s' i)
            = ∑ i ∈ Finset.range (n + 1), d i * s' i from rfl, hsplit, hDtot]
      simp only [zero_mul, add_zero]
      -- Each summand: use partial-sum (Abel) form on range n.
      -- d i * (s' i - s' n) summed: rewrite via cumulative sums.
      have key : ∀ m : ℕ,
          ∑ i ∈ Finset.range (m + 1), d i * (s' i - s' n)
            = (∑ i ∈ Finset.range (m + 1), d i) * (s' m - s' n)
              + ∑ k ∈ Finset.range m,
                  (∑ i ∈ Finset.range (k + 1), d i)
                    * ((s' k - s' n) - (s' (k + 1) - s' n)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : (∑ i ∈ Finset.range (m + 1 + 1), d i * (s' i - s' n))
              = (∑ i ∈ Finset.range (m + 1), d i * (s' i - s' n))
                + d (m + 1) * (s' (m + 1) - s' n) :=
            Finset.sum_range_succ _ _
          have h2 : (∑ i ∈ Finset.range (m + 1 + 1), d i)
              = (∑ i ∈ Finset.range (m + 1), d i) + d (m + 1) :=
            Finset.sum_range_succ _ _
          have h3 : (∑ k ∈ Finset.range (m + 1),
                (∑ i ∈ Finset.range (k + 1), d i)
                  * ((s' k - s' n) - (s' (k + 1) - s' n)))
              = (∑ k ∈ Finset.range m,
                  (∑ i ∈ Finset.range (k + 1), d i)
                    * ((s' k - s' n) - (s' (k + 1) - s' n)))
                + (∑ i ∈ Finset.range (m + 1), d i)
                  * ((s' m - s' n) - (s' (m + 1) - s' n)) :=
            Finset.sum_range_succ _ _
          rw [h1, ihm, h2, h3]
          ring
      have hn' : n = (n - 1) + 1 := by omega
      have hsum_eq : (∑ i ∈ Finset.range n, d i * (s' i - s' n))
          = ∑ i ∈ Finset.range ((n - 1) + 1), d i * (s' i - s' n) := by
        nth_rewrite 1 [hn']
        rfl
      rw [hsum_eq, key (n - 1)]
      apply add_nonneg
      · -- (∑ i<n, d i) = D (n-1+1) ≥ 0 and s' (n-1) ≥ s' n
        apply mul_nonneg
        · exact hD (n - 1) (by omega)
        · have : s' n ≤ s' (n - 1) := hanti (by omega)
          linarith
      · apply Finset.sum_nonneg
        intro k hk
        rw [Finset.mem_range] at hk
        apply mul_nonneg (hD k (by omega))
        have : s' (k + 1) ≤ s' k := hanti (by omega)
        linarith

/-- Combined sign statement: under the hypotheses above the
decomposition's first term is ≤ 0 and second term is ≥ 0, so the
total change is the sum of a nonpositive spacing effect and a
nonnegative weight-shift effect. -/
theorem decomposition_signs {n : ℕ}
    (s s' wMinus wPlus : ℕ → ℝ)
    (hwPlus : ∀ i, 0 ≤ wPlus i)
    (hwMinus : ∀ i, 0 ≤ wMinus i)
    (hsumPlus : ∑ i ∈ Finset.range n, wPlus i = 1)
    (hsumMinus : ∑ i ∈ Finset.range n, wMinus i = 1)
    (hs : ∀ i, s' i ≤ s i)
    (hcdf : ∀ k < n,
      ∑ i ∈ Finset.range (k + 1), wMinus i
        ≤ ∑ i ∈ Finset.range (k + 1), wPlus i)
    (hanti : Antitone s') :
    (∑ i ∈ Finset.range n, wPlus i * s' i)
        - (∑ i ∈ Finset.range n, wMinus i * s i)
      = (∑ i ∈ Finset.range n, wMinus i * (s' i - s i))
        + (∑ i ∈ Finset.range n, (wPlus i - wMinus i) * s' i)
    ∧ (∑ i ∈ Finset.range n, wMinus i * (s' i - s i)) ≤ 0
    ∧ 0 ≤ ∑ i ∈ Finset.range n, (wPlus i - wMinus i) * s' i :=
  ⟨decomposition _ s s' wMinus wPlus,
   first_term_nonpos _ s s' wMinus (fun i _ => hwMinus i) (fun i _ => hs i),
   second_term_nonneg s' wMinus wPlus hwPlus hwMinus hsumPlus hsumMinus
     hcdf hanti⟩

end WeightedSpacingAsymmetry
