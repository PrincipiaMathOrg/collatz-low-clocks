import Mathlib
import Collatz.Community.Ledger.DeficitFloorInterface

/- Mixed e-band deficit telescoping, companion to
DeficitFloorInterface (delegate lean-5982c86bb279, note n-a8b760f21e).

Paper floors (t >= 10, q <= 13): e >= 16 gives deficit >= 0.3342,
e in [8,16) gives deficit >= 0.1859601847 (floor 0.1859), e < 8 gives only >= 0.
An escape path mixes bands; this file proves the bookkeeping:
per-step floors c i telescope to margin >= sum c i, and a path with
n1 high-band steps, n2 mid-band steps and the rest arbitrary
(nonnegative deficit) needs margin >= 0.3342*n1 + 0.1859*n2.
The band floors themselves are hypotheses here, NOT established in
Lean; supplying them for the concrete DP is the same finite-check
obligation named in DeficitFloorInterface. -/

namespace DeficitFloorBands

/-- Per-step floors telescope to total margin. -/
theorem margin_ge_of_step_floors (s r c : ℕ → ℝ) :
    ∀ n : ℕ, (∀ i : ℕ, i < n → c i ≤ s i - r i - s (i + 1)) →
      (∑ i ∈ Finset.range n, c i)
        ≤ s 0 - (∑ i ∈ Finset.range n, r i) - s n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp
  | succ n ih =>
      intro h
      have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hlast := h n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- Two-band count form: if every step deficit is >= 0 and the
high-band steps (set A) have deficit >= 0.3342 while mid-band steps
(set B, disjoint from A) have deficit >= 0.1859601847 (floor 0.1859), total margin is at
least 0.3342 * |A| + 0.1859 * |B|. -/
theorem margin_ge_two_bands (s r : ℕ → ℝ) (n : ℕ)
    (A B : Finset ℕ) (hA : A ⊆ Finset.range n)
    (hB : B ⊆ Finset.range n) (hdisj : Disjoint A B)
    (h0 : ∀ i : ℕ, i < n → 0 ≤ s i - r i - s (i + 1))
    (hhi : ∀ i ∈ A, 3342 / 10000 ≤ s i - r i - s (i + 1))
    (hmid : ∀ i ∈ B, 1859 / 10000 ≤ s i - r i - s (i + 1)) :
    3342 / 10000 * A.card + 1859 / 10000 * B.card
      ≤ s 0 - (∑ i ∈ Finset.range n, r i) - s n := by
  have hstep : ∀ i : ℕ, i < n →
      (if i ∈ A then 3342 / 10000
       else if i ∈ B then 1859 / 10000 else 0)
        ≤ s i - r i - s (i + 1) := by
    intro i hi
    by_cases hiA : i ∈ A
    · simp only [hiA, if_true]; exact hhi i hiA
    · by_cases hiB : i ∈ B
      · simp only [hiA, hiB, if_false, if_true]; exact hmid i hiB
      · simp only [hiA, hiB, if_false]; exact h0 i hi
  have hsum := margin_ge_of_step_floors s r
    (fun i => if i ∈ A then 3342 / 10000
              else if i ∈ B then 1859 / 10000 else 0) n hstep
  have hdecomp : ∀ i : ℕ,
      (if i ∈ A then (3342 : ℝ) / 10000
       else if i ∈ B then 1859 / 10000 else 0)
        = (if i ∈ A then (3342 : ℝ) / 10000 else 0)
          + (if i ∈ B then (1859 : ℝ) / 10000 else 0) := by
    intro i
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
    · exact absurd hiB (fun h => Finset.disjoint_left.mp hdisj hiA h)
    · simp [hiA, hiB]
    · simp [hiA, hiB]
    · simp [hiA, hiB]
  have hsplit : (∑ i ∈ Finset.range n,
        (if i ∈ A then (3342 : ℝ) / 10000
         else if i ∈ B then 1859 / 10000 else 0))
      = 3342 / 10000 * A.card + 1859 / 10000 * B.card := by
    calc (∑ i ∈ Finset.range n,
          (if i ∈ A then (3342 : ℝ) / 10000
           else if i ∈ B then 1859 / 10000 else 0))
        = ∑ i ∈ Finset.range n,
            ((if i ∈ A then (3342 : ℝ) / 10000 else 0)
             + (if i ∈ B then (1859 : ℝ) / 10000 else 0)) :=
          Finset.sum_congr rfl (fun i _ => hdecomp i)
      _ = 3342 / 10000 * A.card + 1859 / 10000 * B.card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA,
            Finset.inter_eq_right.mpr hB, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
  rw [hsplit] at hsum
  exact hsum

end DeficitFloorBands
