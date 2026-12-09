import Mathlib

/-!
Supporting logic for the census-free176 arithmetic. The actual trajectory,
imported analytic inputs, finite matrices and numeric certificates remain
explicit interfaces. This does not assert a full actual-cycle176 theorem.
-/
namespace CollatzConjecture.MarkedPopulation
open Finset

/-- A state-dependent affine reward bound controls the whole high path,
rather than maximizing its rewards separately at every position. -/
theorem reward_prefix_bound {ι : Type*}
    (r : ι → ℝ) (W : ι → ι → ℝ) (A : ℕ → ι → ℝ)
    (hA : ∀ n i, 0 ≤ A n i)
    (hstep : ∀ n i k, r i + W i k * A n k ≤ A (n + 1) i)
    (height : ℕ → ℝ) (state : ℕ → ι)
    (hh : ∀ j, 0 ≤ height j)
    (hedge : ∀ j, height (j + 1) ≤ W (state j) (state (j + 1)) * height j)
    (n : ℕ) :
    (∑ j ∈ range n, r (state j) * height j) ≤ height 0 * A n (state 0) := by
  induction n generalizing height state with
  | zero => simpa using mul_nonneg (hh 0) (hA 0 (state 0))
  | succ n ih =>
    have ht := ih (fun j => height (j + 1)) (fun j => state (j + 1))
      (fun j => hh (j + 1)) (fun j => hedge (j + 1))
    have hb : height 1 * A n (state 1) ≤
        (W (state 0) (state 1) * height 0) * A n (state 1) :=
      mul_le_mul_of_nonneg_right (hedge 0) (hA n (state 1))
    rw [sum_range_succ']
    calc
      (∑ j ∈ range n, r (state (j + 1)) * height (j + 1)) +
          r (state 0) * height 0 = r (state 0) * height 0 +
          ∑ j ∈ range n, r (state (j + 1)) * height (j + 1) := add_comm _ _
      _ ≤
          r (state 0) * height 0 + height 1 * A n (state 1) := by linarith
      _ ≤ r (state 0) * height 0 +
          (W (state 0) (state 1) * height 0) * A n (state 1) := by linarith
      _ = height 0 * (r (state 0) + W (state 0) (state 1) * A n (state 1)) := by ring
      _ ≤ height 0 * A (n + 1) (state 0) :=
        mul_le_mul_of_nonneg_left (hstep n (state 0) (state 1)) (hh 0)

/-- A single exact mass comparison forces an integer number of marks. -/
theorem force_marks (m s a M : ℕ) (q L : ℝ)
    (hs : s ≤ m) (hm : m ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmass : L < (s : ℝ) + ((m - s : ℕ) : ℝ) * q)
    (hcert : (a : ℝ) - 1 + ((M : ℝ) - (a : ℝ) + 1) * q ≤ L) : a ≤ s := by
  by_contra h
  have hsr : s + 1 ≤ a := by omega
  have hsr' : (s : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hsr
  have hmm : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_sub hs] at hmass
  have h1 : 0 ≤ ((a : ℝ) - 1 - (s : ℝ)) * (1 - q) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ((M : ℝ) - (m : ℝ)) * q := mul_nonneg (by linarith) hq0
  nlinarith

/-- Superadditivity collapses all cyclic unmarked gaps to their total length. -/
theorem collapse_gap_cost (C : ℕ → ℝ) (h0 : C 0 = 0)
    (hadd : ∀ a b, C a + C b ≤ C (a + b)) (gaps : List ℕ) :
    (gaps.map C).sum ≤ C gaps.sum := by
  induction gaps with
  | nil => simp [h0]
  | cons a gaps ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      C a + (gaps.map C).sum ≤ C a + C gaps.sum := by linarith
      _ ≤ C (a + gaps.sum) := hadd a gaps.sum

/-- Nonnegative superadditive costs are monotone. -/
theorem gap_cost_monotone (C : ℕ → ℝ) (hpos : ∀ a, 0 ≤ C a)
    (hadd : ∀ a b, C a + C b ≤ C (a + b)) : Monotone C := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact le_trans (le_add_of_nonneg_right (hpos k)) (hadd a k)

/-- The final marked-population arithmetic, with the actual cyclic partition
and per-gap bounds left explicit. It applies to every arrangement of marks. -/
theorem marked_population_bound (m s M forced : ℕ) (gaps : List ℕ)
    (C : ℕ → ℝ) (B K : ℝ) (hB : 0 ≤ B)
    (hs : s ≤ m) (hm : m ≤ M) (hforced : forced ≤ s)
    (hgaps : gaps.sum = m - s)
    (h0 : C 0 = 0) (hpos : ∀ a, 0 ≤ C a)
    (hadd : ∀ a b, C a + C b ≤ C (a + b))
    (hK : K ≤ (s : ℝ) * B + (gaps.map C).sum) :
    K ≤ (M : ℝ) * B + C (M - forced) := by
  have hsM : s ≤ M := le_trans hs hm
  have hb : (s : ℝ) * B ≤ (M : ℝ) * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsM) hB
  have hg : gaps.sum ≤ M - forced := by omega
  have hc := collapse_gap_cost C h0 hadd gaps
  have hmono := gap_cost_monotone C hpos hadd hg
  linarith

#print axioms reward_prefix_bound
#print axioms force_marks
#print axioms collapse_gap_cost
#print axioms gap_cost_monotone
#print axioms marked_population_bound
end CollatzConjecture.MarkedPopulation
