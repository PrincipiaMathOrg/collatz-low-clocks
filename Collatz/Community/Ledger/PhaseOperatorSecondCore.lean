import Mathlib

/- Phase operator thirds / Jensen obstruction, second staged
slice (part lean-a180ed46b4d7), deepening the landed
PhaseOperatorCore remainder.

New here: the Jensen factor excess is exactly
`1706 / 23569`; its powers are unbounded, so iterating an
energy estimate `E' <= (25275 / 23569) * E` certifies no
decay at any number of steps (constant positive energy
satisfies every iterate); the Wielandt ratio bound in
contrapositive form; and the mean-gap vanishing interface
(nonnegative gaps with zero total vanish pointwise).

NOT established here: the exact branch definitions,
`T (A Fbar) = Fbar` for the actual operators, the Perron
eigenfunction mean-gap identity, the Jensen sibling-energy
bound itself, `lambda_L -> 1` or its failure, and any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseOperatorSecondCore

/-- Jensen factor excess over one, exact. -/
theorem jensen_excess :
    (25275 : ℝ) / 23569 - 1 = 1706 / 23569 := by norm_num

/-- Jensen factor powers are unbounded: for every bound
there is a number of iterates whose factor exceeds it. -/
theorem jensen_pow_unbounded (B : ℝ) :
    ∃ n : ℕ, B < (25275 / 23569 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B
    (show (1 : ℝ) < 25275 / 23569 by norm_num)
  exact ⟨n, hn⟩

/-- Constant positive energy satisfies the iterated Jensen
estimate at every step: no decay is certified. -/
theorem constant_energy_satisfies (E : ℝ) (hE : 0 ≤ E)
    (n : ℕ) :
    E ≤ (25275 / 23569 : ℝ) ^ n * E := by
  have h1 : (1 : ℝ) ≤ (25275 / 23569) ^ n := by
    apply one_le_pow₀
    norm_num
  nlinarith [mul_le_mul_of_nonneg_right h1 hE]

/-- Wielandt contrapositive: a ratio above the site bound
cannot satisfy the eigen-inequality at that site. -/
theorem wielandt_contrapositive {lam f a : ℝ} (ha : 0 < a)
    (h : f / a < lam) :
    ¬ lam * a ≤ f := by
  intro hle
  rw [div_lt_iff₀ ha] at h
  linarith

/-- Mean-gap vanishing: nonnegative gaps with zero total
vanish at every site. -/
theorem gap_eq_zero_of_sum_zero {ι : Type*} (s : Finset ι)
    (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hsum : ∑ i ∈ s, g i = 0) :
    ∀ i ∈ s, g i = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum
  exact h

/-- Mean-gap total from equal totals. -/
theorem gap_sum_eq_zero {ι : Type*} (s : Finset ι)
    (TF SbarF : ι → ℝ)
    (h : ∑ i ∈ s, TF i = ∑ i ∈ s, SbarF i) :
    ∑ i ∈ s, (TF i - SbarF i) = 0 := by
  rw [Finset.sum_sub_distrib, h, sub_self]

end CollatzConjecture.PhaseOperatorSecondCore
