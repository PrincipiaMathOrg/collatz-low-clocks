import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.TernaryOorCore

/- Abstract ternary-class proportion core for
lean-611c4350792d (every ternary class contains positive
proportion of oor points). Ballot/Fourier estimates are
explicit hypotheses, as the part allows. Proved:
(1) proportion lower-bound transitivity: a class count
    at least `c * f` with `c > 0` and `f > 0` is
    positive; (2) minimum over finitely many classes:
    if every class in a finset has count at least
    `c * f`, the total is at least `card * (c * f)`;
(3) residue class members `k0 + 3^D * t` are congruent
    to `k0` modulo `3^D`; (4) `exp` constant positivity.
NOT proved here: ballot prefixes, Fourier
equidistribution, oor identification, UFSF mixing.
Collatz is not proved. -/

theorem proportion_positive {count c f : ℝ}
    (hc : 0 < c) (hf : 0 < f) (h : c * f ≤ count) :
    0 < count :=
  lt_of_lt_of_le (mul_pos hc hf) h

theorem total_lower {ι : Type*} (s : Finset ι)
    {count : ι → ℝ} {c f : ℝ}
    (h : ∀ i ∈ s, c * f ≤ count i) :
    s.card * (c * f) ≤ ∑ i ∈ s, count i := by
  have hsum : ∑ _i ∈ s, c * f ≤ ∑ i ∈ s, count i :=
    Finset.sum_le_sum h
  rwa [Finset.sum_const, nsmul_eq_mul] at hsum

theorem class_congr (k0 D t : ℕ) :
    (k0 + 3 ^ D * t) % 3 ^ D = k0 % 3 ^ D := by
  rw [Nat.add_mul_mod_self_left]

theorem exp_const_pos (D : ℝ) : 0 < Real.exp (-0.481 * D) :=
  Real.exp_pos _

end CollatzConjecture.TernaryOorCore
