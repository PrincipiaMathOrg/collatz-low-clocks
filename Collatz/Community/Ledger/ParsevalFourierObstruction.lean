import Mathlib

namespace CollatzConjecture.ParsevalFourierObstruction

open Finset

/-- Exponent obstruction: for `s ≥ 0` (intended `s = log₂ λ`,
`λ ≥ 1`), absolute Fourier summability requiring `τ > s` is
incompatible with a Parseval bound `τ ≤ s / 2`.  The concrete Parseval
input is an explicit hypothesis of the consumer. -/
theorem tau_incompatible {s tau : ℝ}
    (hs : 0 ≤ s) (hneed : s < tau) (hparseval : tau ≤ s / 2) :
    False := by
  linarith

/-- Hence no exponent `tau` satisfies both requirements. -/
theorem no_tau {s : ℝ} (hs : 0 ≤ s) :
    ¬ ∃ tau : ℝ, s < tau ∧ tau ≤ s / 2 := by
  rintro ⟨tau, hneed, hparseval⟩
  exact tau_incompatible hs hneed hparseval

/-- Atom countermodel, finite form: if every one of `N` Fourier
coefficients has squared magnitude `p ^ 2` (an atom of mass `p`), the
total square mass is exactly `N * p ^ 2`. -/
theorem atom_square_mass (p : ℝ) (N : ℕ) :
    ∑ _k ∈ Finset.range N, p ^ 2 = N * p ^ 2 := by
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- That atom square mass is unbounded as the number of frequencies
grows, for any nonzero atom mass.  Thus no fixed Parseval budget bounds
all finite frequency windows for an atom. -/
theorem atom_square_mass_unbounded {p : ℝ} (hp : p ≠ 0) (B : ℝ) :
    ∃ N : ℕ, B < ∑ _k ∈ Finset.range N, p ^ 2 := by
  have hpos : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  obtain ⟨N, hN⟩ := exists_nat_gt (B / p ^ 2)
  refine ⟨N, ?_⟩
  rw [atom_square_mass]
  have := (div_lt_iff₀ hpos).mp hN
  calc
    B < N * p ^ 2 := by
      have h := mul_lt_mul_of_pos_right hN hpos
      rwa [div_mul_cancel₀ B (ne_of_gt hpos)] at h
    _ = (N : ℝ) * p ^ 2 := by norm_num

/-- Combined obstruction in predicate form: an absolute-Fourier
requirement identified with `s < tau` and a Parseval conclusion
identified with `tau ≤ s / 2` cannot both hold when `s ≥ 0`.
Identifications are explicit hypotheses. -/
theorem absolute_fourier_not_parseval {s tau : ℝ}
    (hs : 0 ≤ s) (hneed : s < tau) :
    ¬ tau ≤ s / 2 :=
  fun hparseval => tau_incompatible hs hneed hparseval

end CollatzConjecture.ParsevalFourierObstruction
