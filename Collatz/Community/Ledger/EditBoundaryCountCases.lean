import Collatz.Community.Ledger.EditBoundaryCount

/-! # The other edit types at one boundary (HV06)

The symmetric substitution (`b < a`) and the two one-sided edits (an extra
letter on either path), each reduced to `BoundaryCount.core_count`.
-/

namespace CollatzConjecture
namespace BoundaryCount

open Function

/-- **Substitution boundary, `b < a`.** -/
theorem substitution_boundary_count_gt {N S J a b s₂ H : ℕ} (hba : b < a) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u u' : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          (u : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (a + s₂) + 1) * Nat.fib (S + 2)) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = b + (e + 1) := ⟨a - b - 1, by omega⟩
  have hα : Odd (3 * ((2 : ℤ) ^ (e + 1) - 1)) := by
    have h2 : Even ((2 : ℤ) ^ (e + 1)) := (even_two).pow_of_ne_zero (by omega)
    exact (by decide : Odd (3 : ℤ)).mul (h2.sub_odd odd_one)
  apply core_count (α := 3 * ((2 : ℤ) ^ (e + 1) - 1))
    (β := (2 : ℤ) ^ (e + 1) * (3 : ℤ) ^ (J + 1))
    (γ := -((2 : ℤ) ^ (e + 1) - 1)) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u, u', hu, hu', huu⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := huu.dvd
  have h1 : 3 * (shortcutStep^[S] q : ℤ) + 1 = 2 ^ (b + (e + 1)) * (u : ℤ) := by
    exact_mod_cast hu
  have h2 : 3 * (shortcutStep^[S] q' : ℤ) + 1 = 2 ^ b * (u' : ℤ) := by exact_mod_cast hu'
  have ht' : (u' : ℤ) - u = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro (-t) ?_
  push_cast
  linear_combination -h1 + (2 : ℤ) ^ (e + 1) * h2 + 3 * (2 : ℤ) ^ (e + 1) * hdiff +
    (2 : ℤ) ^ (b + (e + 1)) * ht'

/-- **Extra letter on the partner's path.** The partner takes one more letter
`b ≥ 1` (`3 y' + 1 = 2 ^ b u'`) before the common block: `y ≡ u'` modulo `2 ^ s₂`. -/
theorem insertion_boundary_count {N S J b s₂ H : ℕ} (hb : 1 ≤ b) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u' : ℕ, 3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          ((shortcutStep^[S] q : ℕ) : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (b + s₂) + 1) * Nat.fib (S + 2)) := by
  have hα : Odd ((2 : ℤ) ^ b - 3) := by
    have h2 : Even ((2 : ℤ) ^ b) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd (by decide)
  apply core_count (α := (2 : ℤ) ^ b - 3) (β := -(3 : ℤ) ^ (J + 1)) (γ := 1) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u', hu', hyu⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := hyu.dvd
  have h2 : 3 * (shortcutStep^[S] q' : ℤ) + 1 = 2 ^ b * (u' : ℤ) := by exact_mod_cast hu'
  have ht' : (u' : ℤ) - (shortcutStep^[S] q : ℤ) = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro t ?_
  push_cast
  linear_combination -h2 - 3 * hdiff - (2 : ℤ) ^ b * ht'

/-- **Extra letter on the start's own path.** The start takes one more letter
`a ≥ 1` (`3 y + 1 = 2 ^ a u`) before the common block: `u ≡ y'` modulo `2 ^ s₂`. -/
theorem deletion_boundary_count {N S J a s₂ H : ℕ} (ha : 1 ≤ a) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          (u : ℤ) ≡ ((shortcutStep^[S] q' : ℕ) : ℤ) [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (a + s₂) + 1) * Nat.fib (S + 2)) := by
  have hα : Odd ((2 : ℤ) ^ a - 3) := by
    have h2 : Even ((2 : ℤ) ^ a) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd (by decide)
  apply core_count (α := (2 : ℤ) ^ a - 3) (β := (2 : ℤ) ^ a * (3 : ℤ) ^ J) (γ := 1) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u, hu, huy⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := huy.dvd
  have h1 : 3 * (shortcutStep^[S] q : ℤ) + 1 = 2 ^ a * (u : ℤ) := by exact_mod_cast hu
  have ht' : (shortcutStep^[S] q' : ℤ) - (u : ℤ) = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro (-t) ?_
  push_cast
  linear_combination -h1 + (2 : ℤ) ^ a * hdiff + (2 : ℤ) ^ a * ht'

end BoundaryCount
end CollatzConjecture
