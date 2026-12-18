import Mathlib

namespace CollatzConjecture.ParitySubgroup

/-- The parity pairing: send each even number to the next odd number and
each odd number back to the preceding even number. -/
def pair (n : ℕ) : ℕ := if Even n then n + 1 else n - 1

theorem pair_even {n : ℕ} (hn : Even n) : pair n = n + 1 := by
  unfold pair; rw [ite_eq_left hn]

theorem pair_odd {n : ℕ} (hn : ¬ Even n) : pair n = n - 1 := by
  unfold pair; rw [ite_eq_right hn]

/-- The pairing swaps parity. -/
theorem pair_parity (n : ℕ) : Even (pair n) ↔ ¬ Even n := by
  by_cases hn : Even n
  · rw [pair_even hn]
    constructor
    · intro h
      exact absurd h (Nat.not_even_iff_odd.mpr (Even.add_odd hn odd_one))
    · intro h
      exact absurd hn h
  · rw [pair_odd hn]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    obtain ⟨k, hk⟩ := hodd
    constructor
    · intro _
      exact hn
    · intro _
      use k
      omega

/-- The pairing is an involution, hence a bijection of `ℕ`. -/
theorem pair_pair (n : ℕ) : pair (pair n) = n := by
  by_cases hn : Even n
  · rw [pair_even hn]
    have hodd : ¬ Even (n + 1) := by
      rw [Nat.not_even_iff_odd]
      exact Even.add_odd hn odd_one
    rw [pair_odd hodd]
    omega
  · rw [pair_odd hn]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    obtain ⟨k, hk⟩ := hodd
    have heven : Even (n - 1) := by use k; omega
    rw [pair_even heven]
    omega

theorem pair_bijective : Function.Bijective pair :=
  Function.bijective_iff_has_inverse.mpr ⟨pair, pair_pair, pair_pair⟩

/-- The pairing restricts to a bijection of `range (2 * N)`, pairing the
evens with the odds there. -/
theorem pair_mem_range {N n : ℕ} (hn : n < 2 * N) : pair n < 2 * N := by
  by_cases he : Even n
  · rw [pair_even he]
    obtain ⟨k, hk⟩ := he
    omega
  · rw [pair_odd he]
    omega

/-- The even class is unbounded above: parity/subgroup data alone imposes
no finite cap `E`. -/
theorem evens_unbounded (B : ℕ) : ∃ e : ℕ, Even e ∧ B < e :=
  ⟨2 * (B + 1), ⟨B + 1, by ring⟩, by omega⟩

/-- The odd class is likewise unbounded above. -/
theorem odds_unbounded (B : ℕ) : ∃ o : ℕ, Odd o ∧ B < o :=
  ⟨2 * (B + 1) + 1, ⟨B + 1, by ring⟩, by omega⟩

/-- Counterexample form: no finite bound `E` contains all even numbers,
so any cap on an even-parity parameter must use hypotheses beyond parity. -/
theorem no_even_cap (E : ℕ) : ¬ ∀ e : ℕ, Even e → e ≤ E := by
  intro h
  obtain ⟨e, he, hlt⟩ := evens_unbounded E
  exact absurd (h e he) (not_le_of_gt hlt)

end CollatzConjecture.ParitySubgroup
