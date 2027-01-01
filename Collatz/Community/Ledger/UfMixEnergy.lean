import Mathlib.Tactic

namespace CollatzConjecture.UfMixEnergy

/-- Energy dissipation identity: if `E (i+1) = E i - D i` with
    nonnegative dissipation, energy is antitone. -/
theorem energy_antitone {E D : ℕ → ℚ}
    (hE : ∀ i, E (i + 1) = E i - D i) (hD : ∀ i, 0 ≤ D i) :
    Antitone E := by
  apply antitone_nat_of_succ_le
  intro i
  rw [hE i]
  linarith [hD i]

/-- Telescoped total dissipation over `n` steps. -/
theorem total_dissipation {E D : ℕ → ℚ}
    (hE : ∀ i, E (i + 1) = E i - D i) (n : ℕ) :
    E 0 - E n = ∑ i ∈ Finset.range n, D i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, hE n]
    ring

/-- Partial decay bound form: a contraction factor `q < 1` applied
    at each of `s` steps gives `E s ≤ q^s * E 0` for nonnegative
    initial energy. The UF-mix instance is `q = sqrt(1 - 1.8e-8)`
    for `s ≥ 97`, kept here as an explicit hypothesis. -/
theorem partial_decay {E : ℕ → ℚ} {q : ℚ} (hq : 0 ≤ q)
    (hE0 : 0 ≤ E 0) (hstep : ∀ i, E (i + 1) ≤ q * E i) (s : ℕ) :
    E s ≤ q ^ s * E 0 := by
  induction s with
  | zero => simpa using le_refl (E 0)
  | succ s ih =>
    calc E (s + 1) ≤ q * E s := hstep s
      _ ≤ q * (q ^ s * E 0) := by
          exact mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (s + 1) * E 0 := by ring

/-- Aligned-subspace partial isometry form: on the aligned subspace
    energy is preserved exactly (zero dissipation). -/
theorem aligned_preserved {E D : ℕ → ℚ}
    (hE : ∀ i, E (i + 1) = E i - D i) {i : ℕ} (hD : D i = 0) :
    E (i + 1) = E i := by
  rw [hE i, hD, sub_zero]

end CollatzConjecture.UfMixEnergy
