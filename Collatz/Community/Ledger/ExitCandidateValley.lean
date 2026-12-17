import Collatz.Ledger.LastExit

/-!
# Exit candidates as a valley interval

For `z ≡ 3 (mod 4)` the second Collatz step is `(3z + 1)/2`, so the condition
`2X < 3z + 1` in `ExitCandidate` is implied by the clock condition at `k = 1` whenever the
horizon is at least two (`exitCandidate_iff`). With `valleyMin z = min_{1 ≤ j ≤ 40} T^j z`:
`ExitCandidate X 40 z ↔ X ∈ [z, valleyMin z - 1]` (`exitCandidate_forty_iff_mem_Icc`).
Even numbers, in particular the doubling ray `2^k a` with `k ≥ 1`, are never candidates
(`not_exitCandidate_double`).

This is a characterisation of the finite exit test only; it proves neither open step.
-/

namespace CollatzConjecture
namespace ExitCandidateValley

/-- The two Collatz steps of a number `3 mod 4`. -/
theorem iterate_two_of_mod_four {z : ℕ} (hz : z % 4 = 3) :
    collatzStep^[1 + 1] z = (3 * z + 1) / 2 := by
  have h1 : collatzStep z = 3 * z + 1 := by
    unfold collatzStep
    split_ifs with h
    · rw [Nat.even_iff] at h
      omega
    · rfl
  have h2 : collatzStep (3 * z + 1) = (3 * z + 1) / 2 := by
    unfold collatzStep
    split_ifs with h
    · rfl
    · rw [Nat.even_iff] at h
      omega
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]

/-- For horizons `H ≥ 2` the size condition `2X < 3z + 1` is redundant. -/
theorem exitCandidate_iff {X H z : ℕ} (hH : 2 ≤ H) :
    ExitCandidate X H z ↔ z ≤ X ∧ z % 4 = 3 ∧ ∀ k < H, X < collatzStep^[k + 1] z := by
  unfold ExitCandidate
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    have h := h4 1 (by omega)
    rw [iterate_two_of_mod_four h2] at h
    omega

/-- The valley of `z`: its least value among the steps `1, …, 40`. -/
def valleyMin (z : ℕ) : ℕ :=
  (Finset.range 40).inf' (Finset.nonempty_range_iff.2 (by norm_num))
    (fun k => collatzStep^[k + 1] z)

theorem exitCandidate_forty_iff {X z : ℕ} (hz : z % 4 = 3) :
    ExitCandidate X 40 z ↔ z ≤ X ∧ X < valleyMin z := by
  rw [exitCandidate_iff (by norm_num), valleyMin, Finset.lt_inf'_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, fun k hk => h3 k (Finset.mem_range.1 hk)⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, hz, fun k hk => h3 k (Finset.mem_range.2 hk)⟩

/-- **Valley interval.** For `z ≡ 3 (mod 4)`, `ExitCandidate X 40 z` holds exactly for
`X ∈ [z, valleyMin z - 1]`. -/
theorem exitCandidate_forty_iff_mem_Icc {X z : ℕ} (hz : z % 4 = 3) :
    ExitCandidate X 40 z ↔ X ∈ Finset.Icc z (valleyMin z - 1) := by
  rw [exitCandidate_forty_iff hz, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

/-- Even numbers are never exit candidates; in particular no point `2 * m` of a doubling
ray is one. -/
theorem not_exitCandidate_double (X H m : ℕ) : ¬ExitCandidate X H (2 * m) := by
  unfold ExitCandidate
  rintro ⟨-, h, -⟩
  omega

#print axioms exitCandidate_iff
#print axioms exitCandidate_forty_iff
#print axioms exitCandidate_forty_iff_mem_Icc
#print axioms not_exitCandidate_double

end ExitCandidateValley
end CollatzConjecture
