import Collatz.Ledger.BasinDensityBridge

/-! # Adjacent pairs `(2n, 2n+1)` under the odd branch

Write `n + 1 = 2^a * m`. Two ordinary steps send the pair `(2n, 2n+1)` with `n` odd to
the pair `(2n', 2n'+1)` with `n' + 1 = 2^(a-1) * (3m)`. After `a` such transports the
pair is `(2n₀, 2n₀+1)` with `n₀ + 1 = 3^a * m`. If `3^a * m ≡ 3 (mod 4)` the two orbits
then merge in three more steps; if `3^a * m = 4j + 1` they reach `j` and `6j + 1`.
All statements are exact identities of ordinary iterates at the common clock `2a + 3`.
-/

namespace CollatzConjecture
namespace AdjacentPairTransport

open Function

theorem collatzStep_even {x : ℕ} (h : x % 2 = 0) : collatzStep x = x / 2 := by
  have he : Even x := Nat.even_iff.mpr h
  rw [collatzStep, ite_eq_left he]

theorem collatzStep_odd {x : ℕ} (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  have he : ¬Even x := by
    rw [Nat.even_iff]
    omega
  rw [collatzStep, ite_eq_right he]

/-- Two steps move an adjacent pair with odd half to the next adjacent pair. -/
theorem iterate_two_double_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep^[2] (2 * n) = 3 * n + 1 ∧ collatzStep^[2] (2 * n + 1) = 3 * n + 2 := by
  constructor
  · change collatzStep (collatzStep (2 * n)) = 3 * n + 1
    rw [collatzStep_even (x := 2 * n) (by omega)]
    have e : 2 * n / 2 = n := by omega
    rw [e, collatzStep_odd h]
  · change collatzStep (collatzStep (2 * n + 1)) = 3 * n + 2
    rw [collatzStep_odd (x := 2 * n + 1) (by omega)]
    rw [collatzStep_even (x := 3 * (2 * n + 1) + 1) (by omega)]
    omega

/-- For `n ≡ 2 (mod 4)` the orbits of `2n` and `2n+1` agree after three steps. -/
theorem iterate_three_merge {n : ℕ} (h : n % 4 = 2) :
    collatzStep^[3] (2 * n) = collatzStep^[3] (2 * n + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 4 * s + 2 := ⟨n / 4, by omega⟩
  have a1 : collatzStep (2 * (4 * s + 2)) = 4 * s + 2 := by
    rw [collatzStep_even (x := 2 * (4 * s + 2)) (by omega)]
    omega
  have a2 : collatzStep (4 * s + 2) = 2 * s + 1 := by
    rw [collatzStep_even (x := 4 * s + 2) (by omega)]
    omega
  have a3 : collatzStep (2 * s + 1) = 6 * s + 4 := by
    rw [collatzStep_odd (x := 2 * s + 1) (by omega)]
    ring
  have b1 : collatzStep (2 * (4 * s + 2) + 1) = 24 * s + 16 := by
    rw [collatzStep_odd (x := 2 * (4 * s + 2) + 1) (by omega)]
    ring
  have b2 : collatzStep (24 * s + 16) = 12 * s + 8 := by
    rw [collatzStep_even (x := 24 * s + 16) (by omega)]
    omega
  have b3 : collatzStep (12 * s + 8) = 6 * s + 4 := by
    rw [collatzStep_even (x := 12 * s + 8) (by omega)]
    omega
  change collatzStep (collatzStep (collatzStep (2 * (4 * s + 2)))) =
    collatzStep (collatzStep (collatzStep (2 * (4 * s + 2) + 1)))
  rw [a1, a2, a3, b1, b2, b3]

/-- For `n = 4j` the orbits of `2n` and `2n+1` reach `j` and `6j+1` after three steps. -/
theorem iterate_three_residual (j : ℕ) :
    collatzStep^[3] (2 * (4 * j)) = j ∧ collatzStep^[3] (2 * (4 * j) + 1) = 6 * j + 1 := by
  have a1 : collatzStep (2 * (4 * j)) = 4 * j := by
    rw [collatzStep_even (x := 2 * (4 * j)) (by omega)]
    omega
  have a2 : collatzStep (4 * j) = 2 * j := by
    rw [collatzStep_even (x := 4 * j) (by omega)]
    omega
  have a3 : collatzStep (2 * j) = j := by
    rw [collatzStep_even (x := 2 * j) (by omega)]
    omega
  have b1 : collatzStep (2 * (4 * j) + 1) = 24 * j + 4 := by
    rw [collatzStep_odd (x := 2 * (4 * j) + 1) (by omega)]
    ring
  have b2 : collatzStep (24 * j + 4) = 12 * j + 2 := by
    rw [collatzStep_even (x := 24 * j + 4) (by omega)]
    omega
  have b3 : collatzStep (12 * j + 2) = 6 * j + 1 := by
    rw [collatzStep_even (x := 12 * j + 2) (by omega)]
    omega
  constructor
  · change collatzStep (collatzStep (collatzStep (2 * (4 * j)))) = j
    rw [a1, a2, a3]
  · change collatzStep (collatzStep (collatzStep (2 * (4 * j) + 1))) = 6 * j + 1
    rw [b1, b2, b3]

/-- One transport step in the parametrization `n + 1 = 2^(a+1) * m`. -/
theorem transport {a m n : ℕ} (hn : n + 1 = 2 ^ (a + 1) * m) :
    ∃ n', n' + 1 = 2 ^ a * (3 * m) ∧
      collatzStep^[2] (2 * n) = 2 * n' ∧ collatzStep^[2] (2 * n + 1) = 2 * n' + 1 := by
  have e : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by ring
  have e' : 2 ^ a * (3 * m) = 3 * (2 ^ a * m) := by ring
  rw [e] at hn
  have hodd : n % 2 = 1 := by omega
  obtain ⟨h1, h2⟩ := iterate_two_double_of_odd hodd
  refine ⟨(3 * n + 1) / 2, by omega, ?_, ?_⟩
  · rw [h1]
    omega
  · rw [h2]
    omega

/-- **Certain merger.** If `n + 1 = 2^a * m` and `3^a * m ≡ 3 (mod 4)`, the orbits of
`2n` and `2n+1` agree at the common clock `2a + 3`. -/
theorem merge_of_three_mod_four (a : ℕ) :
    ∀ m n : ℕ, n + 1 = 2 ^ a * m → 3 ^ a * m % 4 = 3 →
      collatzStep^[2 * a + 3] (2 * n) = collatzStep^[2 * a + 3] (2 * n + 1) := by
  induction a with
  | zero =>
    intro m n hn hw
    simp only [pow_zero, one_mul] at hn hw
    exact iterate_three_merge (by omega)
  | succ a ih =>
    intro m n hn hw
    obtain ⟨n', hn', h1, h2⟩ := transport hn
    have hw' : 3 ^ a * (3 * m) % 4 = 3 := by
      have e : 3 ^ a * (3 * m) = 3 ^ (a + 1) * m := by ring
      rw [e]
      exact hw
    have e2 : 2 * (a + 1) + 3 = (2 * a + 3) + 2 := by ring
    rw [e2, iterate_add_apply collatzStep (2 * a + 3) 2 (2 * n),
      iterate_add_apply collatzStep (2 * a + 3) 2 (2 * n + 1), h1, h2]
    exact ih (3 * m) n' hn' hw'

/-- **Exact residual.** If `n + 1 = 2^a * m` and `3^a * m = 4j + 1`, the orbits of `2n`
and `2n+1` are at `j` and `6j + 1` at the common clock `2a + 3`. -/
theorem residual_of_one_mod_four (a : ℕ) :
    ∀ m n j : ℕ, n + 1 = 2 ^ a * m → 3 ^ a * m = 4 * j + 1 →
      collatzStep^[2 * a + 3] (2 * n) = j ∧
        collatzStep^[2 * a + 3] (2 * n + 1) = 6 * j + 1 := by
  induction a with
  | zero =>
    intro m n j hn hw
    simp only [pow_zero, one_mul] at hn hw
    have hnj : n = 4 * j := by omega
    subst hnj
    exact iterate_three_residual j
  | succ a ih =>
    intro m n j hn hw
    obtain ⟨n', hn', h1, h2⟩ := transport hn
    have hw' : 3 ^ a * (3 * m) = 4 * j + 1 := by
      have e : 3 ^ a * (3 * m) = 3 ^ (a + 1) * m := by ring
      rw [e]
      exact hw
    have e2 : 2 * (a + 1) + 3 = (2 * a + 3) + 2 := by ring
    rw [e2, iterate_add_apply collatzStep (2 * a + 3) 2 (2 * n),
      iterate_add_apply collatzStep (2 * a + 3) 2 (2 * n + 1), h1, h2]
    exact ih (3 * m) n' j hn' hw'

/-- A step-invariant predicate is invariant under every iterate. -/
theorem invariant_iterate {P : ℕ → Prop} (hP : ∀ x, P (collatzStep x) ↔ P x) (i x : ℕ) :
    P (collatzStep^[i] x) ↔ P x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply, ih, hP]

/-- On the merging half, every step-invariant label agrees on `2n` and `2n+1`. -/
theorem adjacent_label_eq {P : ℕ → Prop} (hP : ∀ x, P (collatzStep x) ↔ P x)
    {a m n : ℕ} (hn : n + 1 = 2 ^ a * m) (hw : 3 ^ a * m % 4 = 3) :
    P (2 * n + 1) ↔ P (2 * n) := by
  have h := merge_of_three_mod_four a m n hn hw
  rw [← invariant_iterate hP (2 * a + 3) (2 * n + 1),
    ← invariant_iterate hP (2 * a + 3) (2 * n), h]

/-- On the other half, the two labels are those of `j` and `6j + 1`. -/
theorem adjacent_label_residual {P : ℕ → Prop} (hP : ∀ x, P (collatzStep x) ↔ P x)
    {a m n j : ℕ} (hn : n + 1 = 2 ^ a * m) (hw : 3 ^ a * m = 4 * j + 1) :
    (P (2 * n) ↔ P j) ∧ (P (2 * n + 1) ↔ P (6 * j + 1)) := by
  obtain ⟨h1, h2⟩ := residual_of_one_mod_four a m n j hn hw
  constructor
  · rw [← invariant_iterate hP (2 * a + 3) (2 * n), h1]
  · rw [← invariant_iterate hP (2 * a + 3) (2 * n + 1), h2]

/-- The basin of one on the merging half. -/
theorem reachesOne_adjacent_eq {a m n : ℕ} (hn : n + 1 = 2 ^ a * m)
    (hw : 3 ^ a * m % 4 = 3) : ReachesOne (2 * n + 1) ↔ ReachesOne (2 * n) :=
  adjacent_label_eq (fun x => reachesOne_iff_iterate 1 x) hn hw

/-- The basin of one on the residual half. -/
theorem reachesOne_adjacent_residual {a m n j : ℕ} (hn : n + 1 = 2 ^ a * m)
    (hw : 3 ^ a * m = 4 * j + 1) :
    (ReachesOne (2 * n) ↔ ReachesOne j) ∧ (ReachesOne (2 * n + 1) ↔ ReachesOne (6 * j + 1)) :=
  adjacent_label_residual (fun x => reachesOne_iff_iterate 1 x) hn hw

end AdjacentPairTransport
end CollatzConjecture
