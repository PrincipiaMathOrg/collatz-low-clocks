import Collatz.Ledger.ShortcutDirichletTriples
import Collatz.Ledger.ShortcutFirstOddRelocation

/-! # Fibres of the shortcut clock through the first odd input -/

namespace CollatzConjecture

open Function

/-- The first odd state reached after processing the first odd input.
The clock includes any initial and final halving steps in that prefix. -/
def ShortcutOneOddArrival (n t y : ℕ) : Prop :=
  Odd y ∧ shortcutStep^[t] n = y ∧ shortcutOddCount t n = 1

private theorem shortcutOneOddArrival_clock_le {n t u y z : ℕ}
    (h : ShortcutOneOddArrival n t y) (h' : ShortcutOneOddArrival n u z) : t ≤ u := by
  by_contra! hlt
  have hAt : shortcutOddCount (u + 1) n = 2 := by
    rw [shortcutOddCount_add, h'.2.2, h'.2.1]
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr h'.1]
  have hcount := shortcutOddCount_add (u + 1) (t - (u + 1)) n
  rw [Nat.add_sub_of_le (show u + 1 ≤ t by omega), hAt, h.2.2] at hcount
  omega

/-- A start belongs to at most one fibre indexed by its full first odd clock
and the first odd state following that clock. -/
theorem shortcutOneOddArrival_unique {n t u y z : ℕ}
    (h : ShortcutOneOddArrival n t y) (h' : ShortcutOneOddArrival n u z) : t = u ∧ y = z := by
  have ht := le_antisymm (shortcutOneOddArrival_clock_le h h') (shortcutOneOddArrival_clock_le h' h)
  refine ⟨ht, ?_⟩
  rw [← h.2.1, ht, h'.2.1]

private theorem shortcutStep_two_mul_for_fibres (x : ℕ) : shortcutStep (2 * x) = x := by
  rw [shortcutStep, ite_eq_left ⟨x, by omega⟩]
  omega

/-- An odd affine equation with an odd target certifies the entire first
odd-landing clock, including the initial power of two. -/
theorem shortcutOneOddArrival_of_odd_affine {x y e : ℕ} (hx : Odd x) (hy : Odd y)
    (he : 0 < e) (haff : 2 ^ e * y = 3 * x + 1) (i : ℕ) :
    ShortcutOneOddArrival (2 ^ i * x) (i + e) y :=
  ⟨hy, (shortcut_oneOddPrefix_of_dyadic_affine (i := i) hx he haff.symm).2⟩

/-- All starts in the same first odd-landing fibre have equal reciprocal
stationary weights. -/
theorem shortcutOneOddArrival_stationaryHarmonicWeight_eq {p : ℕ → ℝ}
    (hp : ∀ v, p v = shortcutSurvival 1 v * p (shortcutStep v))
    {n m t y : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ShortcutOneOddArrival n t y) (h' : ShortcutOneOddArrival m t y) :
    p n / (n : ℝ) = p m / (m : ℝ) :=
  stationaryHarmonicWeight_eq_of_balanced_hit hp hn hm
    (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)

/-- The two residue classes supporting positive incoming odd-fibre charge
have explicit strictly smaller odd ancestors. -/
theorem exists_smaller_odd_ancestor_of_mod_nine_four_or_eight {y : ℕ}
    (hy : Odd y) (hr : y % 9 = 4 ∨ y % 9 = 8) :
    ∃ n : ℕ, Odd n ∧ 0 < n ∧ n < y ∧ ∃ t, 0 < t ∧ t ≤ 3 ∧ shortcutStep^[t] n = y := by
  have hy₂ := Nat.odd_iff.mp hy
  rcases hr with h | h
  · let k := y / 18
    have hyform : y = 18 * k + 13 := by dsimp [k]; omega
    let n := 16 * k + 11
    let a := 24 * k + 17
    have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    have ha : Odd a := Nat.odd_iff.mpr (by dsimp [a]; omega)
    have h₁ : shortcutStep n = a := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
      dsimp [n, a]
      omega
    have h₂ : shortcutStep a = 2 * y := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha), hyform]
      dsimp [a]
      omega
    refine ⟨n, hn, by dsimp [n]; omega, by rw [hyform]; dsimp [n]; omega, 3, by decide, by decide, ?_⟩
    rw [show 3 = 2 + 1 from rfl, iterate_succ_apply, h₁,
      show 2 = 1 + 1 from rfl, iterate_succ_apply, h₂, iterate_one, shortcutStep_two_mul_for_fibres]
  · let k := y / 18
    have hyform : y = 18 * k + 17 := by dsimp [k]; omega
    let n := 12 * k + 11
    have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    refine ⟨n, hn, by dsimp [n]; omega, by rw [hyform]; dsimp [n]; omega, 1, by decide, by decide, ?_⟩
    rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn), hyform]
    dsimp [n]
    omega

#print axioms shortcutOneOddArrival_unique
#print axioms shortcutOneOddArrival_of_odd_affine
#print axioms shortcutOneOddArrival_stationaryHarmonicWeight_eq
#print axioms exists_smaller_odd_ancestor_of_mod_nine_four_or_eight

end CollatzConjecture
