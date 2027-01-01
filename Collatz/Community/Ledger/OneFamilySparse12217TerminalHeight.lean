import Collatz.Community.Ledger.OneFamilySparse12217SourceHorizon

/-! Terminal height of the original q12217 source.

With `L = H+9` and `g = (H-3)/121`, the source `N` of `2187*N + 17803 = 2^L*M` satisfies
`2^g * N ≤ shortcutStep^[L] N`. From clock 12 the centre has period 11 and each lap multiplies
the coefficient of the correction by 2187 against 2048 from the clock. Eleven laps gain at
least a factor two, `2 * 2048^11 ≤ 2187^11`, and `L = m + 12 + 121*g` with `m = (H-3) % 121`,
so the coefficient at the last clock is at least `(3/2) * 2^g * 2^L`. There is no bound on `M`.
-/

namespace CollatzConjecture.OneFamilySparse12217TerminalHeight
open OneFamilySparse12217SourceHorizon

/-- `k` laps from any clock at or after twelve. -/
theorem laps (m : ℕ) : ∀ k, next^[m + 12 + 11 * k] start =
    ((next^[m + 12] start).1, 2187 ^ k * (next^[m + 12] start).2)
  | 0 => by simp
  | k+1 => by
      have h := period (m + 11 * k)
      rw [show m + 11 * k + 12 + 11 = m + 12 + 11 * (k + 1) by ring,
        show m + 11 * k + 12 = m + 12 + 11 * k by ring, laps m k] at h
      rw [h]
      exact Prod.ext rfl (by simp only; rw [pow_succ]; ring)

theorem eleven : 2 * 2048 ^ 11 ≤ 2187 ^ 11 := by norm_num

/-- The coefficient at the last clock. -/
theorem coefficient (H : ℕ) (hH : 128 ≤ H) :
    3 * (2 ^ ((H - 3) / 121) * 2 ^ (H + 9)) ≤ 2 * (next^[H + 9] start).2 := by
  obtain ⟨g, m, hg, hL⟩ : ∃ g m, (H - 3) / 121 = g ∧ H + 9 = m + 12 + 11 * (11 * g) :=
    ⟨(H - 3) / 121, (H - 3) % 121, rfl, by omega⟩
  rw [hg, hL, laps]
  have ratio := (fine (m + 12)).2.2 (by omega)
  have grow : 2 ^ g * 2048 ^ (11 * g) ≤ 2187 ^ (11 * g) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left eleven g
  have pw : 2 ^ (m + 12 + 11 * (11 * g)) = 2 ^ (m + 12) * 2048 ^ (11 * g) := by
    rw [pow_add, pow_mul]; norm_num
  show 3 * (2 ^ g * 2 ^ (m + 12 + 11 * (11 * g))) ≤
    2 * (2187 ^ (11 * g) * (next^[m + 12] start).2)
  rw [pw]
  calc 3 * (2 ^ g * (2 ^ (m + 12) * 2048 ^ (11 * g)))
      = (2 ^ g * 2048 ^ (11 * g)) * (3 * 2 ^ (m + 12)) := by ring
    _ ≤ 2187 ^ (11 * g) * (2 * (next^[m + 12] start).2) := Nat.mul_le_mul grow ratio
    _ = 2 * (2187 ^ (11 * g) * (next^[m + 12] start).2) := by ring

/-- The source has gained the factor `2^g` at the last clock `L = H+9`. -/
theorem terminal (H M N : ℕ) (hH : 128 ≤ H) (hM : 1 ≤ M)
    (eqn : 2187*N + 17803 = 2^(H+9)*M) :
    2^((H-3)/121) * N ≤ shortcutStep^[H+9] N := by
  have main := track M (H + 9) 0 N start (by simpa [start] using eqn) fun j _ => (fine j).1
  rw [pow_zero, one_mul] at main
  have hp := (fine (H + 9)).2.1
  have coef := Nat.mul_le_mul_right M (coefficient H hH)
  have r1 : 3 * (2 ^ ((H - 3) / 121) * 2 ^ (H + 9)) * M =
      3 * (2 ^ ((H - 3) / 121) * (2 ^ (H + 9) * M)) := by ring
  have r2 : 2 * (next^[H + 9] start).2 * M = 2 * ((next^[H + 9] start).2 * M) := by ring
  rw [r1, r2] at coef
  have scaled : 2187 * (2 ^ ((H - 3) / 121) * N) + 17803 * 2 ^ ((H - 3) / 121) =
      2 ^ ((H - 3) / 121) * (2 ^ (H + 9) * M) := by rw [← eqn]; ring
  have large : 2 ^ 20 ≤ 2 ^ ((H - 3) / 121) * (2 ^ (H + 9) * M) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 20 ≤ H + 9))
      (le_trans (Nat.le_mul_of_pos_right _ hM) (Nat.le_mul_of_pos_left _ (by positivity)))
  generalize 2 ^ ((H - 3) / 121) * (2 ^ (H + 9) * M) = Z at coef scaled large
  generalize (next^[H + 9] start).2 * M = Y at main coef
  generalize (next^[H + 9] start).1 = p at main hp
  generalize 2 ^ ((H - 3) / 121) * N = GN at scaled ⊢
  generalize 2 ^ ((H - 3) / 121) = G at scaled
  norm_num at large
  omega

end CollatzConjecture.OneFamilySparse12217TerminalHeight

#print axioms CollatzConjecture.OneFamilySparse12217TerminalHeight.terminal
#print axioms CollatzConjecture.OneFamilySparse12217TerminalHeight.coefficient
#print axioms CollatzConjecture.OneFamilySparse12217TerminalHeight.laps
