import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodMillion

/-! # A nontrivial `collatzStep` cycle lies above `10^6`

If `n > 0` is a `collatzStep` periodic point other than `1, 2, 4`, then every point of its orbit
exceeds `10^6` (`points_gt`). Uses `FiniteConvergenceMillion.reachesOne_le_million`; a periodic
point whose orbit meets `1` is `1`, `2` or `4` (`of_reaches`). -/

namespace CollatzConjecture.CollatzCycleAboveMillion


open CollatzConjecture NoShortCollatzCycle

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < collatzStep x := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    omega
  · omega

theorem iterate_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < collatzStep^[i] n
  | 0 => hn
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_pos (iterate_pos hn i)

/-- A periodic point whose orbit meets `1` is `1`, `2` or `4`. -/
theorem of_reaches {n p j : ℕ} (hp0 : 0 < p) (hc : collatzStep^[p] n = n)
    (hj : collatzStep^[j] n = 1) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hp : Function.IsPeriodicPt collatzStep p n := hc
  have hper : collatzStep^[p * (j + 1)] n = n := (hp.mul_const (j + 1)).eq
  have hle : j ≤ p * (j + 1) := by nlinarith
  have : n = collatzStep^[p * (j + 1) - j] (collatzStep^[j] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hper]
  rw [hj] at this
  rw [this]
  exact orbit_one _

theorem points_gt {n p : ℕ} (hn : 0 < n) (hp0 : 0 < p) (hc : collatzStep^[p] n = n)
    (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) (i : ℕ) : 1000000 < collatzStep^[i] n := by
  by_contra hle
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp
    (FiniteConvergenceMillion.reachesOne_le_million _ (iterate_pos hn i) (by omega))
  obtain ⟨i', hi'⟩ := shortcut_in_orbit (collatzStep^[i] n) j
  rw [hi', ← Function.iterate_add_apply] at hj
  exact hne (of_reaches hp0 hc hj)

end CollatzConjecture.CollatzCycleAboveMillion
