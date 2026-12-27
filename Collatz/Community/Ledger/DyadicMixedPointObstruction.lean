import Collatz.Community.Ledger.DyadicMixedPoint
import Collatz.Community.Ledger.DyadicMixedPointControl
import Collatz.Community.Ledger.DyadicMixedCensusA
import Collatz.Community.Ledger.DyadicMixedCensusB
import Collatz.Community.Ledger.DyadicMixedCensusC
import Collatz.Community.Ledger.DyadicMixedCensusD
import Collatz.Community.Ledger.DyadicMixedCensusE
import Collatz.Community.Ledger.DyadicMixedCensusF
import Collatz.Community.Ledger.DyadicMixedCensusG
import Collatz.Community.Ledger.DyadicMixedCensusH
import Collatz.Community.Ledger.DyadicMixedCensusI

/-! # The dyadic mixed-point obstruction at `E = 10`, without hypothesis

Assembly of Principia findings n-4233f301f7 in the one-merge certificate model of
n-64042fbed8 (Theorem B).  `DyadicMixedPoint` proves, from the orbit census `Census`,
that no drop line and no merge line with `E = 10` lives on a class containing the point
`(-1, 504259/32)` of `ℤ₂ × ℤ₃`, and that for `E ≥ 10` no finite family of lines covers
the odd `z ≡ 2 (mod 3)`.  The census itself is checked by kernel reflection in
`DyadicMixedCensusCore` (sieve below `2 ^ 16`) and `DyadicMixedCensusA` … `I`
(the `84049` targets).  Here the two are joined.  `DyadicMixedPointControl` shows that the
model itself is satisfiable (a one-merge line with `E = 10` on another class).

This is a statement about one kind of certificate (one-merge lines for the fixed
constants `K = 196609`, target class `67 (mod 243)`).  It gives no information about
the Collatz conjecture itself. -/

namespace CollatzConjecture.DyadicMixedPointObstruction

open CollatzConjecture.DyadicMixedPoint (AtPoint DropLine MergeLine no_line_at_point
  no_finite_cover)

/-- The census, all `84049` targets `m = 20479 + 248832 j` below the price cap: no iterate
of `T^10 m = 1180979 + 14348907 j` is a checkpoint. -/
theorem census_all : ∀ j, j < 84049 → DyadicMixedCensus.Safe (1180979 + 14348907 * j) := by
  intro j hj
  by_cases c0 : j < 11000
  · exact DyadicMixedCensus.batchA j (by omega) c0
  by_cases c1 : j < 21000
  · exact DyadicMixedCensus.batchB j (by omega) c1
  by_cases c2 : j < 30000
  · exact DyadicMixedCensus.batchC j (by omega) c2
  by_cases c3 : j < 39000
  · exact DyadicMixedCensus.batchD j (by omega) c3
  by_cases c4 : j < 48000
  · exact DyadicMixedCensus.batchE j (by omega) c4
  by_cases c5 : j < 57000
  · exact DyadicMixedCensus.batchF j (by omega) c5
  by_cases c6 : j < 66000
  · exact DyadicMixedCensus.batchG j (by omega) c6
  by_cases c7 : j < 75000
  · exact DyadicMixedCensus.batchH j (by omega) c7
  exact DyadicMixedCensus.batchI j (by omega) hj

/-- The census checker iterates the shortcut map. -/
theorem T_eq (n : ℕ) : DyadicMixedCensus.T n = shortcutStep n := by
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    have e1 : DyadicMixedCensus.T n = n / 2 := by
      first
        | exact if_pos h
        | simp [DyadicMixedCensus.T, h]
    have e2 : shortcutStep n = n / 2 := by
      first
        | exact if_pos he
        | simp [shortcutStep, he]
    rw [e1, e2]
  · have h1 : n % 2 = 1 := by omega
    have e1 : DyadicMixedCensus.T n = (3 * n + 1) / 2 := by
      first
        | exact if_neg h
        | simp [DyadicMixedCensus.T, h]
    rw [e1, DyadicMixedPoint.step_odd h1]

theorem T_eq_step : DyadicMixedCensus.T = shortcutStep := funext T_eq

/-- The checkpoints of the semantic file are the checkpoints of the census. -/
theorem checkpoint_bridge {y : ℕ} (h : DyadicMixedPoint.Checkpoint y) :
    DyadicMixedCensus.Checkpoint y := by
  rcases h with h | h
  · have hb : y ∈ DyadicMixedCensus.bank := by
      first
        | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        | (simp only [DyadicMixedCensus.bank, List.mem_cons, List.mem_nil_iff, or_false]; exact h)
    exact Or.inl hb
  · exact Or.inr h

/-- **The orbit census** of n-4233f301f7, as used by `DyadicMixedPoint`. -/
theorem census : DyadicMixedPoint.Census := by
  intro j hj i hck
  have hs : ¬ DyadicMixedCensus.Checkpoint
      (DyadicMixedCensus.T^[i] (1180979 + 14348907 * j)) := census_all j hj i
  rw [T_eq_step] at hs
  exact hs (checkpoint_bridge hck)

/-- **No line through the mixed point.**  A class `r (mod 2 ^ a 3 ^ j)` that contains the
point `(-1, 504259/32)` of `ℤ₂ × ℤ₃` carries neither a drop line nor a one-merge line with
`E = 10`. -/
theorem no_line_at_mixed_point {a j r : ℕ} (hp : AtPoint a j r) :
    ¬ DropLine a r ∧ ¬ MergeLine 10 a j r :=
  no_line_at_point census hp

/-- **No finite one-merge cover for `E ≥ 10`.**  For every finite family of lines
`(a, j, r)`, each a drop line or a merge line with exponent `E ≥ 10` on the class
`r (mod 2 ^ a 3 ^ j)`, there are arbitrarily large odd `z ≡ 2 (mod 3)` in none of the
classes. -/
theorem no_finite_merge_cover {E : ℕ} (hE : 10 ≤ E) (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ l ∈ L, DropLine l.1 l.2.2 ∨ MergeLine E l.1 l.2.1 l.2.2) (N : ℕ) :
    ∃ z, N ≤ z ∧ z % 2 = 1 ∧ z % 3 = 2 ∧
      ∀ l ∈ L, ¬ Nat.ModEq (2 ^ l.1 * 3 ^ l.2.1) z l.2.2 :=
  no_finite_cover census hE L hL N

/-- Consistency with the positive control: the class of
`DyadicMixedPointControl.merge_line_exists`, which carries a one-merge line with `E = 10`,
does not contain the mixed point. -/
theorem control_misses_point : ¬ AtPoint 1 50 (9592 + 3 ^ 50) :=
  fun h => (no_line_at_mixed_point h).2 DyadicMixedPointControl.merge_line_exists

#print axioms census
#print axioms no_line_at_mixed_point
#print axioms no_finite_merge_cover

end CollatzConjecture.DyadicMixedPointObstruction
