import Mathlib

/-!
# Anchor doors reduction: iff and density core

Abstract reduction logic: `Q ↔ (P9 ↔ P243)` gives `Q` from either
both sides or neither, and `¬Q` from exactly one side; anchor
coverage from a funded witness for every pair; two strict doors
into the same `B` compose; low-valuation density bound
`127 / 2^(s+8) < 1 / 2^(s+1)` as exact cross-multiplied arithmetic
(`127 * 2^(s+1) < 2^(s+8)` since `127 < 128 = 2^7`), decaying by a
factor `2` per increment of `s`.

Explicitly NOT established: the actual doors `D/E`, funded
witnesses, `Rs` exact remaining set, or either open step.
-/

namespace CollatzConjecture.AnchorDoorsReduction

/-- `Q ↔ (P9 ↔ P243)`: both sides give `Q`. -/
theorem q_of_both {Q P9 P243 : Prop} (hQ : Q ↔ (P9 ↔ P243))
    (h9 : P9) (h243 : P243) : Q :=
  hQ.mpr ⟨fun _ => h243, fun _ => h9⟩

/-- Neither side also gives `Q`. -/
theorem q_of_neither {Q P9 P243 : Prop} (hQ : Q ↔ (P9 ↔ P243))
    (h9 : ¬P9) (h243 : ¬P243) : Q :=
  hQ.mpr ⟨fun h => absurd h h9, fun h => absurd h h243⟩

/-- Exactly one side refutes `Q`. -/
theorem not_q_of_one {Q P9 P243 : Prop} (hQ : Q ↔ (P9 ↔ P243))
    (h9 : P9) (h243 : ¬P243) : ¬Q :=
  fun hq => h243 ((hQ.mp hq).mp h9)

theorem not_q_of_one' {Q P9 P243 : Prop} (hQ : Q ↔ (P9 ↔ P243))
    (h9 : ¬P9) (h243 : P243) : ¬Q :=
  fun hq => h9 ((hQ.mp hq).mpr h243)

/-- Anchor coverage: a funded witness for every pair gives the
anchor statement for every pair. -/
theorem anchor_coverage {Pair : Type*} {Funded Anchor : Pair → Prop}
    (h : ∀ p, Funded p → Anchor p) (hw : ∀ p, Funded p) :
    ∀ p, Anchor p :=
  fun p => h p (hw p)

/-- Two strict doors into the same `B`: both sources lie below `B`,
and the smaller door source is below the larger. -/
theorem doors_strict {D E B : ℕ} (hD : D < B) (hE : E < B) :
    D < B ∧ E < B ∧ min D E < B ∧ min D E ≤ max D E :=
  ⟨hD, hE, by omega, by omega⟩

/-- Low-valuation density bound, cross-multiplied exact form:
`127 * 2^(s+1) < 2^(s+8)`, i.e. `127/2^(s+8) < 1/2^(s+1)`. -/
theorem lowval_density (s : ℕ) : 127 * 2 ^ (s + 1) < 2 ^ (s + 8) := by
  have h : (2 : ℕ) ^ (s + 8) = 128 * 2 ^ (s + 1) := by
    rw [show s + 8 = (s + 1) + 7 by ring, pow_add]; norm_num; ring
  rw [h]
  have hpos : 0 < 2 ^ (s + 1) := pow_pos (by norm_num) _
  omega

/-- Density halving per increment of `s`:
`127 * 2^(s+9) = 2 * (127 * 2^(s+8))` in denominator form. -/
theorem density_halving (s : ℕ) :
    2 ^ (s + 9) = 2 * 2 ^ (s + 8) := by
  rw [show s + 9 = (s + 8) + 1 by ring, pow_succ]; ring

/-- Complement form: at most `127` of every `256` low-valuation
classes at `s = 0` scale (`127/256 < 1/2`). -/
theorem lowval_base : 127 * 2 < 256 ∧ 127 < 128 := by norm_num

end CollatzConjecture.AnchorDoorsReduction
