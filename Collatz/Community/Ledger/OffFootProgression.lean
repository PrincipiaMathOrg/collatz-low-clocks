import Mathlib.Tactic

/-!
# Original-price off-Foot progression: exact arithmetic core

For `c = 24999058 + 21134460321792 * z`: exact residues
(`c % 576 = 82`, `c % 256 = 146 ≠ 91`, `c % 128 = 18`), and the
lane parametrization `c = 24999058 + 42467328 * t` with
`t = 497664 * z` (since `42467328 * 497664 = 21134460321792`).
Conditional exclusion: if Keep fails at all four selected owner
charts (indices 87, 1430, 2815, 4095) and Mark implies Keep at one
of them, then `¬ Mark extra c` uniformly in `extra`.

Scope: owner-chart tables, `protected_five_iff`, `floor_iff`,
OwnOne/Foot definitions and the unmarked-unshielded lemma are
inputs not formalized here.
-/

namespace CollatzConjecture.OffFootProgression

def c (z : ℕ) : ℕ := 24999058 + 21134460321792 * z

theorem lane_factor : 42467328 * 497664 = 21134460321792 := by norm_num

theorem c_lane (z : ℕ) : c z = 24999058 + 42467328 * (497664 * z) := by
  unfold c
  have h := lane_factor
  nlinarith [h]

theorem c_mod576 (z : ℕ) : c z % 576 = 82 := by
  unfold c; omega

theorem c_mod256 (z : ℕ) : c z % 256 = 146 := by
  unfold c; omega

/-- OwnOne screen form: `c % 256 ≠ 91`. -/
theorem c_ownOne_screen (z : ℕ) : c z % 256 ≠ 91 := by
  rw [c_mod256]; norm_num

theorem c_mod128 (z : ℕ) : c z % 128 = 18 := by
  unfold c; omega

theorem c_mod3 (z : ℕ) : c z % 3 = 1 := by
  unfold c; omega

/-- Conditional Mark exclusion: if Mark at any price `extra`
implies Keep at one of the four selected owner charts, and Keep
fails at all four, then no Mark at any extra. -/
theorem not_mark_of_keep_fail {Mark Keep : ℕ → ℕ → Prop} {z : ℕ}
    (hmark : ∀ extra, Mark extra (c z) →
      Keep 87 (c z) ∨ Keep 1430 (c z) ∨ Keep 2815 (c z) ∨ Keep 4095 (c z))
    (h87 : ¬ Keep 87 (c z)) (h1430 : ¬ Keep 1430 (c z))
    (h2815 : ¬ Keep 2815 (c z)) (h4095 : ¬ Keep 4095 (c z)) :
    ∀ extra, ¬ Mark extra (c z) := by
  intro extra hm
  rcases hmark extra hm with h | h | h | h
  · exact h87 h
  · exact h1430 h
  · exact h2815 h
  · exact h4095 h

end CollatzConjecture.OffFootProgression
