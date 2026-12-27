import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card

namespace GuardExistentialFiniteCore

/-- The existential clause in `Row314SeedContraction.Live314` (the Guard
predicate), with `parent h = 82 + 288 * h` unfolded. -/
def ExistentialClause (h : ℕ) : Prop :=
  ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
    (3 ^ (g + 8) * w) % 32 = 19

/-- No `h < 20000` satisfies the Guard existential clause.

Size forces `g ≤ 1`: `w = 0` fails the mod-32 clause, and for `w ≥ 1`,
`4 ^ (g + 11) ≤ 3 * (82 + 288 * h) < 4 ^ 13`.  Then `g = 0` forces
`w ≤ 4` but `w % 32 = 19`, and `g = 1` forces `w ≤ 1` but
`(3 * w) % 32 = 19`; both are impossible. -/
theorem not_existentialClause_of_lt {h : ℕ} (hh : h < 20000) :
    ¬ ExistentialClause h := by
  rintro ⟨g, w, heq, hmod⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hmod
    · exact hpos
  have hg : g ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hpow : (4 : ℕ) ^ 13 ≤ 4 ^ (g + 11) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 4 ^ (g + 11) ≤ 3 * (82 + 288 * h) := by
      calc 4 ^ (g + 11) ≤ 4 ^ (g + 11) * w :=
            Nat.le_mul_of_pos_right _ hw
        _ ≤ 278 + 4 ^ (g + 11) * w := Nat.le_add_left _ _
        _ = 3 * (82 + 288 * h) := heq.symm
    norm_num at hpow
    omega
  interval_cases g
  · norm_num at heq hmod
    omega
  · norm_num at heq hmod
    omega

noncomputable instance : DecidablePred ExistentialClause :=
  fun _h => Classical.propDecidable _

/-- Count form: the existential clause holds for zero `h < 20000`. -/
theorem card_existentialClause_lt20000 :
    ((Finset.range 20000).filter ExistentialClause).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h hh
  rw [Finset.mem_range] at hh
  exact not_existentialClause_of_lt hh

end GuardExistentialFiniteCore
