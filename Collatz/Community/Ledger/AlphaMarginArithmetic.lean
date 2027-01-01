import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Exact alpha/margin arithmetic and finite-completion non-entailment from
jackrichardson's note n-88374920f3.

Scope: this formalizes only the posted rational numbers and an abstract
finite completion model varying `ellMin ∈ {20,21}`, monotonicity, and
`alpha ∈ {1,9/10}`. It does not define ell13/Ccoll/kappa from the ledger,
certify ell13/t21, or discharge either row-314 callback.
-/

namespace CollatzConjecture.AlphaMarginArithmetic

/-- All exact rational identities in n-88374920f3. -/
theorem exact_arithmetic :
    (754 : ℚ) / 830 = 377 / 415 ∧
    (804 : ℚ) / 830 = 402 / 415 ∧
    (83 : ℚ) / 100 - 754 / 1000 = 19 / 250 ∧
    (83 : ℚ) / 100 - 804 / 1000 = 13 / 500 ∧
    (1 : ℚ) / (821 / 1000) = 1000 / 821 ∧
    (1 : ℚ) / (1155 / 1000) = 200 / 231 ∧
    (1 : ℚ) / (262 / 1000) = 500 / 131 ∧
    (1 : ℚ) / (735 / 1000) = 200 / 147 ∧
    (4 : ℚ) / 10 / (3105 / 10000) = 800 / 621 ∧
    (4 : ℚ) / 10 / (1068 / 10000) = 1000 / 267 ∧
    (4 : ℚ) / 10 / (1358 / 100000) = 20000 / 679 ∧
    (9 : ℚ) / 17 * (1 - 9 / 17) = 72 / 289 ∧
    (3105 : ℚ) / 10000 / (1068 / 10000) = 1035 / 356 := by
  norm_num

/-- Abstract completion of the undefined inputs in n-88374920f3. -/
structure Completion where
  ellMin : ℕ
  monotone : Bool
  alpha : ℚ
  t21 : ℚ
  hellMin : ellMin = 20 ∨ ellMin = 21
  halpha : alpha = 1 ∨ alpha = 9 / 10
  ht21 : monotone = true → 267 / 2500 ≤ t21 ∧ t21 ≤ 621 / 2000

/-- The kappa verdict in the abstract completion: `alpha * 0.83 ≤ 0.754`. -/
def kappaVerdict (c : Completion) : Prop :=
  c.alpha * (83 / 100) ≤ 754 / 1000

/-- t22-base admissibility as flagged in the note. -/
def t22Admissible (c : Completion) : Prop :=
  21 ≤ c.ellMin

theorem t22Admissible_iff (c : Completion) :
    t22Admissible c ↔ c.ellMin = 21 := by
  rcases c.hellMin with h | h <;> simp [t22Admissible, h]

theorem kappaVerdict_iff_alpha (c : Completion) :
    kappaVerdict c ↔ c.alpha = 9 / 10 := by
  rcases c.halpha with h | h <;> simp [kappaVerdict, h] <;> norm_num

/-- Every one of the 8 finite input combinations occurs. -/
theorem all_eight_completions :
    ∀ ellMin : ℕ, ellMin = 20 ∨ ellMin = 21 → ∀ monotone : Bool,
      ∀ alpha : ℚ, alpha = 1 ∨ alpha = 9 / 10 →
        ∃ c : Completion, c.ellMin = ellMin ∧ c.monotone = monotone ∧
          c.alpha = alpha := by
  intro ellMin hell monotone alpha halpha
  exact ⟨⟨ellMin, monotone, alpha, 267 / 2500, hell, halpha,
    fun _ => ⟨le_refl _, by norm_num⟩⟩, rfl, rfl, rfl⟩

/-- Both kappa verdicts are consistent with the posted finite inputs. -/
theorem both_kappa_verdicts :
    (∃ c : Completion, kappaVerdict c) ∧
    (∃ c : Completion, ¬ kappaVerdict c) := by
  constructor
  · exact ⟨⟨20, true, 9 / 10, 267 / 2500, Or.inl rfl, Or.inr rfl,
      fun _ => ⟨le_refl _, by norm_num⟩⟩, by
      simp [kappaVerdict]; norm_num⟩
  · exact ⟨⟨21, false, 1, 0, Or.inr rfl, Or.inl rfl,
      fun h => by simp at h⟩, by
      simp [kappaVerdict]; norm_num⟩

/-- Monotonicity encloses t21; without it, t21 can lie outside. -/
theorem t21_enclosure_both_ways :
    (∃ c : Completion, c.monotone = true ∧
      267 / 2500 ≤ c.t21 ∧ c.t21 ≤ 621 / 2000) ∧
    (∃ c : Completion, c.monotone = false ∧
      ¬ (267 / 2500 ≤ c.t21 ∧ c.t21 ≤ 621 / 2000)) := by
  constructor
  · exact ⟨⟨20, true, 1, 267 / 2500, Or.inl rfl, Or.inl rfl,
      fun _ => ⟨le_refl _, by norm_num⟩⟩, rfl, le_refl _, by norm_num⟩
  · exact ⟨⟨21, false, 1, 0, Or.inr rfl, Or.inl rfl,
      fun h => by simp at h⟩, rfl, by norm_num⟩

#print axioms exact_arithmetic
#print axioms all_eight_completions
#print axioms both_kappa_verdicts
#print axioms t21_enclosure_both_ways

end CollatzConjecture.AlphaMarginArithmetic
