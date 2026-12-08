import Mathlib
import Collatz.Community.Ledger.CycleRankPolynomial

namespace CollatzConjecture.MultiplierObstructionWitness

open Polynomial
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def heightMask : ℕ := 1147168719611605086353957221835239374
def height (r : ℕ) : ℕ := if heightMask.testBit r then 1 else 0
def prefixRank (i : ℕ) : ℕ := (105 * i) % 253
def prefixValue (i : ℕ) : ℕ := (401 * i + prefixRank i) / 253 + height (prefixRank i)
def word : List ℕ := List.ofFn (fun i : Fin 253 => prefixValue (i.val + 1) - prefixValue i.val)
def shapeDenominator : ℕ := 2 ^ 401 - 3 ^ 253

noncomputable def rankPolynomial : ℤ[X] :=
  ∑ r ∈ Finset.range 253, monomial r ((2 : ℤ) ^ height r)

theorem height_zero : height 0 = 0 := by decide
theorem prefix_zero : prefixValue 0 = 0 := by decide
theorem word_length : word.length = 253 := by
  change (List.ofFn (fun i : Fin 253 => prefixValue (i.val + 1) - prefixValue i.val)).length = 253
  exact List.length_ofFn
theorem word_sum : word.sum = 401 := by decide
theorem word_count_one : word.count 1 = 108 := by decide

theorem word_letters : ∀ a ∈ word, 1 ≤ a ∧ a ≤ 3 := by decide

theorem word_coprime : Nat.Coprime word.length word.sum := by
  rw [word_length, word_sum]
  decide

theorem word_denominator : cycleDenominatorNat word = shapeDenominator := by
  rw [cycleDenominatorNat, word_sum, word_length]
  rfl

theorem shapeDenominator_pos : 0 < shapeDenominator := by decide

theorem word_denominator_pos : 0 < cycleDenominator word := by
  simp only [cycleDenominator, word_sum, word_length]
  decide

theorem prefix_sum (i : Fin 254) : (word.take i.val).sum = prefixValue i.val := by
  have h : ∀ j : Fin 254, (word.take j.val).sum = prefixValue j.val := by decide
  exact h i

theorem raw_prefix (i : Fin 253) :
    (253 : ℤ) * (prefixValue i.val : ℤ) - (i.val : ℤ) * 401 =
      (prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ) := by
  have h : ∀ j : Fin 253,
      (253 : ℤ) * (prefixValue j.val : ℤ) - (j.val : ℤ) * 401 =
        (prefixRank j.val : ℤ) + 253 * (height (prefixRank j.val) : ℤ) := by decide
  exact h i

theorem raw_prefix_upper (i : Fin 253) :
    prefixRank i.val + 253 * height (prefixRank i.val) ≤ 372 := by
  have h : ∀ j : Fin 253,
      prefixRank j.val + 253 * height (prefixRank j.val) ≤ 372 := by decide
  exact h i

theorem coeff_rankPolynomial (r : ℕ) :
    rankPolynomial.coeff r = if r < 253 then (2 : ℤ) ^ height r else 0 := by
  classical
  simp [rankPolynomial, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]

theorem rankPolynomial_ne_zero : rankPolynomial ≠ 0 := by
  have h : rankPolynomial.coeff 0 = 1 := by
    rw [coeff_rankPolynomial]
    simp only [show 0 < 253 by decide, ite_true, height_zero, pow_zero]
  intro hz
  rw [hz] at h
  simp at h

theorem rankPolynomial_natDegree_lt : rankPolynomial.natDegree < 253 := by
  have h : rankPolynomial.degree < ((253 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro r hr
    rw [coeff_rankPolynomial, ite_eq_right (by omega)]
  rw [degree_eq_natDegree rankPolynomial_ne_zero] at h
  exact_mod_cast h

theorem shape_and_density_screens :
    200 * word.sum < 317 * word.length ∧
      83 * word.length < 200 * word.count 1 := by
  rw [word_sum, word_length, word_count_one]
  decide

end CollatzConjecture.MultiplierObstructionWitness
