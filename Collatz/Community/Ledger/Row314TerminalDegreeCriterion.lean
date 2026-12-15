import Collatz.Community.Ledger.Row314CompletionExponentCriterion
import Collatz.Community.Ledger.CollatzRay29ClockWitness
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic

namespace CollatzConjecture.Row314TerminalDegreeCriterion
open Polynomial

/-- A nonzero binary polynomial in X and Y, of degree at most D in X,
which vanishes after substitution Y = X^E. Terms are given in the X=1+z basis. -/
def Equation (E D : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ (∀ p ∈ S, p.1 ≤ D) ∧
    (∑ p ∈ S, (X : Polynomial (ZMod 2)) ^ (p.1 + E * p.2)) = 0

private theorem digit_injective {E i j a b : ℕ} (hi : i < E) (ha : a < E)
    (same : i + E * j = a + E * b) : i = a ∧ j = b := by
  have lt {u v x y : ℕ} (h : u < v) (small : x < E) :
      x + E * u < y + E * v := by
    have le := Nat.mul_le_mul_left E (show u + 1 ≤ v from h)
    rw [Nat.mul_succ] at le
    omega
  have jb : j = b := by
    rcases lt_trichotomy j b with less | eq | more
    · exact False.elim ((lt (y := a) less hi).ne same)
    · exact eq
    · exact False.elim ((lt (y := i) more ha).ne same.symm)
  subst b
  exact ⟨by omega, rfl⟩

/-- Allow arbitrary output degree. The linear binomial is already optimal. -/
theorem equation_iff (E D : ℕ) : Equation E D ↔ E ≤ D := by
  constructor
  · rintro ⟨S, ⟨p, hp⟩, width, vanishes⟩
    by_contra! narrow
    have alone : ∀ q ∈ S, q ≠ p → q.1 + E * q.2 ≠ p.1 + E * p.2 := by
      intro q hq ne eq
      obtain ⟨h1, h2⟩ := digit_injective (lt_of_le_of_lt (width q hq) narrow)
        (lt_of_le_of_lt (width p hp) narrow) eq
      exact ne (Prod.ext h1 h2)
    have coeff := congrArg (fun f : Polynomial (ZMod 2) => f.coeff (p.1 + E * p.2)) vanishes
    simp only [finsetSum_coeff, coeff_zero] at coeff
    rw [Finset.sum_eq_single_of_mem p hp] at coeff
    · simp at coeff
    · intro q hq ne
      have distinct := alone q hq ne
      simp [coeff_X_pow, Ne.symm distinct]
  · intro fits
    have diff : ((E, 0) : ℕ × ℕ) ≠ (0, 1) := by simp
    refine ⟨{(E, 0), (0, 1)}, ⟨(E, 0), by simp⟩, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp_all
    · have two : (1 + 1 : ZMod 2) = 0 := by decide
      have cancel : (X : Polynomial (ZMod 2))^E + X^E = 0 := by
        calc
          _ = C (1 + 1 : ZMod 2) * X^E := by simp [add_mul, map_add]
          _ = 0 := by simp [two]
      simpa [diff] using cancel

/-- At a genuine completion h+1 the terminal degree is at least 2^(h+1).
A proved failure-side width below that number closes both original goals. -/
theorem by_event (D h : ℕ) (seen : CollatzSequentialRay.event CollatzSequentialRay.ray29 h)
    (small : D < 2^(h+1))
    (cover : ∀ E, CollatzCompletionExponent.Model CollatzSequentialRay.ray29 E → Equation E D) :
    Row314RayFirstFailureCriteria.Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  have bound := (equation_iff E D).mp (cover E model)
  have high := (model.2 h).mpr seen
  rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt bound small)] at high
  contradiction

private theorem schedule_last {B : ℕ → ℕ} (entries : List ℕ) (n h : ℕ)
    (s : CollatzRay29ClockWitness.Schedule B n (entries ++ [h])) :
    CollatzSequentialRay.event B (n + entries.sum + entries.length + h) := by
  induction entries generalizing n with
  | nil => simpa using s.2.1
  | cons a xs ih =>
    have tail := ih (n + a + 1) s.2.2
    simpa only [List.sum_cons, List.length_cons, Nat.succ_eq_add_one,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail

set_option exponentiation.threshold 11000 in
/-- One actual coefficient from the first 43 completed buyers tests equations
of arbitrary output degree for every first-variable width below 2^10164. -/
theorem at_clock_10164 (D : ℕ) (small : D < 2^10164)
    (cover : ∀ E, CollatzCompletionExponent.Model CollatzSequentialRay.ray29 E → Equation E D) :
    Row314RayFirstFailureCriteria.Goals := by
  apply by_event D 10163 _ small cover
  exact schedule_last (CollatzRay29ClockWitness.beforeEach.take 42) 0 149
    CollatzRay29ClockWitness.ray29_first_forty_three

#print axioms equation_iff
#print axioms by_event
#print axioms at_clock_10164
end CollatzConjecture.Row314TerminalDegreeCriterion
