import Mathlib.Data.Nat.Choose.Lucas
import Collatz.Community.Ledger.Row314CompletionExponentCriterion

namespace CollatzConjecture.Row314CompletionMask
open CollatzCompletionExponent (Model ones)
open CollatzSequentialRay (event ray29)
open Row314RayFirstFailureCriteria (Goals)

private def subset (n e : ℕ) : Prop := ∀ i, n.testBit i = true → e.testBit i = true

private theorem parts (n e : ℕ) : subset n e ↔
    (n%2=1 → e%2=1) ∧ subset (n/2) (e/2) := by
  constructor
  · intro a
    constructor
    · simpa only [← Nat.mod_two_eq_one_iff_testBit_zero] using a 0
    · intro i
      simpa only [Nat.testBit_succ] using a (i+1)
  · rintro ⟨a,b⟩ i
    cases i with
    | zero => simpa only [← Nat.mod_two_eq_one_iff_testBit_zero] using a
    | succ i => simpa only [Nat.testBit_succ] using b i

private theorem coefficient (n e : ℕ) : e.choose n % 2 = 1 ↔ subset n e := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases zero : n=0
    · subst n; simp [subset]
    have lower := ih (n/2) (by omega) (e/2)
    have luc : e.choose n % 2 = (((e%2).choose (n%2))*((e/2).choose (n/2)))%2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
    rw [parts,luc,← lower]
    rcases (show e%2=0 ∨ e%2=1 by omega) with he|he <;>
      rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;>
      simp [he,hn]

/-- A coefficient of the mod-two completion product, specified by the set bits of its degree. -/
def occupied (B : ℕ → ℕ) (n : ℕ) : Prop :=
  n.testBit 0 = false ∧ ∀ h < n.log2, n.testBit (h+1) = true → event B h

private theorem below_top {n i : ℕ} (hit : n.testBit i = true) : i ≤ n.log2 := by
  by_contra! bigger
  have lt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n)) (Nat.pow_le_pow_right (by decide : 0 < 2) bigger)
  rw [Nat.testBit_lt_two_pow lt] at hit
  contradiction

/-- On the integer-power branch the finite observable gives the actual binomial coefficient. -/
theorem coefficient_iff {B : ℕ → ℕ} {E : ℕ} (m : Model B E) (n : ℕ) :
    occupied B n ↔ E.choose n % 2 = 1 := by
  rw [coefficient]
  constructor
  · rintro ⟨z,ev⟩ i hi
    cases i with
    | zero => rw [z] at hi; contradiction
    | succ h => exact (m.2 h).mpr (ev h (by have := below_top hi; omega) hi)
  · intro sub
    constructor
    · apply Bool.eq_false_iff.mpr
      intro yes
      have t := sub 0 yes
      rw [m.1] at t
      contradiction
    · exact fun h _ yes => (m.2 h).mp (sub _ yes)

private theorem count_le (n e : ℕ) (s : subset n e) (h : ℕ) :
    (List.range h).countP n.testBit ≤ (List.range h).countP e.testBit := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.countP_append,List.countP_append]
    have pair := s h
    cases a : n.testBit h <;> cases b : e.testBit h <;> simp_all
    omega

private theorem count_mono (e i j : ℕ) (h : i≤j) :
    (List.range i).countP e.testBit ≤ (List.range j).countP e.testBit := by
  induction h with
  | refl => rfl
  | step h ih => rw [List.range_succ,List.countP_append]; omega

/-- One positive coefficient rejects all candidates of smaller population at once. -/
theorem by_one_coefficient (n : ℕ) (yes : occupied ray29 n)
    (bound : ∀ E, Model ray29 E → ones E < ones n) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  have odd := (coefficient_iff model n).mp yes
  have included := (coefficient n E).mp odd
  have le : n≤E := by
    by_contra! bad
    rw [Nat.choose_eq_zero_of_lt bad] at odd
    contradiction
  have order : n.log2 ≤ E.log2 := by
    by_cases z : n=0
    · simp [z]
    · exact (Nat.le_log2 (by omega : E ≠ 0)).mpr (((Nat.le_log2 z).mp (Nat.le_refl _)).trans le)
  have h := (count_le n E included (n.log2+1)).trans
    (count_mono E _ (E.log2+1) (by omega))
  exact (Nat.not_lt_of_ge h) (bound E model)

#print axioms coefficient_iff
#print axioms by_one_coefficient
end CollatzConjecture.Row314CompletionMask
