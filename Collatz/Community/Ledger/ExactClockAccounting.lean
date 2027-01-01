import Mathlib

/-!
Exact clock accounting core: offsets `199, 207, 225` against budget
`C = 234`, no-double-count partition accounting, and parity period
doubling.

The identification of the offsets/budget with concrete antecedent
clocks, donor existence at `C = 234`, and any lower-bound margin for
the concrete system are caller hypotheses, not proved here.  Neither
open Collatz step is discharged.
-/

namespace CollatzConjecture.ExactClockAccounting

open Finset

/-- Offset gaps and margins against `C = 234`, exact. -/
theorem offset_arithmetic :
    207 - 199 = 8 ∧ 225 - 207 = 18 ∧ 225 - 199 = 26
      ∧ 234 - 225 = 9 ∧ 234 - 207 = 27 ∧ 234 - 199 = 35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- The three offsets are pairwise distinct and all below budget. -/
theorem offsets_distinct_below_budget :
    (199 : ℕ) < 207 ∧ 207 < 225 ∧ 225 < 234 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- No double-count: disjoint antecedent classes partition the total;
the sum of class cards equals the union card. -/
theorem no_double_count {α ι : Type*} [DecidableEq α]
    (s : ι → Finset α) (t : Finset ι)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j)) :
    (t.biUnion s).card = ∑ i ∈ t, (s i).card := by
  rw [Finset.card_biUnion]
  intro i hi j hj hij
  exact hdisj i hi j hj hij

/-- Budget form: if disjoint classes each fit the antecedent budget
in aggregate, total antecedents are at most the budget; any claimed
extra antecedent forces an overlap (double-count) or budget breach. -/
theorem budget_no_extra {α ι : Type*} [DecidableEq α]
    (s : ι → Finset α) (t : Finset ι) (B : ℕ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j))
    (hbudget : ∑ i ∈ t, (s i).card ≤ B) :
    (t.biUnion s).card ≤ B := by
  rw [no_double_count s t hdisj]
  exact hbudget

/-- Offset classes at distinct residues mod `2^C` are disjoint when
the offsets differ by less than the period: no antecedent is counted
at two of the three offsets. -/
theorem offset_classes_disjoint {C a b : ℕ} (hab : a < b)
    (_hperiod : b - a < 2 ^ C) (x : ℕ) :
    ¬ (x % 2 ^ C = a ∧ x % 2 ^ C = b) := by
  rintro ⟨h1, h2⟩
  omega

/-- Parity period doubling: a `2^C`-periodic predicate lifted to
`2^(C+1)` has exactly twice the period count of residues. -/
theorem period_doubling (C : ℕ) : 2 ^ (C + 1) = 2 * 2 ^ C := by
  rw [pow_succ]; ring

/-- Residues mod `2^(C+1)` reducing to a fixed residue mod `2^C`:
exactly two lifts, `a` and `a + 2^C` for `a < 2^C`. -/
theorem two_lifts {C a x : ℕ} (ha : a < 2 ^ C) (hx : x < 2 ^ (C + 1))
    (h : x % 2 ^ C = a) : x = a ∨ x = a + 2 ^ C := by
  have h1 : 2 ^ (C + 1) = 2 * 2 ^ C := period_doubling C
  have h2 : x = 2 ^ C * (x / 2 ^ C) + a := by
    have hdm := Nat.div_add_mod x (2 ^ C)
    rw [h] at hdm
    exact hdm.symm
  have h3 : x / 2 ^ C < 2 := by
    by_contra hc
    push Not at hc
    have : 2 * 2 ^ C ≤ x := by
      calc 2 * 2 ^ C ≤ (x / 2 ^ C) * 2 ^ C :=
            Nat.mul_le_mul_right _ hc
        _ ≤ x := Nat.div_mul_le_self x _
    omega
  have hq : x / 2 ^ C = 0 ∨ x / 2 ^ C = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h3)
  rcases hq with hq | hq
  · rw [hq] at h2
    exact Or.inl (by simpa using h2)
  · rw [hq] at h2
    exact Or.inr (by simpa [add_comm] using h2)

/-- Antecedent budget at `C = 234`: offsets `199, 207, 225` leave
margins `35, 27, 9`; a donor needing margin `≥ 10` can only use
offsets `199` or `207`, not `225`. -/
theorem margin_ten_excludes_225 (offset : ℕ)
    (h : offset = 199 ∨ offset = 207 ∨ offset = 225)
    (hmargin : 10 ≤ 234 - offset) :
    offset = 199 ∨ offset = 207 := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

end CollatzConjecture.ExactClockAccounting
