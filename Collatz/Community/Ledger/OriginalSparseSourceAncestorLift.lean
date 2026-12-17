import Collatz.Community.Ledger.GapCriterionAncestor

/-!
A positive model with no smaller pure predecessor rules out bounded-clock
smaller predecessors throughout a sufficiently deep ternary lift.
-/

namespace CollatzConjecture.OriginalSparseSourceAncestorLift

open Function GapCriterionAncestor

/-- Every pure predecessor of this terminal is at least the terminal itself. -/
def NoSmallerPredecessor (n : ℕ) : Prop :=
  ∀ a j : ℕ, 0 < a → shortcutStep^[j] a = n → n ≤ a

private theorem od_le (j a : ℕ) : od j a ≤ j := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [od_succ]
    have bound := ih (shortcutStep a)
    split_ifs <;> omega

/-- A ternary lift of depth `h` has no smaller pure predecessor at any clock
at most `h`, whenever the positive anchor has no smaller pure predecessor. -/
theorem no_smaller_predecessor_through_lift {n h w y j : ℕ}
    (pn : 0 < n) (anchor : NoSmallerPredecessor n) (clock : j ≤ h)
    (hit : shortcutStep^[j] y = n+3^h*w) : n+3^h*w ≤ y := by
  obtain ⟨a, d, translated, displacement, modelHit, sameOdds, pa⟩ :=
    peel pn hit ((od_le j y).trans clock)
  have low := anchor a j pa modelHit
  have scale := lb j a
  rw [modelHit, sameOdds] at scale
  have cmp : 3^(od j y) ≤ 2^j := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+1)
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right low _)).trans scale
  rw [translated, ← displacement]
  exact Nat.add_le_add low (Nat.mul_le_mul_right _ cmp)

/-- An affine arm also resists shorter inverse receipts if its small anchor
cannot be reached from the positive interval through the source model. -/
theorem no_affordable_affine_predecessor_through_lift {m A C h w y j : ℕ}
    (pA : 0 < A) (pm : 0 < m) (offset : C+1 ≤ 2*A)
    (anchor : ∀ a ≤ m, 0 < a → ∀ i, shortcutStep^[i] a ≠ A*m+C)
    (clock : j ≤ h) (hit : shortcutStep^[j] y = A*(m+3^h*w)+C) :
    m+3^h*w ≤ y := by
  have terminal : 0 < A*m+C := Nat.lt_of_lt_of_le (Nat.mul_pos pA pm) (Nat.le_add_right ..)
  have terminalHit : shortcutStep^[j] y = A*m+C+3^h*(A*w) := by
    rw [hit, Nat.mul_add]
    ac_rfl
  obtain ⟨a, d, translated, displacement, modelHit, sameOdds, pa⟩ :=
    peel terminal terminalHit ((od_le j y).trans clock)
  have low : m+1 ≤ a := by
    by_contra! small
    exact anchor a (by omega) pa j modelHit
  have scale := lb j a
  rw [modelHit, sameOdds] at scale
  have shiftBound : 3^(od j y) ≤ A*2^j := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+2)
    calc
      _ ≤ 3^(od j y)*(a+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^j*(A*m+C+1) := scale
      _ ≤ 2^j*(A*(m+2)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add]; omega)
      _ = (A*2^j)*(m+2) := by ac_rfl
  have liftBound : 3^h*w ≤ 2^j*d := by
    apply Nat.le_of_mul_le_mul_left _ pA
    calc
      A*(3^h*w) = 3^(od j y)*d := by rw [displacement]; ac_rfl
      _ ≤ (A*2^j)*d := Nat.mul_le_mul_right _ shiftBound
      _ = A*(2^j*d) := by rw [Nat.mul_assoc]
  rw [translated]
  exact Nat.add_le_add (by omega) liftBound

private theorem one_cycle (j : ℕ) : shortcutStep^[j] 1 = 1 ∨ shortcutStep^[j] 1 = 2 := by
  have one : shortcutStep 1 = 2 := by decide
  have two : shortcutStep 2 = 1 := by decide
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h, one]; exact Or.inr rfl
    · rw [h, two]; exact Or.inl rfl

/-- The orbit reaches a smaller state without visiting the terminal on the way. -/
private def avoidsUntilDrop (terminal base : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (a < base)
  | fuel+1, a => if a < base then true else
      decide (a ≠ terminal) && avoidsUntilDrop terminal base fuel (shortcutStep a)

private theorem avoids (terminal base : ℕ)
    (smaller : ∀ a < base, ∀ j, shortcutStep^[j] a ≠ terminal)
    (fuel a : ℕ) (hit : avoidsUntilDrop terminal base fuel a = true) (i : ℕ) :
    shortcutStep^[i] a ≠ terminal := by
  induction fuel generalizing a i with
  | zero => exact smaller a (of_decide_eq_true hit) i
  | succ f ih =>
    rw [avoidsUntilDrop] at hit
    split at hit
    · next lt => exact smaller a lt i
    · obtain ⟨now, rest⟩ := Bool.and_eq_true_iff.mp hit
      cases i with
      | zero => exact of_decide_eq_true now
      | succ i =>
        rw [iterate_succ_apply]
        exact ih _ rest _

private def checkBelow (terminal bound fuel : ℕ) : Bool :=
  (List.range bound).all fun a => if a ≤ 1 then true else avoidsUntilDrop terminal a fuel a

private theorem below_of_check {terminal bound fuel : ℕ} (large : 2 < terminal)
    (checked : checkBelow terminal bound fuel = true) :
    ∀ a < bound, ∀ j, shortcutStep^[j] a ≠ terminal := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro lt j
    by_cases small : a ≤ 1
    · have eq : a = 0 ∨ a = 1 := by omega
      rcases eq with zero | one
      · rw [zero, iter_zero]; omega
      · rw [one]
        rcases one_cycle j with h | h <;> rw [h] <;> omega
    · have mem : a ∈ List.range bound := List.mem_range.mpr lt
      have good := List.all_eq_true.mp checked a mem
      simp only [if_neg small] at good
      exact avoids terminal a (fun c ca q => ih c ca (ca.trans lt) q) fuel a good j

private theorem model_of_check {terminal fuel : ℕ} (large : 2 < terminal)
    (checked : checkBelow terminal terminal fuel = true) : NoSmallerPredecessor terminal := by
  intro a j _ h
  by_contra tooSmall
  exact below_of_check large checked a (by omega) j h

/-- The ternary anchor of row 18717 has no smaller pure predecessor. -/
theorem model3709 : NoSmallerPredecessor 3709 :=
  model_of_check (fuel := 81) (by decide) (by decide +kernel)

/-- The ternary anchor of row 18808 has no smaller pure predecessor. -/
theorem model9928 : NoSmallerPredecessor 9928 :=
  model_of_check (fuel := 81) (by decide) (by decide +kernel)

/-- Neither sharp-row anchor permits a replay of an inexpensive upper inverse. -/
theorem upperModel3709 (a : ℕ) (ha : a ≤ 3709) (i : ℕ) :
    shortcutStep^[i] a ≠ 6564882905 :=
  below_of_check (fuel := 81) (bound := 3710) (by decide) (by decide +kernel) a (by omega) i

theorem upperModel9928 (a : ℕ) (ha : a ≤ 9928) (i : ℕ) :
    shortcutStep^[i] a ≠ 17569229273 :=
  below_of_check (fuel := 81) (bound := 9929) (by decide) (by decide +kernel) a (by omega) i

#print axioms no_smaller_predecessor_through_lift
#print axioms model3709
#print axioms model9928
#print axioms no_affordable_affine_predecessor_through_lift
#print axioms upperModel3709
#print axioms upperModel9928

end CollatzConjecture.OriginalSparseSourceAncestorLift
