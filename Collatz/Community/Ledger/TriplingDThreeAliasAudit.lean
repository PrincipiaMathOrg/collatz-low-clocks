import Collatz.Ledger.MixedResiduesMore

/-! Exact audit of the minimal ordinary upper aliases on the three D=3
low-clock profiles. Supporting file for Principia think-8e0a4cb9a589.
Uses the earlier shortcutIterate_add_pow theorem unchanged.
No whole low-clock comparison or Collatz conclusion is asserted. -/
namespace CollatzConjecture.TriplingDThreeAliasAudit
open Function

def parent (t : ℕ) : ℕ := 1 + 27*t
def aliasParent (t : ℕ) : ℕ := 19 + 576*t

theorem alias_identity (t : ℕ) : 3*aliasParent t + 7 = 64*parent t := by
  unfold aliasParent parent
  ring

theorem alias_admitted (t : ℕ) : aliasParent t % 9 = 1 := by
  unfold aliasParent
  omega

theorem alias_charged_residue (t : ℕ) : aliasParent t % 16 = 3 := by
  unfold aliasParent
  omega

theorem alias_size (t : ℕ) (ht : 1 ≤ t) :
    21*parent t < aliasParent t ∧ aliasParent t < 22*parent t := by
  unfold parent aliasParent
  omega

theorem no_larger_parent_below (W : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t)
    (floor : ∀ n, n ≤ W n) (free : W (parent t) = parent t) :
    ¬ W (aliasParent t) < W (parent t) := by
  have h := floor (aliasParent t)
  have s := alias_size t ht
  rw [free]
  omega

private theorem ray (n r s y a : ℕ)
    (ev : shortcutStep^[n] r = y) (sl : shortcutSlope n r = a) (k : ℕ) :
    shortcutStep^[n] (r + (2^n*s)*k) = y + (a*s)*k := by
  rw [Nat.mul_assoc, shortcutIterate_add_pow, ev, sl]
  ring

private theorem iter_iff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (n k : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (hp n).trans (ih (shortcutStep n))

/-- The common six-step lower endpoint is 27B-1, rather than B. -/
theorem lower_six (t : ℕ) :
    shortcutStep^[6] (aliasParent t) = 27*parent t-1 := by
  have h := ray 6 19 9 26 81 (by decide +kernel) (by decide +kernel) t
  convert h using 1 <;> simp only [aliasParent, parent] <;>
    first | omega | (congr 1 <;> omega)

theorem upper_six (t : ℕ) :
    shortcutStep^[6] (9*aliasParent t-1) = 9*parent t-1 := by
  have h := ray 6 170 81 8 3 (by decide +kernel) (by decide +kernel) t
  convert h using 1 <;> simp only [aliasParent, parent] <;>
    first | omega | (congr 1 <;> omega)

theorem lifted_comparison_iff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (aliasParent t) ↔ P (9*aliasParent t-1)) ↔
      (P (27*parent t-1) ↔ P (9*parent t-1)) := by
  have hl := iter_iff hp (aliasParent t) 6
  have hr := iter_iff hp (9*aliasParent t-1) 6
  rw [lower_six] at hl
  rw [upper_six] at hr
  tauto

/-- The exact minimal-admission progression for (2;1,3). -/
theorem clock_two_coordinates (k : ℕ) :
    parent (7+16*k) = 2*(95+216*k) ∧
    27*(95+216*k) = 1+4*(641+1458*k) ∧
    aliasParent (7+16*k) = 4051+9216*k ∧
    27*(4051+9216*k) = 1+64*(1709+3888*k) ∧
    3*(1709+3888*k)+1 = 8*(641+1458*k) := by
  unfold parent aliasParent
  omega

/-- The exact minimal-admission progression for (3;0,3). -/
theorem clock_three_zero_coordinates (k : ℕ) :
    parent (14+16*k) = 379+432*k ∧
    27*(379+432*k) = 1+8*(1279+1458*k) ∧
    aliasParent (14+16*k) = 8083+9216*k ∧
    27*(8083+9216*k) = 1+128*(1705+1944*k) ∧
    3*(1705+1944*k)+1 = 4*(1279+1458*k) := by
  unfold parent aliasParent
  omega

/-- The exact minimal-admission progression for (3;1,3). -/
theorem clock_three_one_coordinates (k : ℕ) :
    parent (15+32*k) = 2*(203+432*k) ∧
    27*(203+432*k) = 1+8*(685+1458*k) ∧
    aliasParent (15+32*k) = 8659+18432*k ∧
    27*(8659+18432*k) = 1+64*(3653+7776*k) ∧
    3*(3653+7776*k)+1 = 16*(685+1458*k) := by
  unfold parent aliasParent
  omega

theorem clock_two_lower (k : ℕ) :
    shortcutStep^[9] (4051+9216*k) = 9*(641+1458*k)+2 := by
  have h := ray 9 4051 18 5771 729 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

theorem clock_two_upper (k : ℕ) :
    shortcutStep^[3] (1709+3888*k) = 641+1458*k := by
  have h := ray 3 1709 486 641 3 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

theorem clock_three_zero_lower (k : ℕ) :
    shortcutStep^[9] (8083+9216*k) = 1279+1458*k := by
  have h := ray 9 8083 18 1279 81 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

theorem clock_three_zero_upper (k : ℕ) :
    shortcutStep^[2] (1705+1944*k) = 1279+1458*k := by
  have h := ray 2 1705 486 1279 3 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

theorem clock_three_one_lower (k : ℕ) :
    shortcutStep^[10] (8659+18432*k) = 9*(685+1458*k)+1 := by
  have h := ray 10 8659 18 6166 729 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

theorem clock_three_one_upper (k : ℕ) :
    shortcutStep^[4] (3653+7776*k) = 685+1458*k := by
  have h := ray 4 3653 486 685 3 (by decide +kernel) (by decide +kernel) k
  convert h using 1 <;> omega

/-- On (3;0,3), the lifted comparison is already an ordinary orbit identity. -/
theorem clock_three_zero_lifted {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (8083+9216*k) ↔ P (1705+1944*k) := by
  have hl := iter_iff hp (8083+9216*k) 9
  have hr := iter_iff hp (1705+1944*k) 2
  rw [clock_three_zero_lower] at hl
  rw [clock_three_zero_upper] at hr
  exact hl.trans hr.symm

/-- Its missing lower merger is exactly the original comparison on this progression. -/
theorem clock_three_zero_missing_iff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (379+432*k) ↔ P (8083+9216*k)) ↔
      (P (379+432*k) ↔ P (1279+1458*k)) := by
  have hl := iter_iff hp (8083+9216*k) 9
  rw [clock_three_zero_lower] at hl
  tauto

#print axioms lower_six
#print axioms upper_six
#print axioms lifted_comparison_iff
#print axioms clock_three_zero_lifted
#print axioms clock_three_zero_missing_iff
end CollatzConjecture.TriplingDThreeAliasAudit
