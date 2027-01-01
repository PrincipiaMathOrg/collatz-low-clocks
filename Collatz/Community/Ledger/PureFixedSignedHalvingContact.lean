import Collatz.Community.Ledger.PureHalvingWord
import Collatz.Community.Ledger.PureSignedOffsetBudget

namespace CollatzConjecture.PureFixedSignedHalvingContact
open Function ScaledSignedPeriodicPump PureSignedOffsetShape PureSignedOffsetBudget

private theorem fixedExit (n x : ℕ) (signedFormula : (x:ℤ) = -1+3^n) :
    x = 3^n-1 := by
  have positive : (1:ℕ) ≤ 3^n := Nat.succ_le_of_lt (by positivity)
  have cast : (x:ℤ) = (((3:ℕ)^n-1:ℕ):ℤ) := by
    rw [Nat.cast_sub positive]
    push_cast
    linarith
  exact_mod_cast cast

/-- Exclude a synchronized lower contact during the parent halving run
once the direct donor's signed preparation has reached minus one. -/
theorem direct (A d δ r : ℕ) (delta : 2 ≤ δ) (normalOffset : 12 ≤ d)
    (fit : d<2^A) (size : 2*r+6 ≤ A)
    (halves : 2^r ∣ (3^(A+δ-4)-1))
    (fixed : (step 1)^[A] (-(d:ℤ)) = -1) :
    shortcutStep^[r] (3^(A+δ-4)-1) ≠
      shortcutStep^[r] (shortcutStep^[A] (2^A-d)) := by
  intro contact
  let j := evenClocks A (-(d:ℤ))
  have budget : δ+j ≤ r+4 :=
    directBudget A d δ r r r (by omega) fit (by omega) le_rfl le_rfl contact
  have evens : j≤A := evens_le A _
  obtain ⟨formula, _⟩ := fixedOffsetExits A d fit
  rw [fixed, slope_eq] at formula
  have exit : shortcutStep^[A] (2^A-d) = 3^(A-j)-1 := fixedExit _ _ formula
  rw [exit] at contact
  have gap := PureHalvingWord.exponentGap r (A+δ-4) (A-j)
    (by omega) (by omega) halves contact
  have shift : j≤3 := by omega
  have dBound : d≤(2:ℕ)^j := by
    exact_mod_cast (inverseBound A d (by omega) fixed)
  have powBound : (2:ℕ)^j≤8 := Nat.pow_le_pow_right (by decide) shift
  omega

/-- The crossed lower contact has the same exclusion
once the donor's upper-arm signed preparation has reached minus one. -/
theorem crossed (A d δ r : ℕ) (delta : 2 ≤ δ) (normalOffset : 12 ≤ d)
    (fit : d<2^A) (size : 2*r+6 ≤ A)
    (halves : 2^r ∣ (3^(A+δ-4)-1))
    (fixed : (step 1)^[A] (-((9*d+1:ℕ):ℤ)) = -1) :
    shortcutStep^[r] (3^(A+δ-4)-1) ≠
      shortcutStep^[r] (shortcutStep^[A] (9*(2^A-d)-1)) := by
  intro contact
  let j := evenClocks A (-((9*d+1:ℕ):ℤ))
  have budget : δ+j ≤ r+6 :=
    crossedBudget A d δ r r r fit (by omega) le_rfl le_rfl contact
  have evens : j≤A := evens_le A _
  obtain ⟨_, formula⟩ := fixedOffsetExits A d fit
  rw [fixed, slope_eq] at formula
  have leading : (3:ℤ)^(2+(A-j)) = 9*3^(A-j) := by rw [pow_add]; norm_num
  have exit : shortcutStep^[A] (9*(2^A-d)-1) = 3^(2+(A-j))-1 := by
    apply fixedExit
    rw [leading]
    exact formula
  rw [exit] at contact
  have gap := PureHalvingWord.exponentGap r (A+δ-4) (2+(A-j))
    (by omega) (by omega) halves contact
  have shift : j≤5 := by omega
  have dBound : 9*d+1≤(2:ℕ)^j := by
    exact_mod_cast (inverseBound A (9*d+1) (by omega) fixed)
  have powBound : (2:ℕ)^j≤32 := Nat.pow_le_pow_right (by decide) shift
  omega

#print axioms direct
#print axioms crossed

end CollatzConjecture.PureFixedSignedHalvingContact
