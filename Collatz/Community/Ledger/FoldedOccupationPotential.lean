import Mathlib

/-!
# N10: a common potential for the full legal folded-level language

The NEW mathematical ingredient is a uniform partition-function bound on ALL
finite legal level words, retaining the shared level at every branch. Paper210
used the weaker Catalan forest bound. The actual-cycle interpretation and its
published height/source-capacity/phase inputs are in the accompanying PROOF.md.
This file does not claim those analytic bridges are formalized in Lean.
-/
namespace CollatzConjecture.FoldedOccupationPotential

open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R : ℚ := 10/9

def weight (j : ℕ) : ℚ := if j=0 then 1 else 1/10

def shift (b : Bool) : ℕ := if b then 1 else 0

def twos : List Bool → ℕ
  | [] => 0
  | b :: bs => shift b + twos bs

/-- Partition of paths ending at zero; each positive date contributes `1/10`.
A Boolean records whether the actual folded-floor increment is two or one. -/
def returning : List Bool → ℕ → ℚ
  | [], e => if e=0 then 1 else 0
  | b :: bs, e => ∑ j ∈ Finset.range (e+shift b+1), weight j * returning bs j

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  split_ifs <;> norm_num

/-- Both legal transition operators share the SAME positive potential. -/
theorem row_identity (e : ℕ) :
    (∑ j ∈ Finset.range (e+1), weight j * R^j) = R^e := by
  induction e with
  | zero => norm_num [weight, R]
  | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have hj : e+1 ≠ 0 := by omega
      simp only [weight, ite_eq_right hj]
      rw [pow_succ]
      unfold R
      ring

/-- Uniform over EVERY word length, EVERY branch placement and EVERY start
level. This is an inductive theorem, not a finite word census. -/
theorem partition_bound (bs : List Bool) (e : ℕ) :
    returning bs e ≤ R^(e+twos bs) := by
  induction bs generalizing e with
  | nil =>
      by_cases he : e=0
      · subst e; norm_num [returning, twos, R]
      · simp only [returning, ite_eq_right he, twos, Nat.add_zero]
        exact pow_nonneg (by norm_num [R]) e
  | cons b bs ih =>
      change (∑ j ∈ Finset.range (e+shift b+1), weight j * returning bs j) ≤ _
      calc
        _ ≤ ∑ j ∈ Finset.range (e+shift b+1), weight j * R^(j+twos bs) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (ih j) (weight_nonneg j)
        _ = (∑ j ∈ Finset.range (e+shift b+1), weight j * R^j) * R^(twos bs) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_add]
          ring
        _ = R^(e+shift b) * R^(twos bs) := by rw [row_identity]
        _ = R^(e+twos (b::bs)) := by
          rw [← pow_add]
          simp only [twos]
          congr 1
          omega

/-- The zero-to-zero partition is at most `(10/9)^#twos`. -/
theorem returning_from_zero (bs : List Bool) :
    returning bs 0 ≤ (10/9 : ℚ)^(twos bs) := by
  simpa [R] using partition_bound bs 0

/-- Exact finite arithmetic for the NEW6.64% consumer. The logarithmic
endpoints are independently checked by bounded positive series externally. -/
theorem strict_entropy_margin :
    (5116201/1000000 : ℚ) *
      ((158496250072116/100000000000000-1) * (105360515658/1000000000000) +
        (83/1250)*(2302585092995/1000000000000)) <
      (99903/100000)*(1098612288668/1000000000000) := by
  norm_num

theorem trimming_constant :
    (2 : ℚ)*(10/9)^2 / ((1-1/10)*(1-3/10)^2) < 6 := by
  norm_num

theorem improves_requested_fraction : (8/125 : ℚ) < 83/1250 := by norm_num

#print axioms row_identity
#print axioms partition_bound
#print axioms returning_from_zero
#print axioms strict_entropy_margin

end CollatzConjecture.FoldedOccupationPotential
