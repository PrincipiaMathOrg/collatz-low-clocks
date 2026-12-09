import Collatz.Ledger.AffinePacketEndpointBudget

/-! # Variable-grade differences along two matching dimer tracks -/

namespace CollatzConjecture

open scoped BigOperators

/-- A homogeneous difference along a matching run uses the sums of the
    possibly different binary and ternary grades of its individual steps. -/
theorem dimerAgreement_grade_relation {n : ℕ} (p q : ℕ → ℕ) (d : ℕ → ℤ)
    (hstep : ∀ i < n, (2 : ℤ) ^ p i * d (i + 1) = (3 : ℤ) ^ q i * d i) :
    (2 : ℤ) ^ (∑ i ∈ Finset.range n, p i) * d n =
      (3 : ℤ) ^ (∑ i ∈ Finset.range n, q i) * d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hnext := hstep n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add]
    linear_combination ((2 : ℤ) ^ (∑ i ∈ Finset.range n, p i)) * hnext +
      ((3 : ℤ) ^ q n) * hprev

/-- The common affine translations disappear when comparing two tracks. -/
theorem dimerAgreement_grade_relation_of_tracks {n : ℕ} (p q : ℕ → ℕ)
    (x y c : ℕ → ℤ)
    (hx : ∀ i < n, (2 : ℤ) ^ p i * x (i + 1) = (3 : ℤ) ^ q i * x i + c i)
    (hy : ∀ i < n, (2 : ℤ) ^ p i * y (i + 1) = (3 : ℤ) ^ q i * y i + c i) :
    (2 : ℤ) ^ (∑ i ∈ Finset.range n, p i) * (y n - x n) =
      (3 : ℤ) ^ (∑ i ∈ Finset.range n, q i) * (y 0 - x 0) := by
  apply dimerAgreement_grade_relation p q (fun i => y i - x i)
  intro i hi
  linear_combination hy i hi - hx i hi

/-- At the internal comparison phase the unused binary grades and the
    already consumed ternary grades divide the same integer difference. -/
theorem dimerAgreement_internal_twoPlace_dvd {n t : ℕ} (p q : ℕ → ℕ) (d : ℕ → ℤ)
    (ht : t ≤ n)
    (hstep : ∀ i < n, (2 : ℤ) ^ p i * d (i + 1) = (3 : ℤ) ^ q i * d i) :
    (2 : ℤ) ^ ((∑ i ∈ Finset.range n, p i) - ∑ i ∈ Finset.range t, p i) *
        (3 : ℤ) ^ (∑ i ∈ Finset.range t, q i) ∣ d t := by
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop' : IsCoprime
      ((2 : ℤ) ^ (∑ i ∈ Finset.range n, p i))
      ((3 : ℤ) ^ (∑ i ∈ Finset.range n, q i)) := hcop.pow_left.pow_right
  have hfull := dimerAgreement_grade_relation p q d hstep
  have hstart : (2 : ℤ) ^ (∑ i ∈ Finset.range n, p i) ∣ d 0 :=
    hcop'.dvd_of_dvd_mul_left (by rw [← hfull]; exact dvd_mul_right _ _)
  have hle : (∑ i ∈ Finset.range t, p i) ≤ ∑ i ∈ Finset.range n, p i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (by intros; positivity)
  have hpref := dimerAgreement_grade_relation p q d
    (fun i hi => hstep i (lt_of_lt_of_le hi ht))
  exact affinePacket_internal_twoPlace_dvd hle hstart hpref

#print axioms dimerAgreement_grade_relation
#print axioms dimerAgreement_grade_relation_of_tracks
#print axioms dimerAgreement_internal_twoPlace_dvd

end CollatzConjecture
