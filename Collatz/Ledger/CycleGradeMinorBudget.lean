import Mathlib

namespace CollatzConjecture

/-- A strictly positive grade minor has size at least the gcd of the
whole period and whole odd count. -/
theorem cycleGradeMinor_pos_cost {n v m b : ℕ} (h : v * m < n * b) :
    v * m + n.gcd v ≤ n * b := by
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n v
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n v
  have hprod : n.gcd v * (c * m) < n.gcd v * (a * b) := by
    calc
      n.gcd v * (c * m) = v * m := by rw [← mul_assoc, ← hc]
      _ < n * b := h
      _ = n.gcd v * (a * b) := by rw [← mul_assoc, ← ha]
  have hmul : c * m + 1 ≤ a * b := by
    by_contra! h'
    have hle : a * b ≤ c * m := by omega
    exact (not_le_of_gt hprod) (Nat.mul_le_mul_left _ hle)
  calc
    v * m + n.gcd v = n.gcd v * (c * m + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← mul_assoc, ← hc]
    _ ≤ n.gcd v * (a * b) := Nat.mul_le_mul_left _ hmul
    _ = n * b := by rw [← mul_assoc, ← ha]

/-- The positive integer grade minors fit inside the whole correction
budget plus the sum of positive homogeneous block drifts. -/
theorem cycleGradeMinor_positive_budget {ι : Type*} (s : Finset ι)
    (m b : ι → ℕ) (drift : ι → ℝ) (n v : ℕ) (L defect : ℝ)
    (hdefect : 0 ≤ defect) (hn : ∑ i ∈ s, m i = n)
    (hgrade : ∀ i ∈ s, L * ((n : ℝ) * b i - (v : ℝ) * m i) =
      (m i : ℝ) * defect + (n : ℝ) * drift i) :
    L * (∑ i ∈ s, max 0 ((n : ℝ) * b i - (v : ℝ) * m i)) ≤
      (n : ℝ) * (defect + ∑ i ∈ s, max 0 (drift i)) := by
  have hn' : (∑ i ∈ s, (m i : ℝ)) = (n : ℝ) := by exact_mod_cast hn
  calc
    L * (∑ i ∈ s, max 0 ((n : ℝ) * b i - (v : ℝ) * m i)) =
        ∑ i ∈ s, L * max 0 ((n : ℝ) * b i - (v : ℝ) * m i) :=
      Finset.mul_sum ..
    _ ≤ ∑ i ∈ s, ((m i : ℝ) * defect + (n : ℝ) * max 0 (drift i)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hs : 0 ≤ (n : ℝ) * b i - (v : ℝ) * m i
      · rw [max_eq_right hs, hgrade i hi]
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (drift i)) (Nat.cast_nonneg n))
      · rw [max_eq_left (le_of_not_ge hs), mul_zero]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hdefect)
          (mul_nonneg (Nat.cast_nonneg n) (le_max_left (0 : ℝ) (drift i)))
    _ = (n : ℝ) * (defect + ∑ i ∈ s, max 0 (drift i)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hn', mul_add]

/-- Below the cost of one positive minor, every block has the grade
ratio of the whole period. -/
theorem cycleGradeMinor_eq_zero_of_small_drift {ι : Type*} (s : Finset ι)
    (m b : ι → ℕ) (drift : ι → ℝ) (n v : ℕ) (L defect : ℝ)
    (hL : 0 < L) (hdefect : 0 ≤ defect)
    (hn : ∑ i ∈ s, m i = n) (hv : ∑ i ∈ s, b i = v)
    (hgrade : ∀ i ∈ s, L * ((n : ℝ) * b i - (v : ℝ) * m i) =
      (m i : ℝ) * defect + (n : ℝ) * drift i)
    (hsmall : (n : ℝ) * (defect + ∑ i ∈ s, max 0 (drift i)) <
      L * (n.gcd v : ℝ)) :
    ∀ i ∈ s, n * b i = v * m i := by
  classical
  let minor (i : ι) : ℝ := (n : ℝ) * b i - (v : ℝ) * m i
  have hbudget := cycleGradeMinor_positive_budget s m b drift n v L defect
    hdefect hn hgrade
  have hnonpos : ∀ i ∈ s, minor i ≤ 0 := by
    intro i hi
    by_contra! hpos
    have hnat : v * m i < n * b i := by
      have hcast : (v : ℝ) * m i < (n : ℝ) * b i := sub_pos.mp hpos
      exact_mod_cast hcast
    have hcost : (n.gcd v : ℝ) ≤ minor i := by
      have hcast : (v : ℝ) * m i + (n.gcd v : ℝ) ≤ (n : ℝ) * b i := by
        exact_mod_cast cycleGradeMinor_pos_cost hnat
      exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using hcast)
    have hterm : max 0 (minor i) ≤ ∑ j ∈ s, max 0 (minor j) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (minor j)) hi
    have hsum := (hcost.trans ((le_max_right 0 (minor i)).trans hterm))
    have htotal := mul_le_mul_of_nonneg_left hsum hL.le
    exact (not_lt_of_ge (htotal.trans hbudget)) hsmall
  have hn' : (∑ i ∈ s, (m i : ℝ)) = (n : ℝ) := by exact_mod_cast hn
  have hv' : (∑ i ∈ s, (b i : ℝ)) = (v : ℝ) := by exact_mod_cast hv
  have hsum : (∑ i ∈ s, minor i) = 0 := by
    simp only [minor, Finset.sum_sub_distrib, ← Finset.mul_sum, hn', hv']
    ring
  intro i hi
  have hsum_neg : (∑ j ∈ s, -minor j) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  have hneg := Finset.single_le_sum
    (f := fun j => -minor j) (fun j hj => neg_nonneg.mpr (hnonpos j hj)) hi
  rw [hsum_neg] at hneg
  have hzero : minor i = 0 := le_antisymm (hnonpos i hi) (neg_nonpos.mp hneg)
  have hcast : (n : ℝ) * b i = (v : ℝ) * m i := sub_eq_zero.mp hzero
  exact_mod_cast hcast

#print axioms cycleGradeMinor_pos_cost
#print axioms cycleGradeMinor_positive_budget
#print axioms cycleGradeMinor_eq_zero_of_small_drift

end CollatzConjecture
