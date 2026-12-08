import Mathlib

namespace CollatzConjecture

/-- A bounded sum of dyadic progression steps can supply its lower binary
digits only from progression steps below that bit cutoff. -/
theorem dimerCutoff_lowerBits_le_capacity {ι : Type*} (s : Finset ι)
    (grade chosen capacity : ι → ℕ) (target cutoff : ℕ)
    (htarget : target = ∑ i ∈ s, 2 ^ grade i * chosen i)
    (hcap : ∀ i ∈ s, chosen i ≤ capacity i) :
    target % (2 ^ cutoff) ≤
      ∑ i ∈ s.filter (fun i => grade i < cutoff), 2 ^ grade i * capacity i := by
  classical
  let step (i : ι) : ℕ := 2 ^ grade i * chosen i
  let small := s.filter (fun i => grade i < cutoff)
  let large := s.filter (fun i => ¬grade i < cutoff)
  have hpart : (∑ i ∈ small, step i) + ∑ i ∈ large, step i = target :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => grade i < cutoff) step).trans
      htarget.symm
  have hlarge : 2 ^ cutoff ∣ ∑ i ∈ large, step i := by
    apply Finset.dvd_sum
    intro i hi
    have hgrade : cutoff ≤ grade i := Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
    exact (Nat.pow_dvd_pow 2 hgrade).trans (dvd_mul_right _ _)
  calc
    target % (2 ^ cutoff) = (∑ i ∈ small, step i) % (2 ^ cutoff) := by
      rw [← hpart, Nat.add_mod, Nat.mod_eq_zero_of_dvd hlarge, add_zero, Nat.mod_mod]
    _ ≤ ∑ i ∈ small, step i := Nat.mod_le _ _
    _ ≤ ∑ i ∈ small, 2 ^ grade i * capacity i :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i (Finset.mem_filter.mp hi).1)

#print axioms dimerCutoff_lowerBits_le_capacity

end CollatzConjecture
