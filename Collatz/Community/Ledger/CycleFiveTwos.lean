import Collatz.Community.Ledger.CycleFiveDenominator
import Collatz.Community.Ledger.CycleConstantRoot

/-! For the all-two word the period is four, as witnessed already by length two. -/

namespace CollatzConjecture.CycleFive

theorem five_dvd_twos_iff (k : ℕ) :
    5 ∣ wordNumerator (List.replicate k 2) ↔ k % 4 = 0 := by
  have h := five_dvd_denominator_iff (List.replicate k 2)
  rw [← CycleConstant.twos_numerator] at h
  simp only [List.sum_replicate, nsmul_eq_mul, List.length_replicate] at h
  have he : (k * 2 + k) % 4 = 0 ↔ k % 4 = 0 := by
    rw [show k * 2 + k = 3 * k by omega, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨(show Nat.Coprime 4 3 by decide).dvd_of_dvd_mul_left,
      fun hd => dvd_mul_of_dvd_right hd 3⟩
  exact_mod_cast h.trans he

theorem length_two_counterexample :
    Even ([2, 2] : List ℕ).length ∧ wordNumerator [2, 2] = 7 ∧ ¬ 5 ∣ wordNumerator [2, 2] := by
  exact ⟨⟨1, rfl⟩, by decide, by decide⟩

#print axioms five_dvd_twos_iff
#print axioms length_two_counterexample

end CollatzConjecture.CycleFive
