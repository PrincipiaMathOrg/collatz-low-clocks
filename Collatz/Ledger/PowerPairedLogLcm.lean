import Mathlib

namespace CollatzConjecture.PowerPairedLog

/-! An effective denominator for a Laurent integral.  The upper half
of the interval is handled by Vandermonde and the pointing identity. -/

open Finset

theorem half_dvd {n r : ℕ} (half : n ≤ 2*r) :
    Nat.lcmUpto n ∣ Nat.lcmUpto r * n.choose r := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd1,hdn⟩ := Finset.mem_Icc.mp hd
  change d ∣ Nat.lcmUpto r * n.choose r
  by_cases h : d ≤ r
  · exact dvd_mul_of_dvd_left
      (Finset.dvd_lcm (f := id) (s := Icc 1 r) (b := d) (mem_Icc.mpr ⟨hd1,h⟩)) _
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hdn, Nat.add_choose_eq]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hij
  have ij : i+j = r := by simpa using hij
  change d ∣ Nat.lcmUpto r * (d.choose i * (n-d).choose j)
  rcases i with _|i
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-d < j), mul_zero, mul_zero]
    exact dvd_zero _
  have div : i+1 ∣ Nat.lcmUpto r :=
    Finset.dvd_lcm (f := id) (s := Icc 1 r) (b := i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  obtain ⟨t,ht⟩ := div
  have dv : d ∣ d.choose (i+1) * (i+1) := by
    cases d with
    | zero => omega
    | succ m => rw [← Nat.add_one_mul_choose_eq]; exact dvd_mul_right _ _
  rw [ht, show (i+1)*t*(d.choose (i+1)*(n-d).choose j) =
    d.choose (i+1)*(i+1)*(t*(n-d).choose j) by ring]
  exact dvd_mul_of_dvd_left dv _

theorem lcm_le_four (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · interval_cases n
      · simp [Nat.lcmUpto]
      · norm_num [Nat.lcmUpto]
    let r := (n+1)/2
    have hr : r < n := by dsimp [r]; omega
    have hhalf : n ≤ 2*r := by dsimp [r]; omega
    have hsize : 2*r + (n-1) ≤ 2*n := by dsimp [r]; omega
    have hc : n.choose r ≤ 2^(n-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        Nat.choose_succ_le_two_pow (n-1) r
    calc
      _ ≤ Nat.lcmUpto r * n.choose r := Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos hr.le)) (half_dvd hhalf)
      _ ≤ 4^r * 2^(n-1) := Nat.mul_le_mul (ih r hr) hc
      _ ≤ 4^n := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) hsize

#print axioms half_dvd
#print axioms lcm_le_four
end CollatzConjecture.PowerPairedLog
