import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Ternary stride / size overhead arithmetic (tcejvan19, n-027739e9d1).

The stride at ternary depth `m` and binary precision `P` is
`9 * 3^m * 2^P`.  This file proves:

* `size_stride`: multiplying by `2^P` adds exactly `P` to `Nat.size`;
* explicit two-sided bounds for `Nat.size (9 * 3^m * (q+1))` in terms of
  `Nat.size (q+1)` and `m`;
* the exact threshold: the stride exceeds `9 * 3^m * (q+1)` iff
  `Nat.size (q+1) ≤ P` (in particular it suffices that
  `Nat.size (9 * 3^m * (q+1)) ≤ P`, the stated cover-exceed condition);
* the `m = 1`, `L = 15` constants: `3^55 ≡ 14283 (mod 2^15)`,
  `32744 + 24 = 32768`, and the covered fraction `32744/32768 = 4093/4096`
  in cross-multiplied form.

This is verification/formalization of the stated arithmetic, not a new
mechanism.  It does not prove the prescribed ternary cover, a uniform
cover for unbounded `m`, StepOnS, or either row-314 callback.
-/

namespace TernaryStrideSize

/-- Ternary stride at depth `m` and binary precision `P`. -/
def stride (m P : ℕ) : ℕ := 9 * 3 ^ m * 2 ^ P

theorem stride_eq_pow (m P : ℕ) : stride m P = 3 ^ (m + 2) * 2 ^ P := by
  unfold stride
  rw [pow_add]
  ring

theorem stride_pos (m P : ℕ) : 0 < stride m P := by
  unfold stride
  positivity

theorem stride_succ_m (m P : ℕ) : stride (m + 1) P = 3 * stride m P := by
  unfold stride
  rw [pow_succ]
  ring

theorem stride_succ_P (m P : ℕ) : stride m (P + 1) = 2 * stride m P := by
  unfold stride
  rw [pow_succ]
  ring

/-- Multiplying a nonzero natural by `2^P` adds exactly `P` to its size. -/
theorem size_mul_two_pow {a : ℕ} (ha : a ≠ 0) (P : ℕ) :
    Nat.size (a * 2 ^ P) = Nat.size a + P := by
  have h : a * 2 ^ P = a <<< P := by rw [Nat.shiftLeft_eq]
  rw [h, Nat.size_shiftLeft ha]

theorem size_stride (m P : ℕ) :
    Nat.size (stride m P) = Nat.size (9 * 3 ^ m) + P := by
  unfold stride
  exact size_mul_two_pow (by positivity) P

/-- Lower size bound for the ternary target `9 * 3^m * (q+1)`. -/
theorem size_target_lower (m q : ℕ) :
    m + Nat.size (q + 1) + 3 ≤ Nat.size (9 * 3 ^ m * (q + 1)) := by
  have hsize : 1 ≤ Nat.size (q + 1) := Nat.size_pos.mpr (by omega)
  have hA : 2 ^ (m + 3) ≤ 9 * 3 ^ m := by
    have h1 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
    calc 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; norm_num; ring
      _ ≤ 9 * 3 ^ m := by
          apply Nat.mul_le_mul (by norm_num) h1
  have hB : 2 ^ (Nat.size (q + 1) - 1) ≤ q + 1 := by
    rw [← Nat.lt_size]
    omega
  have hprod : 2 ^ (m + Nat.size (q + 1) + 2) ≤ 9 * 3 ^ m * (q + 1) := by
    have hexp : m + Nat.size (q + 1) + 2
        = (m + 3) + (Nat.size (q + 1) - 1) := by omega
    rw [hexp, pow_add]
    exact Nat.mul_le_mul hA hB
  have hlt : m + Nat.size (q + 1) + 2 < Nat.size (9 * 3 ^ m * (q + 1)) :=
    Nat.lt_size.mpr hprod
  omega

/-- Upper size bound for the ternary target `9 * 3^m * (q+1)`. -/
theorem size_target_upper (m q : ℕ) :
    Nat.size (9 * 3 ^ m * (q + 1)) ≤ Nat.size (q + 1) + 2 * m + 4 := by
  have hA : 9 * 3 ^ m < 2 ^ (2 * m + 4) := by
    have h1 : 3 ^ m < 4 ^ m ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inr rfl
      · exact Or.inl (Nat.pow_lt_pow_left (by norm_num) (by omega))
    rcases h1 with h1 | rfl
    · calc 9 * 3 ^ m < 16 * 4 ^ m := by
            apply Nat.mul_lt_mul_of_lt_of_le (by norm_num) (le_of_lt h1)
            positivity
        _ = 2 ^ (2 * m + 4) := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num,
              show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1
            omega
    · norm_num
  have hB : q + 1 < 2 ^ Nat.size (q + 1) := Nat.lt_size_self _
  have hprod : 9 * 3 ^ m * (q + 1)
      < 2 ^ (Nat.size (q + 1) + 2 * m + 4) := by
    have hexp : Nat.size (q + 1) + 2 * m + 4
        = (2 * m + 4) + Nat.size (q + 1) := by omega
    rw [hexp, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hA (le_of_lt hB) (by positivity)
  exact Nat.size_le.mpr hprod

/-- Exact threshold: the stride exceeds the ternary target iff the binary
precision reaches `Nat.size (q+1)`. -/
theorem stride_gt_target_iff (m P q : ℕ) :
    9 * 3 ^ m * (q + 1) < stride m P ↔ Nat.size (q + 1) ≤ P := by
  have hA : 0 < 9 * 3 ^ m := by positivity
  have hcancel : 9 * 3 ^ m * (q + 1) < stride m P ↔ q + 1 < 2 ^ P := by
    unfold stride
    exact Nat.mul_lt_mul_left hA
  rw [hcancel]
  constructor
  · intro h
    by_contra hle
    have hle : P < Nat.size (q + 1) := Nat.lt_of_not_ge hle
    have h1 : 2 ^ P ≤ 2 ^ (Nat.size (q + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.size (q + 1) - 1) ≤ q + 1 := by
      rw [← Nat.lt_size]
      have : 1 ≤ Nat.size (q + 1) := Nat.size_pos.mpr (by omega)
      omega
    omega
  · intro h
    exact lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (by norm_num) h)

/-- The stated cover-exceed condition is sufficient: if the precision
reaches the size of the whole ternary target, the stride exceeds it. -/
theorem stride_gt_target_of_size_le {m P q : ℕ}
    (h : Nat.size (9 * 3 ^ m * (q + 1)) ≤ P) :
    9 * 3 ^ m * (q + 1) < stride m P := by
  apply (stride_gt_target_iff m P q).mpr
  exact le_trans (Nat.size_le_size (by
    have hA : 1 ≤ 9 * 3 ^ m := by
      have : 0 < 9 * 3 ^ m := by positivity
      omega
    calc q + 1 = 1 * (q + 1) := (one_mul _).symm
      _ ≤ 9 * 3 ^ m * (q + 1) := Nat.mul_le_mul_right _ hA)) h

/-- The `m = 1`, `L = 15` phase constant: `β = 14283` is the residue of
`3^55` modulo `2^15`, and it is odd and below the modulus. -/
theorem beta_m1 : 3 ^ 55 % 2 ^ 15 = 14283 ∧ 14283 % 2 = 1 ∧ 14283 < 2 ^ 15 := by
  decide

/-- The `m = 1` covered count `32744` of `32768` leaves exactly `24`
uncovered; the covered fraction is `4093/4096` (cross-multiplied). -/
theorem count_m1 {covered uncovered : ℕ}
    (htotal : covered + uncovered = 32768) (hcovered : covered = 32744) :
    uncovered = 24 ∧ covered * 4096 = 4093 * 32768 := by
  subst hcovered
  constructor <;> omega

/-- The stated `m = 1` ratio `77/32` exceeds `2` (cross-multiplied). -/
theorem ratio_m1 : 2 * 32 < 77 ∧ 32 * 77 = 2464 := by norm_num

#print axioms size_stride
#print axioms size_target_lower
#print axioms size_target_upper
#print axioms stride_gt_target_iff
#print axioms stride_gt_target_of_size_le
#print axioms beta_m1
#print axioms count_m1

end TernaryStrideSize
