import Mathlib

/-!
# Hot-depth recursion along a Syracuse orbit (orbit-3adic §0.2 / §1)

Syracuse form: odd orbit points `y_k` with `2^{a_k} · y_k = 3 y_{k-1} + 1`, `a_k ≥ 1`.
The hot depth is `h(y) = v₃(y + 1)`.

* `block_identity`: `2^{a} (z + 1) = 3 (y + 1) + (2^{a} − 2)`.
* `hot_step`: `v₃(z + 1) = v₃(3 (y + 1) + 2^{a} − 2)`.
* `hot_step_one`: `a = 1 → v₃(z + 1) = v₃(y + 1) + 1`.
* `hot_step_even`: `a` even `→ v₃(z + 1) = 0`.
* `v3_two_pow_sub_two`: `a` odd, `a ≠ 1 → v₃(2^{a} − 2) = 1 + v₃(a − 1)` (lifting the exponent).
* `hot_step_odd_le` / `hot_step_odd_eq`: for odd `a ≥ 3`,
  `v₃(z + 1) ≥ 1 + min(v₃(y + 1), v₃(a − 1))`, with equality unless the two valuations tie.
* `hot_syracuse`: the same recursion for the actual Syracuse step
  `a = v₂(3y + 1)`, `z = (3y + 1) / 2^{a}`.
-/

namespace CollatzConjecture.Ceiling.HotDepthRecursion

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The exact affine block identity. -/
theorem block_identity {y z a : ℕ} (ha : 1 ≤ a) (h : 2 ^ a * z = 3 * y + 1) :
    2 ^ a * (z + 1) = 3 * (y + 1) + (2 ^ a - 2) := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  rw [Nat.mul_add, h]; omega

theorem v3_two_pow_mul (a n : ℕ) : padicValNat 3 (2 ^ a * n) = padicValNat 3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (by positivity) hn.ne']
  have : ¬ 3 ∣ 2 ^ a := fun h =>
    absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h) (by norm_num)
  rw [multiplicity_eq_zero_of_not_dvd this, zero_add]

/-- **Hot-depth recursion.** `v₃(z + 1) = v₃(3 (y + 1) + 2^{a} − 2)`. -/
theorem hot_step {y z a : ℕ} (ha : 1 ≤ a) (h : 2 ^ a * z = 3 * y + 1) :
    padicValNat 3 (z + 1) = padicValNat 3 (3 * (y + 1) + (2 ^ a - 2)) := by
  rw [← block_identity ha h, v3_two_pow_mul]

/-- (i) After an `a = 1` block the hot depth grows by exactly one. -/
theorem hot_step_one {y z : ℕ} (h : 2 ^ 1 * z = 3 * y + 1) :
    padicValNat 3 (z + 1) = padicValNat 3 (y + 1) + 1 := by
  rw [hot_step le_rfl h]
  norm_num
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
    Nat.multiplicity_self (by norm_num), add_comm]

/-- (ii) After an even block the hot depth is zero. -/
theorem hot_step_even {y z a : ℕ} (ha : 1 ≤ a) (he : Even a) (h : 2 ^ a * z = 3 * y + 1) :
    padicValNat 3 (z + 1) = 0 := by
  rw [hot_step ha h]
  obtain ⟨m, rfl⟩ := he
  have hm : 1 ≤ m := by omega
  have hmod : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
  have h2 : 2 ≤ 2 ^ (m + m) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.padicValNat_def]
  apply multiplicity_eq_zero_of_not_dvd
  omega

/-- (iii-a) Lifting the exponent: for odd `a ≠ 1`, `v₃(2^{a} − 2) = 1 + v₃(a − 1)`. -/
theorem v3_two_pow_sub_two {a : ℕ} (ho : Odd a) (h1 : a ≠ 1) :
    padicValNat 3 (2 ^ a - 2) = 1 + padicValNat 3 (a - 1) := by
  obtain ⟨m, rfl⟩ := ho
  have hm : m ≠ 0 := by omega
  have hsplit : 2 ^ (2 * m + 1) - 2 = 2 * (4 ^ m - 1 ^ m) := by
    have : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [this, one_pow, Nat.mul_sub, mul_one]
  rw [hsplit, show 2 * m + 1 - 1 = 2 ^ 1 * m by omega, v3_two_pow_mul, ← pow_one 2,
    v3_two_pow_mul, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_pow_sub_pow (by decide) (by norm_num) (by norm_num) (by norm_num) hm]
  norm_num [Nat.multiplicity_self]

theorem v3_three_mul (n : ℕ) (hn : n ≠ 0) : padicValNat 3 (3 * n) = 1 + padicValNat 3 n := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) hn,
    Nat.multiplicity_self (by norm_num)]

/-- Ultrametric lower bound in `ℕ`. -/
theorem min_le_v3_add {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    min (padicValNat 3 A) (padicValNat 3 B) ≤ padicValNat 3 (A + B) := by
  have hAB : A + B ≠ 0 := by omega
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← multiplicity_dvd_iff_le hAB]
  apply dvd_add
  · exact (pow_dvd_pow 3 (min_le_left _ _)).trans ((multiplicity_dvd_iff_le hA).2 le_rfl)
  · exact (pow_dvd_pow 3 (min_le_right _ _)).trans ((multiplicity_dvd_iff_le hB).2 le_rfl)

/-- Ultrametric equality in `ℕ` off ties. -/
theorem v3_add_eq_min {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hne : padicValNat 3 A ≠ padicValNat 3 B) :
    padicValNat 3 (A + B) = min (padicValNat 3 A) (padicValNat 3 B) := by
  have key := padicValRat.add_eq_min (p := 3) (q := (A : ℚ)) (r := (B : ℚ))
    (by positivity) (by exact_mod_cast hA) (by exact_mod_cast hB)
    (by rw [padicValRat.of_nat, padicValRat.of_nat]; rw [Nat.padicValNat_def,
      Nat.padicValNat_def] at hne; exact_mod_cast hne)
  rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat] at key
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact_mod_cast key

/-- (iii) Odd `a ≥ 3`: the hot depth is at least `1 + min(v₃(y + 1), v₃(a − 1))`. -/
theorem hot_step_odd_le {y z a : ℕ} (ho : Odd a) (h1 : a ≠ 1) (h : 2 ^ a * z = 3 * y + 1) :
    1 + min (padicValNat 3 (y + 1)) (padicValNat 3 (a - 1)) ≤ padicValNat 3 (z + 1) := by
  have ha : 1 ≤ a := ho.pos
  have hB : 2 ^ a - 2 ≠ 0 := by
    have h3 : 3 ≤ a := by obtain ⟨m, rfl⟩ := ho; omega
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h3
    omega
  rw [hot_step ha h]
  refine le_trans ?_ (min_le_v3_add (by omega) hB)
  rw [v3_three_mul _ (by omega), v3_two_pow_sub_two ho h1, Nat.add_min_add_left]

/-- (iii) Odd `a ≥ 3`, no tie: the hot depth is exactly `1 + min(v₃(y + 1), v₃(a − 1))`. -/
theorem hot_step_odd_eq {y z a : ℕ} (ho : Odd a) (h1 : a ≠ 1) (h : 2 ^ a * z = 3 * y + 1)
    (hne : padicValNat 3 (y + 1) ≠ padicValNat 3 (a - 1)) :
    padicValNat 3 (z + 1) = 1 + min (padicValNat 3 (y + 1)) (padicValNat 3 (a - 1)) := by
  have ha : 1 ≤ a := ho.pos
  have hB : 2 ^ a - 2 ≠ 0 := by
    have h3 : 3 ≤ a := by obtain ⟨m, rfl⟩ := ho; omega
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h3
    omega
  rw [hot_step ha h, v3_add_eq_min (by omega) hB, v3_three_mul _ (by omega),
    v3_two_pow_sub_two ho h1, Nat.add_min_add_left]
  rw [v3_three_mul _ (by omega), v3_two_pow_sub_two ho h1]; omega

/-- The actual Syracuse block: for odd `y`, `a = v₂(3y + 1) ≥ 1` and
`2^{a} · ((3y + 1) / 2^{a}) = 3y + 1`, so all of the above apply to `z = (3y + 1)/2^{a}`. -/
theorem syracuse_block {y : ℕ} (hy : Odd y) :
    1 ≤ padicValNat 2 (3 * y + 1) ∧
      2 ^ padicValNat 2 (3 * y + 1) * ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1)) = 3 * y + 1 := by
  simp only [Nat.padicValNat_def]
  refine ⟨?_, Nat.mul_div_cancel' (pow_multiplicity_dvd _ _)⟩
  apply one_le_multiplicity_of_dvd (by omega)
  obtain ⟨k, rfl⟩ := hy
  exact ⟨3 * k + 2, by ring⟩

/-- Hot-depth recursion for the Syracuse map itself. -/
theorem hot_syracuse {y : ℕ} (hy : Odd y) :
    padicValNat 3 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) =
      padicValNat 3 (3 * (y + 1) + (2 ^ padicValNat 2 (3 * y + 1) - 2)) :=
  hot_step (syracuse_block hy).1 (syracuse_block hy).2

end CollatzConjecture.Ceiling.HotDepthRecursion

open CollatzConjecture.Ceiling.HotDepthRecursion in
#print axioms hot_syracuse
open CollatzConjecture.Ceiling.HotDepthRecursion in
#print axioms hot_step_one
open CollatzConjecture.Ceiling.HotDepthRecursion in
#print axioms hot_step_even
open CollatzConjecture.Ceiling.HotDepthRecursion in
#print axioms hot_step_odd_le
open CollatzConjecture.Ceiling.HotDepthRecursion in
#print axioms hot_step_odd_eq
