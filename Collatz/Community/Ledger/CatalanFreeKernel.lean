import Mathlib

/-!
# The free kernel of the Catalan chain: closed form, ballot form and the differenced kernel

@anton's notes n-872042f921 and n-2238b73694 use the *free kernel*: for the walk whose moves are
`2 - ν` with `ν ≥ 1` geometric of parameter `1/2` (the shortcut gaps), the probability `K m z`
that the walk started at height `z` stays nonnegative and is at height `0` after `m` moves.
`K` is defined here by first-step analysis: from `z` the walk moves to `y = z + 2 - ν`, with
probability `2^-(z + 2 - y)`, and only `0 ≤ y ≤ z + 1` keep it alive.
`gapSum m n` is the law of the sum `d_m = ν_1 + ... + ν_m`, by the same recursion.

* `K_closed`: `K (m+1) z = (z+2)/(m+z+2) · C(2m+z+1, m) / 2^(2m+z+2)`.
* `K_eq_ballot` (n-872042f921, "the free kernel is `(r+2)/(m+r+1) Pr(2m - d_m = -r)`"):
  for `m > 0`, `K m z = (z+2)/(m+z+1) · Pr(d_m = 2m+z)`.
* `gapSum_closed`: `Pr(d_(m+1) = k+1) = C(k, m) / 2^(k+1)`.
* `K_ratio` and `K_diff` (n-2238b73694, "take the difference before estimating the kernel"):
  `K_m(z) - K_(m+1)(z) = K_m(z) (6m - z^2 - z) / (4m(m+z+2))` for `m > 0`.
* `K_succ_lt_iff`: for `m > 0`, `K_(m+1)(z) < K_m(z)` exactly when `z^2 + z < 6m`.
-/

namespace CatalanFreeKernel

open Finset

/-- The free kernel: from height `z`, stay `≥ 0` and end at `0` after `m` moves `2 - ν`. -/
def K : ℕ → ℕ → ℚ
  | 0, z => if z = 0 then 1 else 0
  | m + 1, z => ∑ y ∈ range (z + 2), K m y / 2 ^ (z + 2 - y)

/-- `gapSum m n = Pr(ν_1 + ... + ν_m = n)` for independent geometric gaps `ν_i ≥ 1`. -/
def gapSum : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ j ∈ range n, gapSum m j / 2 ^ (n - j)

theorem K_zero (z : ℕ) : K 0 z = if z = 0 then 1 else 0 := rfl

theorem K_succ (m z : ℕ) : K (m + 1) z = ∑ y ∈ range (z + 2), K m y / 2 ^ (z + 2 - y) := rfl

theorem gapSum_zero (n : ℕ) : gapSum 0 n = if n = 0 then 1 else 0 := rfl

theorem gapSum_succ (m n : ℕ) :
    gapSum (m + 1) n = ∑ j ∈ range n, gapSum m j / 2 ^ (n - j) := rfl

/-! ## The law of `d_m` -/

theorem sum_range_choose_hockey (m : ℕ) : ∀ N : ℕ, ∑ i ∈ range N, i.choose m = N.choose (m + 1)
  | 0 => by simp
  | N + 1 => by
      rw [sum_range_succ, sum_range_choose_hockey m N, Nat.choose_succ_succ]
      ring

theorem gapSum_succ_zero (m : ℕ) : gapSum (m + 1) 0 = 0 := by
  simp [gapSum_succ]

/-- `Pr(d_(m+1) = k+1) = C(k, m) / 2^(k+1)`. -/
theorem gapSum_closed (m : ℕ) : ∀ k : ℕ, gapSum (m + 1) (k + 1) = (k.choose m : ℚ) / 2 ^ (k + 1) := by
  induction m with
  | zero =>
      intro k
      rw [gapSum_succ, sum_range_succ']
      simp [gapSum_zero]
  | succ m ih =>
      intro k
      rw [gapSum_succ, sum_range_succ', gapSum_succ_zero, zero_div, add_zero]
      have hterm : ∀ i ∈ range k, gapSum (m + 1) (i + 1) / 2 ^ (k + 1 - (i + 1)) =
          (i.choose m : ℚ) / 2 ^ (k + 1) := by
        intro i hi
        have hik : i < k := mem_range.mp hi
        rw [ih i, div_div, ← pow_add, show i + 1 + (k + 1 - (i + 1)) = k + 1 by omega]
      rw [sum_congr rfl hterm, ← sum_div, ← Nat.cast_sum, sum_range_choose_hockey]

/-! ## The closed form of the free kernel -/

/-- The ballot sum behind `K_closed`. -/
theorem sum_ballot (m : ℕ) : ∀ n : ℕ,
    ∑ y ∈ range n, (y + 2 : ℚ) / (m + y + 2) * ((2 * m + y + 1).choose m : ℚ) =
      n * ((2 * m + n + 1).choose m : ℚ) / (m + 1)
  | 0 => by simp
  | n + 1 => by
      rw [sum_range_succ, sum_ballot m n]
      have key := Nat.choose_mul_succ_eq (2 * m + n + 1) m
      rw [show 2 * m + n + 1 + 1 - m = m + n + 2 by omega] at key
      rw [show 2 * m + (n + 1) + 1 = 2 * m + n + 1 + 1 by ring]
      set C := (2 * m + n + 1).choose m with hC
      set C' := (2 * m + n + 1 + 1).choose m with hC'
      have keyQ : (C : ℚ) * ((2 * m + n + 1 + 1 : ℕ) : ℚ) = (C' : ℚ) * ((m + n + 2 : ℕ) : ℚ) := by
        exact_mod_cast key
      push_cast at keyQ ⊢
      have hpos : (m : ℚ) + n + 2 ≠ 0 := by positivity
      have hC'eq : (C' : ℚ) = C * (2 * m + n + 2) / (m + n + 2) := by
        field_simp
        linarith
      rw [hC'eq]
      field_simp
      ring

/-- **Closed form of the free kernel.** -/
theorem K_closed (m : ℕ) : ∀ z : ℕ,
    K (m + 1) z = (z + 2 : ℚ) / (m + z + 2) * ((2 * m + z + 1).choose m : ℚ) / 2 ^ (2 * m + z + 2) := by
  induction m with
  | zero =>
      intro z
      rw [K_succ, sum_eq_single 0]
      · have hz : (z : ℚ) + 2 ≠ 0 := by positivity
        simp only [K_zero, ite_true, Nat.sub_zero, Nat.cast_zero, Nat.choose_zero_right,
          Nat.cast_one, mul_zero, zero_add, mul_one]
        field_simp
      · intro b _ hb
        simp [K_zero, hb]
      · intro h
        simp at h
  | succ m ih =>
      intro z
      rw [K_succ]
      have hterm : ∀ y ∈ range (z + 2), K (m + 1) y / 2 ^ (z + 2 - y) =
          ((y + 2 : ℚ) / (m + y + 2) * ((2 * m + y + 1).choose m : ℚ)) / 2 ^ (2 * m + z + 4) := by
        intro y hy
        have hyz : y < z + 2 := mem_range.mp hy
        rw [ih y, div_div, ← pow_add, show 2 * m + y + 2 + (z + 2 - y) = 2 * m + z + 4 by omega]
      rw [sum_congr rfl hterm, ← sum_div, sum_ballot m (z + 2)]
      have hc := Nat.choose_succ_right_eq (2 * m + z + 3) m
      rw [show 2 * m + z + 3 - m = m + z + 3 by omega] at hc
      rw [show 2 * (m + 1) + z + 1 = 2 * m + z + 3 by ring,
        show 2 * m + (z + 2) + 1 = 2 * m + z + 3 by ring,
        show 2 * (m + 1) + z + 2 = 2 * m + z + 4 by ring]
      set C1 := (2 * m + z + 3).choose m with hC1
      set C2 := (2 * m + z + 3).choose (m + 1) with hC2
      have hcQ : (C2 : ℚ) * ((m + 1 : ℕ) : ℚ) = (C1 : ℚ) * ((m + z + 3 : ℕ) : ℚ) := by
        exact_mod_cast hc
      push_cast at hcQ ⊢
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hC2eq : (C2 : ℚ) = C1 * (m + z + 3) / (m + 1) := by
        field_simp
        linarith
      rw [hC2eq]
      field_simp
      ring

/-- **The ballot form** (n-872042f921): for `m > 0`, the free kernel is
`(z+2)/(m+z+1) · Pr(d_m = 2m+z)`, i.e. `(r+2)/(m+r+1) Pr(2m - d_m = -r)` with `r = z`. -/
theorem K_eq_ballot (m z : ℕ) (hm : 0 < m) :
    K m z = (z + 2 : ℚ) / (m + z + 1) * gapSum m (2 * m + z) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [K_closed, show 2 * (k + 1) + z = (2 * k + z + 1) + 1 by ring, gapSum_closed]
  push_cast
  ring

theorem K_pos (m z : ℕ) : 0 < K (m + 1) z := by
  rw [K_closed]
  have hc : 0 < (2 * m + z + 1).choose m := Nat.choose_pos (by omega)
  have hcQ : (0 : ℚ) < ((2 * m + z + 1).choose m : ℚ) := by exact_mod_cast hc
  apply div_pos _ (by positivity)
  exact mul_pos (div_pos (by positivity) (by positivity)) hcQ

/-! ## The differenced kernel (n-2238b73694) -/

/-- One step in `m`: `4 (m+1)(m+z+3) K_(m+2)(z) = (2m+z+2)(2m+z+3) K_(m+1)(z)`. -/
theorem K_ratio (m z : ℕ) :
    4 * ((m : ℚ) + 1) * (m + z + 3) * K (m + 2) z =
      (2 * m + z + 2) * (2 * m + z + 3) * K (m + 1) z := by
  rw [K_closed (m + 1), K_closed m]
  have ha := Nat.add_one_mul_choose_eq (2 * m + z + 1) m
  have hb := Nat.choose_mul_succ_eq (2 * m + z + 2) (m + 1)
  rw [show 2 * m + z + 2 + 1 - (m + 1) = m + z + 2 by omega] at hb
  rw [show 2 * (m + 1) + z + 1 = 2 * m + z + 2 + 1 by ring,
    show 2 * (m + 1) + z + 2 = 2 * m + z + 2 + 2 by ring]
  rw [show 2 * m + z + 1 + 1 = 2 * m + z + 2 by ring] at ha
  set C1 := (2 * m + z + 1).choose m with hC1
  set C2 := (2 * m + z + 2).choose (m + 1) with hC2
  set C3 := (2 * m + z + 2 + 1).choose (m + 1) with hC3
  have haQ : ((2 * m + z + 2 : ℕ) : ℚ) * C1 = (C2 : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast ha
  have hbQ : (C2 : ℚ) * ((2 * m + z + 2 + 1 : ℕ) : ℚ) = (C3 : ℚ) * ((m + z + 2 : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast at haQ hbQ ⊢
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hmz : (m : ℚ) + z + 2 ≠ 0 := by positivity
  have hC2eq : (C2 : ℚ) = C1 * (2 * m + z + 2) / (m + 1) := by
    field_simp
    linarith
  have hC3eq : (C3 : ℚ) = C2 * (2 * m + z + 3) / (m + z + 2) := by
    field_simp
    linarith
  rw [hC3eq, hC2eq, pow_add]
  field_simp
  ring

/-- **The differenced kernel** (n-2238b73694):
`K_m(z) - K_(m+1)(z) = K_m(z) (6m - z^2 - z) / (4m(m+z+2))` for `m > 0`. -/
theorem K_diff (m z : ℕ) (hm : 0 < m) :
    K m z - K (m + 1) z = K m z * ((6 * m - z ^ 2 - z : ℚ) / (4 * m * (m + z + 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hr := K_ratio k z
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkz : (k : ℚ) + z + 3 ≠ 0 := by positivity
  have hK2 : K (k + 2) z =
      (2 * k + z + 2) * (2 * k + z + 3) * K (k + 1) z / (4 * ((k : ℚ) + 1) * (k + z + 3)) := by
    field_simp
    linarith
  rw [show k + 1 + 1 = k + 2 by ring, hK2]
  push_cast
  field_simp
  ring

/-- **Sign of the differenced kernel.** For `m > 0`, `K_(m+1)(z) < K_m(z)` exactly when
`z^2 + z < 6m`. -/
theorem K_succ_lt_iff (m z : ℕ) (hm : 0 < m) : K (m + 1) z < K m z ↔ z ^ 2 + z < 6 * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hK := K_pos k z
  have hd := K_diff (k + 1) z hm
  have hden : (0 : ℚ) < 4 * ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) + z + 2) := by positivity
  rw [← sub_pos, hd, mul_pos_iff_of_pos_left hK, div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    have : ((z ^ 2 + z : ℕ) : ℚ) < ((6 * (k + 1) : ℕ) : ℚ) := by push_cast at h ⊢; linarith
    exact_mod_cast this
  · intro h
    have : ((z ^ 2 + z : ℕ) : ℚ) < ((6 * (k + 1) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this ⊢
    linarith

end CatalanFreeKernel

#print axioms CatalanFreeKernel.gapSum_closed
#print axioms CatalanFreeKernel.K_closed
#print axioms CatalanFreeKernel.K_eq_ballot
#print axioms CatalanFreeKernel.K_ratio
#print axioms CatalanFreeKernel.K_diff
#print axioms CatalanFreeKernel.K_succ_lt_iff
