import Mathlib

/-!
# Syracuse labels: label classes, predecessor parity, anchor separation (integer core)

Part lean-bf892592bba9, label dynamics of note n-7dd4ff90cd (spec as in n-87b45832a9).
A Syracuse step with label `k` is `Step x y k : x odd, y odd, 1 ≤ k, 3x + 1 = 2^k y`
(so `y = S(x)` and `k = v₂(3x+1)`).

* `label_class` / `label_class_converse` : `3x ≡ 2^k - 1 (mod 2^(k+1))` characterizes label `k`.
* `image_mod_three` : `S(x) ≡ (-1)^k (mod 3)`; hence `image_not_dvd_three`, `image_ne_zero`
  (multiples of 3 have no predecessor; no contact with the anchor `0`).
* `exists_pred_iff` : an odd `y` has a label-`k` predecessor iff `y ≡ (-1)^k (mod 3)`;
  `pred_iff_parity` : iff `k` is even when `y ≡ 1`, odd when `y ≡ 2 (mod 3)`.
* `merge_same_parity` : two predecessors of one `y` have labels of the same parity.
* `label_ge_iff` : `2^K ∣ 3x + 1 ↔ 3x ≡ -1 (mod 2^K)` (`κ ≥ K` iff `x ≡ -1/3` to precision `K`).
* `image_one_even` : `S(x) = 1` forces an even label.
* `anchor_approx` : `a_K = (4^K - 1)/3` is odd with `3a_K ≡ -1 (mod 2^K)` (the
  predecessors of `1` converge 2-adically to `-1/3`).
-/

namespace SyracuseLabelCore

/-- A Syracuse step `x ↦ y` with label `k`. -/
abbrev Step (x y : ℤ) (k : ℕ) : Prop :=
  x % 2 = 1 ∧ y % 2 = 1 ∧ 1 ≤ k ∧ 3 * x + 1 = 2 ^ k * y

/-- `2^k mod 3` together with `(-1)^k` and the parity of `k`. -/
theorem pow_two_mod_three (k : ℕ) :
    ((2 : ℤ) ^ k % 3 = 1 ∧ (-1 : ℤ) ^ k = 1 ∧ k % 2 = 0) ∨
    ((2 : ℤ) ^ k % 3 = 2 ∧ (-1 : ℤ) ^ k = -1 ∧ k % 2 = 1) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; rw [h2]; refine ⟨?_, by ring, by omega⟩; omega
    · left; rw [h2]; refine ⟨?_, by ring, by omega⟩; omega

theorem two_pow_even {k : ℕ} (hk : 1 ≤ k) : (2 : ℤ) ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; omega

/-- The label class of `x`. -/
theorem label_class {x y : ℤ} {k : ℕ} (h : Step x y k) :
    3 * x ≡ 2 ^ k - 1 [ZMOD 2 ^ (k + 1)] := by
  obtain ⟨-, hy, -, he⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-m, ?_⟩
  linear_combination (-1 : ℤ) * he - (2 : ℤ) ^ k * hm

/-- Converse of the label class: the cofactor is odd. -/
theorem label_class_converse {x : ℤ} {k : ℕ} (h : 3 * x ≡ 2 ^ k - 1 [ZMOD 2 ^ (k + 1)]) :
    ∃ y : ℤ, y % 2 = 1 ∧ 3 * x + 1 = 2 ^ k * y := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨-2 * t + 1, by omega, ?_⟩
  linear_combination (-1 : ℤ) * ht

/-- The image is `≡ (-1)^k (mod 3)`. -/
theorem image_mod_three {x y : ℤ} {k : ℕ} (h : Step x y k) : y % 3 = (-1) ^ k % 3 := by
  obtain ⟨-, -, -, he⟩ := h
  have h3 : (2 ^ k * y) % 3 = 1 := by rw [← he]; omega
  rw [Int.mul_emod] at h3
  rcases pow_two_mod_three k with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h1] at h3; rw [h2]; omega
  · rw [h1] at h3; rw [h2]; omega

theorem image_not_dvd_three {x y : ℤ} {k : ℕ} (h : Step x y k) : ¬ (3 : ℤ) ∣ y := by
  have hm := image_mod_three h
  rcases pow_two_mod_three k with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> rw [h2] at hm <;> omega

theorem image_ne_zero {x y : ℤ} {k : ℕ} (h : Step x y k) : y ≠ 0 := by
  intro h0
  apply image_not_dvd_three h
  rw [h0]
  exact dvd_zero 3

/-- An odd `y` has a label-`k` predecessor iff `y ≡ (-1)^k (mod 3)`. -/
theorem exists_pred_iff {y : ℤ} {k : ℕ} (hy : y % 2 = 1) (hk : 1 ≤ k) :
    (∃ x, Step x y k) ↔ y % 3 = (-1) ^ k % 3 := by
  constructor
  · rintro ⟨x, hx⟩; exact image_mod_three hx
  · intro hm
    have he2 := two_pow_even hk
    have hpar : (2 ^ k * y) % 2 = 0 := by rw [Int.mul_emod, he2]; simp
    have hmod : (2 ^ k * y) % 3 = 1 := by
      rw [Int.mul_emod]
      rcases pow_two_mod_three k with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [h1]; rw [h2] at hm; omega
      · rw [h1]; rw [h2] at hm; omega
    refine ⟨(2 ^ k * y - 1) / 3, ?_, hy, hk, ?_⟩ <;> omega

/-- Predecessor labels have the parity fixed by `y mod 3`. -/
theorem pred_iff_parity {y : ℤ} {k : ℕ} (hy : y % 2 = 1) (hk : 1 ≤ k) :
    (∃ x, Step x y k) ↔ ((y % 3 = 1 ∧ k % 2 = 0) ∨ (y % 3 = 2 ∧ k % 2 = 1)) := by
  rw [exists_pred_iff hy hk]
  rcases pow_two_mod_three k with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rw [h2] <;> omega

/-- Two predecessors of the same `y` have labels of the same parity. -/
theorem merge_same_parity {x x' y : ℤ} {k k' : ℕ} (h : Step x y k) (h' : Step x' y k') :
    k % 2 = k' % 2 := by
  have hm := image_mod_three h
  have hm' := image_mod_three h'
  rcases pow_two_mod_three k with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;>
    rcases pow_two_mod_three k' with ⟨-, h2', h3'⟩ | ⟨-, h2', h3'⟩ <;>
    rw [h2] at hm <;> rw [h2'] at hm' <;> omega

/-- `S(x) = 1` forces an even label. -/
theorem image_one_even {x : ℤ} {k : ℕ} (h : Step x 1 k) : k % 2 = 0 := by
  have hm := image_mod_three h
  rcases pow_two_mod_three k with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rw [h2] at hm <;> omega

/-- `κ(x) ≥ K` iff `3x ≡ -1 (mod 2^K)`. -/
theorem label_ge_iff (x : ℤ) (K : ℕ) : (2 : ℤ) ^ K ∣ 3 * x + 1 ↔ 3 * x ≡ -1 [ZMOD 2 ^ K] := by
  rw [Int.modEq_iff_dvd, show (-1 : ℤ) - 3 * x = -(3 * x + 1) by ring, dvd_neg]

/-- The anchor approximants `a_K = (4^K - 1)/3`: odd, `3a_K + 1 = 4^K`,
`3a_K ≡ -1 (mod 2^K)`. -/
theorem anchor_approx (K : ℕ) (hK : 1 ≤ K) :
    ∃ a : ℤ, a % 2 = 1 ∧ 3 * a + 1 = 4 ^ K ∧ 3 * a ≡ -1 [ZMOD 2 ^ K] := by
  have base : ∀ n : ℕ, ∃ a : ℤ, a % 2 = 1 ∧ 3 * a + 1 = 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨1, by norm_num, by norm_num⟩
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := ih
      refine ⟨4 * a + 1, by omega, ?_⟩
      rw [pow_succ]; linear_combination 4 * he
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  obtain ⟨a, ha, he⟩ := base n
  refine ⟨a, ha, he, ?_⟩
  rw [← label_ge_iff, he]
  exact ⟨2 ^ (n + 1), by rw [← mul_pow]; norm_num⟩

end SyracuseLabelCore
