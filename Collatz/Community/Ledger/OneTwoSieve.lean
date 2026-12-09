import Mathlib

/-!
# Soundness lemmas for the residue sieve on cycles with valuations in {1,2}

Pure arithmetic statements behind the two pruning rules used by the exhaustive searches for the
least element of a Syracuse cycle whose valuations all lie in `{1,2}` (rStation paper 74 v2,
Proposition 5; card N01).  Nothing here asserts that a search was exhaustive.

* backward walk `3 * y (j+1) + 1 = 2 ^ e j * y j` from `y 0 = x`:
  `3^j * y j + offset e j = 2^(expSum e j) * x`, hence the residue of `x` modulo `3^N`
  and, when `x ≤ y N`, the slope condition `3^N < 2^(expSum e N)`;
* forward shortcut steps keep an affine form `2^s * z = 3^k * x + c`, and a class with
  `3^k < 2^s`, `c < (2^s - 3^k) * F` has `z < x` for every `x ≥ F`.
-/

namespace CollatzConjecture
namespace OneTwoSieve

/-- Exponent sum of a backward word. -/
def expSum (e : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, e i

/-- Offset of a backward word: `d 0 = 0`, `d (j+1) = 2^(e j) * d j + 3^j`. -/
def offset (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ e j * offset e j + 3 ^ j

theorem expSum_succ (e : ℕ → ℕ) (j : ℕ) : expSum e (j + 1) = expSum e j + e j := by
  simp [expSum, Finset.sum_range_succ]

/-- The affine identity along a backward walk. -/
theorem backward_affine (y e : ℕ → ℕ) (N : ℕ)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j) :
    ∀ j ≤ N, 3 ^ j * y j + offset e j = 2 ^ expSum e j * y 0 := by
  intro j
  induction j with
  | zero => intro _; simp [offset, expSum]
  | succ j ih =>
    intro hj
    have h1 := h j (Nat.lt_of_succ_le hj)
    have h2 := ih (Nat.le_of_succ_le hj)
    have h3 : offset e (j + 1) = 2 ^ e j * offset e j + 3 ^ j := rfl
    rw [expSum_succ, h3]
    calc 3 ^ (j + 1) * y (j + 1) + (2 ^ e j * offset e j + 3 ^ j)
        = 3 ^ j * (3 * y (j + 1) + 1) + 2 ^ e j * offset e j := by ring
      _ = 3 ^ j * (2 ^ e j * y j) + 2 ^ e j * offset e j := by rw [h1]
      _ = 2 ^ e j * (3 ^ j * y j + offset e j) := by ring
      _ = 2 ^ e j * (2 ^ expSum e j * y 0) := by rw [h2]
      _ = 2 ^ (expSum e j + e j) * y 0 := by ring

theorem offset_pos (e : ℕ → ℕ) {j : ℕ} (hj : 0 < j) : 0 < offset e j := by
  cases j with
  | zero => omega
  | succ j =>
    show 0 < 2 ^ e j * offset e j + 3 ^ j
    positivity

/-- Slope rule: if the walk never goes below its start, then `3^N < 2^(S_N)` for `N ≥ 1`. -/
theorem backward_slope (y e : ℕ → ℕ) (N : ℕ) (hN : 0 < N)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j)
    (hmin : y 0 ≤ y N) : 3 ^ N < 2 ^ expSum e N := by
  have h1 := backward_affine y e N h N le_rfl
  have h2 := offset_pos e hN
  have h3 : 3 ^ N * y 0 < 2 ^ expSum e N * y 0 := by
    calc 3 ^ N * y 0 ≤ 3 ^ N * y N := Nat.mul_le_mul_left _ hmin
      _ < 3 ^ N * y N + offset e N := Nat.lt_add_of_pos_right h2
      _ = 2 ^ expSum e N * y 0 := h1
  exact lt_of_mul_lt_mul_right h3 (Nat.zero_le _)

/-- Residue rule: the backward word determines `2^(S_N) * x` modulo `3^N`. -/
theorem backward_residue (y e : ℕ → ℕ) (N : ℕ)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j) :
    2 ^ expSum e N * y 0 ≡ offset e N [MOD 3 ^ N] := by
  have h1 := backward_affine y e N h N le_rfl
  unfold Nat.ModEq
  rw [← h1, Nat.mul_add_mod]

/-- A backward step with exponent 1 or 2: the target is prime to 3 and its residue fixes the exponent. -/
theorem backward_exponent (y y' e : ℕ) (he : e = 1 ∨ e = 2) (h : 3 * y' + 1 = 2 ^ e * y) :
    y % 3 ≠ 0 ∧ (e = 2 ↔ y % 3 = 1) := by
  rcases he with rfl | rfl
  · norm_num at h
    refine ⟨by omega, ?_⟩
    constructor <;> intro h' <;> omega
  · norm_num at h
    refine ⟨by omega, ?_⟩
    constructor <;> intro h' <;> omega

/-- The least element of a cycle is entered by a step of exponent 2: exponent 1 increases. -/
theorem backward_first_exponent (x y' e : ℕ) (he : e = 1 ∨ e = 2) (h : 3 * y' + 1 = 2 ^ e * x)
    (hmin : x ≤ y') : e = 2 := by
  rcases he with rfl | rfl
  · norm_num at h; omega
  · rfl

/-- Forward affine form after an odd shortcut step `z' = (3z+1)/2`. -/
theorem forward_odd_step (x z z' k s c : ℕ) (h : 2 ^ s * z = 3 ^ k * x + c)
    (hz : 2 * z' = 3 * z + 1) :
    2 ^ (s + 1) * z' = 3 ^ (k + 1) * x + (3 * c + 2 ^ s) := by
  calc 2 ^ (s + 1) * z' = 2 ^ s * (2 * z') := by ring
    _ = 2 ^ s * (3 * z + 1) := by rw [hz]
    _ = 3 * (2 ^ s * z) + 2 ^ s := by ring
    _ = 3 * (3 ^ k * x + c) + 2 ^ s := by rw [h]
    _ = 3 ^ (k + 1) * x + (3 * c + 2 ^ s) := by ring

/-- Forward affine form after an even shortcut step `z' = z/2`. -/
theorem forward_even_step (x z z' k s c : ℕ) (h : 2 ^ s * z = 3 ^ k * x + c)
    (hz : 2 * z' = z) :
    2 ^ (s + 1) * z' = 3 ^ k * x + c := by
  rw [← h, ← hz]; ring

/-- Dead class: if `3^k < 2^s` and `c < (2^s - 3^k) * F`, every `x ≥ F` has its iterate below `x`. -/
theorem forward_dead (x z k s c F : ℕ) (h : 2 ^ s * z = 3 ^ k * x + c) (hs : 3 ^ k < 2 ^ s)
    (hc : c < (2 ^ s - 3 ^ k) * F) (hF : F ≤ x) : z < x := by
  have h1 : (2 ^ s - 3 ^ k) * F ≤ (2 ^ s - 3 ^ k) * x := Nat.mul_le_mul_left _ hF
  have h2 : 3 ^ k * x + (2 ^ s - 3 ^ k) * x = 2 ^ s * x := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hs)]
  have h3 : 2 ^ s * z < 2 ^ s * x := by
    calc 2 ^ s * z = 3 ^ k * x + c := h
      _ < 3 ^ k * x + (2 ^ s - 3 ^ k) * x := Nat.add_lt_add_left (lt_of_lt_of_le hc h1) _
      _ = 2 ^ s * x := h2
  exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)

end OneTwoSieve
end CollatzConjecture
