import Mathlib

namespace CollatzConjecture.AlphaTransitionFormulas

/- Abstract alpha = a / 2^s transition arithmetic from
note n-c661661de9.  Each map's (a', s') relation is an
explicit hypothesis; validity/reachability, any alpha
upper bound, R1/V/Q and tau >= 7/32 are NOT claimed.
mu0.51 is paper+finite, not Lean-established here. -/

/-- The alpha coordinate, over the rationals, s an integer. -/
def alpha (a : ℚ) (s : ℤ) : ℚ := a / 2 ^ s

/-- imin table for n = 0..7. -/
def imin : ℕ → ℤ
  | 0 => 11
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | 7 => 0
  | _ => 0

/-- delta_O(n) = imin(n) - 1 - imin(n+1). -/
def deltaO (n : ℕ) : ℤ := imin n - 1 - imin (n + 1)

/-- delta_I(n) = 1 + imin(n) - imin(n-1). -/
def deltaI (n : ℕ) : ℤ := 1 + imin n - imin (n - 1)

theorem deltaO_table :
    deltaO 0 = 1 ∧ deltaO 1 = 2 ∧ deltaO 2 = 0 ∧
    deltaO 3 = 0 ∧ deltaO 4 = 1 ∧ deltaO 5 = 0 ∧
    deltaO 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem deltaI_table :
    deltaI 1 = -1 ∧ deltaI 2 = -2 ∧ deltaI 3 = 0 ∧
    deltaI 4 = 0 ∧ deltaI 5 = -1 ∧ deltaI 6 = 0 ∧
    deltaI 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private theorem two_zpow_ne (s : ℤ) : (2 : ℚ) ^ s ≠ 0 :=
  zpow_ne_zero s (by norm_num)

/-- H: a' = a/2, s' = s-1 leaves alpha invariant. -/
theorem alpha_H (a : ℚ) (s : ℤ) :
    alpha (a / 2) (s - 1) = alpha a s := by
  unfold alpha
  rw [zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  field_simp

/-- D: a' = 2a, s' = s+1 leaves alpha invariant. -/
theorem alpha_D (a : ℚ) (s : ℤ) :
    alpha (2 * a) (s + 1) = alpha a s := by
  unfold alpha
  rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  field_simp

/-- A: a' = 4a+1, s' = s+2 gives alpha + 2^-(s+2). -/
theorem alpha_A (a : ℚ) (s : ℤ) :
    alpha (4 * a + 1) (s + 2) = alpha a s + 2 ^ (-(s + 2)) := by
  unfold alpha
  have h1 : (2 : ℚ) ^ (s + 2) = 4 * 2 ^ s := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
    ring
  have h2 : (2 : ℚ) ^ (-(s + 2)) = 1 / (4 * 2 ^ s) := by
    rw [zpow_neg, h1]
    norm_num
  rw [h1, h2]
  field_simp

/-- J: a' = (a-1)/4, s' = s-2 gives alpha - 2^-s. -/
theorem alpha_J (a : ℚ) (s : ℤ) :
    alpha ((a - 1) / 4) (s - 2) = alpha a s - 2 ^ (-s) := by
  unfold alpha
  have h1 : (2 : ℚ) ^ (s - 2) = 2 ^ s / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  have h2 : (2 : ℚ) ^ (-s) = 1 / 2 ^ s := by
    rw [zpow_neg]
    norm_num
  rw [h1, h2]
  field_simp

/-- O: a' = (3a+1)/2, s' = s + delta gives
(3*alpha + 2^-s) / 2^(delta+1). -/
theorem alpha_O (a : ℚ) (s delta : ℤ) :
    alpha ((3 * a + 1) / 2) (s + delta) =
      (3 * alpha a s + 2 ^ (-s)) / 2 ^ (delta + 1) := by
  unfold alpha
  have h1 : (2 : ℚ) ^ (s + delta) = 2 ^ s * 2 ^ delta :=
    zpow_add₀ (by norm_num) s delta
  have h2 : (2 : ℚ) ^ (delta + 1) = 2 ^ delta * 2 :=
    zpow_add_one₀ (by norm_num) delta
  have h3 : (2 : ℚ) ^ (-s) = 1 / 2 ^ s := by
    rw [zpow_neg]
    norm_num
  rw [h1, h2, h3]
  field_simp

/-- I: a' = (2a-1)/3, s' = s + delta gives
(2*alpha - 2^-s) / (3 * 2^delta). -/
theorem alpha_I (a : ℚ) (s delta : ℤ) :
    alpha ((2 * a - 1) / 3) (s + delta) =
      (2 * alpha a s - 2 ^ (-s)) / (3 * 2 ^ delta) := by
  unfold alpha
  have h1 : (2 : ℚ) ^ (s + delta) = 2 ^ s * 2 ^ delta :=
    zpow_add₀ (by norm_num) s delta
  have h3 : (2 : ℚ) ^ (-s) = 1 / 2 ^ s := by
    rw [zpow_neg]
    norm_num
  rw [h1, h3]
  field_simp

/-- Lower endpoints m_n for n = 0..7 from the note. -/
def mEnd : ℕ → ℚ
  | 0 => 139
  | 1 => 209 / 2
  | 2 => 39
  | 3 => 59
  | 4 => 89
  | 5 => 67
  | 6 => 101
  | 7 => 152
  | _ => 0

/-- O lower-endpoint relation (3*m_n+1)/2^(delta_O(n)+1)
= m_(n+1) holds exactly for n = 0,2,3,4,5,6, and fails
at n = 1, where the left side is 629/16, not 39. -/
theorem mEnd_O_relation :
    (3 * mEnd 0 + 1) / 2 ^ (deltaO 0 + 1) = mEnd 1 ∧
    (3 * mEnd 2 + 1) / 2 ^ (deltaO 2 + 1) = mEnd 3 ∧
    (3 * mEnd 3 + 1) / 2 ^ (deltaO 3 + 1) = mEnd 4 ∧
    (3 * mEnd 4 + 1) / 2 ^ (deltaO 4 + 1) = mEnd 5 ∧
    (3 * mEnd 5 + 1) / 2 ^ (deltaO 5 + 1) = mEnd 6 ∧
    (3 * mEnd 6 + 1) / 2 ^ (deltaO 6 + 1) = mEnd 7 ∧
    (3 * mEnd 1 + 1) / 2 ^ (deltaO 1 + 1) = 629 / 16 ∧
    (629 : ℚ) / 16 ≠ mEnd 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [mEnd, deltaO, imin]

end CollatzConjecture.AlphaTransitionFormulas
