import Mathlib

namespace TertiaryWordW1W2

/-- Parity word: `true` = odd step (O), `false` = even step (E). -/
abbrev Word := List Bool

def odds (w : Word) : ℕ := w.count true
def evens (w : Word) : ℕ := w.count false

/-- W2 = O E O (E O O)^20 from the part statement. -/
def W2 : Word :=
  [true, false, true] ++ (List.replicate 20 [false, true, true]).flatten

/-- W1 = E^(l-2) O E O^(f1-1) from the part statement. -/
def W1 (l f1 : ℕ) : Word :=
  List.replicate (l - 2) false ++ [true, false] ++ List.replicate (f1 - 1) true

theorem W2_counts : odds W2 = 42 ∧ evens W2 = 21 ∧ W2.length = 63 := by
  decide

theorem W1_counts {l f1 : ℕ} (hl : 2 ≤ l) (hf : 1 ≤ f1) :
    odds (W1 l f1) = f1 ∧ evens (W1 l f1) = l - 1 ∧
      (W1 l f1).length = l + f1 - 1 := by
  unfold W1 odds evens
  simp [List.count_append, List.count_replicate]
  omega

set_option maxRecDepth 10000 in
theorem gain_pos_int : 2 ^ 63 < 3 ^ 42 := by norm_num

set_option maxRecDepth 10000 in
theorem gain_pos : (0 : ℝ) < 42 * Real.logb 2 3 - 63 := by
  have h : (2 : ℝ) ^ 63 < 3 ^ 42 := by exact_mod_cast gain_pos_int
  have hlog : Real.logb 2 ((2 : ℝ) ^ 63) < Real.logb 2 ((3 : ℝ) ^ 42) :=
    Real.logb_lt_logb (by norm_num) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-- Price ratio bound stated in the part: 2^63 / 3^42 ≤ 0.67.
    (Exact value ≈ 0.0843; the 0.67 is the worst-centre bound.) -/
theorem price_ratio_le : (2 : ℚ) ^ 63 / 3 ^ 42 ≤ 67 / 100 := by norm_num

/-- Endpoint formula −19/4 + 3^e·U/4, cleared of denominators. -/
theorem endpoint_cleared {e : ℕ} {U endpoint : ℚ}
    (h : endpoint = -19 / 4 + 3 ^ e * U / 4) :
    4 * endpoint + 19 = 3 ^ e * U := by
  rw [h]; ring

/-- Deficit bookkeeping: a deficit of D − 1 with D ≥ 1 is nonnegative,
    and D = (D − 1) + 1. -/
theorem deficit_bookkeeping {D : ℕ} (hD : 1 ≤ D) :
    D - 1 + 1 = D ∧ D - 1 < D := by omega

/-- Packaging: given the centre identification as an explicit hypothesis
    (endpoint of the W1W2 composite at a centre equals −19/4 + 3^e·U/4,
    with price ratio given by 2^63/3^42), the stated conclusions follow.
    The centre identification itself is NOT proved here. -/
theorem centre_package {e : ℕ} {U endpoint ratio : ℚ}
    (hendpoint : endpoint = -19 / 4 + 3 ^ e * U / 4)
    (hratio : ratio = 2 ^ 63 / 3 ^ 42) :
    odds W2 = 42 ∧ evens W2 = 21 ∧ W2.length = 63 ∧
      4 * endpoint + 19 = 3 ^ e * U ∧ ratio ≤ 67 / 100 ∧
      (0 : ℝ) < 42 * Real.logb 2 3 - 63 :=
  ⟨W2_counts.1, W2_counts.2.1, W2_counts.2.2,
    endpoint_cleared hendpoint, hratio ▸ price_ratio_le, gain_pos⟩

#print axioms W2_counts
#print axioms W1_counts
#print axioms gain_pos
#print axioms price_ratio_le
#print axioms centre_package
end TertiaryWordW1W2
