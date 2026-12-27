import Mathlib
import Collatz.Community.Ledger.QBQuantization

/-!
[lean-b] QBQuantization sign dichotomy companion for lean-c899975491ae
(thinking-e n-6478154652; consumer: Q(B)/ChartAsk first-crossing
analysis complementing lean-d4fa357299fe).

Trichotomy form of the landed quantization gap
(`QBQuantization`, check ebc2ea56ee2844ccaad152513a8a20cd):
at `D = 2 + k`, `B ≤ -2/3^k` or `B = 0` or `B ≥ 2/3^k`;
at `D = 2 - e`, `B ≤ -2` or `B = 0` or `B ≥ 2`.
No fibre/flip/recurrence claims.
-/

namespace CollatzConjecture.QBQuantizationDichotomy

open CollatzConjecture.QBQuantization

/-- Representation at `D = 2 + k`: `B = 2m / 3^k` for some integer `m`. -/
theorem repr_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (k : ℕ) :
    ∃ m : ℤ, Bval X Y (2 + (k : ℤ)) = 2 * (m : ℚ) / (3 : ℚ) ^ k := by
  obtain ⟨m, hm⟩ := even_numerator_ge hX hY k
  refine ⟨m, ?_⟩
  rw [bval_ge, hm]
  push_cast
  ring

/-- Sign trichotomy at `D = 2 + k`. -/
theorem trichotomy_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (k : ℕ) :
    Bval X Y (2 + (k : ℤ)) ≤ -(2 / (3 : ℚ) ^ k) ∨
      Bval X Y (2 + (k : ℤ)) = 0 ∨
      2 / (3 : ℚ) ^ k ≤ Bval X Y (2 + (k : ℤ)) := by
  rcases lt_trichotomy (Bval X Y (2 + (k : ℤ))) 0 with h | h | h
  · exact Or.inl (neg_le_ge hX hY k h)
  · exact Or.inr (Or.inl h)
  · right; right
    have hg := gap_ge hX hY k (ne_of_gt h)
    rwa [abs_of_pos h] at hg

/-- Sign trichotomy at `D = 2 - e`. -/
theorem trichotomy_le {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (e : ℕ) :
    Bval X Y (2 - (e : ℤ)) ≤ -2 ∨
      Bval X Y (2 - (e : ℤ)) = 0 ∨
      (2 : ℚ) ≤ Bval X Y (2 - (e : ℤ)) := by
  rcases lt_trichotomy (Bval X Y (2 - (e : ℤ))) 0 with h | h | h
  · exact Or.inl (neg_le_le hX hY e h)
  · exact Or.inr (Or.inl h)
  · right; right
    have hg := gap_le hX hY e (ne_of_gt h)
    rwa [abs_of_pos h] at hg

/-- At `D = 2`, `B` is an even integer with the `±2` trichotomy. -/
theorem trichotomy_two {X Y : ℤ} (hX : Odd X) (hY : Odd Y) :
    Bval X Y 2 ≤ -2 ∨ Bval X Y 2 = 0 ∨ (2 : ℚ) ≤ Bval X Y 2 := by
  have h := trichotomy_le hX hY 0
  simpa using h

/-- Positive `B` at `D = 3` is at least `2/3`. -/
theorem pos_ge_three {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : 0 < Bval X Y 3) :
    2 / 3 ≤ Bval X Y 3 := by
  have hg := gap_ge hX hY 1 (by simpa using ne_of_gt hB)
  rw [abs_of_pos (by simpa using hB)] at hg
  norm_num at hg ⊢
  simpa using hg

/-- Positive `B` at `D = 4` is at least `2/9`. -/
theorem pos_ge_four {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : 0 < Bval X Y 4) :
    2 / 9 ≤ Bval X Y 4 := by
  have hg := gap_ge hX hY 2 (by simpa using ne_of_gt hB)
  rw [abs_of_pos (by simpa using hB)] at hg
  norm_num at hg ⊢
  simpa using hg

/-- Positive `B` at `D = 6` is at least `2/81`. -/
theorem pos_ge_six {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : 0 < Bval X Y 6) :
    2 / 81 ≤ Bval X Y 6 := by
  have hg := gap_ge hX hY 4 (by simpa using ne_of_gt hB)
  rw [abs_of_pos (by simpa using hB)] at hg
  norm_num at hg ⊢
  simpa using hg

end CollatzConjecture.QBQuantizationDichotomy
