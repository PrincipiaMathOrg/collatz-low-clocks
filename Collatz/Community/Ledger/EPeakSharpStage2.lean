import Mathlib

/- E_peak sharp eps/theta stage 2 (lean-a461b7154a56).
Abstract packaging of stage 1 ingredients: all three theta
cap expressions at G <= 1 are <= 3003/1000 (the i=3 cap is
the binding one), the caps are ordered i=1 < i=2 < i=3 at
G = 1, and the defect coefficient d_u = (2/3)^u - (1/3)^u
equals 1/3 exactly at u = 1, 2 and is strict < 1/3 for
u >= 3 (so the stage 1 bound d_u <= 1/3 is sharp only at
u in {1,2}).
NOT established: gap-line definitions, family-min identities,
exc identity, eps <= 2/(3V) itself, theta formula, mu/Gamma.
Abstract-conditional only. -/

namespace EPeakSharpStage2

theorem theta_all_le {G : ℚ} (hG : G ≤ 1) :
    43 / 16 + 5 * G / 16 + 26 / 10000 ≤ 3003 / 1000 ∧
    17 / 8 + 2 * G / 3 + 1 / 1000 ≤ 3003 / 1000 ∧
    7 / 4 + 43 * G / 72 + 1 / 1000 ≤ 3003 / 1000 := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem theta_caps_ordered :
    (7 / 4 : ℚ) + 43 / 72 + 1 / 1000 < 17 / 8 + 2 / 3 + 1 / 1000 ∧
    (17 / 8 : ℚ) + 2 / 3 + 1 / 1000 < 43 / 16 + 5 / 16 + 26 / 10000 := by
  constructor
  · norm_num
  · norm_num

theorem d_eq_third (u : ℕ) (hu : u = 1 ∨ u = 2) :
    (2 / 3 : ℚ) ^ u - (1 / 3 : ℚ) ^ u = 1 / 3 := by
  rcases hu with h | h <;> rw [h] <;> norm_num

theorem d_strict {u : ℕ} (hu : 3 ≤ u) :
    (2 / 3 : ℚ) ^ u - (1 / 3 : ℚ) ^ u < 1 / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 3 + k := ⟨u - 3, by omega⟩
  have hk : (2 / 3 : ℚ) ^ k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have heq : (2 / 3 : ℚ) ^ (3 + k) = 8 / 27 * (2 / 3 : ℚ) ^ k := by
    rw [pow_add]
    congr 1
    norm_num
  have hle : 8 / 27 * (2 / 3 : ℚ) ^ k ≤ 8 / 27 := by
    calc 8 / 27 * (2 / 3 : ℚ) ^ k ≤ 8 / 27 * 1 :=
          mul_le_mul_of_nonneg_left hk (by norm_num)
      _ = 8 / 27 := by norm_num
  have hpos : (0 : ℚ) < (1 / 3 : ℚ) ^ (3 + k) := by positivity
  rw [heq]
  linarith

end EPeakSharpStage2
