import Mathlib

/- 3cfe first/two-letter table + HJ receiver arithmetic
(lean-d5b4dd8576b3, thinking-c note/script
audit/verify_thinking_c_3cfe_first_letter.py).
Arithmetic only; no Q(B) claim. -/

namespace FirstLetterHJArithmetic

theorem receiver_lt_B (k : ℕ) : 1 + 18 * k < 10 + 144 * k := by omega

theorem u_lt_B (k : ℕ) : 5 + 72 * k < 10 + 144 * k := by omega

theorem u_odd (k : ℕ) : (5 + 72 * k) % 2 = 1 := by omega

theorem u_mod_three (k : ℕ) : (5 + 72 * k) % 3 = 2 := by omega

theorem u_mod_eight (k : ℕ) : (5 + 72 * k) % 8 = 5 := by omega

theorem endpoints_not_gate_residues (k : ℕ) :
    (5 + 72 * k) % 144 ≠ 10 ∧ (5 + 72 * k) % 144 ≠ 89 ∧
    (20 + 288 * k) % 144 ≠ 10 ∧ (20 + 288 * k) % 144 ≠ 89 ∧
    (59 + 864 * k) % 144 ≠ 10 ∧ (59 + 864 * k) % 144 ≠ 89 ∧
    (134 + 1944 * k) % 144 ≠ 10 ∧ (134 + 1944 * k) % 144 ≠ 89 ∧
    (357 + 5184 * k) % 144 ≠ 10 ∧ (357 + 5184 * k) % 144 ≠ 89 ∧
    (8 + 108 * k) % 144 ≠ 10 ∧ (8 + 108 * k) % 144 ≠ 89 ∧
    (3 + 48 * k) % 144 ≠ 10 ∧ (3 + 48 * k) % 144 ≠ 89 ∧
    (21 + 288 * k) % 144 ≠ 10 ∧ (21 + 288 * k) % 144 ≠ 89 ∧
    (1 + 18 * k) % 144 ≠ 10 ∧ (1 + 18 * k) % 144 ≠ 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem endpoint_residues_exact (k : ℕ) :
    (20 + 288 * k) % 144 = 20 ∧ (59 + 864 * k) % 144 = 59 ∧
    (357 + 5184 * k) % 144 = 69 ∧ (21 + 288 * k) % 144 = 21 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem d_back_eq_B (k : ℕ) : 2 * (5 + 72 * k) = 10 + 144 * k := by ring

theorem y_eq (k : ℕ) : 89 + 1296 * k = 9 * (10 + 144 * k) - 1 := by omega

theorem receiver_eq (k : ℕ) : 1 + 18 * k = (10 + 144 * k - 2) / 8 := by omega

end FirstLetterHJArithmetic
