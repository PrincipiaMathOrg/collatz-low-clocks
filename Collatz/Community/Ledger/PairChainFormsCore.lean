import Collatz.Community.Ledger.PairChainParityCore

/- Pair-chain tower-jump, x-forms slice
   (lean-7fc5e44b7429), deepening
   PairChainParityCore: x = 3*x1 + 2 with x1 even,
   target below x1, exponent gap exactly five.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace PairChainFormsCore

theorem x_eq_three_x1_add_two {h w : ℕ} (hw : 0 < w) :
    3 ^ (h + 2) * w - 1 = 3 * (3 ^ (h + 1) * w - 1) + 2 := by
  have hpos : 1 ≤ 3 ^ (h + 1) * w :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
  have h3 : 3 ^ (h + 2) * w = 3 * (3 ^ (h + 1) * w) := by
    rw [pow_succ]
    ring
  omega

theorem x1_even {h w : ℕ} (hw : Odd w) :
    Even (3 ^ (h + 1) * w - 1) := by
  have hodd : Odd (3 ^ (h + 1) * w) :=
    Odd.mul (Odd.pow (by decide)) hw
  obtain ⟨n, hn⟩ := hodd
  exact ⟨n, by omega⟩

theorem target_lt_x1 {h w : ℕ} (hw : 0 < w) :
    2 ^ (h + 1) * w - 1 < 3 ^ (h + 1) * w - 1 := by
  have hlt : 2 ^ (h + 1) < 3 ^ (h + 1) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have hmul : 2 ^ (h + 1) * w < 3 ^ (h + 1) * w :=
    mul_lt_mul_of_pos_right hlt hw
  have hpos : 1 ≤ 2 ^ (h + 1) * w :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
  omega

theorem exponent_gap (E b : ℕ) :
    4 + E + b = (E - 1 + b) + 5 ∨ E = 0 := by
  rcases Nat.eq_zero_or_pos E with hE | hE
  · exact Or.inr hE
  · left
    omega

theorem exponent_gap_succ (h b : ℕ) :
    4 + (h + 2) + b = (h + 2 - 1 + b) + 5 := by
  omega

theorem target_odd_form {h w : ℕ} (hw : Odd w) :
    Odd (2 ^ (h + 1) * w - 1) := by
  obtain ⟨m, hm⟩ := hw
  rw [hm]
  refine ⟨2 ^ h * (2 * m + 1) - 1, ?_⟩
  have hpos : 1 ≤ 2 ^ h * (2 * m + 1) :=
    Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
  have h2 : 2 ^ (h + 1) * (2 * m + 1)
      = 2 * (2 ^ h * (2 * m + 1)) := by
    rw [pow_succ]
    ring
  omega

theorem forms_package {h w b : ℕ} (hw : Odd w) :
    3 ^ (h + 2) * w - 1 = 3 * (3 ^ (h + 1) * w - 1) + 2 ∧
    Even (3 ^ (h + 1) * w - 1) ∧
    2 ^ (h + 1) * w - 1 < 3 ^ (h + 1) * w - 1 ∧
    4 + (h + 2) + b = (h + 2 - 1 + b) + 5 :=
  ⟨x_eq_three_x1_add_two (by obtain ⟨m, hm⟩ := hw; omega), x1_even hw,
   target_lt_x1 (by obtain ⟨m, hm⟩ := hw; omega),
   exponent_gap_succ h b⟩

end PairChainFormsCore
