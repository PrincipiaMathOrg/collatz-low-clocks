import Mathlib
import Collatz.Community.Ledger.CarryLower

/-!
# Survival above 16 forces odd steps

`survive`: if `16 ≤ T^i z` for all `i < ℓ`, then `2^ℓ · 48^J · T^ℓ z ≤ 147^J · z`
(`J = oddCount ℓ z`). Each odd step from `y ≥ 16` multiplies by at most `(3/2)(49/48)`.

`survive_count`: if moreover `16 ≤ T^ℓ z` and `z ≤ 2^L`, then `2^(ℓ+4) · 48^J ≤ 147^J · 2^L`,
i.e. `J log₂(147/48) ≥ ℓ + 4 - L`, so `J ≥ (ℓ + 4 - L)/1.6147`. In the notation of
n-a9bd8a5d1a (rows from `r ≤ R = 2^L` stopped at the first entry into `[1,15]`), a row with `m`
complete 64-step blocks has total signed excess `W = 2J - 64m ≥ 15.27 m - 1.24 L`: the
deterministic per-row lower bound that the main target `P_k ≤ C Q log k` is compared with.
-/

namespace CollatzConjecture.SurviveOdd


open CollatzConjecture.SignedPrefixGate

theorem survive : ∀ ℓ z : ℕ, (∀ i < ℓ, 16 ≤ shortcutStep^[i] z) →
    2 ^ ℓ * 48 ^ oddCount ℓ z * shortcutStep^[ℓ] z ≤ 147 ^ oddCount ℓ z * z
  | 0, z, _ => by simp [oddCount]
  | ℓ + 1, z, h => by
    have h0 : 16 ≤ z := by simpa using h 0 (by omega)
    have ih := survive ℓ (shortcutStep z) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    rw [Function.iterate_succ_apply, oddCount]
    generalize oddCount ℓ (shortcutStep z) = J at ih ⊢
    generalize shortcutStep^[ℓ] (shortcutStep z) = X at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [if_pos (Nat.even_iff.mpr hz), zero_add]
      rw [TenHalvingMerger.step_of_even hz] at ih
      have h2 : z = 2 * (z / 2) := by omega
      generalize 48 ^ J = P at ih ⊢
      generalize 147 ^ J = Q at ih ⊢
      calc 2 ^ (ℓ + 1) * P * X = 2 * (2 ^ ℓ * P * X) := by ring
        _ ≤ 2 * (Q * (z / 2)) := Nat.mul_le_mul_left _ ih
        _ = Q * (2 * (z / 2)) := by ring
        _ = Q * z := by rw [← h2]
    · rw [if_neg (by rw [Nat.even_iff]; omega), add_comm 1 J, pow_succ 48 J, pow_succ 147 J]
      rw [TenHalvingMerger.step_of_odd hz] at ih
      have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      generalize 48 ^ J = P at ih ⊢
      generalize 147 ^ J = Q at ih ⊢
      generalize (3 * z + 1) / 2 = Y at ih h2
      have h3 : 48 * (2 * Y) ≤ 147 * z := by omega
      calc 2 ^ (ℓ + 1) * (P * 48) * X = 48 * 2 * (2 ^ ℓ * P * X) := by ring
        _ ≤ 48 * 2 * (Q * Y) := Nat.mul_le_mul_left _ ih
        _ = Q * (48 * (2 * Y)) := by ring
        _ ≤ Q * (147 * z) := Nat.mul_le_mul_left _ h3
        _ = Q * 147 * z := by ring

theorem survive_count {ℓ z L : ℕ} (h : ∀ i ≤ ℓ, 16 ≤ shortcutStep^[i] z) (hz : z ≤ 2 ^ L) :
    2 ^ (ℓ + 4) * 48 ^ oddCount ℓ z ≤ 147 ^ oddCount ℓ z * 2 ^ L := by
  have hs := survive ℓ z fun i hi => h i hi.le
  have hl := h ℓ le_rfl
  calc 2 ^ (ℓ + 4) * 48 ^ oddCount ℓ z = 2 ^ ℓ * 48 ^ oddCount ℓ z * 16 := by ring
    _ ≤ 2 ^ ℓ * 48 ^ oddCount ℓ z * shortcutStep^[ℓ] z := Nat.mul_le_mul_left _ hl
    _ ≤ 147 ^ oddCount ℓ z * z := hs
    _ ≤ 147 ^ oddCount ℓ z * 2 ^ L := Nat.mul_le_mul_left _ hz

end CollatzConjecture.SurviveOdd
