import Collatz.Ledger.OddRunUnits

/-! # Decoding the exact shifted numerator of a shortcut path -/

namespace CollatzConjecture

open Function

/-- The possible shifted corrections of a formal parity word with prescribed length and odd count. -/
inductive ShiftedShortcutRecipe : ℕ → ℕ → ℕ → Prop
  | nil : ShiftedShortcutRecipe 0 0 0
  | odd {t k c : ℕ} : ShiftedShortcutRecipe t k c →
      ShiftedShortcutRecipe (t + 1) (k + 1) (2 * c)
  | even {t k c : ℕ} : ShiftedShortcutRecipe t k c →
      ShiftedShortcutRecipe (t + 1) k (2 * c + 3 ^ k)

private theorem even_two_mul (n : ℕ) : Even (2 * n) := ⟨n, by ring⟩

private theorem odd_three_pow (k : ℕ) : Odd ((3 : ℕ) ^ k) :=
  (show Odd (3 : ℕ) by decide).pow

private theorem shifted_shortcut_step_even {x : ℕ} (hx : Even x) :
    2 * (shortcutStep x + 1) = x + 2 := by
  have hm := Nat.even_iff.mp hx
  rw [shortcutStep, ite_eq_left hx]
  omega

private theorem shifted_shortcut_step_odd {x : ℕ} (hx : ¬ Even x) :
    2 * (shortcutStep x + 1) = 3 * (x + 1) := by
  have hm : x % 2 ≠ 0 := fun h => hx (Nat.even_iff.mpr h)
  rw [shortcutStep, ite_eq_right hx]
  omega

/-- Every actual finite shortcut path produces a word in the decoder. -/
theorem shortcutOffsetRecipe_actual (t x : ℕ) :
    ShiftedShortcutRecipe t (shortcutOddCount t x) (shortcutShiftedCorrection t x) := by
  induction t generalizing x with
  | zero => exact .nil
  | succ t ih =>
    rw [shortcutOddCount, shortcutShiftedCorrection, shortcutSlope_eq_three_pow]
    by_cases hx : Even x
    · simpa only [ite_eq_left hx, add_zero] using
        ShiftedShortcutRecipe.even (ih (shortcutStep x))
    · simpa only [ite_eq_right hx, add_zero] using
        ShiftedShortcutRecipe.odd (ih (shortcutStep x))

/-- For a decoded word a single integral endpoint equation forces the actual
    parities, the odd count, and the claimed endpoint. -/
theorem ShiftedShortcutRecipe.realizes {t k c : ℕ} (hw : ShiftedShortcutRecipe t k c)
    {x y : ℕ} (heq : 2 ^ t * (y + 1) = 3 ^ k * (x + 1) + c) :
    shortcutStep^[t] x = y ∧ shortcutOddCount t x = k ∧ shortcutShiftedCorrection t x = c := by
  induction hw generalizing x y with
  | nil =>
    simp only [pow_zero, one_mul, add_zero] at heq
    simp [iterate_zero_apply, shortcutOddCount, shortcutShiftedCorrection, Nat.add_right_cancel heq]
  | @odd t k c hw ih =>
    have hleft : Even (2 ^ (t + 1) * (y + 1)) := by
      rw [pow_succ, show (2 : ℕ) ^ t * 2 * (y + 1) = 2 * (2 ^ t * (y + 1)) by ring]
      exact even_two_mul _
    have hx : ¬ Even x := by
      intro hev
      have hr : Odd (3 ^ (k + 1) * (x + 1) + 2 * c) :=
        ((odd_three_pow _).mul (hev.add_odd (by decide : Odd 1))).add_even (even_two_mul c)
      exact (Nat.not_even_iff_odd.mpr hr) (heq ▸ hleft)
    have ht : 2 ^ t * (y + 1) = 3 ^ k * (shortcutStep x + 1) + c := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        _ = 2 ^ (t + 1) * (y + 1) := by rw [pow_succ]; ring
        _ = 3 ^ (k + 1) * (x + 1) + 2 * c := heq
        _ = 3 ^ k * (3 * (x + 1)) + 2 * c := by rw [pow_succ]; ring
        _ = _ := by rw [← shifted_shortcut_step_odd hx]; ring
    obtain ⟨hy, hk, hc⟩ := ih ht
    simp [iterate_succ_apply, shortcutOddCount, shortcutShiftedCorrection, hx, hy, hk, hc]
  | @even t k c hw ih =>
    have hleft : Even (2 ^ (t + 1) * (y + 1)) := by
      rw [pow_succ, show (2 : ℕ) ^ t * 2 * (y + 1) = 2 * (2 ^ t * (y + 1)) by ring]
      exact even_two_mul _
    have hx : Even x := by
      by_contra hn
      have hxp := (Nat.not_even_iff_odd.mp hn).add_odd (by decide : Odd 1)
      obtain ⟨u, hu⟩ := hxp
      have hprod : Even (3 ^ k * (x + 1)) := ⟨3 ^ k * u, by rw [hu]; ring⟩
      have hr : Odd (3 ^ k * (x + 1) + (2 * c + 3 ^ k)) :=
        hprod.add_odd ((even_two_mul c).add_odd (odd_three_pow k))
      exact (Nat.not_even_iff_odd.mpr hr) (heq ▸ hleft)
    have ht : 2 ^ t * (y + 1) = 3 ^ k * (shortcutStep x + 1) + c := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        _ = 2 ^ (t + 1) * (y + 1) := by rw [pow_succ]; ring
        _ = 3 ^ k * (x + 1) + (2 * c + 3 ^ k) := heq
        _ = 3 ^ k * (x + 2) + 2 * c := by ring
        _ = _ := by rw [← shifted_shortcut_step_even hx]; ring
    obtain ⟨hy, hk, hc⟩ := ih ht
    simp [iterate_succ_apply, shortcutOddCount, shortcutShiftedCorrection,
      shortcutSlope_eq_three_pow, hx, hy, hk, hc]

/-- Decode by the parity of the remaining correction, rejecting invalid counts and offsets. -/
def shortcutOffsetDecode : ℕ → ℕ → ℕ → Bool
  | 0, k, c => (k == 0) && (c == 0)
  | t + 1, k, c =>
    if c % 2 = 0 then
      if k = 0 then false else shortcutOffsetDecode t (k - 1) (c / 2)
    else
      if 3 ^ k ≤ c then shortcutOffsetDecode t k ((c - 3 ^ k) / 2) else false

theorem shortcutOffsetDecode_eq_true_iff {t k c : ℕ} :
    shortcutOffsetDecode t k c = true ↔ ShiftedShortcutRecipe t k c := by
  constructor
  · induction t generalizing k c with
    | zero =>
      intro hd
      simp [shortcutOffsetDecode] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact .nil
    | succ t ih =>
      intro hd
      by_cases hc : c % 2 = 0
      · have hk : k ≠ 0 := by
          intro hk
          simp [shortcutOffsetDecode, hc, hk] at hd
        have htail : shortcutOffsetDecode t (k - 1) (c / 2) = true := by
          simpa [shortcutOffsetDecode, hc, hk] using hd
        have hcount : k - 1 + 1 = k := by omega
        have hcorr : 2 * (c / 2) = c := by omega
        simpa only [hcount, hcorr] using ShiftedShortcutRecipe.odd (ih htail)
      · have hp : 3 ^ k ≤ c := by
          by_contra hp
          simp [shortcutOffsetDecode, hc, hp] at hd
        have htail : shortcutOffsetDecode t k ((c - 3 ^ k) / 2) = true := by
          simpa [shortcutOffsetDecode, hc, hp] using hd
        have hm : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (odd_three_pow k)
        have hcorr : 2 * ((c - 3 ^ k) / 2) + 3 ^ k = c := by omega
        simpa only [hcorr] using ShiftedShortcutRecipe.even (ih htail)
  · intro hw
    induction hw with
    | nil => decide
    | @odd t k c hw ih =>
      have hm : 2 * c % 2 = 0 := by omega
      have hcorr : 2 * c / 2 = c := by omega
      simp [shortcutOffsetDecode, hm, hcorr, ih]
    | @even t k c hw ih =>
      have hp : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (odd_three_pow k)
      have hm : ¬ (2 * c + 3 ^ k) % 2 = 0 := by omega
      have hc : 3 ^ k ≤ 2 * c + 3 ^ k := by omega
      have hcorr : (2 * c + 3 ^ k - 3 ^ k) / 2 = c := by omega
      simpa only [shortcutOffsetDecode, ite_eq_right hm, ite_eq_left hc, hcorr] using ih

/-- An arithmetic criterion for a prescribed source and terminal at fixed shortcut clock and grade. -/
theorem shortcutOffsetDecode_common_endpoint_iff {t k x y : ℕ} :
    (shortcutStep^[t] x = y ∧ shortcutOddCount t x = k) ↔
      3 ^ k * (x + 1) ≤ 2 ^ t * (y + 1) ∧
      shortcutOffsetDecode t k (2 ^ t * (y + 1) - 3 ^ k * (x + 1)) = true := by
  constructor
  · rintro ⟨hy, hk⟩
    have heq := shortcutShifted_affine t x
    rw [hy, shortcutSlope_eq_three_pow, hk] at heq
    have hd := shortcutOffsetRecipe_actual t x
    rw [hk] at hd
    rw [heq, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, shortcutOffsetDecode_eq_true_iff.mpr hd⟩
  · rintro ⟨hle, hd⟩
    have heq : 2 ^ t * (y + 1) = 3 ^ k * (x + 1) +
        (2 ^ t * (y + 1) - 3 ^ k * (x + 1)) := by omega
    obtain ⟨h1, h2, _⟩ := (shortcutOffsetDecode_eq_true_iff.mp hd).realizes heq
    exact ⟨h1, h2⟩

#print axioms shortcutOffsetRecipe_actual
#print axioms ShiftedShortcutRecipe.realizes
#print axioms shortcutOffsetDecode_eq_true_iff
#print axioms shortcutOffsetDecode_common_endpoint_iff

end CollatzConjecture
