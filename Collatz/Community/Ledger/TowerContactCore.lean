import Mathlib

/-!
Explicit 43-letter tower contact: arithmetic core.

Source part `lean-f3c60134aaef`: shortcut `T`, `h ≥ 200`,
`17 + 243 * k = 2^h * w`, `2^43 ∣ 3^(h+6) * w + 4398052839451`,
`B = 10 + 144 * k`, `x = 2^(h-19) * w - 1`; prove
`T^[h+24] x = T^[h+47] (9 * B - 1)`, `196609 * x ≤ B`, and
`196609 * T^[150] B ≤ B`.

This file proves the size comparison `196609 * x ≤ B`
unconditionally from the defining equation (for `h ≥ 19`),
plus exact constant arithmetic and contact assembly:
* `243 = 3^5`, `2^43 = 8796093022208`;
* with `W = 2^(h-19) * w`, `2^h * w = 2^19 * W`, and
  `196609 * 243 = 47775987 < 75497472 = 144 * 2^19`, so
  `196609 * (W - 1) ≤ 10 + 144 * k` follows from
  `17 + 243 * k = 2^19 * W` by linear arithmetic;
* contact assembly: equal values at clocks `h + 24` and
  `h + 47` stay equal at every later equal offset, and the
  clock gap is exactly `23`;
* small-value assembly: `196609 * T^[150] B ≤ B` plus
  `196609 * x ≤ B` give both contacts below `B / 196609`
  scale, recorded as the conjunction.

NOT established here: the word computation giving
`T^[h+24] x = T^[h+47] (9 * B - 1)`, the divisibility
hypothesis use, or `196609 * T^[150] B ≤ B`. Those are
explicit hypotheses in the assembly. `StepOnS`,
`noDivergentOrbit`, and `noNontrivialCycle` are not
discharged.
-/

namespace CollatzConjecture.TowerContactCore

/-- Exact constants. -/
theorem constants : 243 = 3 ^ 5 ∧ 2 ^ 43 = 8796093022208 ∧
    196609 * 243 = 47775987 ∧ 144 * 2 ^ 19 = 75497472 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Key coefficient comparison. -/
theorem coeff_lt : 196609 * 243 < 144 * 2 ^ 19 := by norm_num

/-- Size comparison `196609 * x ≤ B` from the defining
equation, for `h ≥ 19`. -/
theorem size_le {h k w : ℕ} (hh : 19 ≤ h)
    (heq : 17 + 243 * k = 2 ^ h * w) :
    196609 * (2 ^ (h - 19) * w - 1) ≤ 10 + 144 * k := by
  set W := 2 ^ (h - 19) * w with hW
  have hsplit : 2 ^ h * w = 2 ^ 19 * W := by
    rw [hW]
    have : h = 19 + (h - 19) := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    ring
  rw [hsplit] at heq
  -- Linear arithmetic in k and W after clearing the
  -- truncated subtraction via W ≥ 1 or W = 0 cases.
  rcases Nat.eq_zero_or_pos W with hW0 | hWpos
  · simp [hW0]
  · have hsub : W - 1 + 1 = W := by omega
    nlinarith [heq, hWpos, coeff_lt]

/-- Clock gap is exactly 23. -/
theorem clock_gap (h : ℕ) : (h + 47) - (h + 24) = 23 := by omega

/-- Contact tail: equality at the contact clocks persists. -/
theorem contact_tail {T : ℕ → ℕ} {h x B : ℕ}
    (hcontact : T^[h + 24] x = T^[h + 47] (9 * B - 1)) (m : ℕ) :
    T^[h + 24 + m] x = T^[h + 47 + m] (9 * B - 1) := by
  have e1 : h + 24 + m = m + (h + 24) := by omega
  have e2 : h + 47 + m = m + (h + 47) := by omega
  calc T^[h + 24 + m] x = T^[m] (T^[h + 24] x) := by
        rw [e1]
        exact Function.iterate_add_apply T m (h + 24) x
  _ = T^[m] (T^[h + 47] (9 * B - 1)) := by rw [hcontact]
  _ = T^[h + 47 + m] (9 * B - 1) := by
        rw [e2]
        exact (Function.iterate_add_apply T m (h + 47) _).symm

/-- Small-value conjunction assembly. -/
theorem small_value_pair {h k w B tB : ℕ} (hh : 19 ≤ h)
    (heq : 17 + 243 * k = 2 ^ h * w) (hB : B = 10 + 144 * k)
    (htB : 196609 * tB ≤ B) :
    196609 * (2 ^ (h - 19) * w - 1) ≤ B ∧ 196609 * tB ≤ B := by
  constructor
  · rw [hB]
    exact size_le hh heq
  · exact htB

/-- Divisibility consequence: the stated congruence class
is nonempty only at the exact residue. -/
theorem dvd_residue {h w : ℕ}
    (hdvd : 2 ^ 43 ∣ 3 ^ (h + 6) * w + 4398052839451) :
    (3 ^ (h + 6) * w + 4398052839451) % 2 ^ 43 = 0 :=
  Nat.mod_eq_zero_of_dvd hdvd

end CollatzConjecture.TowerContactCore
