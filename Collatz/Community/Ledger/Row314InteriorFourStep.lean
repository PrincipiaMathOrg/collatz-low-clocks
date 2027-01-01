import Collatz.Community.Ledger.Row314InteriorOneStep

/-!
# The exact four-step normal pair at every interior Shield arrival

Part lean-7dd7c7ebbeab (n-962e756ce4). With the ledger's `shortcutStep` and
`B = 51346 + 147456 t`, `C = 28882 + 82944 t`, `X = 16247 + 46656 t`:

* `four_B`  : `T^4 B = C + 1`,
* `four_9B` : `T^4 (9B - 1) = 9C + 1`,
* `four_C`  : `T^4 C = X`,
* `four_9C` : `T^4 (9C - 1) = 9X - 8`,

as literal affine orbit identities (all intermediate parities are fixed by the
strides `2^14·9`, `2^10·81`). For an actual `Transition b c`,
`Row314InteriorOneStep.shape` puts `b, c` on these lines with the same `t`, so
`transition_four` gives the same correspondence with `X = (9c + 14)/16`.
-/

namespace CollatzConjecture.Row314InteriorFourStep

open Row314ConditionalInterior (Transition)

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, he] <;> omega

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have he : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, he] <;> omega

theorem four_B (t : ℕ) :
    shortcutStep^[4] (51346 + 147456 * t) = 28882 + 82944 * t + 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (51346 + 147456 * t)))) = _
  rw [step_even (n := 51346 + 147456 * t) (by omega),
    show (51346 + 147456 * t) / 2 = 25673 + 73728 * t by omega,
    step_odd (n := 25673 + 73728 * t) (by omega),
    show (3 * (25673 + 73728 * t) + 1) / 2 = 38510 + 110592 * t by omega,
    step_even (n := 38510 + 110592 * t) (by omega),
    show (38510 + 110592 * t) / 2 = 19255 + 55296 * t by omega,
    step_odd (n := 19255 + 55296 * t) (by omega)]
  omega

theorem four_9B (t : ℕ) :
    shortcutStep^[4] (9 * (51346 + 147456 * t) - 1) = 9 * (28882 + 82944 * t) + 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (9 * (51346 + 147456 * t) - 1)))) = _
  rw [show 9 * (51346 + 147456 * t) - 1 = 462113 + 1327104 * t by omega,
    step_odd (n := 462113 + 1327104 * t) (by omega),
    show (3 * (462113 + 1327104 * t) + 1) / 2 = 693170 + 1990656 * t by omega,
    step_even (n := 693170 + 1990656 * t) (by omega),
    show (693170 + 1990656 * t) / 2 = 346585 + 995328 * t by omega,
    step_odd (n := 346585 + 995328 * t) (by omega),
    show (3 * (346585 + 995328 * t) + 1) / 2 = 519878 + 1492992 * t by omega,
    step_even (n := 519878 + 1492992 * t) (by omega)]
  omega

theorem four_C (t : ℕ) :
    shortcutStep^[4] (28882 + 82944 * t) = 16247 + 46656 * t := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (28882 + 82944 * t)))) = _
  rw [step_even (n := 28882 + 82944 * t) (by omega),
    show (28882 + 82944 * t) / 2 = 14441 + 41472 * t by omega,
    step_odd (n := 14441 + 41472 * t) (by omega),
    show (3 * (14441 + 41472 * t) + 1) / 2 = 21662 + 62208 * t by omega,
    step_even (n := 21662 + 62208 * t) (by omega),
    show (21662 + 62208 * t) / 2 = 10831 + 31104 * t by omega,
    step_odd (n := 10831 + 31104 * t) (by omega)]
  omega

theorem four_9C (t : ℕ) :
    shortcutStep^[4] (9 * (28882 + 82944 * t) - 1) = 9 * (16247 + 46656 * t) - 8 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (9 * (28882 + 82944 * t) - 1)))) = _
  rw [show 9 * (28882 + 82944 * t) - 1 = 259937 + 746496 * t by omega,
    step_odd (n := 259937 + 746496 * t) (by omega),
    show (3 * (259937 + 746496 * t) + 1) / 2 = 389906 + 1119744 * t by omega,
    step_even (n := 389906 + 1119744 * t) (by omega),
    show (389906 + 1119744 * t) / 2 = 194953 + 559872 * t by omega,
    step_odd (n := 194953 + 559872 * t) (by omega),
    show (3 * (194953 + 559872 * t) + 1) / 2 = 292430 + 839808 * t by omega,
    step_even (n := 292430 + 839808 * t) (by omega)]
  omega

/-- Every actual interior transition `b → c` carries the four-step normal pair, with
`X = (9c + 14)/16`. -/
theorem transition_four {b c : ℕ} (step : Transition b c) :
    ∃ t : ℕ, b = 51346 + 147456 * t ∧ c = 28882 + 82944 * t ∧
      shortcutStep^[4] b = c + 1 ∧ shortcutStep^[4] (9 * b - 1) = 9 * c + 1 ∧
      shortcutStep^[4] c = (9 * c + 14) / 16 ∧
      shortcutStep^[4] (9 * c - 1) = 9 * ((9 * c + 14) / 16) - 8 := by
  obtain ⟨hb, hc, he⟩ := Row314InteriorOneStep.shape step
  obtain ⟨t, rfl⟩ : ∃ t, b = 51346 + 147456 * t := ⟨b / 147456, by omega⟩
  obtain rfl : c = 28882 + 82944 * t := by omega
  refine ⟨t, rfl, rfl, four_B t, four_9B t, ?_, ?_⟩
  · rw [four_C]; omega
  · rw [four_9C]; omega

end CollatzConjecture.Row314InteriorFourStep
