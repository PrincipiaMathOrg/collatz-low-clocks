import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Ten isolated halvings: a merger family with a variable final odd run

Task lean-0e4f9942aca6 (asked for by @kolpakovalexander). Opus 5.5 via Claude Code.

For `n = 1239719 + 2^25 t` and `b = 929791 + 3·2^23 t` the shortcut iterates satisfy
`T^25 n = 1590430 + 3^16 t =: x` and `T^23 b = 3x + 2`.  If `x + 1 = 2^j h` and
`3^j h ≡ 3 (mod 4)` then `T^(25+j+2) n = T^(23+j+2) b`, `0 < b < n`, so `MeetsSmaller n`.
The run lemma `commonRun` keeps `V + 1 = 3 (W + 1)` along `j` common odd shortcuts;
the endings `EO` (from `W`) and `EE` (from `V = 3W+2`) then agree.
No parity hypothesis on `h` is needed (it is implied by the congruence).
-/

namespace CollatzConjecture
namespace TenHalvingMerger

open Function

theorem step_of_odd {w : ℕ} (hw : w % 2 = 1) : shortcutStep w = (3 * w + 1) / 2 := by
  have : ¬Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

theorem step_of_even {w : ℕ} (hw : w % 2 = 0) : shortcutStep w = w / 2 := by
  have : Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

/-- Along `j` common odd shortcuts the relation `V + 1 = 3 (W + 1)`, i.e. `V = 3W + 2`, persists. -/
theorem commonRun : ∀ (j w h : ℕ), w + 1 = 2 ^ j * h →
    shortcutStep^[j] w + 1 = 3 ^ j * h ∧
      shortcutStep^[j] (3 * w + 2) = 3 * shortcutStep^[j] w + 2
  | 0, w, h, hw => by
    refine ⟨?_, rfl⟩
    simpa using hw
  | j + 1, w, h, hw => by
    have hw2 : w + 1 = 2 * (2 ^ j * h) := by rw [hw, pow_succ]; ring
    have hodd : w % 2 = 1 := by omega
    have hodd' : (3 * w + 2) % 2 = 1 := by omega
    have h3 : 2 ^ j * (3 * h) = 3 * (2 ^ j * h) := by ring
    have hw' : (3 * w + 1) / 2 + 1 = 2 ^ j * (3 * h) := by rw [h3]; omega
    obtain ⟨h1, h2⟩ := commonRun j ((3 * w + 1) / 2) (3 * h) hw'
    have hs : shortcutStep (3 * w + 2) = 3 * ((3 * w + 1) / 2) + 2 := by
      rw [step_of_odd hodd']; omega
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply, step_of_odd hodd, h1, pow_succ]; ring
    · rw [iterate_succ_apply, iterate_succ_apply, hs, step_of_odd hodd]
      exact h2

/-- The two endings `EO` from `Y` and `EE` from `3Y + 2` meet when `Y ≡ 2 (mod 4)`. -/
theorem ending (y : ℕ) (hy : y % 4 = 2) :
    shortcutStep^[2] y = shortcutStep^[2] (3 * y + 2) := by
  show shortcutStep (shortcutStep y) = shortcutStep (shortcutStep (3 * y + 2))
  rw [step_of_even (by omega : y % 2 = 0), step_of_even (by omega : (3 * y + 2) % 2 = 0),
    step_of_odd (by omega : (y / 2) % 2 = 1),
    step_of_even (by omega : ((3 * y + 2) / 2) % 2 = 0)]
  omega

theorem target_clock25 (t : ℕ) :
    shortcutStep^[25] (1239719 + 2 ^ 25 * t) = 1590430 + 3 ^ 16 * t := by
  rw [shortcutIterate_add_pow]
  have hb : shortcutStep^[25] 1239719 = 1590430 := by decide +kernel
  have hs : shortcutSlope 25 1239719 = 3 ^ 16 := by decide +kernel
  rw [hb, hs]

theorem visitor_clock23 (t : ℕ) :
    shortcutStep^[23] (929791 + 3 * 2 ^ 23 * t) = 3 * (1590430 + 3 ^ 16 * t) + 2 := by
  rw [show 929791 + 3 * 2 ^ 23 * t = 929791 + 2 ^ 23 * (3 * t) by ring, shortcutIterate_add_pow]
  have hb : shortcutStep^[23] 929791 = 4771292 := by decide +kernel
  have hs : shortcutSlope 23 929791 = 3 ^ 16 := by decide +kernel
  rw [hb, hs]
  ring

/-- Main theorem: the variable-run merger at clocks `25 + j + 2` and `23 + j + 2`. -/
theorem merge_variable_run (t j h : ℕ)
    (hx : (1590430 + 3 ^ 16 * t) + 1 = 2 ^ j * h) (hmod : 3 ^ j * h % 4 = 3) :
    shortcutStep^[25 + j + 2] (1239719 + 2 ^ 25 * t) =
        shortcutStep^[23 + j + 2] (929791 + 3 * 2 ^ 23 * t) ∧
      0 < 929791 + 3 * 2 ^ 23 * t ∧ 929791 + 3 * 2 ^ 23 * t < 1239719 + 2 ^ 25 * t := by
  refine ⟨?_, by positivity, by
    have : 3 * 2 ^ 23 * t ≤ 2 ^ 25 * t := Nat.mul_le_mul_right t (by norm_num)
    omega⟩
  obtain ⟨hy, hv⟩ := commonRun j _ h hx
  have hy4 : shortcutStep^[j] (1590430 + 3 ^ 16 * t) % 4 = 2 := by omega
  rw [show 25 + j + 2 = 2 + (j + 25) by omega, show 23 + j + 2 = 2 + (j + 23) by omega]
  simp only [iterate_add_apply]
  rw [target_clock25, visitor_clock23, hv]
  exact ending _ hy4

theorem meetsSmaller_variable_run (t j h : ℕ)
    (hx : (1590430 + 3 ^ 16 * t) + 1 = 2 ^ j * h) (hmod : 3 ^ j * h % 4 = 3) :
    MeetsSmaller (1239719 + 2 ^ 25 * t) := by
  obtain ⟨hmeet, hpos, hlt⟩ := merge_variable_run t j h hx hmod
  obtain ⟨i1, hi1⟩ := exists_collatzIterate_eq_shortcutIterate (25 + j + 2) (1239719 + 2 ^ 25 * t)
  obtain ⟨i2, hi2⟩ := exists_collatzIterate_eq_shortcutIterate (23 + j + 2) (929791 + 3 * 2 ^ 23 * t)
  exact ⟨_, i1, i2, hpos, hlt, hi1.trans (hmeet.trans hi2.symm)⟩

/-- The task's exact form, with `x = T^25 n`, `h` odd and positive. -/
theorem meetsSmaller_of_run (t j h : ℕ)
    (hx : shortcutStep^[25] (1239719 + 2 ^ 25 * t) + 1 = 2 ^ j * h)
    (_hodd : ¬Even h) (_hpos : 0 < h) (hmod : 3 ^ j * h % 4 = 3) :
    MeetsSmaller (1239719 + 2 ^ 25 * t) := by
  rw [target_clock25] at hx
  exact meetsSmaller_variable_run t j h hx hmod

/-- Base test for j = 2, exactly as stated in the task. -/
theorem tenIsolatedEvenMerger (t : ℕ) : MeetsSmaller (437447335 + 2^29*t) :=
  meetsSmaller_of_affine_shortcut_merger 29 27 1 3 437447335 328085503 (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) t

end TenHalvingMerger

#print axioms TenHalvingMerger.commonRun
#print axioms TenHalvingMerger.merge_variable_run
#print axioms TenHalvingMerger.meetsSmaller_variable_run
#print axioms TenHalvingMerger.meetsSmaller_of_run
#print axioms TenHalvingMerger.tenIsolatedEvenMerger

end CollatzConjecture
