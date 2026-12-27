import Collatz.Community.Ledger.PowerWindowPeriodTwoAllowed

/-!
# Power window: the two base levels 85 and 86 are exact 3-adic rescaling comparisons

For `d j t = 7570 + 9 · 2^j (2t+1)`, `PowerWindowPeriodTwoAllowed.comparison_ge_85` reduces the
comparisons at every level `j ≥ 85` to levels 85 and 86. Both base orbits reach the cycle
(`7570` and `68129 = 9·7570 − 1` are at `2` after 85 shortcut steps, with 46 and 40 odd steps).
So the base levels are equivalent to the following statements, for every odd `u`:

* level 85: `P (2 + 3^48 u) ↔ P (2 + 3^44 u)`;
* level 86: `P (1 + 3^48 u) ↔ P (1 + 3^44 u)`.

`all_levels_ge_85_iff` states this as an iff for every shortcut-invariant `P`. Both statements
quantify over all odd `u`, so no finite check closes levels 85 and 86. They are genuine
comparisons of two affine families (`y = 81 x − 160` and `y = 81 x − 80`).
-/

namespace CollatzConjecture
namespace PowerWindowBaseRescaling

open Function PowerWindowPeriodTwoLift

set_option maxRecDepth 10000 in
theorem iterate86_7570 : shortcutStep^[86] 7570 = 1 := by decide
set_option maxRecDepth 10000 in
theorem oddCount86_7570 : shortcutOddCount 86 7570 = 46 := by decide
set_option maxRecDepth 10000 in
theorem iterate86_68129 : shortcutStep^[86] 68129 = 1 := by decide
set_option maxRecDepth 10000 in
theorem oddCount86_68129 : shortcutOddCount 86 68129 = 40 := by decide

/-- Level 85 of the power window is the rescaling comparison `2 + 3^48 u` against `2 + 3^44 u`. -/
theorem level85_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    PowerWindowPeriodTwoAllowed.Comparison P (d 85 t) ↔
      (P (2 + 3 ^ 48 * (2 * t + 1)) ↔ P (2 + 3 ^ 44 * (2 * t + 1))) := by
  have e1 : shortcutStep^[85] (d 85 t) = 2 + 3 ^ 48 * (2 * t + 1) := by
    rw [d_eq, shortcutIterate_add_two_pow_mul, iterate85_7570, oddCount85_7570]
    ring
  have e2 : shortcutStep^[85] (9 * d 85 t - 1) = 2 + 3 ^ 44 * (2 * t + 1) := by
    rw [nine_d_sub_one_eq, shortcutIterate_add_two_pow_mul, iterate85_68129, oddCount85_68129]
    ring
  have h1 := invariantLabel_iterate hP 85 (d 85 t)
  have h2 := invariantLabel_iterate hP 85 (9 * d 85 t - 1)
  rw [e1] at h1
  rw [e2] at h2
  exact iff_congr h1 h2

/-- Level 86 of the power window is the rescaling comparison `1 + 3^48 u` against `1 + 3^44 u`. -/
theorem level86_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    PowerWindowPeriodTwoAllowed.Comparison P (d 86 t) ↔
      (P (1 + 3 ^ 48 * (2 * t + 1)) ↔ P (1 + 3 ^ 44 * (2 * t + 1))) := by
  have e1 : shortcutStep^[86] (d 86 t) = 1 + 3 ^ 48 * (2 * t + 1) := by
    rw [d_eq, shortcutIterate_add_two_pow_mul, iterate86_7570, oddCount86_7570]
    ring
  have e2 : shortcutStep^[86] (9 * d 86 t - 1) = 1 + 3 ^ 44 * (2 * t + 1) := by
    rw [nine_d_sub_one_eq, shortcutIterate_add_two_pow_mul, iterate86_68129, oddCount86_68129]
    ring
  have h1 := invariantLabel_iterate hP 86 (d 86 t)
  have h2 := invariantLabel_iterate hP 86 (9 * d 86 t - 1)
  rw [e1] at h1
  rw [e2] at h2
  exact iff_congr h1 h2

/-- **Every power-window level `j ≥ 85` holds iff the two base rescaling comparisons hold for all
odd `u`.** -/
theorem all_levels_ge_85_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ j, 85 ≤ j → ∀ t, PowerWindowPeriodTwoAllowed.Comparison P (d j t)) ↔
      ∀ u, Odd u → ((P (2 + 3 ^ 48 * u) ↔ P (2 + 3 ^ 44 * u)) ∧
        (P (1 + 3 ^ 48 * u) ↔ P (1 + 3 ^ 44 * u))) := by
  constructor
  · rintro h u ⟨t, rfl⟩
    exact ⟨(level85_iff hP t).mp (h 85 le_rfl t), (level86_iff hP t).mp (h 86 (by norm_num) t)⟩
  · intro h j hj t
    have hodd : ∀ t : ℕ, Odd (2 * t + 1) := fun t => ⟨t, rfl⟩
    exact PowerWindowPeriodTwoAllowed.comparison_ge_85 hP
      (fun t => (level85_iff hP t).mpr (h _ (hodd t)).1)
      (fun t => (level86_iff hP t).mpr (h _ (hodd t)).2) hj t

end PowerWindowBaseRescaling
end CollatzConjecture
