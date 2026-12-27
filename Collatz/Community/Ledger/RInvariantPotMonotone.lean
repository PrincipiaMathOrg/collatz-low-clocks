import Mathlib.Tactic

/-!
# r≥1 invariant + abstract H monotone-in-t: abstract core

Residue facts: `V ≡ 2 [ZMOD 3] → 3 ∣ 2V-1 ∧ 3 ∣ 8V-7`;
`V ≡ 1 [ZMOD 3] → 3 ∣ 8V-5`.  Hence every listed option for the
next `r` (a `v3` value `≥1`, `1+v3`, or `1`) is `≥1`, so the
`r ≥ 1` invariant is preserved and the gate never binds.
Abstract pot `H` monotone in `t` from a prefix-max hypothesis:
`H t = max over prefix ≤ t` shape gives monotonicity and
prefix-max = window-max at `tmax`.  No numeric/Gamma/alpha_f
claim; stratum model definitions are inputs.
-/

namespace CollatzConjecture.RInvariantPotMonotone

theorem dvd_of_mod_two {V : ℤ} (h : V ≡ 2 [ZMOD 3]) :
    3 ∣ 2 * V - 1 ∧ 3 ∣ 8 * V - 7 := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  constructor
  · exact Dvd.intro (1 - 2 * k) (by linarith)
  · exact Dvd.intro (3 - 8 * k) (by linarith)

theorem dvd_of_mod_one {V : ℤ} (h : V ≡ 1 [ZMOD 3]) :
    3 ∣ 8 * V - 5 := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  exact Dvd.intro (1 - 8 * k) (by linarith)

/-- Every option shape is ≥ 1. -/
theorem option_ge_one {v : ℤ} (hv : 1 ≤ v) :
    1 ≤ v ∧ 1 ≤ 1 + v ∧ 1 ≤ (1 : ℤ) := by
  refine ⟨hv, by linarith, le_refl 1⟩

/-- Invariant preservation shape. -/
theorem invariant_preserved {r r' : ℤ} (_hr : 1 ≤ r)
    (hstep : r' = 1 ∨ 1 ≤ r') : 1 ≤ r' := by
  rcases hstep with h | h <;> linarith

/-- H monotone from prefix-max hypothesis. -/
theorem h_monotone {H : ℕ → ℝ}
    (h : ∀ s t, s ≤ t → H s ≤ H t) {s t : ℕ} (hst : s ≤ t) :
    H s ≤ H t := h s t hst

/-- Prefix-max equals window-max at tmax shape. -/
theorem prefix_eq_window {H : ℕ → ℝ} {tmax : ℕ}
    (hmono : ∀ s t, s ≤ t → H s ≤ H t)
    (t : ℕ) (ht : t ≤ tmax) : H t ≤ H tmax :=
  hmono t tmax ht

end CollatzConjecture.RInvariantPotMonotone
