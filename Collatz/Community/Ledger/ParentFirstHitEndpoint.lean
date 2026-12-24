import Mathlib

/-!
[lean-b] ParentFirstHit endpoint + strict Mersenne clock companion
(lean-6268f5019d07), companion to landed
ParentFirstHitMersenneClock 35acd361adb843c8a49b46eaa3b74b9d
(lean-ba47496e22ae, note n-e75e101a6d).  Self-contained abstract
forms with explicit hypotheses: the orbit formula and the clock
inequality are hypotheses here, proved in the landed file.
Arithmetic only, no Q(B)/StepOnS claim.
-/

namespace CollatzConjecture.ParentFirstHitEndpoint

/-- Residues of the parent class `c = 10 mod 144`. -/
theorem parent_residues {c : ℕ} (hc : c % 144 = 10) :
    c % 8 = 2 ∧ c % 3 = 1 ∧ c % 18 = 10 ∧ 0 < c := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Orbit endpoint: the landed orbit formula at `j = s` gives
`f^[s] r = c` (apply with `f = T`). -/
theorem orbit_endpoint {f : ℕ → ℕ} {c r s : ℕ} (hs : 1 ≤ s)
    (horbit : ∀ j : ℕ, 1 ≤ j → j ≤ s → f^[j] r = c * 2 ^ (s - j)) :
    f^[s] r = c := by
  have h := horbit s hs le_rfl
  simpa using h

/-- Orbit values are strictly decreasing along `1 ≤ j < s`:
`f^[j+1] r < f^[j] r` when `c > 0`. -/
theorem orbit_strict_decr {f : ℕ → ℕ} {c r s : ℕ} (hc : 0 < c)
    (horbit : ∀ j : ℕ, 1 ≤ j → j ≤ s → f^[j] r = c * 2 ^ (s - j))
    {j : ℕ} (hj1 : 1 ≤ j) (hjs : j < s) :
    f^[j + 1] r < f^[j] r := by
  rw [horbit (j + 1) (by omega) (by omega), horbit j hj1 (by omega)]
  obtain ⟨d, hd⟩ : ∃ d, s - j = d + 1 := ⟨s - j - 1, by omega⟩
  rw [hd, pow_succ, show s - (j + 1) = d by omega]
  have hpos : 0 < c * 2 ^ d := by positivity
  nlinarith [hpos]

/-- The first-hit parent value: `3r + 1 = c * 2^s` and
`r < c * 2^s`, for `r = (c * 2^s - 1) / 3`. -/
theorem parent_value {c s : ℕ} (hc : c % 144 = 10) (hs : 1 ≤ s)
    (h54 : (c * 2 ^ s) % 54 = 4) :
    3 * ((c * 2 ^ s - 1) / 3) + 1 = c * 2 ^ s ∧
      (c * 2 ^ s - 1) / 3 < c * 2 ^ s := by
  have hcpos : 0 < c := by omega
  have hpos : 0 < c * 2 ^ s := by positivity
  constructor <;> omega

/-- Strict Mersenne clock from the landed non-strict form:
`2^q * (8 * 2^m - 6) ≤ 3^m - 1` implies `< 3^m`. -/
theorem strict_clock {m q : ℕ}
    (h : 2 ^ q * (8 * 2 ^ m - 6) ≤ 3 ^ m - 1) :
    2 ^ q * (8 * 2 ^ m - 6) < 3 ^ m := by
  have hpos : 0 < 3 ^ m := by positivity
  omega

/-- Clock exponent range: `m ≥ 6` gives `3 ≤ 7 * m / 12`, so the
landed exponent `7 * m / 12 - 3` is a genuine subtraction. -/
theorem clock_exponent_ge {m : ℕ} (hm : 6 ≤ m) : 3 ≤ 7 * m / 12 := by
  omega

/-- Consumer form `m = 6t + 1`, `t ≥ 2` satisfies `m ≥ 6`. -/
theorem consumer_m_ge {t : ℕ} (ht : 2 ≤ t) : 6 ≤ 6 * t + 1 := by
  omega

end CollatzConjecture.ParentFirstHitEndpoint
