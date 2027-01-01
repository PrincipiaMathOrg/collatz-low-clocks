import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Residue-class measure is neither sufficient nor necessary for clock descent

Exact versions, for every depth `b`, of the claims in note n-6d1efed2a8
(part lean-fde10c1df16a). `shortcutStep n = n/2` (even `n`), `(3n+1)/2` (odd `n`).

* `count_class` : in `[0, 2^b N)` every residue class mod `2^b` has exactly `N` members,
  so its natural density is exactly `2^-b`.
* `density_lt_iff` : `2^-b < 10^-6 ↔ 20 ≤ b` (the measure cutoff `b = 20`).
* `minus_one_clock` : `S^[b] (2^b a - 1) = 3^b a - 1` (every step odd), and
  `minus_one_grows` : this endpoint is above the start for `a, b ≥ 1`. So the class
  `-1 mod 2^b` never descends within its own clock, however small its measure
  (`b = 20`: `minus_one_twenty`).
* `zero_clock` : `S^[b] (2^b m) = m` (every step even), and `zero_descends`: for `m ≥ 1`, `b ≥ 1`
  the class `0 mod 2^b` descends strictly, however large its measure (`b = 18`, density
  `2^-18 > 10^-6`: `zero_eighteen`).
-/

namespace CollatzConjecture.ResidueClockDensityExact

/-- Exact count: `[0, 2^b N)` holds exactly `N` numbers `≡ v [MOD 2^b]`. -/
theorem count_class (b N v : ℕ) :
    Nat.count (· ≡ v [MOD 2^b]) (2^b * N) = N := by
  have hr : 0 < 2^b := by positivity
  rw [Nat.count_modEq_card _ hr]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hr]

/-- The same as a density: the proportion is exactly `1/2^b` at every scale `2^b N`. -/
theorem density_class (b N v : ℕ) (hN : 0 < N) :
    (Nat.count (· ≡ v [MOD 2^b]) (2^b * N) : ℚ) / (2^b * N : ℕ) = 1 / 2^b := by
  rw [count_class]
  have : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

/-- The measure cutoff: `2^-b < 10^-6` exactly when `b ≥ 20`. -/
theorem density_lt_iff (b : ℕ) : (1 : ℚ) / 2^b < 1 / 10^6 ↔ 20 ≤ b := by
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hb
    have : (2:ℚ)^b ≤ 2^19 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (2:ℚ)^19 = 524288 by norm_num]
  · intro h
    have : (2:ℚ)^20 ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
    linarith [show (2:ℚ)^20 = 1048576 by norm_num]

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3*n+1)/2 := by
  have : ¬ Even n := by rw [Nat.not_even_iff]; exact h
  simp [shortcutStep, this]

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n/2 := by
  have : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, this]

/-- One odd step on `2^(b+1) a - 1` gives `2^b (3a) - 1`. -/
theorem minus_one_step (b a : ℕ) (ha : 0 < a) :
    shortcutStep (2^(b+1)*a - 1) = 2^b*(3*a) - 1 := by
  have hp : 0 < 2^b := by positivity
  have e : 2^(b+1)*a = 2*(2^b*a) := by ring
  have hpa : 0 < 2^b*a := Nat.mul_pos hp ha
  rw [step_odd (by rw [e]; omega), e]
  rw [show 2^b*(3*a) = 3*(2^b*a) by ring]
  generalize 2^b*a = N at hpa ⊢
  omega

/-- The class `-1 mod 2^b` runs `b` odd steps: `S^[b] (2^b a - 1) = 3^b a - 1`. -/
theorem minus_one_clock (b a : ℕ) (ha : 0 < a) :
    shortcutStep^[b] (2^b*a - 1) = 3^b*a - 1 := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, minus_one_step b a ha, ih (3*a) (by omega)]
    ring_nf

theorem minus_one_grows {b a : ℕ} (hb : 1 ≤ b) (ha : 0 < a) :
    2^b*a - 1 < shortcutStep^[b] (2^b*a - 1) := by
  rw [minus_one_clock b a ha]
  have h1 : 2^b < 3^b := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h2 : 2^b*a < 3^b*a := Nat.mul_lt_mul_of_pos_right h1 ha
  have h3 : 0 < 2^b*a := Nat.mul_pos (by positivity) ha
  omega

/-- The class `0 mod 2^b` runs `b` even steps: `S^[b] (2^b m) = m`. -/
theorem zero_clock (b m : ℕ) : shortcutStep^[b] (2^b*m) = m := by
  induction b generalizing m with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    have e : 2^(b+1)*m = 2*(2^b*m) := by ring
    rw [e, step_even (by omega), show 2*(2^b*m)/2 = 2^b*m by omega, ih]

theorem zero_descends {b m : ℕ} (hb : 1 ≤ b) (hm : 0 < m) :
    shortcutStep^[b] (2^b*m) < 2^b*m := by
  rw [zero_clock]
  have : 2 ≤ 2^b := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb
  nlinarith

/-- Anti-cash at the cutoff: density `2^-20 < 10^-6`, yet `S^[20]` raises every member. -/
theorem minus_one_twenty (a : ℕ) (ha : 0 < a) :
    (1 : ℚ) / 2^20 < 1 / 10^6 ∧
    shortcutStep^[20] (2^20*a - 1) = 3^20*a - 1 ∧
    2^20*a - 1 < shortcutStep^[20] (2^20*a - 1) :=
  ⟨(density_lt_iff 20).2 le_rfl, minus_one_clock 20 a ha, minus_one_grows (by norm_num) ha⟩

/-- Measure is not necessary: density `2^-18 ≥ 10^-6`, yet `S^[18]` divides every member by
`2^18`. -/
theorem zero_eighteen (m : ℕ) (hm : 0 < m) :
    ¬ (1 : ℚ) / 2^18 < 1 / 10^6 ∧
    shortcutStep^[18] (2^18*m) = m ∧
    shortcutStep^[18] (2^18*m) < 2^18*m :=
  ⟨fun h => by have := (density_lt_iff 18).1 h; omega,
    zero_clock 18 m, zero_descends (by norm_num) hm⟩

end CollatzConjecture.ResidueClockDensityExact
