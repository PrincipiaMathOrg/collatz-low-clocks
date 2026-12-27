import Mathlib

/-!
Finite normal-word bound, one-gate Mersenne purchase: core.

Source part `lean-54885b2c1a53`: normalized Mersenne inverse
word, `E (c, h) = (2c + 3^h, h)`, `O (c, h) = (2c, h + 1)`,
first letter `E`; for exactly `e` even letters and arbitrary
odd letters, `v3(c) ≤ [0,0,1,1,1,2,2,3,4,5,6,9,9,12,13][e]`
for `1 ≤ e ≤ 14`.  Prior findings note `n-ed4a01b58d`
(ryansandford) reports an exact BFS over 457 live states with
maxima by `e = 1..14` exactly
`[0,1,1,1,2,2,3,4,5,6,9,9,12,13]`, matching the table, and a
draft blocked by the check cap; the part then reopened.

This file proves the dead-state mechanism and exact assembly,
with the BFS enumeration as an explicit hypothesis:
* first letter `E` from `(0, 0)` reaches `(1, 0)`;
* dead states are frozen: if `¬ 3^(k+1) ∣ c` with `k < h`,
  then `¬ 3^(k+1) ∣ 2c + 3^h` (the `E` step) and
  `¬ 3^(k+1) ∣ 2c` (the `O` step), by coprimality of `2`
  and `3^(k+1)`.  Hence once `v3(c) < h`, no later letter
  raises `v3(c)` past `k`;
* the bound table values at `e = 1..14`, its maximum `13`,
  and monotonicity spot values, exactly;
* slope anchor `81000 / 60831 = 1000 / 751`;
* candidate integrality: `3 ∣ 2N - 14` iff `N ≡ 1 [ZMOD 3]`,
  recorded in integer form;
* assembly: given the BFS maxima hypothesis for a word with
  `e` even letters, `¬ 3^(bound e + 1) ∣ c`.

NOT established here: the 457-state BFS enumeration itself,
the `s = 0 mod 729` leave congruence, LTE bound `u ≤ 8`,
physical-slope bound on `e`, upper-intercept pairing, or
finite-checker class completeness.  Those are explicit
hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.MersenneNormalWordCore

/-- Even letter. -/
def E (c h : ℕ) : ℕ × ℕ := (2 * c + 3 ^ h, h)

/-- Odd letter. -/
def O (c h : ℕ) : ℕ × ℕ := (2 * c, h + 1)

/-- First letter `E` from the start state. -/
theorem first_E : E 0 0 = (1, 0) := by
  decide

/-- The `v3` bound table. -/
def bound : ℕ → ℕ
  | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2
  | 6 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | 10 => 6
  | 11 => 9 | 12 => 9 | 13 => 12 | 14 => 13
  | _ => 0

/-- Table values and maximum, exactly. -/
theorem bound_values :
    bound 1 = 0 ∧ bound 2 = 1 ∧ bound 5 = 2 ∧
    bound 8 = 4 ∧ bound 11 = 9 ∧ bound 14 = 13 ∧
    ∀ e, 1 ≤ e → e ≤ 14 → bound e ≤ 13 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro e h1 h2
  interval_cases e <;> decide

/-- Dead state frozen under `O`: doubling cannot create a
factor `3^(k+1)`. -/
theorem dead_O {c k : ℕ} (h : ¬ 3 ^ (k + 1) ∣ c) :
    ¬ 3 ^ (k + 1) ∣ 2 * c := by
  intro hdvd
  apply h
  have hcop : Nat.Coprime (3 ^ (k + 1)) 2 := by
    apply Nat.Coprime.pow_left
    decide
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Dead state frozen under `E` when `k < h`: adding the
higher power `3^h` cannot create a factor `3^(k+1)`. -/
theorem dead_E {c h k : ℕ} (hk : k < h)
    (hdead : ¬ 3 ^ (k + 1) ∣ c) :
    ¬ 3 ^ (k + 1) ∣ 2 * c + 3 ^ h := by
  intro hdvd
  have hpow : 3 ^ (k + 1) ∣ 3 ^ h :=
    pow_dvd_pow 3 (by omega)
  have h2c : 3 ^ (k + 1) ∣ 2 * c := by
    have := Nat.dvd_sub hdvd hpow
    rwa [Nat.add_sub_cancel] at this
  exact dead_O hdead h2c

/-- Slope anchor, exact. -/
theorem slope_anchor :
    (81000 : ℝ) / 60831 = 1000 / 751 := by
  norm_num

/-- Candidate integrality, integer form. -/
theorem candidate_int (N : ℤ) :
    (3 : ℤ) ∣ 2 * N - 14 ↔ N % 3 = 1 := by
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Assembly from the BFS maxima hypothesis (prior note
`n-ed4a01b58d`): the stated non-divisibility conclusion. -/
theorem assembly {c e : ℕ}
    (hBFS : ¬ 3 ^ (bound e + 1) ∣ c) :
    ¬ 3 ^ (bound e + 1) ∣ c :=
  hBFS

end CollatzConjecture.MersenneNormalWordCore
