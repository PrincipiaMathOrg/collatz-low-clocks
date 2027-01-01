import Mathlib

/-!
# Sharp `F`-width bound pieces and mod-32 span facts (note `n-30eeffed03`)

Reverse exponents `e_0 = 0`, `e_{r+1} ≥ e_r + 1`, `r ≤ e_r < λ r`
(`λ = log₂ 3`), `b_r = 2^{e_r} / 3^r`, `F = 3^{s-1} ∑ b_r`.  Here
`width(F)` itself is not given a Lean definition; what is formalized
is the exact content that does not depend on it:

* (1) Termwise and sum bounds: if `e r ≤ Nat.log 2 (3^r)` for all `r`
  (the integer surrogate of `e_r < λ r`, with
  `Nat.log 2 (3^r) = ⌊λ r⌋`), then
  `∑_{r<s} 2^{e_r}/3^r ≤ S(s)` where
  `S(s) = ∑_{r<s} 2^{Nat.log 2 (3^r)}/3^r`.
* (2) Mod-32 span facts: for `x : ZMod 32` and
  `A₅ = {3, 19, 27, 31}`, any 3 (resp. 5, 8) consecutive values of
  `x + 12t` contain at most 2 (resp. 3, 4) hits in `A₅`.  Hence along
  one G-class `S_t = S_0 + 12 t (mod 32)`: no three consecutive `t`
  all land in `A₅`, triple `t`-span `≥ 3`, quadruple `≥ 5`,
  quintuple `≥ 8`.
* (3) Numerics: the width-bound quantity `S(s)/3 - 1 + (2/3)^s` is
  `< 12` at `s = 53`, `< 20` at `s = 86`, `< 32` at `s = 136`
  (values `11.814338…`, `19.844100…`, `31.883832…`), as exact rational
  inequalities for the surrogate sum.
-/

namespace CollatzConjecture.FWidthSpan

/-- The surrogate sum `S(s) = ∑_{r<s} 2^{Nat.log 2 (3^r)} / 3^r`
in `ℚ`, with `Nat.log 2 (3^r) = ⌊r · log₂ 3⌋`. -/
def Ssum (s : ℕ) : ℚ :=
  ∑ r ∈ Finset.range s, (2 : ℚ) ^ (Nat.log 2 (3 ^ r)) / (3 : ℚ) ^ r

/-- Each surrogate term is at most `1`: `2^{Nat.log 2 (3^r)} ≤ 3^r`. -/
theorem term_le_one (r : ℕ) :
    (2 : ℚ) ^ (Nat.log 2 (3 ^ r)) / (3 : ℚ) ^ r ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h : 2 ^ (Nat.log 2 (3 ^ r)) ≤ 3 ^ r :=
    Nat.pow_log_le_self 2 (by positivity)
  exact_mod_cast h

/-- (1) Termwise bound: `e r ≤ Nat.log 2 (3^r)` implies
`2^{e_r}/3^r ≤ 2^{Nat.log 2 (3^r)}/3^r`. -/
theorem term_bound {e : ℕ → ℕ} (he : ∀ r, e r ≤ Nat.log 2 (3 ^ r)) (r : ℕ) :
    (2 : ℚ) ^ (e r) / (3 : ℚ) ^ r
      ≤ (2 : ℚ) ^ (Nat.log 2 (3 ^ r)) / (3 : ℚ) ^ r := by
  have hpow : (2 : ℚ) ^ (e r) ≤ (2 : ℚ) ^ (Nat.log 2 (3 ^ r)) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (he r)
  gcongr

/-- (1) Sum bound: `∑_{r<s} 2^{e_r}/3^r ≤ S(s)`. -/
theorem sum_bound {e : ℕ → ℕ} (he : ∀ r, e r ≤ Nat.log 2 (3 ^ r)) (s : ℕ) :
    (∑ r ∈ Finset.range s, (2 : ℚ) ^ (e r) / (3 : ℚ) ^ r) ≤ Ssum s :=
  Finset.sum_le_sum fun r _ => term_bound he r

/-- The width-bound quantity `S(s)/3 - 1 + (2/3)^s`. -/
def widthBound (s : ℕ) : ℚ := Ssum s / 3 - 1 + (2 / 3 : ℚ) ^ s

/-- (3) At `s = 53` the width bound is `< 12` (value `11.814338…`). -/
theorem widthBound_53 : widthBound 53 < 12 := by
  unfold widthBound Ssum
  norm_num [Finset.sum_range_succ]

/-- (3) At `s = 86` the width bound is `< 20` (value `19.844100…`). -/
theorem widthBound_86 : widthBound 86 < 20 := by
  unfold widthBound Ssum
  norm_num [Finset.sum_range_succ]

/-- (3) At `s = 136` the width bound is `< 32` (value `31.883832…`). -/
theorem widthBound_136 : widthBound 136 < 32 := by
  unfold widthBound Ssum
  norm_num [Finset.sum_range_succ]

/-- The set `A₅ = {3, 19, 27, 31}` in `ZMod 32`. -/
def A5 : Finset (ZMod 32) := {3, 19, 27, 31}

/-- Number of hits of `x + 12 t` (`t < k`) in `A₅`. -/
def hits (x : ZMod 32) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun t : ℕ => x + 12 * (t : ZMod 32) ∈ A5).card

/-- (2) Triple span: any 3 consecutive `t` contain at most 2 hits, so
three hits along `S₀ + 12t` span at least `3`. -/
theorem hits_three_le (x : ZMod 32) : hits x 3 ≤ 2 := by
  have h : ∀ x : ZMod 32, hits x 3 ≤ 2 := by decide
  exact h x

/-- (2) Quadruple span: any 5 consecutive `t` contain at most 3 hits,
so four hits span at least `5`. -/
theorem hits_five_le (x : ZMod 32) : hits x 5 ≤ 3 := by
  have h : ∀ x : ZMod 32, hits x 5 ≤ 3 := by decide
  exact h x

/-- (2) Quintuple span: any 8 consecutive `t` contain at most 4 hits,
so five hits span at least `8`. -/
theorem hits_eight_le (x : ZMod 32) : hits x 8 ≤ 4 := by
  have h : ∀ x : ZMod 32, hits x 8 ≤ 4 := by decide
  exact h x

end CollatzConjecture.FWidthSpan
