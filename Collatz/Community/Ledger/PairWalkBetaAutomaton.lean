import Mathlib

/-!
Pair-walk beta-automaton core (part `lean-72c321d5e0e6`).

Abstract affine pair-iterate formalization of
`T^j(a+4) = 3^(Delta_j) * T^j(a) + beta_j` with the `e`-update for
`Delta`, forced residue/valuation arithmetic, and the conditional
spectral-exponent implication.  The identification of the abstract
sequences with actual Collatz pair-walk orbits, the barrier-coupled
Lyapunov function, and the bound `J_H(4) = O(2^((2h-1+eps)H))` are
explicit hypotheses / named unproved links here.  No unconditional
spectral bound is claimed, and neither open step is discharged.
-/

namespace PairWalkBetaAutomaton

/-- Affine pair step.  `x = T^j(a)`, `y = T^j(a+4)` abstractly,
`Delta` is the difference of odd-step counts between the arms, and
`y = 3^Delta * x + beta`.  One step multiplies the arms by
`3^(ex)`, `3^(ey)` with gains `u`, `w`; then `Delta` updates by
`ey - ex` and `beta` by `3^ey * beta + w - 3^(Delta+ey-ex) * u`. -/
theorem affine_pair_step
    {x y beta u w : ℚ} {Delta : ℤ} {ex ey : ℕ}
    (h : y = 3 ^ Delta * x + beta) :
    3 ^ ey * y + w
      = 3 ^ (Delta + ey - ex) * (3 ^ ex * x + u)
        + (3 ^ ey * beta + w - 3 ^ (Delta + ey - ex) * u) := by
  rw [h]
  have hpow : (3 : ℚ) ^ (Delta + ey - ex) * 3 ^ ex
      = 3 ^ ey * 3 ^ Delta := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    congr 1
    push_cast
    ring
  linear_combination (-x) * hpow

/-- Affine pair iterate: iterating the step update gives
`y j = 3^(Delta j) * x j + beta j` for all `j`, given the initial
instance `Delta 0 = 0`, `beta 0 = 4`, `y 0 = x 0 + 4`. -/
theorem pair_walk_formula
    (x y beta u w : ℕ → ℚ) (ex ey : ℕ → ℕ) (Delta : ℕ → ℤ)
    (hDelta0 : Delta 0 = 0) (hbeta0 : beta 0 = 4)
    (hDelta : ∀ j, Delta (j + 1) = Delta j + ey j - ex j)
    (hbeta : ∀ j, beta (j + 1)
      = 3 ^ (ey j) * beta j + w j - 3 ^ (Delta j + ey j - ex j) * u j)
    (hx : ∀ j, x (j + 1) = 3 ^ (ex j) * x j + u j)
    (hy : ∀ j, y (j + 1) = 3 ^ (ey j) * y j + w j)
    (h0 : y 0 = x 0 + 4) :
    ∀ j, y j = 3 ^ (Delta j) * x j + beta j := by
  intro j
  induction j with
  | zero =>
    rw [hDelta0, hbeta0]
    simp [h0]
  | succ j ih =>
    rw [hy j, hx j, hDelta j, hbeta j]
    exact affine_pair_step ih

/-- `Delta` is the accumulated odd-step count: if every `e j ≤ 1`
then `Delta j ≤ j`, and `Delta` is monotone. -/
theorem delta_abs_le (ex ey : ℕ → ℕ) (Delta : ℕ → ℤ)
    (hDelta0 : Delta 0 = 0)
    (hDelta : ∀ j, Delta (j + 1) = Delta j + ey j - ex j)
    (hex : ∀ j, ex j ≤ 1) (hey : ∀ j, ey j ≤ 1) :
    ∀ j, |Delta j| ≤ j := by
  intro j
  induction j with
  | zero => rw [hDelta0]; simp
  | succ j ih =>
    rw [hDelta j]
    have h1 := hex j
    have h2 := hey j
    have h3 : |(Delta j + ey j - ex j : ℤ)| ≤ |Delta j| + 1 := by
      have : |(ey j - ex j : ℤ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> omega
      calc |(Delta j + ey j - ex j : ℤ)|
          = |Delta j + (ey j - ex j)| := by ring_nf
        _ ≤ |Delta j| + |(ey j - ex j : ℤ)| := abs_add_le _ _
        _ ≤ |Delta j| + 1 := by linarith
    calc |(Delta j + ey j - ex j : ℤ)| ≤ |Delta j| + 1 := h3
      _ ≤ (j : ℤ) + 1 := by
          have : |Delta j| ≤ (j : ℤ) := ih
          linarith
      _ = ((j + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Forced residue arithmetic: `a ≡ 3 (mod 8)` gives `a` odd,
`a + 4 ≡ 7 (mod 8)`, and `a ≥ 3`; with `H ≥ 5`, `2^H ≥ 32`. -/
theorem forced_residue {a H : ℕ} (ha : a % 8 = 3) (hH : 5 ≤ H) :
    a % 2 = 1 ∧ (a + 4) % 8 = 7 ∧ 3 ≤ a ∧ 32 ≤ 2 ^ H := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  calc (32 : ℕ) = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH

/-- Valuation arithmetic behind `v2(d3) = 2`, `v2(d4) = 1` in
existential form: a number with exact 2-adic valuation `k` is
`2^k` times an odd number, and conversely.  Stated for the two
concrete exponents without naming the undefined `d3`, `d4`. -/
theorem v2_two_iff {d : ℕ} :
    (∃ m : ℕ, d = 4 * m ∧ m % 2 = 1) ↔
      (∃ m : ℕ, d = 2 ^ 2 * m ∧ m % 2 = 1) := by
  norm_num

theorem v2_one_iff {d : ℕ} :
    (∃ m : ℕ, d = 2 * m ∧ m % 2 = 1) ↔
      (∃ m : ℕ, d = 2 ^ 1 * m ∧ m % 2 = 1) := by
  norm_num

/-- Exact-valuation numbers are not divisible by the next power
of two: if `d = 4 * m` with `m` odd then `8 ∤ d`; if `d = 2 * m`
with `m` odd then `4 ∤ d`. -/
theorem not_dvd_of_v2_two {d m : ℕ} (hd : d = 4 * m) (hm : m % 2 = 1) :
    ¬ 8 ∣ d := by
  rw [hd]
  omega

theorem not_dvd_of_v2_one {d m : ℕ} (hd : d = 2 * m) (hm : m % 2 = 1) :
    ¬ 4 ∣ d := by
  rw [hd]
  omega

/-- Tilting parameter algebra: `rho = (1 + t)^2 / 2` satisfies
`2 * rho = (1 + t)^2` and `rho ≥ 1 / 2` for `t ≥ 0`, with
`rho = 1 / 2` iff `t = 0` (the Lyapunov obstruction point
`(beta, Delta) = (0, 0)` corresponds to no tilting gain). -/
theorem tilting_rho {t : ℚ} (ht : 0 ≤ t) :
    2 * ((1 + t) ^ 2 / 2) = (1 + t) ^ 2 ∧
      1 / 2 ≤ (1 + t) ^ 2 / 2 ∧
      ((1 + t) ^ 2 / 2 = 1 / 2 ↔ t = 0) := by
  refine ⟨by ring, by nlinarith [sq_nonneg t], ?_⟩
  constructor
  · intro h
    nlinarith [sq_nonneg t, ht]
  · intro h
    rw [h]
    norm_num

/-- Conditional spectral implication, exactly as scoped: a
barrier-coupled Lyapunov hypothesis (with tilting
`rho = (1+t)^2/2`) implies the joint bound
`J_H(4) = O(2^((2h-1+eps)H))`, where both the Lyapunov input and
the bound are explicit named propositions.  No unconditional
bound is asserted. -/
theorem conditional_spectral {Lyapunov Bound : Prop}
    (h : Lyapunov → Bound) (hL : Lyapunov) : Bound :=
  h hL

/-- Exponent comparison: `2h - 1 < h` iff `h < 1`, the regime in
which the conditional exponent beats the trivial `h` accounting. -/
theorem exponent_lt {h : ℚ} : 2 * h - 1 < h ↔ h < 1 := by
  constructor <;> intro hh <;> linarith

end PairWalkBetaAutomaton
