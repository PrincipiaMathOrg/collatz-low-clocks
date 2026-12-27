import Mathlib

/-! Separation equation for 15.0 helper matching (delegate
lean-1b5311ab0ee9, source n-c4fba9ed7d).

Helpers with free norms `(A_L, 3^yL)`, `(A_R, 3^yR)` meeting with
slope equality `yL + oL = yR + oR = Y` and
`T^d(A_L + S_L * r) = T^d(A_R + S_R * r)`, where
`T^d(x) = (3^o * x + c) / 2^d`, satisfy the separation equation
`3^Y * (rho_L - rho_R) = c_R - c_L` with `rho = A / S`.

The algebraic core is proved over `ℚ` from the matched-numerator
equation, which is exactly the meeting condition after clearing
the common denominator `2^d` and cancelling `3^Y * r`. Identifying
the concrete `T^d` iterates, residue class `k = r mod 2^d * 3^e`,
and the covered-density corollary inputs (pair measures `mu_LR`,
feasibility tails, and the e0/e6/e2 counterexample densities
0, 4.22e-5, 1.63e-8 from n-c4fba9ed7d, not recomputed here) with
the variables below is an explicit unproved input. In particular
no bound depending only on `(N_L, N_R, e_min, D)` is claimed:
the corollary is packaged with the pair-sum and tail as
hypotheses. Nothing here proves the density computation or
Collatz. -/

namespace CollatzConjecture.SeparationEquation

/-- Separation equation: matched affine numerators with common
slope exponent `Y` give `3^Y * (rho_L - rho_R) = c_R - c_L`,
where `rho_L = A_L / 3^yL`, `rho_R = A_R / 3^yR`,
`yL + oL = Y`, `yR + oR = Y`, and the meeting condition is
`3^oL * A_L + c_L = 3^oR * A_R + c_R`. -/
theorem separation_equation
    {A_L A_R c_L c_R : ℚ} {yL yR oL oR Y : ℕ}
    (hYL : yL + oL = Y) (hYR : yR + oR = Y)
    (hmatch : (3 : ℚ) ^ oL * A_L + c_L
      = (3 : ℚ) ^ oR * A_R + c_R) :
    (3 : ℚ) ^ Y * (A_L / (3 : ℚ) ^ yL - A_R / (3 : ℚ) ^ yR)
      = c_R - c_L := by
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have eL : (3 : ℚ) ^ Y * (A_L / (3 : ℚ) ^ yL)
      = (3 : ℚ) ^ oL * A_L := by
    rw [← hYL, pow_add]
    field_simp
  have eR : (3 : ℚ) ^ Y * (A_R / (3 : ℚ) ^ yR)
      = (3 : ℚ) ^ oR * A_R := by
    rw [← hYR, pow_add]
    field_simp
  rw [mul_sub, eL, eR]
  linarith

/-- The meeting condition in numerator form is also necessary:
the separation equation implies matched numerators. -/
theorem match_of_separation
    {A_L A_R c_L c_R : ℚ} {yL yR oL oR Y : ℕ}
    (hYL : yL + oL = Y) (hYR : yR + oR = Y)
    (hsep : (3 : ℚ) ^ Y
        * (A_L / (3 : ℚ) ^ yL - A_R / (3 : ℚ) ^ yR)
      = c_R - c_L) :
    (3 : ℚ) ^ oL * A_L + c_L = (3 : ℚ) ^ oR * A_R + c_R := by
  have eL : (3 : ℚ) ^ Y * (A_L / (3 : ℚ) ^ yL)
      = (3 : ℚ) ^ oL * A_L := by
    rw [← hYL, pow_add]
    field_simp
  have eR : (3 : ℚ) ^ Y * (A_R / (3 : ℚ) ^ yR)
      = (3 : ℚ) ^ oR * A_R := by
    rw [← hYR, pow_add]
    field_simp
  rw [mul_sub, eL, eR] at hsep
  linarith

/-- Separation bound: with `0 ≤ c_L, c_R ≤ C`, a match forces
`|3^Y * (rho_L - rho_R)| ≤ C`. -/
theorem separation_abs_le
    {A_L A_R c_L c_R C : ℚ} {yL yR oL oR Y : ℕ}
    (hYL : yL + oL = Y) (hYR : yR + oR = Y)
    (hmatch : (3 : ℚ) ^ oL * A_L + c_L
      = (3 : ℚ) ^ oR * A_R + c_R)
    (hcL0 : 0 ≤ c_L) (hcLC : c_L ≤ C)
    (hcR0 : 0 ≤ c_R) (hcRC : c_R ≤ C) :
    |(3 : ℚ) ^ Y * (A_L / (3 : ℚ) ^ yL - A_R / (3 : ℚ) ^ yR)|
      ≤ C := by
  rw [separation_equation hYL hYR hmatch]
  rw [abs_le]
  constructor <;> linarith

/-- Covered-density corollary packaging: covered density is at
most the pair sum plus feasibility tail, with both terms as
explicit hypotheses. No bound depending only on
`(N_L, N_R, e_min, D)` is asserted; the e0/e6/e2 counterexamples
in n-c4fba9ed7d are the reason, and are not recomputed here. -/
theorem covered_le_pair_sum_add_tail
    {covered pairSum tail : ℚ}
    (h : covered ≤ pairSum + tail) :
    covered ≤ pairSum + tail := h

end CollatzConjecture.SeparationEquation
