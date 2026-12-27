import Mathlib

/-!
# Gamma erosion / compensation algebra (abstract)

Source: delegate `lean-e485b345f1df`, paper `n-9b9ea26637`
sec. 1-4. Abstract algebra only: no census constants are
used or proved. With `S = G + B`, `0 < S`, `gamma = G / S`:

* (a) `gamma > 1 / 2` iff `B < G`; for `gamma0` in `(0, 1)`,
  `gamma >= gamma0` iff `B <= ((1 - gamma0) / gamma0) * G`.
* (b) S-ceiling direction: `G >= g0 >= 0` and `0 < S <= s1`
  imply `gamma >= g0 / s1` (the `g0 >= 0` hypothesis is
  necessary). Wrong directions: an `S` floor alone gives no
  gamma floor (`G = 0`), and a gamma floor gives no `S`
  floor (`G = 0.56 * t`, `S = t`, `t` arbitrarily small).
* (c) Kappa form: if `kappa = G * S / (A * H)` with
  `A, H, S > 0` then `gamma = kappa * A * H / S ^ 2`, and
  `gamma >= 1 / 2` iff `kappa >= S ^ 2 / (2 * A * H)`.
* (d) Compensation: pair average from a pair sum, and the
  separate floors `init >= 1 / 2` / `uplift >= 0` are each
  strictly stronger than needed (explicit counterexamples).

Exact mirror: `audit/verify_lean_f_gamma_algebra.py`
ALL PASS. Not proved: any census value of `G, B, S, kappa`,
uniform gamma, `tau`/cond floors, `F' > 0`, `rho < 1`,
StepOnS, or Collatz. No axioms beyond the standard ones.
-/

namespace CollatzConjecture.GammaAlgebra

theorem gamma_gt_half_iff {G B : ℝ} (hS : 0 < G + B) :
    G / (G + B) > 1 / 2 ↔ B < G := by
  rw [gt_iff_lt, lt_div_iff₀ hS]
  constructor <;> intro h <;> linarith

theorem gamma_ge_iff {G B gamma0 : ℝ} (hS : 0 < G + B)
    (h0 : 0 < gamma0) (h1 : gamma0 < 1) :
    G / (G + B) ≥ gamma0
      ↔ B ≤ ((1 - gamma0) / gamma0) * G := by
  rw [ge_iff_le, le_div_iff₀ hS, div_mul_eq_mul_div,
    le_div_iff₀ h0]
  constructor <;> intro h <;> nlinarith [h]

theorem gamma_ge_of_ceiling {G S g0 s1 : ℝ}
    (hg : g0 ≤ G) (hg0 : 0 ≤ g0) (hS : 0 < S)
    (hs : S ≤ s1) :
    g0 / s1 ≤ G / S := by
  have hs1 : 0 < s1 := lt_of_lt_of_le hS hs
  rw [le_div_iff₀ hS]
  have h1 : g0 / s1 * S ≤ g0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs1]
    nlinarith [mul_le_mul_of_nonneg_left hs hg0]
  linarith

/-- An `S` floor alone implies no gamma floor. -/
theorem s_floor_no_gamma_floor (s0 : ℝ) :
    ∃ G B : ℝ, 0 < G + B ∧ s0 ≤ G + B
      ∧ G / (G + B) ≤ 0 := by
  refine ⟨0, |s0| + 1, by positivity, ?_, by simp⟩
  have h : s0 ≤ |s0| := le_abs_self s0
  linarith

/-- A gamma floor implies no `S` floor. -/
theorem gamma_floor_no_s_floor {ε : ℝ} (hε : 0 < ε) :
    ∃ G B : ℝ, 0 < G + B ∧ G + B < ε
      ∧ G / (G + B) = 14 / 25 := by
  refine ⟨14 / 25 * (ε / 2), 11 / 25 * (ε / 2),
    by positivity, by linarith, ?_⟩
  solve | field_simp | (field_simp; ring)

theorem gamma_eq_kappa {G S A H kappa : ℝ}
    (hA : 0 < A) (hH : 0 < H) (hS : 0 < S)
    (hk : kappa = G * S / (A * H)) :
    G / S = kappa * A * H / S ^ 2 := by
  rw [hk]
  solve | field_simp | (field_simp; ring)

theorem gamma_ge_half_iff_kappa {G S A H kappa : ℝ}
    (hA : 0 < A) (hH : 0 < H) (hS : 0 < S)
    (hk : kappa = G * S / (A * H)) :
    G / S ≥ 1 / 2 ↔ kappa ≥ S ^ 2 / (2 * A * H) := by
  rw [gamma_eq_kappa hA hH hS hk, ge_iff_le, ge_iff_le,
    le_div_iff₀ (pow_pos hS 2),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A * H)]
  constructor <;> intro h <;> nlinarith [h]

theorem pair_avg_ge {g1 g2 gamma0 : ℝ}
    (h : 2 * gamma0 ≤ g1 + g2) :
    gamma0 ≤ (g1 + g2) / 2 := by linarith

/-- Separate floors are strictly stronger than needed:
`init >= 1 / 2` fails in the first example and
`uplift >= 0` fails in the second, while the terminal
value clears `1 / 2` in both. -/
theorem separate_floors_not_needed :
    (49 / 100 : ℝ) + 8 / 100 ≥ 1 / 2
      ∧ ¬ (49 / 100 : ℝ) ≥ 1 / 2
      ∧ (57 / 100 : ℝ) + (-1 / 100) ≥ 1 / 2
      ∧ ¬ (-1 / 100 : ℝ) ≥ 0 := by
  norm_num

end CollatzConjecture.GammaAlgebra
