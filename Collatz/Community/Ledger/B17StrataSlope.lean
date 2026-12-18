import Mathlib
import Collatz.Community.Ledger.B17StrataAffine
import Collatz.Community.Ledger.B17StrataTable
import Collatz.Community.Ledger.B17StrataAffineT

/-! B17 58-strata slope identity + uniform ratio (delegate
lean-0fa526f775e4). PREP (lean-h): submit only after
B17StrataAffineT.lean lands.

Slope arithmetic: denominator slope per unit `t`
(`r = 230 + 256*low + 65536*t`) is
`9663676416 * 65536 = 2^46 * 3^2`. Numerator slope is
`C * 2^(27-j+F) * 3^(7+o-d)` (forward slope
`2^(27-j)*3^(7+o)`, backward word divides by `3^d` and
multiplies by `2^F`). Hence slope ratio equals the table limit
`L = C * 3^(5+o-d) / 2^(19+j-F) < 4`, and the candidate ratio
is `< 4` uniformly in `t >= 0`.

Guards: connecting the abstract numerator/denominator affine
forms to `arm_category`/`arm_best`/`c1` remains explicit;
58-strata `c1 <= 3` is not proved by this file alone. -/

namespace B17StrataSlope

open B17StrataTable

/-- Extra finite check: every row has `d <= 5 + o`
(so `3^(7+o-d) = 9 * 3^(5+o-d)` without Nat truncation). -/
theorem rows_d_le : rows.all
    (fun r => decide (r.2.2.2.1.length ≤ 5 + r.2.2.1)) = true := by
  decide

theorem row_d_le {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) : r.2.2.2.1.length ≤ 5 + r.2.2.1 := by
  have h := List.all_eq_true.mp rows_d_le r hr
  simpa using h

/-- Denominator slope factorization. -/
theorem denom_slope_eq : 9663676416 * 65536 = 2 ^ 46 * 3 ^ 2 := by
  norm_num

/-- Slope cross-multiplication identity (Nat form). -/
theorem slope_cross {j o d F : Nat}
    (hj : j ≤ 27) (hF : F ≤ 19 + j) (hd : d ≤ 5 + o) :
    393218 * 2 ^ (27 - j + F) * 3 ^ (7 + o - d) * 2 ^ (19 + j - F)
      = 393218 * 3 ^ (5 + o - d) * (9663676416 * 65536) := by
  have h2 : 27 - j + F + (19 + j - F) = 46 := by omega
  have h3 : 7 + o - d = (5 + o - d) + 2 := by omega
  have hpow2 : 2 ^ (27 - j + F) * 2 ^ (19 + j - F) = 2 ^ 46 := by
    rw [← pow_add, h2]
  calc 393218 * 2 ^ (27 - j + F) * 3 ^ (7 + o - d)
        * 2 ^ (19 + j - F)
      = 393218 * 3 ^ (5 + o - d) * 3 ^ 2
        * (2 ^ (27 - j + F) * 2 ^ (19 + j - F)) := by
        rw [h3, pow_add]; ring
    _ = 393218 * 3 ^ (5 + o - d) * (9663676416 * 65536) := by
        rw [hpow2, denom_slope_eq]; ring

/-- Uniform-in-`t` candidate ratio `< 4` for a table row,
with explicit numerator/denominator slopes. -/
theorem row_uniform_ratio_lt_four
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    {t : ℝ} (ht : 0 ≤ t) :
    ((393218 * r.2.2.2.2 : Nat)
        + (393218 * 2 ^ (27 - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
            * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * t)
      / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat)
        + (9663676416 * 65536 : Nat) * t) < 4 := by
  have hok := List.all_eq_true.mp all_rows_ok r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hj : r.2.1 ≤ 27 := hok.1.1.1.1
  have hF : (r.2.2.2.1.map (fun f => f + 1)).sum ≤ 19 + r.2.1 :=
    hok.1.1.2
  have hd := row_d_le hr
  have hL : ((393218 * 2 ^ (27 - r.2.1
        + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) : ℝ)
      / ((9663676416 * 65536 : Nat) : ℝ) < 4 := by
    have hcross := slope_cross hj hF hd
    rw [div_lt_iff₀ (by positivity :
      (0 : ℝ) < ((9663676416 * 65536 : Nat) : ℝ))]
    have hlim' : (393218 : ℝ) * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
        < 4 * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
      have h := (B17StrataAssembly.row_endpoints hr).2
      have h' : (393218 : ℝ)
          * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
          < 4 * 2 ^ (19 + r.2.1
              - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
        exact_mod_cast h
      exact h'
    have hcross' : ((393218 * 2 ^ (27 - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) : ℝ)
        * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum)
        = (393218 : ℝ) * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
          * ((9663676416 * 65536 : Nat) : ℝ) := by
      exact_mod_cast hcross
    have hpow : (0 : ℝ) < 2 ^ (19 + r.2.1
        - (r.2.2.2.1.map (fun f => f + 1)).sum) := by positivity
    have hds : (0 : ℝ) < ((9663676416 * 65536 : Nat) : ℝ) := by
      positivity
    have key : ((393218 * 2 ^ (27 - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) : ℝ)
        * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum)
        < (4 * ((9663676416 * 65536 : Nat) : ℝ))
          * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
      rw [hcross']
      have := mul_lt_mul_of_pos_right hlim' hds
      linarith [this]
    exact lt_of_mul_lt_mul_right key (le_of_lt hpow)
  have hfin := B17StrataAssembly.row_ratio_lt_four hr
    (by positivity) ht hL
  simpa using hfin

end B17StrataSlope
