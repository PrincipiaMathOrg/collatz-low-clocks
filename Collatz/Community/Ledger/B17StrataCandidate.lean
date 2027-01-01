import Mathlib
import Collatz.Community.Ledger.B17StrataSlope
import Collatz.Community.Ledger.B17StrataCert

/-! B17 58-strata candidate ratio assembly (delegate
lean-0fa526f775e4, lean-h PREP: submit only after
B17StrataCert.lean lands).

For a table row, scale `S >= 26` and `t >= 0`, both arms of
the `arm_category` candidate ratio at the certificate node
are `< 4`: the `C*u_d(t)/B(t)` arm is `row_certificate`, and
the `C*v/N` arm with `v = 2^(11+S-j+F)*3^(7+o-d)`,
`N = 9663676416*2^S` equals the slope limit
`C*3^(5+o-d)/2^(19+j-F) < 4` by cross-multiplication.

Guards: `arm_category`/`arm_best`/`c1` C-code matching
(visit/prune/best over the tree) is NOT in this file;
`c1 <= 3` is not established here. This packages the two
ratio arms in `max` form for that matching step. -/

namespace B17StrataCandidate

open B17StrataTable

theorem row_candidate_ratio_lt_four
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    {t : ℝ} (ht : 0 ≤ t) {S : Nat} (hS : 26 ≤ S) :
    max (((393218 * r.2.2.2.2 : Nat)
        + (393218 * 2 ^ (27 - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * t)
      / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat)
        + (9663676416 * 65536 : Nat) * t))
      (((393218 * (2 ^ (11 + S - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) : Nat) : ℝ)
        / ((9663676416 * 2 ^ S : Nat) : ℝ)) < 4 := by
  refine max_lt (B17StrataCert.row_certificate hr ht).2.2 ?_
  have hok := List.all_eq_true.mp all_rows_ok r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hj : r.2.1 ≤ 27 := hok.1.1.1.1
  have hF : (r.2.2.2.1.map (fun f => f + 1)).sum ≤ 19 + r.2.1 :=
    hok.1.1.2
  have hd := B17StrataSlope.row_d_le hr
  have hcross :
      (393218 * (2 ^ (11 + S - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)))
        * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum)
      = 393218 * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
          * (9663676416 * 2 ^ S) := by
    have h2 : 11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum
        + (19 + r.2.1
          - (r.2.2.2.1.map (fun f => f + 1)).sum) = 30 + S := by
      omega
    have h3 : 7 + r.2.2.1 - r.2.2.2.1.length
        = (5 + r.2.2.1 - r.2.2.2.1.length) + 2 := by omega
    have hpow2 : 2 ^ (11 + S - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum)
        = 2 ^ (30 + S) := by
      rw [← pow_add, h2]
    calc (393218 * (2 ^ (11 + S - r.2.1
              + (r.2.2.2.1.map (fun f => f + 1)).sum)
            * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)))
          * 2 ^ (19 + r.2.1
              - (r.2.2.2.1.map (fun f => f + 1)).sum)
        = 393218 * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length) * 3 ^ 2
            * (2 ^ (11 + S - r.2.1
                + (r.2.2.2.1.map (fun f => f + 1)).sum)
              * 2 ^ (19 + r.2.1
                - (r.2.2.2.1.map (fun f => f + 1)).sum)) := by
          rw [h3, pow_add]; ring
      _ = 393218 * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
            * (9663676416 * 2 ^ S) := by
          rw [hpow2,
            show (9663676416 : Nat) = 2 ^ 30 * 3 ^ 2 by norm_num,
            pow_add]
          ring
  have hend := (B17StrataAssembly.row_endpoints hr).2
  have hmul :
      (393218 * (2 ^ (11 + S - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)))
        * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum)
      < (4 * (9663676416 * 2 ^ S))
        * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
    rw [hcross]
    have h1 : 393218 * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
          * (9663676416 * 2 ^ S)
        < (4 * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum))
          * (9663676416 * 2 ^ S) :=
      Nat.mul_lt_mul_of_pos_right hend (by positivity)
    linarith [h1]
  have hnat : 393218 * (2 ^ (11 + S - r.2.1
            + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length))
      < 4 * (9663676416 * 2 ^ S) :=
    (Nat.mul_lt_mul_right (by positivity :
      0 < 2 ^ (19 + r.2.1
        - (r.2.2.2.1.map (fun f => f + 1)).sum))).mp hmul
  rw [div_lt_iff₀ (by positivity :
    (0 : ℝ) < ((9663676416 * 2 ^ S : Nat) : ℝ))]
  exact_mod_cast hnat

end B17StrataCandidate
