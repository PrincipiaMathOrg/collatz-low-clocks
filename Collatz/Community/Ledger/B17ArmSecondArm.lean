import Mathlib
import Collatz.Community.Ledger.B17ArmInvariance

/-! B17 arm matching step 10 (delegate lean-514db225444d,
lean-h). Second-arm visit bound at a certificate path node:
for `v = 2^(11+S-j+Fk) * 3^(7+o-k)` and
`N = 9663676416 * 2^S`, the bound `C * v < 4 * N` follows
from the normalized identPath inequality
`C * 3^(5+o-k) < 4 * 2^(19+j-Fk)` by cross-multiplication
(the endpoint case `k = d, Fk = F` is the second arm in
`B17StrataCandidate.row_candidate_ratio_lt_four`).

Guards: instantiating `v` as the actual path-node slope
coordinate is NOT done here; c1 <= 3 not established yet. -/

namespace B17ArmMatching

theorem second_arm_bound {S j o k Fk : Nat}
    (hj : j ≤ 11 + S) (hFk : Fk ≤ 19 + j) (hk : k ≤ 5 + o)
    (hnorm : 393218 * 3 ^ (5 + o - k) < 4 * 2 ^ (19 + j - Fk)) :
    C * (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k))
      < 4 * (9663676416 * 2 ^ S) := by
  have hcross :
      (393218 * (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)))
        * 2 ^ (19 + j - Fk)
      = 393218 * 3 ^ (5 + o - k) * (9663676416 * 2 ^ S) := by
    have h2 : 11 + S - j + Fk + (19 + j - Fk) = 30 + S := by
      omega
    have h3 : 7 + o - k = (5 + o - k) + 2 := by omega
    have hpow2 : 2 ^ (11 + S - j + Fk) * 2 ^ (19 + j - Fk)
        = 2 ^ (30 + S) := by
      rw [← pow_add, h2]
    calc (393218 * (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)))
          * 2 ^ (19 + j - Fk)
        = 393218 * 3 ^ (5 + o - k) * 3 ^ 2
          * (2 ^ (11 + S - j + Fk) * 2 ^ (19 + j - Fk)) := by
          rw [h3, pow_add]; ring
      _ = 393218 * 3 ^ (5 + o - k) * (9663676416 * 2 ^ S) := by
          rw [hpow2,
            show (9663676416 : Nat) = 2 ^ 30 * 3 ^ 2 by norm_num,
            pow_add]
          ring
  have hmul :
      (393218 * (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)))
        * 2 ^ (19 + j - Fk)
      < (4 * (9663676416 * 2 ^ S)) * 2 ^ (19 + j - Fk) := by
    rw [hcross]
    have h1 : 393218 * 3 ^ (5 + o - k) * (9663676416 * 2 ^ S)
        < (4 * 2 ^ (19 + j - Fk)) * (9663676416 * 2 ^ S) :=
      Nat.mul_lt_mul_of_pos_right hnorm (by positivity)
    linarith [h1]
  have hnat : 393218 * (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k))
      < 4 * (9663676416 * 2 ^ S) :=
    (Nat.mul_lt_mul_right (by positivity :
      0 < 2 ^ (19 + j - Fk))).mp hmul
  exact hnat

end B17ArmMatching
