import Mathlib
import Collatz.Community.Ledger.B17StrataPackage
import Collatz.Community.Ledger.B17ArmMatching

/-! B17 arm matching step 2 (delegate lean-514db225444d,
lean-h PREP do-not-submit until taken and land1 lands).
Affine candidate ratio at the certificate node: first arm
C*u_d(t)/B(t) with u_d, B affine in integer t; second arm
C*v/N. This is exactly the max in
B17StrataPackage.row_candidate_ratio_nat_lt_four, hence < 4
for every table row, S >= 26. Guards: visited-node proof and
C-recursion identification NOT here; c1 <= 3 not established
until the certificate node is shown visited in arm_best. -/

namespace B17ArmMatching

open B17StrataTable

noncomputable def candidateAffine (r : Nat × Nat × Nat × List Nat × Nat)
    (n S : Nat) : ℝ :=
  max (((393218 * r.2.2.2.2 : Nat)
      + (393218 * 2 ^ (27 - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * (n : ℝ))
    / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat)
      + (9663676416 * 65536 : Nat) * (n : ℝ)))
    (((393218 * (2 ^ (11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) : Nat) : ℝ)
      / ((9663676416 * 2 ^ S : Nat) : ℝ))

theorem row_candidateAffine_lt_four
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    (n : Nat) {S : Nat} (hS : 26 ≤ S) :
    candidateAffine r n S < 4 :=
  B17StrataPackage.row_candidate_ratio_nat_lt_four hr n hS

end B17ArmMatching
