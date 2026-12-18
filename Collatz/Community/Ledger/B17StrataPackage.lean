import Mathlib
import Collatz.Community.Ledger.B17StrataCandidate
import Collatz.Community.Ledger.B17StrataRowBounds

/-! B17 58-strata Nat-parameter package (delegate lean-0fa526f775e4, lean-h).
Integer-t specializations of the row certificate and candidate ratio,
plus the row bounds, in one file for the arm_category matching step
(which quantifies over integer t). Guards: arm_category/arm_best/c1
C-code matching is NOT in this file; c1 <= 3 is not established here. -/

namespace B17StrataPackage

open B17StrataTable

theorem row_certificate_nat {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows) (n : Nat) : B17StrataForward.oddCount (fun i => tStep^[i] (1442098 + 4478976 * (230 + 256 * r.1))) r.2.1 = r.2.2.1 ∧ back (tStep^[r.2.1] (1442098 + 4478976 * (230 + 256 * r.1))) r.2.2.2.1 = r.2.2.2.2 ∧ ((393218 * r.2.2.2.2 : Nat) + (393218 * 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum) * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * (n : ℝ)) / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) + (9663676416 * 65536 : Nat) * (n : ℝ)) < 4 :=
  B17StrataCert.row_certificate hr (Nat.cast_nonneg n)

theorem row_candidate_ratio_nat_lt_four {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows) (n : Nat) {S : Nat} (hS : 26 ≤ S) : max (((393218 * r.2.2.2.2 : Nat) + (393218 * 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum) * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * (n : ℝ)) / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) + (9663676416 * 65536 : Nat) * (n : ℝ))) (((393218 * (2 ^ (11 + S - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum) * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) : Nat) : ℝ) / ((9663676416 * 2 ^ S : Nat) : ℝ)) < 4 :=
  B17StrataCandidate.row_candidate_ratio_lt_four hr (Nat.cast_nonneg n) hS

theorem row_package_bounds {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    {S : Nat} (hS : 26 ≤ S) :
    r.1 < 256 ∧ r.2.1 ≤ 11 + S ∧ r.2.2.2.1.length ≤ 10 ∧
      (∀ f ∈ r.2.2.2.1, f ≤ 20) ∧ (r.2.2.2.1.map (fun f => f + 1)).sum ≤ 8 :=
  ⟨(B17StrataRowBounds.row_bounds hr).1,
   B17StrataRowBounds.row_j_le hr (by omega),
   B17StrataRowBounds.row_depth_le_ten hr,
   B17StrataRowBounds.row_f_le_twenty hr,
   (B17StrataRowBounds.row_bounds hr).2.2.2.2.2.2.2⟩

end B17StrataPackage
