import Mathlib
import Collatz.Community.Ledger.B17StrataSlope
import Collatz.Community.Ledger.B17StrataConnect

/-! B17 58-strata row certificate assembly (delegate
lean-0fa526f775e4, lean-h PREP: submit only after
B17StrataSlope.lean and B17StrataConnect.lean land).

One statement per table row packaging: forward-orbit
identification (odd count and backward-word value), the
affine start, and the uniform-in-t ratio bound < 4.

Guards: `arm_category`/`arm_best`/`c1` C-code matching is
NOT in this file; c1 <= 3 is not established here. -/

namespace B17StrataCert

open B17StrataTable

theorem row_certificate
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    {t : ℝ} (ht : 0 ≤ t) :
    B17StrataForward.oddCount
        (fun i => tStep^[i]
          (1442098 + 4478976 * (230 + 256 * r.1))) r.2.1
      = r.2.2.1 ∧
    back (tStep^[r.2.1]
          (1442098 + 4478976 * (230 + 256 * r.1))) r.2.2.2.1
      = r.2.2.2.2 ∧
    ((393218 * r.2.2.2.2 : Nat)
      + (393218 * 2 ^ (27 - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) : Nat) * t)
      / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat)
        + (9663676416 * 65536 : Nat) * t) < 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (B17StrataConnect.row_orbit_ident hr).1
  · exact (B17StrataConnect.row_orbit_ident hr).2
  · exact B17StrataSlope.row_uniform_ratio_lt_four hr ht

end B17StrataCert
