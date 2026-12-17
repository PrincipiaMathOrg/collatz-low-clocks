import Mathlib
import Collatz.Community.Ledger.B17StrataTable

/-! B17 58-strata row bounds packaging (delegate
lean-0fa526f775e4, lean-h PREP: submit only after
B17StrataCandidate.lean lands, as the last packaging file
before the arm_category matching delegate).

Exact finite bounds the matching step needs, for every table
row: low < 256, 23 <= j <= 27, 11 <= o <= 13, word length
d <= 6 (hence <= 10, the backward-tree depth cap), every
f <= 1 (hence <= 20), and F = sum (f+1) <= 8. In particular
j <= 11 + S whenever 16 <= S.

Guards: arm_category/arm_best/c1 C-code matching is NOT in
this file; c1 <= 3 is not established here. -/

namespace B17StrataRowBounds

open B17StrataTable

def rowBoundsOk (r : Nat × Nat × Nat × List Nat × Nat) : Bool :=
  decide (r.1 < 256) && decide (23 ≤ r.2.1) && decide (r.2.1 ≤ 27) &&
    decide (11 ≤ r.2.2.1) && decide (r.2.2.1 ≤ 13) &&
    decide (r.2.2.2.1.length ≤ 6) &&
    r.2.2.2.1.all (fun f => decide (f ≤ 1)) &&
    decide ((r.2.2.2.1.map (fun f => f + 1)).sum ≤ 8)

theorem all_rows_bounds_ok : rows.all rowBoundsOk = true := by decide

theorem row_bounds {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) :
    r.1 < 256 ∧ 23 ≤ r.2.1 ∧ r.2.1 ≤ 27 ∧
      11 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 13 ∧
      r.2.2.2.1.length ≤ 6 ∧
      (∀ f ∈ r.2.2.2.1, f ≤ 1) ∧
      (r.2.2.2.1.map (fun f => f + 1)).sum ≤ 8 := by
  have h := List.all_eq_true.mp all_rows_bounds_ok r hr
  simp only [rowBoundsOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem row_j_le {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) {S : Nat} (hS : 16 ≤ S) :
    r.2.1 ≤ 11 + S := by
  have h := (row_bounds hr).2.2.1
  omega

theorem row_depth_le_ten {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) : r.2.2.2.1.length ≤ 10 := by
  have h := (row_bounds hr).2.2.2.2.2.1
  omega

theorem row_f_le_twenty {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) : ∀ f ∈ r.2.2.2.1, f ≤ 20 := by
  intro f hf
  have h := (row_bounds hr).2.2.2.2.2.2.1 f hf
  omega

end B17StrataRowBounds
