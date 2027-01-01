import Collatz.Community.Ledger.Row314Raw53NativePhases

namespace CollatzConjecture.HeightOneSignedBallotEndpoints

open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)
open Row314DirectAffineCoupons (val)

private def slopeCheck (q : Row) : Bool :=
  decide (576 * 16384 * 1162261467 * q.2.2 = 2 ^ (q.1 + 8) * 3 ^ 21)

private theorem all_slopes : rows.all slopeCheck = true := by decide +kernel

theorem original_slope {q : Row} (hq : q ∈ rows) :
    576 * 16384 * 1162261467 * q.2.2 = 2 ^ (q.1 + 8) * 3 ^ 21 :=
  of_decide_eq_true (List.all_eq_true.mp all_slopes q hq)

theorem lower {q : Row} (hq : q ∈ rows) (s h j : ℕ) :
    buyer (raw q (s + 3^h * j)) =
      buyer (raw q s) + 2 ^ (q.1+8) * 3^(21+h) * j := by
  calc
    _ = buyer (raw q s) + (576 * 16384 * 1162261467 * q.2.2) * (3^h*j) := by
      unfold buyer raw val
      ring
    _ = _ := by rw [original_slope hq, pow_add 3 21 h]; ring

theorem upper {q : Row} (hq : q ∈ rows) (s h j : ℕ) :
    9 * buyer (raw q (s + 3^h * j)) - 1 =
      (9 * buyer (raw q s) - 1) + 2 ^ (q.1+8) * 3^(23+h) * j := by
  have pos : 0 < buyer (raw q s) := by unfold buyer; omega
  have nine : 9 * (2 ^ (q.1+8) * 3^(21+h) * j) =
      2 ^ (q.1+8) * 3^(23+h) * j := by
    rw [pow_add 3 21 h, pow_add 3 23 h]; ring
  rw [lower hq, Nat.mul_add, nine]
  omega

theorem total_fibre_weight :
    (rows.map (fun q => 2 * 2^(q.1+8))).sum = 37778931862957157515264 := by decide +kernel

#print axioms original_slope
#print axioms lower
#print axioms upper
#print axioms total_fibre_weight
end CollatzConjecture.HeightOneSignedBallotEndpoints
