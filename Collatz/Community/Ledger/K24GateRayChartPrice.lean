import Collatz.Community.Ledger.Ray40ChartClassSource

/-!
# The k = 24 gate ray lies in the ray-40 chart class

`B t = 2366899515154 + 7044820107264*t` (`7044820107264 = 2^30*3^8`; the buyers of gate 16 of
book b6561_3297 at index `20 + 64 t`, on the binary ray (2,24), note n-1186e916b4) satisfies
`B t % 18345885696 = 280260370` for every `t`. Hence, by the landed
`Ray40ChartClassSource.unmarked / shield_price / not_source`: every `B t` is unmarked, a Shield
`B t` has the exact retained price `K * (2^30 * B t)`, and a non-Shield `B t` is never the parent of
a `Row314ResidualBuyerRank.Source`. Part lean-33c1e464e606 (same statement proposed by
jackrichardson as prop-17dc67f25926).
-/
namespace CollatzConjecture.K24GateRayChartPrice
open Row314TwoFamilyIndependentFootprints (Shield)
open RayFortyClass1841 (cost Mark)
open Row314CommonRank (parent)

/-- The k = 24 gate-ray buyer at parameter `t`. -/
def B (t : ℕ) : ℕ := 2366899515154 + 7044820107264 * t

/-- (1) Affine identity: the whole ray lies in the chart class. -/
theorem chart (t : ℕ) : B t % 18345885696 = 280260370 := by
  unfold B
  have k : 7044820107264 * t = 18345885696 * (384 * t) := by ring
  rw [k, Nat.add_mul_mod_self_left]

/-- (2a) Every `B t` is unmarked, for every extra discount predicate. -/
theorem unmarked (extra : ℕ → Prop) (t : ℕ) : ¬ Mark extra (B t) :=
  Ray40ChartClassSource.unmarked extra (chart t)

/-- (2b) A Shield `B t` has the exact retained price. -/
theorem shield_price (extra : ℕ → Prop) (t : ℕ) (sh : Shield (B t)) :
    cost extra (B t) = Row314CostedPointed.K * (2^30 * B t) :=
  Ray40ChartClassSource.shield_price extra (chart t) sh

/-- (2c) A non-Shield `B t` is never the parent of a residual-buyer source. -/
theorem not_source {h t : ℕ} (hp : parent h = B t) (ns : ¬ Shield (B t)) :
    ¬ Row314ResidualBuyerRank.Source h :=
  Ray40ChartClassSource.not_source (by rw [hp]; exact chart t) (by rw [hp]; exact ns)

#print axioms chart
#print axioms unmarked
#print axioms shield_price
#print axioms not_source
end CollatzConjecture.K24GateRayChartPrice
