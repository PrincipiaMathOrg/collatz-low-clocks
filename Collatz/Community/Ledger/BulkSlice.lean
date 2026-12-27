import Mathlib
import Collatz.Community.Ledger.MuMass
import Collatz.Community.Ledger.BulkTilt

/-!
# Bulk ones-slice exact mass

Bulk ratio assembly, slice step: every length-`H` word with `k` ones
has the same Bernoulli weight `b ^ k * (1 - b) ^ (H - k)`, so a slice
family has exact mass `card * b ^ k * (1 - b) ^ (H - k)`, that product
is at most `1` (landed `sum_mu_le_one`), and a bulk family whose first
components lie in one slice has exact total Hellinger weight
`sqrt ((1 - b) / b) * (card * b ^ k * (1 - b) ^ (H - k))` by the landed
`sum_sqrt_mu_bulk`.  Identifying the concrete assembly family with a
slice, and estimating its cardinality, remains paper-only.
-/

namespace TiltWeight

/-- Bernoulli weight of a word in a fixed ones-slice. -/
theorem mu_eq_of_ones (p : ℝ) {H k : ℕ} {w : List Bool}
    (hlen : w.length = H) (hones : ones w = k) :
    mu p w = p ^ k * (1 - p) ^ (H - k) := by
  rw [mu_eq_pow p w, hlen, hones]

/-- Exact mass of a ones-slice family. -/
theorem sum_mu_ones_slice (p : ℝ) {H k : ℕ} (T : Finset (List Bool))
    (hT : ∀ w ∈ T, w.length = H ∧ ones w = k) :
    (∑ w ∈ T, mu p w) =
      T.card * (p ^ k * (1 - p) ^ (H - k)) := by
  have h : (∑ w ∈ T, mu p w) =
      ∑ _w ∈ T, p ^ k * (1 - p) ^ (H - k) :=
    Finset.sum_congr rfl
      (fun w hw => mu_eq_of_ones p (hT w hw).1 (hT w hw).2)
  rw [h, Finset.sum_const, nsmul_eq_mul]

/-- Slice cardinality times slice weight is at most `1`. -/
theorem card_mul_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {H k : ℕ} (T : Finset (List Bool))
    (hT : ∀ w ∈ T, w.length = H ∧ ones w = k) :
    (T.card : ℝ) * (p ^ k * (1 - p) ^ (H - k)) ≤ 1 := by
  rw [← sum_mu_ones_slice p T hT]
  exact sum_mu_le_one hp0 hp1 T (fun w hw => (hT w hw).1)

/-- Exact total Hellinger weight of a bulk family whose first
components lie in one ones-slice (no injectivity needed). -/
theorem sum_sqrt_mu_bulk_slice {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {H k : ℕ} (S : Finset (List Bool × List Bool))
    (hS : ∀ q ∈ S, q.1.length = q.2.length ∧ ones q.2 + 1 = ones q.1)
    (hslice : ∀ q ∈ S, q.1.length = H ∧ ones q.1 = k) :
    (∑ q ∈ S, Real.sqrt (mu b q.1 * mu b q.2)) =
      Real.sqrt ((1 - b) / b) *
        (S.card * (b ^ k * (1 - b) ^ (H - k))) := by
  rw [sum_sqrt_mu_bulk hb0 hb1 S hS]
  congr 1
  have h : (∑ q ∈ S, mu b q.1) =
      ∑ _q ∈ S, b ^ k * (1 - b) ^ (H - k) :=
    Finset.sum_congr rfl
      (fun q hq => mu_eq_of_ones b (hslice q hq).1 (hslice q hq).2)
  rw [h, Finset.sum_const, nsmul_eq_mul]

end TiltWeight
