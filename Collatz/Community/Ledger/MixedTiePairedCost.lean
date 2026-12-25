import Mathlib
import Collatz.Community.Ledger.MixedTieMenuActual

/-!
# Paired cost (F) of n-54e86f81fc / n-25e7723694: two visitors at one price force `F > g + 1`

If `x` and `x + g` are both unit visitors at phase `i` with the minimum price
(`At a b n i x 0`, `At a b n i (x+g) 0`), then `F_i > g + 1`.

The proof needs no common meeting date: the refined telescope (`defect_le_refined` at `k = 0`)
gives `K x − x ≤ F_i`, and `add_one_lt` gives `K y − y > 1` for `y = x + g`; since
`K x = K y = U_i`, `F_i ≥ K x − x = g + (K y − y) > g + 1`. The hypothesis `g ≥ 2` of the note
is not needed.
-/


namespace CollatzConjecture.MixedTiePairedCost

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- `K x − x ≤ F_i` for every minimum-price unit visitor `x` at phase `i`. -/
theorem defect_le_vF (r : Row a b n d) {i x : ℕ} (hx : At a b n i x 0)
    (hs : Summable (vw n i)) : K x - (x : ℝ) ≤ vF n i 0 := by
  have h := defect_le_refined r hx hs 0
  simpa [height] using h

/-- **Paired cost (F).** Two unit visitors `x < x + g` at the same minimum price `U_i` at phase
`i` force `F_i > g + 1`. -/
theorem paired_cost (r : Row a b n d) {i x g : ℕ} (hs : Summable (vw n i))
    (hx : At a b n i x 0) (hy : At a b n i (x+g) 0) :
    (g : ℝ) + 1 < vF n i 0 := by
  have h1 := defect_le_vF r hx hs
  have h2 := add_one_lt hy.1.odd (hy.1.phase.hasUnboundedOrbit r.escape)
  have hK : K x = K (x+g) := by rw [hx.2, hy.2]
  push_cast at h2
  linarith

/-- The same along the actual chain: a unit visitor `X k + g` at the chain's price at date `k`
forces `F_k > g + 1`. -/
theorem paired_cost_chain (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {k g : ℕ} (hy : At a b n (i₀+k) (X k + g) 0) :
    (g : ℝ) + 1 < vF n i₀ k := by
  have h := paired_cost r (summable_shift hs k) (hXu k) hy
  rwa [vF_eq (show i₀ + k + 0 = i₀ + k by omega)] at h

/-- Under the mixed-tie cap `F ≤ 7`, two unit visitors at one minimum price are at most `5`
apart. -/
theorem sep_le_five (r : Row a b n d) {i x g : ℕ} (hs : Summable (vw n i))
    (hx : At a b n i x 0) (hy : At a b n i (x+g) 0) (hcap : vF n i 0 ≤ 7) : g ≤ 5 := by
  have h := paired_cost r hs hx hy
  have : (g : ℝ) < 6 := by linarith
  have h6 : g < 6 := by exact_mod_cast this
  omega

end CollatzConjecture.MixedTiePairedCost
