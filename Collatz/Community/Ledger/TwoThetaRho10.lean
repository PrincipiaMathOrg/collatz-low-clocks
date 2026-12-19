import Mathlib
import Collatz.Community.Ledger.TwoThetaStopping

/- Two-theta rho=10 factor + factor-scaled stopping
(companion to landed TwoThetaStopping lean-aea4555b9110,
delegate lean-50e4fec7fdc0). Source n-ac08694895 used
rho2 = 10 at theta = 11/6; the delegate aea4 specified
35/4, proved there. Here the source value. Plus stopping
with children sum at most F * node weight, F <= 1.
Cylinder/delta/Below/tail NOT claimed.
Draft lean-a 2026-12-18. -/

namespace TwoThetaRho10

open TwoThetaStopping

/-- Source-value factor: `F_A(11/6,10) < 1` and
`F_D(11/6,10) < 1` as reals (paper 0.98433, 0.94736;
enclosure bounds 0.98477, 0.94804). -/
theorem factor_116_rho10 :
    fA (11 / 6) 10 < 1 ∧ fD (11 / 6) 10 < 1 := by
  apply factor_lt_one_of_bounds (by norm_num)
    (xu := 7010 / 10000) (zu := 2807 / 10000)
  · apply le_of_lt
    apply lt_of_pow_lt (n := 6) (by norm_num)
    rw [xOf_pow_six]
    norm_num
  · norm_num
  · apply le_of_lt
    apply lt_of_pow_lt (n := 6) (by norm_num)
    rw [z_pow_six]
    norm_num
  · norm_num
  · norm_num

/-- Factor-scaled stopping: children weight sum at most
`F * w p` with `0 <= F <= 1` (in particular
`F = F_A` or `F_D` above once the option-sum
identification is supplied) implies any antichain
stopped leaf set has total weight at most the root. -/
theorem stopping_scaled {k : ℕ} (w : List (Fin k) → ℝ)
    (hw : ∀ p, 0 ≤ w p) {F : ℝ} (hF : F ≤ 1)
    (hchild : ∀ p, ∑ i, w (p ++ [i]) ≤ F * w p)
    (S : Finset (List (Fin k)))
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, w p ≤ w [] :=
  stopping_lemma w hw
    (fun p => le_trans (hchild p)
      (mul_le_of_le_one_left (hw p) hF)) S hanti

end TwoThetaRho10
