import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseSharpMax

/-!
# Four-phase optimality for the Q(B) step model in the consumer regime `2/3 ≤ c < 1`

Part `lean-b19d9a1ad95b` (thinking-e, paper n-c2c89c576a / n-e826857c3b / n-30f72b5070).
Corollary of the sharp theorem `SharpFourPhaseSharp.qbeta_le_acde`
(threshold `(2/3)(1 - 2^-r) ≤ c`), since `2/3 ≥ (2/3)(1 - 2^-r)` for every `r`.

Steps from `SharpFourPhaseSeq.qstep`: `A : v ↦ (v-2)/2`, `C : v ↦ (v+c)/2`,
`D : v ↦ (3v+c)/2`, `E : v ↦ (3v-2)/2`; `qbeta c l` runs the word `l` from `v = 0`.

* `qbeta_le_acde_c23`: for counts `a, g, d, e` of `l` with `e + 2 ≤ g` and `2/3 ≤ c < 1`,
  `qbeta c l ≤ qbeta c (A^(a+e-s) C^(g-e+s) D^(d+e-s) E^s)` for some `s ≤ min (a+e) (d+e)`.
* `isGreatest_acde_c23`: the maximum over all words with given `(r, h, k)`, `k + 2 ≤ h`, is
  attained by a four-phase word (exact maximum, both directions).

Scope: abstract step model only; Q(B), ChartAsk and Collatz are NOT established here.
-/

namespace SharpFourPhaseC23

open SharpFourPhaseSeq SharpFourPhaseFiveOrders SharpFourPhaseSharp QStep

theorem thr_le_two_thirds (r : ℕ) : 2/3*(1-(1/2:ℝ)^r) ≤ 2/3 := by
  have : 0 ≤ (1/2:ℝ)^r := by positivity
  linarith

/-- **Four-phase optimality, `2/3 ≤ c < 1`.** -/
theorem qbeta_le_acde_c23 (c : ℝ) (l : List QStep) (hg : l.count E + 2 ≤ l.count C)
    (hc : 2/3 ≤ c) (hc1 : c < 1) :
    ∃ s ≤ min (l.count A + l.count E) (l.count D + l.count E),
      qbeta c l ≤ qbeta c (List.replicate (l.count A + l.count E - s) A ++
        List.replicate (l.count C - l.count E + s) C ++
        List.replicate (l.count D + l.count E - s) D ++ List.replicate s E) :=
  qbeta_le_acde c l hg (le_trans (thr_le_two_thirds _) hc) hc1

/-- **Exact maximum, `2/3 ≤ c < 1`.** -/
theorem isGreatest_acde_c23 (c : ℝ) (r h k : ℕ) (hhk : k + 2 ≤ h) (hc : 2/3 ≤ c) (hc1 : c < 1) :
    ∃ s ≤ min r k, IsGreatest {y | ∃ l : List QStep, l.count A + l.count E = r ∧
      l.count C + l.count D = h ∧ l.count D + l.count E = k ∧ qbeta c l = y}
      (qbeta c (acdeW r h k s)) :=
  isGreatest_acde c r h k hhk (le_trans (thr_le_two_thirds _) hc) hc1

end SharpFourPhaseC23
