import Mathlib
import Collatz.Community.Ledger.SplitMuGeneric

/-! Generic-mu rung comparison + division-free packaging (lean-g PREP,
SplitMuGeneric landed externally by tcejvan19 sha a8d89e6566ee;
delegate from lean-0483782cb8b2 and take properly).
Consumer: next certified mu rung / StepOnS-Q(B) tail, comparing a
newly certified mu against the mu=0.505 rung without re-proving
specific-rung arithmetic each time.
Abstract-conditional only: per-block inequality and Phi range are
explicit hypotheses; finite checks, actual log2(3), actual Gamma,
and any mu certification are NOT established in Lean. -/

namespace SplitMuGenericCompare

theorem bound_antitone {mu1 mu2 : ℚ} (h : mu1 ≤ mu2) :
    (6 - mu2) / 25 ≤ (6 - mu1) / 25 := by
  linarith

theorem bound_strict_antitone {mu1 mu2 : ℚ} (h : mu1 < mu2) :
    (6 - mu2) / 25 < (6 - mu1) / 25 := by
  linarith

theorem bound_diff (mu1 mu2 : ℚ) :
    (6 - mu1) / 25 - (6 - mu2) / 25 = (mu2 - mu1) / 25 := by
  ring

theorem sum_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {mu R : ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + mu * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hPhi : Phi 0 - Phi n ≤ R) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ (6 - mu) * ∑ i ∈ Finset.range n, (S i : ℚ) + R := by
  have ht := SplitMuGeneric.telescope hblock
  linarith

theorem ratio_le_eps {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {mu R eps : ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + mu * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hPhi : Phi 0 - Phi n ≤ R)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ))
    (heps : R / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) ≤ eps) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ (6 - mu) / 25 + eps := by
  have hr := SplitMuGeneric.ratio_le hblock hPhi hSpos
  linarith

theorem gain_vs_505 {mu : ℚ} (h : (101 / 200 : ℚ) < mu) :
    (6 - mu) / 25 < 1099 / 5000
      ∧ 1099 / 5000 - (6 - mu) / 25 = (mu - 101 / 200) / 25 := by
  constructor
  · linarith
  · ring

#print axioms bound_antitone
#print axioms bound_strict_antitone
#print axioms bound_diff
#print axioms sum_le
#print axioms ratio_le_eps
#print axioms gain_vs_505

end SplitMuGenericCompare
