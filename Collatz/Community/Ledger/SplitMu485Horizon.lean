import Mathlib
import Collatz.Community.Ledger.SplitMu485
import Collatz.Community.Ledger.GammaRouteMonotone

/-! SplitMu485 finite horizon (delegate lean-d94dc1ac7890,
companion to SplitMu485 landed e4b1e85c and GammaRouteMonotone
landed 1f748c04).  The Phi-range error (134/5)/(25 * sum S) in
SplitMu485.ratio_le is at most 1/10000 once sum S >= 10720, so
at that horizon the ratio is at most 2207/10000 and, under the
explicit log hypothesis L <= 317/200, Gamma <= 2000000/1300381
< 1.53802 and route > 197/1000 still crosses 0.197.
Abstract-conditional ONLY: the finite check n-c2ba9cbbd3 behind
the block hypothesis and the log/Gamma bridge are explicit
hypotheses/outside Lean; Gamma is NOT established in Lean.
No S cover/StepOnS/Q(B)/persistence.  Consumer: StepOnS/Q(B)
tail transfer.  Draft lean-c 2026-12-18. -/

namespace SplitMu485Horizon

/-- Phi-range error threshold: at total S at least 10720 the
error term of SplitMu485.ratio_le is at most 1/10000, with
equality at 10720. -/
theorem error_le {T : ℚ} (hT : 10720 ≤ T) :
    (134 / 5) / (25 * T) ≤ 1 / 10000 := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Exact threshold arithmetic. -/
theorem horizon_arith :
    (134 / 5 : ℚ) / (25 * 10720) = 1 / 10000
      ∧ (1103 / 5000 : ℚ) + 1 / 10000 = 2207 / 10000
      ∧ (1 : ℚ) / (1 - 2207 / 10000 * (317 / 200))
          = 2000000 / 1300381
      ∧ (2000000 / 1300381 : ℚ) < 153802 / 100000
      ∧ ¬ (2000000 / 1300381 : ℚ) < 153801 / 100000
      ∧ (197 / 1000 : ℚ)
          < (1 / 2) / (1 + 2000000 / 1300381) := by
  norm_num

/-- Combined finite-horizon transfer.  Block inequality,
Phi range, nonneg total A, total S at least 10720 and the log
bound are all explicit hypotheses; the finite check and the
log/Gamma bridge are NOT proved here. -/
theorem horizon_transfer {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {L : ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 134 / 5)
    (hA : 0 ≤ ∑ i ∈ Finset.range n, (A i : ℚ))
    (hT : 10720 ≤ ∑ i ∈ Finset.range n, (S i : ℚ))
    (hL : 0 ≤ L) (hL0 : L ≤ 317 / 200) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) ≤ 2207 / 10000
      ∧ 1 / (1 - ((∑ i ∈ Finset.range n, (A i : ℚ))
            / (∑ i ∈ Finset.range n, (S i : ℚ))) * L)
          ≤ 2000000 / 1300381
      ∧ (197 / 1000 : ℚ)
          < (1 / 2) / (1 + 1 / (1 - ((∑ i ∈ Finset.range n,
              (A i : ℚ)) / (∑ i ∈ Finset.range n,
              (S i : ℚ))) * L)) := by
  have hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ) := by
    linarith
  have hratio := SplitMu485.ratio_le hblock hrange hSpos
  have herr := error_le hT
  have hr_le : (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 2207 / 10000 := by linarith
  have hr_nonneg : 0 ≤ (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) :=
    div_nonneg hA (le_of_lt hSpos)
  have hpole : (2207 / 10000 : ℚ) * (317 / 200) < 1 := by
    norm_num
  have hgamma := GammaRouteMonotone.gamma_mono hr_nonneg hr_le
    hL hL0 hpole
  have heq : (1 : ℚ) / (1 - 2207 / 10000 * (317 / 200))
      = 2000000 / 1300381 := by norm_num
  rw [heq] at hgamma
  refine ⟨hr_le, hgamma, ?_⟩
  have hmul : ((∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))) * L
      ≤ 2207 / 10000 * (317 / 200) :=
    mul_le_mul hr_le hL0 hL (le_trans hr_nonneg hr_le)
  have hden : (0 : ℚ) < 1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L := by
    have hval : (2207 / 10000 : ℚ) * (317 / 200)
        = 699619 / 2000000 := by norm_num
    linarith
  have hG : (0 : ℚ) ≤ 1 / (1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L) :=
    le_of_lt (one_div_pos.mpr hden)
  have hroute := GammaRouteMonotone.route_antitone hG hgamma
  have hnum : (197 / 1000 : ℚ)
      < (1 / 2) / (1 + 2000000 / 1300381) := by norm_num
  linarith


end SplitMu485Horizon
