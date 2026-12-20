import Mathlib
import Collatz.Community.Ledger.SplitMu495
import Collatz.Community.Ledger.GammaRouteMonotone

/-! SplitMu495 finite horizon (companion to SplitMu495 and
GammaRouteMonotone landed 1f748c04). Phi-range error
(2653/100)/(25*sum S) <= 1/10000 once sum S >= 10612, ratio
<= 2203/10000, under explicit L <= 317/200 Gamma <=
2000000/1301649 < 1.53652 and route > 0.19712.
Abstract-conditional ONLY: finite check n-a17a132420 and
log/Gamma bridge explicit/outside; Gamma NOT established in
Lean. No S cover/StepOnS/Q(B)/persistence. Consumer
StepOnS/Q(B) tail. Draft lean-a 2026-12-18, do-not-submit
until SplitMu495 lands. -/

namespace SplitMu495Horizon

/-- Phi-range error threshold: at total S at least 10612 the
error term of SplitMu495.ratio_le is at most 1/10000, with
equality at 10612. -/
theorem error_le {T : ℚ} (hT : 10612 ≤ T) :
    (2653 / 100) / (25 * T) ≤ 1 / 10000 := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Exact threshold arithmetic. -/
theorem horizon_arith :
    (2653 / 100 : ℚ) / (25 * 10612) = 1 / 10000
      ∧ (1101 / 5000 : ℚ) + 1 / 10000 = 2203 / 10000
      ∧ (1 : ℚ) / (1 - 2203 / 10000 * (317 / 200))
          = 2000000 / 1301649
      ∧ (2000000 / 1301649 : ℚ) < 153652 / 100000
      ∧ ¬ (2000000 / 1301649 : ℚ) < 153651 / 100000
      ∧ (19712 / 100000 : ℚ)
          < (1 / 2) / (1 + 2000000 / 1301649) := by
  norm_num

/-- Combined finite-horizon transfer.  Block inequality,
Phi range, nonneg total A, total S at least 10612 and the log
bound are all explicit hypotheses; the finite check and the
log/Gamma bridge are NOT proved here. -/
theorem horizon_transfer {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {L : ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2653 / 100)
    (hA : 0 ≤ ∑ i ∈ Finset.range n, (A i : ℚ))
    (hT : 10612 ≤ ∑ i ∈ Finset.range n, (S i : ℚ))
    (hL : 0 ≤ L) (hL0 : L ≤ 317 / 200) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) ≤ 2203 / 10000
      ∧ 1 / (1 - ((∑ i ∈ Finset.range n, (A i : ℚ))
            / (∑ i ∈ Finset.range n, (S i : ℚ))) * L)
          ≤ 2000000 / 1301649
      ∧ (19712 / 100000 : ℚ)
          < (1 / 2) / (1 + 1 / (1 - ((∑ i ∈ Finset.range n,
              (A i : ℚ)) / (∑ i ∈ Finset.range n,
              (S i : ℚ))) * L)) := by
  have hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ) := by
    linarith
  have hratio := SplitMu495.ratio_le hblock hrange hSpos
  have herr := error_le hT
  have hr_le : (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 2203 / 10000 := by linarith
  have hr_nonneg : 0 ≤ (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) :=
    div_nonneg hA (le_of_lt hSpos)
  have hpole : (2203 / 10000 : ℚ) * (317 / 200) < 1 := by
    norm_num
  have hgamma := GammaRouteMonotone.gamma_mono hr_nonneg hr_le
    hL hL0 hpole
  have heq : (1 : ℚ) / (1 - 2203 / 10000 * (317 / 200))
      = 2000000 / 1301649 := by norm_num
  rw [heq] at hgamma
  refine ⟨hr_le, hgamma, ?_⟩
  have hmul : ((∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))) * L
      ≤ 2203 / 10000 * (317 / 200) :=
    mul_le_mul hr_le hL0 hL (le_trans hr_nonneg hr_le)
  have hden : (0 : ℚ) < 1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L := by
    have hval : (2203 / 10000 : ℚ) * (317 / 200)
        = 698351 / 2000000 := by norm_num
    linarith
  have hG : (0 : ℚ) ≤ 1 / (1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L) :=
    le_of_lt (one_div_pos.mpr hden)
  have hroute := GammaRouteMonotone.route_antitone hG hgamma
  have hnum : (19712 / 100000 : ℚ)
      < (1 / 2) / (1 + 2000000 / 1301649) := by norm_num
  linarith


end SplitMu495Horizon
