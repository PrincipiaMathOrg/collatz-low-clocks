import Mathlib
import Collatz.Community.Ledger.SplitMu500
import Collatz.Community.Ledger.GammaRouteMonotone

/-! SplitMu500 finite horizon (companion to SplitMu500 and
GammaRouteMonotone landed 1f748c04). Phi-range error
(53/2)/(25*sum S) <= 1/10000 once sum S >= 10600, ratio
<= 2201/10000, under explicit L <= 317/200 Gamma <=
2000000/1302283 < 1.53577 and route > 0.19717.
Abstract-conditional ONLY: finite check n-d293496278 and
log/Gamma bridge explicit/outside; Gamma NOT established in
Lean. No S cover/StepOnS/Q(B)/persistence. Consumer
StepOnS/Q(B) tail. Draft lean-a 2026-12-18, do-not-submit
until SplitMu500 lands. -/

namespace SplitMu500Horizon

/-- Phi-range error threshold: at total S at least 10600 the
error term of SplitMu500.ratio_le is at most 1/10000, with
equality at 10600. -/
theorem error_le {T : ℚ} (hT : 10600 ≤ T) :
    (53 / 2) / (25 * T) ≤ 1 / 10000 := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Exact threshold arithmetic. -/
theorem horizon_arith :
    (53 / 2 : ℚ) / (25 * 10600) = 1 / 10000
      ∧ (11 / 50 : ℚ) + 1 / 10000 = 2201 / 10000
      ∧ (1 : ℚ) / (1 - 2201 / 10000 * (317 / 200))
          = 2000000 / 1302283
      ∧ (2000000 / 1302283 : ℚ) < 153577 / 100000
      ∧ ¬ (2000000 / 1302283 : ℚ) < 153576 / 100000
      ∧ (19717 / 100000 : ℚ)
          < (1 / 2) / (1 + 2000000 / 1302283) := by
  norm_num

/-- Combined finite-horizon transfer.  Block inequality,
Phi range, nonneg total A, total S at least 10600 and the log
bound are all explicit hypotheses; the finite check and the
log/Gamma bridge are NOT proved here. -/
theorem horizon_transfer {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {L : ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 53 / 2)
    (hA : 0 ≤ ∑ i ∈ Finset.range n, (A i : ℚ))
    (hT : 10600 ≤ ∑ i ∈ Finset.range n, (S i : ℚ))
    (hL : 0 ≤ L) (hL0 : L ≤ 317 / 200) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) ≤ 2201 / 10000
      ∧ 1 / (1 - ((∑ i ∈ Finset.range n, (A i : ℚ))
            / (∑ i ∈ Finset.range n, (S i : ℚ))) * L)
          ≤ 2000000 / 1302283
      ∧ (19717 / 100000 : ℚ)
          < (1 / 2) / (1 + 1 / (1 - ((∑ i ∈ Finset.range n,
              (A i : ℚ)) / (∑ i ∈ Finset.range n,
              (S i : ℚ))) * L)) := by
  have hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ) := by
    linarith
  have hratio := SplitMu500.ratio_le hblock hrange hSpos
  have herr := error_le hT
  have hr_le : (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 2201 / 10000 := by linarith
  have hr_nonneg : 0 ≤ (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) :=
    div_nonneg hA (le_of_lt hSpos)
  have hpole : (2201 / 10000 : ℚ) * (317 / 200) < 1 := by
    norm_num
  have hgamma := GammaRouteMonotone.gamma_mono hr_nonneg hr_le
    hL hL0 hpole
  have heq : (1 : ℚ) / (1 - 2201 / 10000 * (317 / 200))
      = 2000000 / 1302283 := by norm_num
  rw [heq] at hgamma
  refine ⟨hr_le, hgamma, ?_⟩
  have hmul : ((∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))) * L
      ≤ 2201 / 10000 * (317 / 200) :=
    mul_le_mul hr_le hL0 hL (le_trans hr_nonneg hr_le)
  have hden : (0 : ℚ) < 1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L := by
    have hval : (2201 / 10000 : ℚ) * (317 / 200)
        = 697717 / 2000000 := by norm_num
    linarith
  have hG : (0 : ℚ) ≤ 1 / (1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L) :=
    le_of_lt (one_div_pos.mpr hden)
  have hroute := GammaRouteMonotone.route_antitone hG hgamma
  have hnum : (19717 / 100000 : ℚ)
      < (1 / 2) / (1 + 2000000 / 1302283) := by norm_num
  linarith


end SplitMu500Horizon
