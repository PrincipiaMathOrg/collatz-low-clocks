import Mathlib
import Collatz.Community.Ledger.SplitMu490
import Collatz.Community.Ledger.GammaRouteMonotone

/-! SplitMu490 finite horizon (delegate lean-45be050fe616,
companion to SplitMu490 landed 2578bf39 and GammaRouteMonotone
landed 1f748c04).  The Phi-range error (1333/50)/(2500 * sum S)
in SplitMu490.ratio_le, with Phi range 8.46-(-18.20)=1333/50 as
an explicit hypothesis, is at most 1/100000 once sum S >= 5332/5,
so at that horizon the ratio is at most 22041/100000 and, under
the explicit log hypothesis L <= 317/200, Gamma <=
20000000/13013003 < 1.53693 and route > 0.19708.
Abstract-conditional ONLY: the finite check n-f1661b2a5d behind
the block hypothesis and the log/Gamma bridge are explicit
hypotheses/outside Lean; Gamma is NOT established in Lean.
No S cover/StepOnS/Q(B)/persistence.  Consumer: StepOnS/Q(B)
tail transfer.  Draft lean-c 2026-12-18. -/

namespace SplitMu490Horizon

/-- Phi-range error threshold: at total S at least 5332/5 the
error term of SplitMu490.ratio_le with range 1333/50 is at most
1/100000, with equality at 5332/5. -/
theorem error_le {T : ℚ} (hT : 5332 / 5 ≤ T) :
    (1333 / 50) / (2500 * T) ≤ 1 / 100000 := by
  have hpos : (0 : ℚ) < 2500 * T := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Exact threshold arithmetic. -/
theorem horizon_arith :
    (1333 / 50 : ℚ) / (2500 * (5332 / 5)) = 1 / 100000
      ∧ (551 / 2500 : ℚ) + 1 / 100000 = 22041 / 100000
      ∧ (1 : ℚ) / (1 - 22041 / 100000 * (317 / 200))
          = 20000000 / 13013003
      ∧ (20000000 / 13013003 : ℚ) < 153693 / 100000
      ∧ ¬ (20000000 / 13013003 : ℚ) < 153692 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 20000000 / 13013003)
          = 13013003 / 66026006
      ∧ (19708 / 100000 : ℚ) < 13013003 / 66026006
      ∧ ¬ (19709 / 100000 : ℚ) < 13013003 / 66026006 := by
  norm_num

/-- Combined finite-horizon transfer.  Block inequality,
Phi range, nonneg total A, total S at least 5332/5 and the log
bound are all explicit hypotheses; the finite check and the
log/Gamma bridge are NOT proved here. -/
theorem horizon_transfer {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    {L : ℚ}
    (hblock : ∀ i < n, (2500 * A i - 600 * S i : ℚ) + 49 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 1333 / 50)
    (hA : 0 ≤ ∑ i ∈ Finset.range n, (A i : ℚ))
    (hT : 5332 / 5 ≤ ∑ i ∈ Finset.range n, (S i : ℚ))
    (hL : 0 ≤ L) (hL0 : L ≤ 317 / 200) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) ≤ 22041 / 100000
      ∧ 1 / (1 - ((∑ i ∈ Finset.range n, (A i : ℚ))
            / (∑ i ∈ Finset.range n, (S i : ℚ))) * L)
          ≤ 20000000 / 13013003
      ∧ (19708 / 100000 : ℚ)
          < (1 / 2) / (1 + 1 / (1 - ((∑ i ∈ Finset.range n,
              (A i : ℚ)) / (∑ i ∈ Finset.range n,
              (S i : ℚ))) * L)) := by
  have hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ) := by
    linarith
  have hratio := SplitMu490.ratio_le hblock hrange hSpos
  have herr := error_le hT
  have hr_le : (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 22041 / 100000 := by linarith
  have hr_nonneg : 0 ≤ (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ)) :=
    div_nonneg hA (le_of_lt hSpos)
  have hpole : (22041 / 100000 : ℚ) * (317 / 200) < 1 := by
    norm_num
  have hgamma := GammaRouteMonotone.gamma_mono hr_nonneg hr_le
    hL hL0 hpole
  have heq : (1 : ℚ) / (1 - 22041 / 100000 * (317 / 200))
      = 20000000 / 13013003 := by norm_num
  rw [heq] at hgamma
  refine ⟨hr_le, hgamma, ?_⟩
  have hmul : ((∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))) * L
      ≤ 22041 / 100000 * (317 / 200) :=
    mul_le_mul hr_le hL0 hL (le_trans hr_nonneg hr_le)
  have hden : (0 : ℚ) < 1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L := by
    have hval : (22041 / 100000 : ℚ) * (317 / 200)
        = 6986997 / 20000000 := by norm_num
    linarith
  have hG : (0 : ℚ) ≤ 1 / (1 - ((∑ i ∈ Finset.range n,
        (A i : ℚ)) / (∑ i ∈ Finset.range n, (S i : ℚ))) * L) :=
    le_of_lt (one_div_pos.mpr hden)
  have hroute := GammaRouteMonotone.route_antitone hG hgamma
  have hnum : (19708 / 100000 : ℚ)
      < (1 / 2) / (1 + 20000000 / 13013003) := by norm_num
  linarith

end SplitMu490Horizon
