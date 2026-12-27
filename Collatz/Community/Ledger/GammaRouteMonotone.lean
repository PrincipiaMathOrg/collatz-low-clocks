import Mathlib

/-! Gamma/route monotonicity (delegate lean-3b8ec416894b,
SplitMu485 companion; SplitMu485 landed e4b1e85c has only the
mu = 97/200 instance).  Abstract rational algebra: Gamma =
1/(1 - r*L) is monotone in the ratio r = A/S and the log
bound L, and route = (1/2)/(1 + Gamma) is antitone in Gamma.
Explicit hypotheses only: neither the finite check behind
r <= 1103/5000 nor a log2(3) bound is proved here; Gamma is
NOT established in Lean.  Consumer: mu-ladder / StepOnS-Q(B)
tail transfer between rungs.  Draft lean-c 2026-12-18. -/

namespace GammaRouteMonotone

/-- Gamma monotonicity: enlarging the ratio bound or the log
bound (staying below the pole r0 * L0 < 1) enlarges Gamma. -/
theorem gamma_mono {r r0 L L0 : ℚ}
    (hr : 0 ≤ r) (hr0 : r ≤ r0)
    (hL : 0 ≤ L) (hL0 : L ≤ L0)
    (hpole : r0 * L0 < 1) :
    1 / (1 - r * L) ≤ 1 / (1 - r0 * L0) := by
  have hmul : r * L ≤ r0 * L0 :=
    mul_le_mul hr0 hL0 hL (le_trans hr hr0)
  have hden : 0 < 1 - r0 * L0 := by linarith
  have hle : 1 - r0 * L0 ≤ 1 - r * L := by linarith
  exact one_div_le_one_div_of_le hden hle

/-- Route antitonicity: a larger Gamma gives a smaller
route value (1/2)/(1 + Gamma). -/
theorem route_antitone {G G0 : ℚ}
    (hG : 0 ≤ G) (hGG0 : G ≤ G0) :
    (1 / 2) / (1 + G0) ≤ (1 / 2) / (1 + G) := by
  have h1 : (0 : ℚ) < 1 + G := by linarith
  have h2 : (0 : ℚ) < 1 + G0 := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- Combined transfer at the SplitMu485 rung: from explicit
hypotheses r <= 1103/5000 and L <= 317/200 (finite check and
log bound NOT proved here), Gamma <= 1000000/650349 and
route > 0.19703, crossing 0.197. -/
theorem splitmu485_transfer {r L : ℚ}
    (hr : 0 ≤ r) (hr0 : r ≤ 1103 / 5000)
    (hL : 0 ≤ L) (hL0 : L ≤ 317 / 200) :
    1 / (1 - r * L) ≤ 1000000 / 650349
      ∧ (19703 / 100000 : ℚ)
        < (1 / 2) / (1 + 1 / (1 - r * L)) := by
  have hpole : (1103 / 5000 : ℚ) * (317 / 200) < 1 := by norm_num
  have hgamma := gamma_mono hr hr0 hL hL0 hpole
  have heq : (1 : ℚ) / (1 - 1103 / 5000 * (317 / 200))
      = 1000000 / 650349 := by norm_num
  rw [heq] at hgamma
  refine ⟨hgamma, ?_⟩
  have hmul : r * L ≤ 1103 / 5000 * (317 / 200) :=
    mul_le_mul hr0 hL0 hL (le_trans hr hr0)
  have hden : (0 : ℚ) < 1 - r * L := by
    have : (1103 / 5000 : ℚ) * (317 / 200) = 349651 / 1000000 := by
      norm_num
    linarith
  have hG : (0 : ℚ) ≤ 1 / (1 - r * L) :=
    le_of_lt (one_div_pos.mpr hden)
  have hroute := route_antitone hG hgamma
  have hnum : (19703 / 100000 : ℚ)
      < (1 / 2) / (1 + 1000000 / 650349) := by norm_num
  linarith

#print axioms gamma_mono
#print axioms route_antitone
#print axioms splitmu485_transfer

end GammaRouteMonotone
