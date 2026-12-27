import Mathlib.Tactic

/-!
# Ballot ratio bounds giving diagonal `q* ≤ 0.68` (E1a arithmetic core)

With `q = r * p1 + (1 - r) * p0`, `0 ≤ r ≤ 0.64`, `0 ≤ p1 ≤ 0.85`,
`0 ≤ p0 ≤ 0.375`, one gets `q ≤ 0.679 ≤ 0.68`.  The ballot ratio
bounds themselves are explicit hypotheses here; the weighted-μ
sigma-finiteness repair and the derivation of the ratio bounds from
the ballot process are not formalised in this file.
-/

namespace CollatzConjecture.BallotRatioBound

theorem q_le {r p1 p0 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 0.64)
    (hp10 : 0 ≤ p1) (hp1 : p1 ≤ 0.85)
    (hp00 : 0 ≤ p0) (hp0 : p0 ≤ 0.375) :
    r * p1 + (1 - r) * p0 ≤ 0.679 := by
  have h1 : r * p1 ≤ 0.64 * 0.85 :=
    mul_le_mul hr hp1 hp10 (by norm_num)
  have h2 : (1 - r) * p0 ≤ (1 - r) * 0.375 :=
    mul_le_mul_of_nonneg_left hp0 (by linarith)
  nlinarith

theorem q_le_068 {r p1 p0 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 0.64)
    (hp10 : 0 ≤ p1) (hp1 : p1 ≤ 0.85)
    (hp00 : 0 ≤ p0) (hp0 : p0 ≤ 0.375) :
    r * p1 + (1 - r) * p0 ≤ 0.68 :=
  le_trans (q_le hr0 hr hp10 hp1 hp00 hp0) (by norm_num)

theorem q_le_low {r p1 p0 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 0.45)
    (hp10 : 0 ≤ p1) (hp1 : p1 ≤ 0.85)
    (hp00 : 0 ≤ p0) (hp0 : p0 ≤ 0.375) :
    r * p1 + (1 - r) * p0 ≤ 0.58875 := by
  have h1 : r * p1 ≤ 0.45 * 0.85 :=
    mul_le_mul hr hp1 hp10 (by norm_num)
  have h2 : (1 - r) * p0 ≤ (1 - r) * 0.375 :=
    mul_le_mul_of_nonneg_left hp0 (by linarith)
  nlinarith

/-- Sup version over heights `h`, with ballot ratios as hypotheses. -/
theorem qstar_le {ι : Type*} {r p1 p0 : ι → ℝ}
    (hr0 : ∀ h, 0 ≤ r h) (hr : ∀ h, r h ≤ 0.64)
    (hp10 : ∀ h, 0 ≤ p1 h) (hp1 : ∀ h, p1 h ≤ 0.85)
    (hp00 : ∀ h, 0 ≤ p0 h) (hp0 : ∀ h, p0 h ≤ 0.375) (h : ι) :
    r h * p1 h + (1 - r h) * p0 h ≤ 0.68 :=
  q_le_068 (hr0 h) (hr h) (hp10 h) (hp1 h) (hp00 h) (hp0 h)

#print axioms q_le
#print axioms qstar_le

end CollatzConjecture.BallotRatioBound
