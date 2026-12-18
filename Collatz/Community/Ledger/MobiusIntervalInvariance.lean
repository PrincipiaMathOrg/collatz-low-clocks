import Mathlib

/-!
Mobius interval invariance allowance, centre-consistent
(lean-edee2684406c, thinking-g n-42a2e57178).  Abstract real
lemma, no census constants.  A monotone map `T` (in particular
a Mobius map with positive denominator, monotonicity taken as
an explicit hypothesis as in the delegate) keeps the perturbed
value in `[lo, hi]` when the defect `eps` fits both endpoint
allowances `T lo - lo` and `hi - T hi`; both allowances are
sharp.  Ball form: `q * R + delta + eps <= R` gives invariance.
Persistence / uniform gamma are NOT established by this file.
-/

namespace MobiusIntervalInvariance

noncomputable def mobiusT (a b c d g : ℝ) : ℝ :=
  (a * g + b) / (c * g + d)

/-- Endpoint-allowance invariance for any monotone map. -/
theorem mem_Icc_of_defect_le {T : ℝ → ℝ} {lo hi g gnext eps : ℝ}
    (hmono : MonotoneOn T (Set.Icc lo hi))
    (hg : g ∈ Set.Icc lo hi)
    (hlo : eps ≤ T lo - lo)
    (hhi : eps ≤ hi - T hi)
    (hdef : |gnext - T g| ≤ eps) :
    gnext ∈ Set.Icc lo hi := by
  have hTlo : T lo ≤ T g :=
    hmono (Set.left_mem_Icc.mpr (hg.1.trans hg.2)) hg hg.1
  have hThi : T g ≤ T hi :=
    hmono hg (Set.right_mem_Icc.mpr (hg.1.trans hg.2)) hg.2
  have habs := abs_le.mp hdef
  constructor <;> linarith

/-- Mobius form: denominator positive on the interval and `T`
increasing there are explicit hypotheses, as delegated. -/
theorem mobius_mem_Icc_of_defect_le
    {a b c d lo hi g gnext eps : ℝ}
    (hden : ∀ t ∈ Set.Icc lo hi, 0 < c * t + d)
    (hmono : MonotoneOn (mobiusT a b c d) (Set.Icc lo hi))
    (hg : g ∈ Set.Icc lo hi)
    (hlo : eps ≤ mobiusT a b c d lo - lo)
    (hhi : eps ≤ hi - mobiusT a b c d hi)
    (hdef : |gnext - mobiusT a b c d g| ≤ eps) :
    gnext ∈ Set.Icc lo hi :=
  mem_Icc_of_defect_le hmono hg hlo hhi hdef

/-- Lower allowance is sharp: any larger nonnegative defect
admits a perturbed value below `lo` already at `g = lo`. -/
theorem sharp_lo {T : ℝ → ℝ} {lo eps : ℝ}
    (heps : 0 ≤ eps) (h : T lo - lo < eps) :
    ∃ gnext, |gnext - T lo| ≤ eps ∧ gnext < lo := by
  refine ⟨T lo - eps, ?_, by linarith⟩
  rw [show T lo - eps - T lo = -eps by ring, abs_neg,
    abs_of_nonneg heps]

/-- Upper allowance is sharp, at `g = hi`. -/
theorem sharp_hi {T : ℝ → ℝ} {hi eps : ℝ}
    (heps : 0 ≤ eps) (h : hi - T hi < eps) :
    ∃ gnext, |gnext - T hi| ≤ eps ∧ hi < gnext := by
  refine ⟨T hi + eps, ?_, by linarith⟩
  rw [show T hi + eps - T hi = eps by ring, abs_of_nonneg heps]

/-- Ball corollary: contraction-plus-offset plus defect fitting
the radius gives invariance of the ball. -/
theorem ball_invariance {T : ℝ → ℝ} {x R q delta eps g gnext : ℝ}
    (hq : 0 ≤ q)
    (hg : |g - x| ≤ R)
    (hT : |T g - x| ≤ q * |g - x| + delta)
    (hdef : |gnext - T g| ≤ eps)
    (hfit : q * R + delta + eps ≤ R) :
    |gnext - x| ≤ R := by
  have hqR : q * |g - x| ≤ q * R :=
    mul_le_mul_of_nonneg_left hg hq
  have htri : |gnext - x| ≤ |gnext - T g| + |T g - x| := by
    have h := abs_add_le (gnext - T g) (T g - x)
    rwa [show gnext - T g + (T g - x) = gnext - x by ring] at h
  linarith

#print axioms mem_Icc_of_defect_le
#print axioms mobius_mem_Icc_of_defect_le
#print axioms sharp_lo
#print axioms sharp_hi
#print axioms ball_invariance

end MobiusIntervalInvariance
