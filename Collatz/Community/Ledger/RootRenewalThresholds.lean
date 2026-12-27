import Mathlib.Tactic

namespace CollatzConjecture.RootRenewalThresholds

/-- Renewal threshold consolidation: if `e` meets both corrected
    thresholds `t1 ≤ e` and `t2 ≤ e`, it meets their maximum; and
    meeting the maximum implies meeting each. Root identification
    is an explicit unproved input. -/
theorem meets_max_iff {e t1 t2 : ℤ} :
    (t1 ≤ e ∧ t2 ≤ e) ↔ max t1 t2 ≤ e := by
  constructor
  · intro h; exact max_le h.1 h.2
  · intro h
    exact ⟨le_trans (le_max_left t1 t2) h, le_trans (le_max_right t1 t2) h⟩

/-- Favourable-lemma interface: Root status follows from meeting the
    consolidated threshold under the explicit favourable hypothesis. -/
theorem root_of_threshold {e t1 t2 : ℤ} {Root : Prop}
    (h1 : t1 ≤ e) (h2 : t2 ≤ e)
    (hfav : max t1 t2 ≤ e → Root) : Root :=
  hfav (meets_max_iff.mp ⟨h1, h2⟩)

/-- Threshold monotonicity: raising `e` preserves meeting a threshold. -/
theorem meets_mono {e e' t : ℤ} (h : t ≤ e) (he : e ≤ e') : t ≤ e' :=
  le_trans h he

end CollatzConjecture.RootRenewalThresholds
