import Mathlib.Tactic

namespace CollatzConjecture.DeltaTermChecker

/-- A pair term: left/right coverage masks and the claimed merged
    coverage, as finite sets of classes. -/
structure PairTerm where
  maskL : Finset ℕ
  maskR : Finset ℕ
  cov : Finset ℕ

/-- Checker for one pair term: claimed coverage must lie in the
    intersection of the two masks (merge bridge interface). -/
def checkTerm (t : PairTerm) : Bool :=
  decide (t.cov ⊆ t.maskL ∩ t.maskR)

theorem checkTerm_sound {t : PairTerm} (h : checkTerm t = true) :
    t.cov ⊆ t.maskL ∧ t.cov ⊆ t.maskR := by
  unfold checkTerm at h
  rw [decide_eq_true_eq] at h
  constructor
  · exact h.trans Finset.inter_subset_left
  · exact h.trans Finset.inter_subset_right

/-- Frontier checker: every frontier node's path-OR mask is full
    (contains the target class set). -/
def checkFrontier (frontier : Finset ℕ) (pathMask : ℕ → Finset ℕ)
    (target : Finset ℕ) : Bool :=
  decide (∀ node ∈ frontier, target ⊆ pathMask node)

theorem checkFrontier_sound {frontier : Finset ℕ}
    {pathMask : ℕ → Finset ℕ} {target : Finset ℕ}
    (h : checkFrontier frontier pathMask target = true)
    {node : ℕ} (hnode : node ∈ frontier) :
    target ⊆ pathMask node := by
  unfold checkFrontier at h
  rw [decide_eq_true_eq] at h
  exact h node hnode

/-- Saturation soundness: if the frontier check passes and the
    mask-to-active bridge hypothesis holds (every class in a node's
    path mask is active at that node), then every target class is
    active at every frontier node: frontier full implies subtree
    coverage.  The bridge is an explicit hypothesis. -/
theorem saturation_sound {frontier : Finset ℕ}
    {pathMask : ℕ → Finset ℕ} {target : Finset ℕ}
    {active : ℕ → ℕ → Prop}
    (hcheck : checkFrontier frontier pathMask target = true)
    (hbridge : ∀ node c, c ∈ pathMask node → active node c)
    {node : ℕ} (hnode : node ∈ frontier) :
    ∀ c ∈ target, active node c := by
  intro c hc
  exact hbridge node c (checkFrontier_sound hcheck hnode hc)

/-- Combined checker: a list of pair terms all pass and the frontier
    is full; then coverage conclusions and active conclusions hold
    simultaneously. -/
theorem combined_sound {terms : List PairTerm} {frontier : Finset ℕ}
    {pathMask : ℕ → Finset ℕ} {target : Finset ℕ}
    {active : ℕ → ℕ → Prop}
    (hterms : ∀ t ∈ terms, checkTerm t = true)
    (hcheck : checkFrontier frontier pathMask target = true)
    (hbridge : ∀ node c, c ∈ pathMask node → active node c) :
    (∀ t ∈ terms, t.cov ⊆ t.maskL ∧ t.cov ⊆ t.maskR)
      ∧ ∀ node ∈ frontier, ∀ c ∈ target, active node c := by
  constructor
  · intro t ht
    exact checkTerm_sound (hterms t ht)
  · intro node hnode c hc
    exact saturation_sound hcheck hbridge hnode c hc

end CollatzConjecture.DeltaTermChecker
