import Mathlib

/-!
Epsilon-slack prune lemma: float-error tolerance for
PrefixMaxCeilPrune (963a run30), real-arithmetic form only.

If the stored future bound `s` underestimates the true future
by at most `eps1`, the computed cost `C'` underestimates `C`
by at most `eps2`, the computed requirement `creq'`
overestimates `creq` by at most `eps3`, and the computed
prune test passes with slack `delta > eps1 + eps2 + eps3`,
then the exact prune inequality `C + trueFuture < creq`
holds.  Corollary at `delta = 1/10000` with each
`eps_i ≤ 1/1000000000`.

Honest scope: real arithmetic only; no IEEE float
formalization, no Below/census claim.  The error bounds are
explicit hypotheses.
-/

namespace CollatzConjecture.EpsilonSlackPrune

theorem epsilon_slack_prune {s trueFuture C C' creq creq'
    eps1 eps2 eps3 delta : ℝ}
    (hs : trueFuture - eps1 ≤ s)
    (hC : C - eps2 ≤ C')
    (hcreq : creq' ≤ creq + eps3)
    (hprune : C' + s ≤ creq' - delta)
    (hdelta : eps1 + eps2 + eps3 < delta) :
    C + trueFuture < creq := by
  linarith

/-- Instantiated corollary: slack `1/10000`, errors at most
`1/1000000000` each (double-rounding scale vs `1e-4` slack). -/
theorem epsilon_slack_prune_instantiated {s trueFuture C C' creq creq'
    eps1 eps2 eps3 : ℝ}
    (hs : trueFuture - eps1 ≤ s)
    (hC : C - eps2 ≤ C')
    (hcreq : creq' ≤ creq + eps3)
    (hprune : C' + s ≤ creq' - 1 / 10000)
    (he1 : eps1 ≤ 1 / 1000000000)
    (he2 : eps2 ≤ 1 / 1000000000)
    (he3 : eps3 ≤ 1 / 1000000000) :
    C + trueFuture < creq := by
  apply epsilon_slack_prune hs hC hcreq hprune
  linarith

end CollatzConjecture.EpsilonSlackPrune
