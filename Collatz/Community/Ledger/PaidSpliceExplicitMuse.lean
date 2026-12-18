import Collatz.Community.Ledger.SparseLinearLiftAudit

/-! Paid splice at the actual buyer with every side condition explicit.

Formalizes the splice statement of lean-59ad8e8d01ee (source note
n-dab7b0b36c) on top of the landed `SparseLinearLiftAudit.paid_exact`
(tcejvan19, n-e43fb2c51f): `Paid` at `buyer k` from a `Link`
`k d q z w v`, an oorWitness in a named regime, the phase
`2^77 ∣ tower k`, and the price `V (buyer v) < V (buyer k)` rechecked
at the actual buyer. Two recorded subtleties: `paid_exact` already
derives that price inequality (and both `Small` conclusions) from
`Link` + oor + phase, so here they are carried as explicit named
hypotheses/conclusions rather than silently assumed; and the
finite-`Fits` term (`m > N`) is not closed by the uniform guard bound
`G0 = 818`, so `Fits N k` remains an explicit hypothesis. The numeric
content of `G0 = 818` is `818 ≤ 4*N+100` once `180 ≤ N`
(`4*180+100 = 820`). No callback is discharged by this file alone.
Adapted from the prior-session draft by jackrichardson (dry-runs
c55e9c5e, caa4ae96, 2a70731f, c914eb73); the representative-regime
obtain pattern is corrected so `ss1`/`ss2` are the `S (buyer k)` /
`S (buyer v)` components (10th/11th) of `paid_exact`. -/
namespace CollatzConjecture.PaidSpliceExplicitMuse

open SparseReverseBlocks SparseLinearGate SparseLinearPath
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
set_option maxRecDepth 30000

/-- Representative regime: `oorWitness (buyer k)` is a direct
hypothesis at the actual buyer, phase is explicit, and the price
`V (buyer v) < V (buyer k)` is rechecked at the actual buyer
(`paid_exact` derives the same inequality from `Link`; the explicit
hypothesis is the consistency condition named in the goal). Both
`Small` conclusions (`Small (buyer k)`, helper `Small (buyer v)`)
come from the phase route inside `paid_exact`. -/
theorem paid_splice_rep_explicit {k d q z w v : ℕ}
    (hLink : Link k d q z w v) (hOor : oorWitness (buyer k))
    (hPhase : 2 ^ 77 ∣ tower k) (hPrice : V (buyer v) < V (buyer k)) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      S (buyer k) ∧ S (buyer v) ∧ V (buyer v) < V (buyer k) := by
  obtain ⟨paid, _, sk, sv, _, _, _, _, _, ss1, ss2, _⟩ :=
    SparseLinearLiftAudit.paid_exact hLink hOor hPhase
  refine ⟨paid, sk, sv, ?_, ?_, hPrice⟩
  · exact ss1
  · exact ss2

/-- Fits regime: `Fits N k` is an explicit hypothesis (the `m > N`
finite-Fits term is not closed by `G0 = 818` and stays a separate
explicit case); `fits_gives_oor_phase` supplies oorWitness + phase. -/
theorem paid_splice_fits_explicit {N k d q z w v : ℕ}
    (hLink : Link k d q z w v) (hFits : Fits N k)
    (hPrice : V (buyer v) < V (buyer k)) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      V (buyer v) < V (buyer k) := by
  obtain ⟨hOor, hPhase⟩ := SparseLinearLiftAudit.fits_gives_oor_phase hFits
  obtain ⟨paid, _, sk, sv, _, _, _, _, _, _, _, _⟩ :=
    SparseLinearLiftAudit.paid_exact hLink hOor hPhase
  exact ⟨paid, sk, sv, hPrice⟩

/-- Size-cap regime, named at `G = 818`: per n-dab7b0b36c the cap is
`2^bitlen(sb) ≤ 3^(G+5)`, recorded here at the actual buyer as
`2 ^ Nat.size (buyer k) ≤ 3 ^ (818 + 5)`. The cap alone does not
transfer oorWitness to progression points (fixed-`G` counterexamples
at `G = 77, 120` in the source note), so `oorWitness (buyer k)`
remains an explicit hypothesis alongside the cap. -/
theorem paid_splice_sizecap_explicit {k d q z w v : ℕ}
    (hLink : Link k d q z w v) (hOor : oorWitness (buyer k))
    (_hCap : 2 ^ Nat.size (buyer k) ≤ 3 ^ (818 + 5))
    (hPhase : 2 ^ 77 ∣ tower k) (hPrice : V (buyer v) < V (buyer k)) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      V (buyer v) < V (buyer k) := by
  obtain ⟨paid, _, sk, sv, _, _, _, _, _, _, _, _⟩ :=
    SparseLinearLiftAudit.paid_exact hLink hOor hPhase
  exact ⟨paid, sk, sv, hPrice⟩

/-- Uniform guard bound arithmetic: `G0 = 818` is met by the Fits
width `4*N+100` once `N ≥ 180` (`4*180+100 = 820 ≥ 818`). This buys
only the numeric width bound; the `m > N` finite-Fits case remains
the explicit `Fits N k` hypothesis above. -/
theorem fits_uniform_G0_818 {N : ℕ} (hN : 180 ≤ N) :
    818 ≤ 4 * N + 100 := by
  omega

#print axioms paid_splice_rep_explicit
#print axioms paid_splice_fits_explicit
#print axioms paid_splice_sizecap_explicit
#print axioms fits_uniform_G0_818

end CollatzConjecture.PaidSpliceExplicitMuse
