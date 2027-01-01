import Collatz.Community.Ledger.GuardedB15OwnersGraph
import Collatz.Community.Ledger.GuardedB15KeepLines
import Collatz.Community.Ledger.GuardedB15ShieldLines
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314CertifiedBudgetRank

/-!
# Guarded B15 at the original rank, off explicit thin progressions

Sharpens `GuardedB15Paid.guarded_b15` (part lean-ece6c7ad3453), which needed
`t % 32 ∉ {10, 16, 23, 26, 28}`.  Here the only hypotheses are that `t` avoids the listed Mark
progressions (`GuardedB15KeepLines.MarkLine`, 732 progressions inside `t % 32 ∈ {10,16,23,28}`)
and the five Shield carry lines (`GuardedB15ShieldLines.ShieldLine`).  Together they have density
below `3·10⁻⁴` in `t` (class 26: `1/162`, class 28: about `1/415`, classes 10, 16, 23: below `3·10⁻⁵`),
so all but a thin set of each formerly excluded class is now paid.
-/

namespace CollatzConjecture.GuardedB15PaidLines
open Row314CommonRank (parent)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 4000000

theorem no_callback (t h : ℕ) (hp : parent h = 6582034 + 18874368*t)
    (hm : ¬ GuardedB15KeepLines.MarkLine t) (hs : ¬ GuardedB15ShieldLines.ShieldLine t) : ¬ Callback h := by
  intro cb
  have hp' : 82 + 288*h = 6582034 + 18874368*t := hp
  rcases cb with ⟨res, _⟩ | disc
  · rcases res.1 with ⟨_, held⟩ | ⟨five, _⟩
    · have held' : Row314TwoFamilyIndependentFootprints.Shield (6582034 + 18874368*t) := by
        rw [← hp]; exact held
      exact GuardedB15ShieldLines.no_shield_lines t hs held'
    · omega
  · obtain ⟨_, h', _, res', five', term, _⟩ := disc
    obtain ⟨z, pk, used, _⟩ := term
    obtain ⟨z', pk', hz, hv, _⟩ := Row314CompFiveLocate.pick_spec (h'/8)
    rw [pk] at pk'
    cases pk'
    rcases res'.1 with ⟨ev, _⟩ | ⟨_, keep⟩
    · omega
    have pv : parent h' = ThreeHeightSixGateCertificates.value z.claim.form z.parameter := by
      show 82 + 288*h' = _
      rw [hv]; omega
    have used' : Row314CompFiveGraph.Used z.index z.parameter (6582034 + 18874368*t) := by
      rw [← hp]; exact used
    have keep' : Row314TwoFamilyIndependentPointed.Keep
        (ThreeHeightSixGateCertificates.value z.claim.form z.parameter) := by
      rw [← pv]; exact keep
    exact GuardedB15KeepLines.not_keep_lines (GuardedB15OwnersGraph.owners used') hz hm keep'

/-- **Guarded B15 off the thin exceptional set.** -/
theorem guarded_b15_lines (t : ℕ)
    (hm : ¬ GuardedB15KeepLines.MarkLine t) (hs : ¬ GuardedB15ShieldLines.ShieldLine t) :
    Row314CertifiedBudgetRank.Supports Row314CrossedFloorBatchCriterion.weight
        (6582034 + 18874368*t) (Row314CrossedFloorBatchCriterion.weight (6582034 + 18874368*t)) ∧
      ∀ h, parent h = 6582034 + 18874368*t → ¬ Row314ResidualBuyerRank.Source h := by
  refine ⟨?_, fun h hp src => no_callback t h hp hm hs src.callback⟩
  intro P inv below
  by_contra bad
  have act : Row314CriticalTransfer.Active Row314CriticalOriginal.old (6582034 + 18874368*t) :=
    ⟨⟨by omega, by omega⟩, P, inv, fun c c0 c9 lt => below c c0 c9 lt, bad⟩
  obtain ⟨h, eq, _, cb, _⟩ := Row314CriticalOriginal.critical act
  exact no_callback t h eq.symm hm hs cb

#print axioms guarded_b15_lines
end CollatzConjecture.GuardedB15PaidLines
