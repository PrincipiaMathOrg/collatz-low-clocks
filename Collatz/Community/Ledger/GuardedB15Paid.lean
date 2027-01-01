import Collatz.Community.Ledger.GuardedB15OwnersGraph
import Collatz.Community.Ledger.GuardedB15Keep
import Collatz.Community.Ledger.GuardedB15ShieldOff
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314CertifiedBudgetRank

/-!
# Guarded B15 at the original rank, `t % 32 ∉ {10, 16, 23, 26, 28}`

Part lean-ece6c7ad3453 (n-fd6de1f00f, n-8a41b3e590).  With `B t = 6582034 + 18874368 t` and
`W = Row314CrossedFloorBatchCriterion.weight`, for `t % 32` outside `{10,16,23,26,28}`:
`Supports W (B t) (W (B t))`, and no `h` with `parent h = B t` is a
`Row314ResidualBuyerRank.Source`.

Both reduce to `¬Callback h` for `parent h = B t`:
* the Residual branch needs `Shield (B t)` (`h` is even), refuted by
  `GuardedB15ShieldOff.no_shield_off`;
* the Discounted branch needs a CompFive `Used` path ending at `B t` whose start
  `value (header z.index).form z.parameter = parent h'` is `Keep`; the start lies on an owner
  family (`GuardedB15OwnersGraph.owners`) and is not `Keep` (`GuardedB15Keep.not_keep`).
Then `Row314CriticalOriginal.critical` gives `Supports`.
-/

namespace CollatzConjecture.GuardedB15Paid
open Row314CommonRank (parent)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 4000000

theorem no_callback (t h : ℕ) (hp : parent h = 6582034 + 18874368*t)
    (h10 : t % 32 ≠ 10) (h16 : t % 32 ≠ 16) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26)
    (h28 : t % 32 ≠ 28) : ¬ Callback h := by
  intro cb
  have hp' : 82 + 288*h = 6582034 + 18874368*t := hp
  rcases cb with ⟨res, _⟩ | disc
  · rcases res.1 with ⟨_, held⟩ | ⟨five, _⟩
    · have held' : Row314TwoFamilyIndependentFootprints.Shield (6582034 + 18874368*t) := by
        rw [← hp]; exact held
      exact GuardedB15ShieldOff.no_shield_off t h23 h26 h28 held'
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
    exact GuardedB15Keep.not_keep (GuardedB15OwnersGraph.owners used') hz
      h10 h16 h23 h26 h28 keep'

/-- **Guarded B15, 27/32.** -/
theorem guarded_b15 (t : ℕ)
    (h10 : t % 32 ≠ 10) (h16 : t % 32 ≠ 16) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26)
    (h28 : t % 32 ≠ 28) :
    Row314CertifiedBudgetRank.Supports Row314CrossedFloorBatchCriterion.weight
        (6582034 + 18874368*t) (Row314CrossedFloorBatchCriterion.weight (6582034 + 18874368*t)) ∧
      ∀ h, parent h = 6582034 + 18874368*t → ¬ Row314ResidualBuyerRank.Source h := by
  refine ⟨?_, fun h hp src => no_callback t h hp h10 h16 h23 h26 h28 src.callback⟩
  intro P inv below
  by_contra bad
  have act : Row314CriticalTransfer.Active Row314CriticalOriginal.old (6582034 + 18874368*t) :=
    ⟨⟨by omega, by omega⟩, P, inv, fun c c0 c9 lt => below c c0 c9 lt, bad⟩
  obtain ⟨h, eq, _, cb, _⟩ := Row314CriticalOriginal.critical act
  exact no_callback t h eq.symm h10 h16 h23 h26 h28 cb

#print axioms guarded_b15
end CollatzConjecture.GuardedB15Paid
