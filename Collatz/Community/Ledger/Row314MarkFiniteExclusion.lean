import Collatz.Community.Ledger.Row314FirstFloorCrossed
import Collatz.Community.Ledger.WalletFirstOriginalFloor
import Collatz.Community.Ledger.WalletGlobalMarkFailure
import Collatz.Community.Ledger.Row314PrimitiveJointFrontier

namespace CollatzConjecture.Row314MarkFiniteExclusion

open Row314CommonRank (parent)
open Row314NestedSiblingRule (Mark Base)
open ThreeHeightSixGateCertificates (value)

/-- The least companion-five Floor input at the exact `LowDonors` is
`WalletFirstOriginalFloor.first = 1460530`: every `x ≡ 2098 [MOD 2304]`
with literal `Floor LowDonors x` is at least it. This is the already
landed census theorem (`WalletFirstOriginalFloor.minimum`); the bound is
attained by `WalletFirstOriginalFloor.present`. -/
theorem floor_minimum {x : ℕ} (five : x % 2304 = 2098)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors x) :
    WalletFirstOriginalFloor.first ≤ x :=
  WalletFirstOriginalFloor.minimum five floor

/-- The least Floor donor itself has literal `Floor LowDonors`. -/
theorem floor_present :
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
      WalletFirstOriginalFloor.first :=
  WalletFirstOriginalFloor.present

/-- Both physical arms of the least Floor donor reach one, at shortcut
clocks 46 and 130 (`WalletGlobalMarkFailure.left/right`, landed). -/
theorem donor_arms :
    shortcutStep^[46] WalletFirstOriginalFloor.first = 1 ∧
    shortcutStep^[130] (9 * WalletFirstOriginalFloor.first - 1) = 1 :=
  ⟨WalletGlobalMarkFailure.left, WalletGlobalMarkFailure.right⟩

/-- Strict stock gap: at the exact stock weight, every other unraised kept
companion-five owner is strictly more expensive than the least Floor
donor. On Floor this is the checked minimum plus `parent h ≠ first`;
off Floor the kept price is at the middle or grade charge, at least
`2^65` times the positive physical amount. Landed as
`Row314FirstFloorCrossed.donor_stock_lt`. -/
theorem donor_stock_lt {h : ℕ} (five : h % 8 = 7)
    (exception : h % 32768 ≠ 20871)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (different : parent h ≠ WalletFirstOriginalFloor.first) :
    Row314BatchRetainedShield.stock WalletFirstOriginalFloor.first <
      Row314BatchRetainedShield.stock (parent h) :=
  Row314FirstFloorCrossed.donor_stock_lt five exception keep different

/-- If both arms of a kept companion-five owner reach one, the owner is
paid at the exact stock weight, via the two meetings with the donor arms
(clocks 46 and 130). Landed as the first component of
`Row314FirstFloorCrossed.paid_and_crossed_of_kept_five`. -/
theorem paid_of_both_arms {h : ℕ} (five : h % 8 = 7)
    (exception : h % 32768 ≠ 20871)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (lower : ShortcutReachesOne (parent h))
    (upper : ShortcutReachesOne (9 * parent h - 1)) :
    Row314CommonRank.Paid Row314BatchRetainedShield.stock h :=
  (Row314FirstFloorCrossed.paid_and_crossed_of_kept_five
    five exception keep lower upper).1

/-- Owner bound on an actual terminal: the selected owner's parent is at
most five times the terminal. Assembly from n-db9a76b89c, using
`Row314ActualTerminalBounds.bounds` with
`Row314GradedTerminalAudit.bounds_safe` (both sections of the landed
Community `Row314PrimitiveJointFrontier`). -/
theorem owner_le_five_terminal {h c : ℕ} (five : h % 8 = 7)
    (terminal : Row314CostedPointed.terminal h c) :
    parent h ≤ 5 * c := by
  obtain ⟨selected, chosen, used, _⟩ := terminal
  obtain ⟨actual, picked, header, address, _⟩ :=
    Row314CompFiveLocate.pick_spec (h / 8)
  have eq : selected = actual := Option.some.inj (chosen.symm.trans picked)
  subst selected
  obtain ⟨_, _, bound⟩ :=
    Row314ActualTerminalBounds.bounds Row314GradedTerminalAudit.bounds_safe used header
  have physical : value actual.claim.form actual.parameter = parent h :=
    address.trans (by unfold parent; omega)
  exact physical ▸ bound

/-- Every literal `Mark` witness has a selected actual owner at least one
of whose two physical arms does not reach one by shortcut steps. The
paid-field exclusion is `Row314FirstFloorCrossed.not_residual_of_both_arms`. -/
theorem mark_nonreacher {extra : ℕ → Prop} {c : ℕ} (m : Mark extra c) :
    ∃ h, h % 8 = 7 ∧ Row314CostedPointed.terminal h c ∧
      (¬ShortcutReachesOne (parent h) ∨
        ¬ShortcutReachesOne (9 * parent h - 1)) := by
  obtain ⟨_, h, _, res, five, used, _⟩ := m
  refine ⟨h, five, used, ?_⟩
  by_contra! both
  exact Row314FirstFloorCrossed.not_residual_of_both_arms five both.1 both.2 res

/-- Every literal `Mark` witness supplies a positive ordinary nonreacher
strictly below `45 * c`: the owner bound gives `parent h ≤ 5 * c`, so the
lower arm is at most `5 * c` and the upper arm `9 * parent h - 1` is
below `45 * c`. -/
theorem mark_nonreacher_below {extra : ℕ → Prop} {c : ℕ} (m : Mark extra c) :
    ∃ n, 0 < n ∧ n < 45 * c ∧ ¬ReachesOne n := by
  obtain ⟨h, five, terminal, bad⟩ := mark_nonreacher m
  have bound : parent h ≤ 5 * c := owner_le_five_terminal five terminal
  have positive : 0 < parent h := by unfold parent; omega
  rcases bad with lower | upper
  · exact ⟨parent h, positive, by omega,
      fun reaches => lower ((reachesOne_iff_shortcut _).mp reaches)⟩
  · exact ⟨9 * parent h - 1, by omega, by omega,
      fun reaches => upper ((reachesOne_iff_shortcut _).mp reaches)⟩

/-- Finite-base transfer, ordinary form: a verified base through `N`
(every positive `n ≤ N` reaches one) excludes every mark `c` with
`45 * c ≤ N + 1`, since the nonreacher from `mark_nonreacher_below` is
positive and below `45 * c`. -/
theorem no_mark_of_verified_base {extra : ℕ → Prop} {c N : ℕ}
    (verified : ∀ n, 0 < n → n ≤ N → ReachesOne n) (hc : 45 * c ≤ N + 1) :
    ¬Mark extra c := by
  intro m
  obtain ⟨n, positive, lt45, bad⟩ := mark_nonreacher_below m
  exact bad (verified n positive (by omega))

/-- Finite-base transfer, shortcut form. -/
theorem no_mark_of_verified_shortcut_base {extra : ℕ → Prop} {c N : ℕ}
    (verified : ∀ n, 0 < n → n ≤ N → ShortcutReachesOne n) (hc : 45 * c ≤ N + 1) :
    ¬Mark extra c := by
  intro m
  obtain ⟨h, five, terminal, bad⟩ := mark_nonreacher m
  have bound : parent h ≤ 5 * c := owner_le_five_terminal five terminal
  have positive : 0 < parent h := by unfold parent; omega
  rcases bad with lower | upper
  · exact lower (verified (parent h) positive (by omega))
  · exact upper (verified (9 * parent h - 1) (by omega) (by omega))


end CollatzConjecture.Row314MarkFiniteExclusion
