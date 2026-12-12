import Collatz.Community.Ledger.TriplingBandWalletWalks
import Collatz.Community.Ledger.TriplingShortcutHeightGrowth
import Collatz.Community.Ledger.TriplingLegacyHeightCap

namespace CollatzConjecture.TriplingHorizonBandWallet

open Function TriplingBandWalletWalks TriplingShortcutHeightGrowth TriplingLegacyHeightCap
open TriplingOrbitComponentResidual (Join upper)
open TriplingShortAncestorResidual (search search_iff shortAncestor reverse_search_eq)

theorem prefix_at_horizon {B x j : ℕ} (clk : j ≤ horizon B) (init : x+1 ≤ 9*B) :
    Prefix (heightCap B) x (shortcutStep^[j] x) := by
  refine ⟨j, rfl, fun i hi => ?_⟩
  exact (Nat.le_succ _).trans (prefix_le_height (hi.trans clk) init)

theorem forwardCheck_walletPath {B x : ℕ} (pos : 0 < x) (init : x+1 ≤ 9*B)
    (check : ResistantTwoBlockNative.forwardCheck B x = true) :
    WalletPath B (heightCap B) x := by
  obtain ⟨j, jc, py, fee⟩ := (ResistantTwoBlockNative.forwardCheck_true ..).mp check
  exact walletPath_of_paid_prefix pos py fee (Or.inl (prefix_at_horizon jc init))

theorem search_walletPath {B x t : ℕ} (pos : 0 < x) (clk : t ≤ horizon B)
    (check : search B t x = true) : WalletPath B (heightCap B) x := by
  obtain ⟨y,j,py,fee,steps,hit⟩ := (search_iff ..).mp check
  have init : y+1 ≤ 9*B := by omega
  have rev := prefix_at_horizon (steps.trans clk) init
  rw [hit] at rev
  exact walletPath_of_paid_prefix pos py fee (Or.inr rev)

theorem shortAncestor_walletPath {B x : ℕ} (pos : 0 < x)
    (check : shortAncestor B x = true) : WalletPath B (heightCap B) x := by
  rw [← reverse_search_eq] at check
  exact search_walletPath pos (le_rfl : horizon B ≤ horizon B) check

theorem join_of_paired_search {B t₁ t₂ : ℕ} (pos : 0 < B)
    (clk₁ : t₁ ≤ horizon B) (clk₂ : t₂ ≤ horizon B)
    (lo : search B t₁ B = true) (hi : search B t₂ (upper B) = true) :
    Join B (heightCap B) :=
  join_of_walletPaths (search_walletPath pos clk₁ lo)
    (search_walletPath (by change 0 < 9*B-1; omega) clk₂ hi)

#print axioms forwardCheck_walletPath
#print axioms join_of_paired_search

end CollatzConjecture.TriplingHorizonBandWallet
