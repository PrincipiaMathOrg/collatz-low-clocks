import Collatz.Community.Ledger.TriplingBandWalletWalks
import Collatz.Community.Ledger.TriplingShortcutHeightGrowth
import Collatz.Community.Ledger.TriplingLegacyHeightCap

namespace CollatzConjecture.TriplingOneBlockBandWallet

open Function TriplingBandWalletWalks TriplingShortcutHeightGrowth TriplingLegacyHeightCap
open TriplingOrbitComponentResidual (upper)
open TriplingExactWordDecision (Buys bank bank_iff bounds)
open private halves from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

private theorem halving_prefix (d j x : ℕ) (clock : j ≤ d) :
    shortcutStep^[j] (2^d*x) = 2^(d-j)*x := by
  have f : 2^d*x = 2^j*(2^(d-j)*x) := by
    conv_lhs => rw [show d = j+(d-j) by omega, pow_add]
    ring
  rw [f, halves]

/-- The bank's increasing odd run reaches its peak inside the legacy cap.
The remaining halving prefix stays below that peak. -/
theorem buys_prefix {B Z : ℕ} (base : B ≤ Z) (bought : Buys B Z) :
    ∃ y, 0 < y ∧ 196609*y ≤ B ∧ Prefix (heightCap B) y Z := by
  obtain ⟨d,h,u,y,hu,py,dy,ter,fee⟩ := bought
  have bp : 0 < B := by omega
  have clk : h ≤ horizon B := (bounds base hu py dy ter fee).2.trans (log2_succ_le_horizon bp)
  have init : y+1 ≤ 9*B := by omega
  have mid : shortcutStep^[h] y = 2^d*Z := by
    have run := (ResistantTwoBlockNative.Price.odd_run_exact h u hu).2
    change shortcutStep^[h] (2^h*u-1) = 3^h*u-1 at run
    simpa only [← dy, ter, Nat.add_sub_cancel] using run
  have cap : 2^d * Z ≤ heightCap B := by
    rw [← mid]
    exact (Nat.le_succ _).trans (prefix_le_height clk init)
  have peak : shortcutStep^[d+h] y = Z := by
    rw [iterate_add_apply, mid, halves]
  refine ⟨y, py, fee, d+h, peak, ?_⟩
  intro i hi
  by_cases before : i ≤ h
  · exact (Nat.le_succ _).trans (prefix_le_height (before.trans clk) init)
  · have sum : i = (i-h)+h := by omega
    have room : i-h ≤ d := by omega
    rw [sum, iterate_add_apply, mid, halving_prefix d (i-h) Z room]
    apply le_trans _ cap
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem bank_walletPath {B Z : ℕ} (base : B ≤ Z) (paid : bank B Z = true) :
    WalletPath B (heightCap B) Z := by
  obtain ⟨y, py, fee, walk⟩ := buys_prefix base ((bank_iff base).mp paid)
  exact walletPath_of_paid_prefix (by omega) py fee (Or.inr walk)

theorem upper_bank_walletPath {B : ℕ} (pos : 0 < B)
    (paid : bank B (6*B-1) = true) : WalletPath B (heightCap B) (upper B) := by
  have next : shortcutStep (6*B-1) = upper B := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    change (3*(6*B-1)+1)/2 = 9*B-1
    omega
  have inside : upper B ≤ heightCap B := by
    have size : upper B + 1 ≤ 9*B := by change 9*B-1+1 ≤ 9*B; omega
    exact (Nat.le_succ _).trans (prefix_le_height (Nat.zero_le (horizon B)) size)
  rw [← next]
  exact (bank_walletPath (by omega) paid).follow
    (by rw [next]; change 0 < 9*B-1; omega) (by simpa only [next] using inside)

#print axioms buys_prefix
#print axioms upper_bank_walletPath

end CollatzConjecture.TriplingOneBlockBandWallet
