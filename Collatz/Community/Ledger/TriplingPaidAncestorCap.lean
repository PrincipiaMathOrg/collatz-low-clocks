import Collatz.Community.Ledger.TriplingHorizonBandWallet

namespace CollatzConjecture.TriplingPaidAncestorCap

open Function TriplingBandWalletWalks TriplingShortcutHeightGrowth TriplingLegacyHeightCap
open TriplingOrbitComponentResidual (Join upper)
open TriplingShortAncestorResidual (search search_iff)

/-- A replay cap that measures growth from the largest affordable starting value. -/
def ancestorCap (B : ℕ) : ℕ :=
  (3 ^ horizon B * (B / 196609 + 1)) / 2 ^ horizon B

theorem search_iff_paid_prefix {B t x : ℕ} (clock : t ≤ horizon B) :
    search B t x = true ↔
      ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ t ∧ shortcutStep^[j] y = x ∧
        ∀ i ≤ j, shortcutStep^[i] y ≤ ancestorCap B := by
  rw [search_iff]
  constructor
  · rintro ⟨y, j, pos, fee, clk, finish⟩
    refine ⟨y, j, pos, fee, clk, finish, fun i hi => ?_⟩
    have initial : y + 1 ≤ B / 196609 + 1 := by omega
    exact (Nat.le_succ _).trans (prefix_le_height ((hi.trans clk).trans clock) initial)
  · rintro ⟨y, j, pos, fee, clk, finish, _⟩
    exact ⟨y, j, pos, fee, clk, finish⟩

theorem ancestorCap_savings {B : ℕ} (wallet : 196609 ≤ B) :
    786436 * ancestorCap B ≤ heightCap B := by
  have q := Nat.div_mul_le_self B 196609
  have initial : 786436 * (B / 196609 + 1) ≤ 9 * B := by omega
  have rounded :
      ancestorCap B * 2 ^ horizon B ≤ 3 ^ horizon B * (B / 196609 + 1) :=
    Nat.div_mul_le_self _ _
  rw [heightCap, Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ = 786436 * (ancestorCap B * 2 ^ horizon B) := by ring
    _ ≤ 786436 * (3 ^ horizon B * (B / 196609 + 1)) := Nat.mul_le_mul_left _ rounded
    _ = 3 ^ horizon B * (786436 * (B / 196609 + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ initial

theorem ancestorCap_le_legacy {B : ℕ} (wallet : 196609 ≤ B) :
    ancestorCap B ≤ heightCap B := by
  have h := ancestorCap_savings wallet
  omega

theorem search_tight_walletPath {B t x : ℕ} (pos : 0 < x) (clock : t ≤ horizon B)
    (ok : search B t x = true) : WalletPath B (ancestorCap B) x := by
  obtain ⟨y, j, py, fee, _, finish, safe⟩ := (search_iff_paid_prefix clock).mp ok
  exact walletPath_of_paid_prefix pos py fee (Or.inr ⟨j, finish, safe⟩)

theorem join_of_tight_pair {B t₁ t₂ : ℕ} (pos : 0 < B)
    (c₁ : t₁ ≤ horizon B) (c₂ : t₂ ≤ horizon B)
    (lo : search B t₁ B = true) (hi : search B t₂ (upper B) = true) :
    Join B (ancestorCap B) :=
  join_of_walletPaths (search_tight_walletPath pos c₁ lo)
    (search_tight_walletPath (by change 0 < 9*B-1; omega) c₂ hi)

theorem fullPair_tight {k : ℕ} (ok : TriplingFullHorizonResidual.fullPair k = true) :
    let B := 10 + 144*k
    Join B (ancestorCap B) := by
  let B := 10 + 144*k
  have pos : 0 < B := by dsimp [B]; omega
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp ok
  exact join_of_tight_pair pos (le_rfl : horizon B ≤ horizon B) le_rfl lo hi

theorem symmetricPair_tight {k : ℕ} (ok : TriplingSymmetricResidual.pairSearch k = true) :
    let B := 10 + 144*k
    Join B (ancestorCap B) := by
  let B := 10 + 144*k
  have pos : 0 < B := by dsimp [B]; omega
  have clock : TriplingSymmetricResidual.clock B ≤ horizon B := Nat.min_le_left _ _
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp ok
  exact join_of_tight_pair pos clock clock lo hi

#print axioms search_iff_paid_prefix
#print axioms ancestorCap_savings
#print axioms fullPair_tight
#print axioms symmetricPair_tight

end CollatzConjecture.TriplingPaidAncestorCap
