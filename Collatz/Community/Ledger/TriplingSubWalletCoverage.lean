import Collatz.Community.Ledger.TriplingBandCapacity
import Collatz.Community.Ledger.TriplingSubWalletTraceData

namespace CollatzConjecture.TriplingSubWalletCoverage

open TriplingOrbitComponentResidual TriplingBandCapacity TriplingBandForwardTrace
open TriplingSubWalletTraceData

theorem profile_hits {B : ℕ} (profile : B % 144 = 10) (price : B < 196609) :
    hitWithin (testedCap B) 1 260 B = true ∧
      hitWithin (testedCap B) 1 260 (upper B) = true := by
  let k := B / 144
  have eq : B = 10 + 144 * k := by dsimp [k]; omega
  have hk : k < 1366 := by omega
  rw [eq]
  exact indexed_hits hk

private theorem start_in_band {M y j x : ℕ} (hit : hitWithin M y j x = true) :
    x ≤ M := by
  obtain ⟨i, _, _, safe⟩ := (hitWithin_iff ..).mp hit
  exact safe 0 (Nat.zero_le i)

theorem join_subwallet {B : ℕ} (hit : TriplingMersenneSupport.S B) (price : B < 196609) :
    Join B (testedCap B) := by
  have eq : B = 10 + 144 * (B/144) := TriplingSparsePivotWallet.sparse_index hit
  have prof : B % 144 = 10 := by omega
  obtain ⟨lo, up⟩ := profile_hits prof price
  have pos : 0 < B := by omega
  have cap := start_in_band lo
  have pup : 0 < upper B := by change 0 < 9*B-1; omega
  exact join_of_hits pos cap pup (start_in_band up) (by decide : 0 < 1)
    ((Nat.succ_le_of_lt pos).trans cap) lo up

theorem join_tripled_subwallet {B : ℕ} (hit : TriplingMersenneSupport.S B)
    (price : B < 196609) : Join B (3 * B ^ 2) :=
  join_mono (testedCap_le_tripled B) (join_subwallet hit price)

theorem subwallet_step : OneFamilyResidual.StepOn (fun B => B < 196609) := by
  intro P hp B _ hit price below
  exact join_implies_comparison hp hit below (join_subwallet hit price)

/-- Below the wallet price none of the tests in Residual4 can buy a positive vertex. -/
theorem residual4_of_unfunded {B : ℕ} (hit : TriplingMersenneSupport.S B) (price : B < 196609) :
    TriplingFullHorizonResidual.Residual4 B := by
  let k := B/144
  have eq : B = 10+144*k := TriplingSparsePivotWallet.sparse_index hit
  have noPay {y : ℕ} (pos : 0 < y) : ¬ 196609*y ≤ 10+144*k := by
    have lower := Nat.le_mul_of_pos_right 196609 pos
    omega
  have ext : TriplingShortAncestorResidual.extended k = false :=
    TriplingGenuineSparseSymmetricResidual.old_rejects_of_lower_exclusions
      (fun ⟨_, _, pos, fee⟩ => noPay pos fee)
      (fun word => by
        obtain ⟨_, _, pos, fee, _⟩ := TriplingExactWordDecision.bank_orbit word
        exact noPay pos fee)
  have miss (t x : ℕ) : TriplingShortAncestorResidual.search (10+144*k) t x = false := by
    cases h : TriplingShortAncestorResidual.search (10+144*k) t x with
    | false => rfl
    | true =>
      obtain ⟨y, j, pos, fee, _, _⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
      exact False.elim (noPay pos fee)
  change TriplingFullHorizonResidual.test4 k = false
  simp [TriplingFullHorizonResidual.test4, TriplingFullHorizonResidual.fullPair,
    TriplingSymmetricResidual.test, TriplingSymmetricResidual.pairSearch, ext, miss]

#print axioms subwallet_step
#print axioms residual4_of_unfunded

end CollatzConjecture.TriplingSubWalletCoverage
