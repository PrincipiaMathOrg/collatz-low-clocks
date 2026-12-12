import Collatz.Community.Ledger.TriplingOneBlockBandWallet
import Collatz.Community.Ledger.TriplingHorizonBandWallet
import Collatz.Community.Ledger.TriplingSubWalletCoverage
import Collatz.Community.Ledger.TriplingOrbitComponentHeightRefinement

namespace CollatzConjecture.TriplingLegacyTestsGraph

open TriplingBandWalletWalks TriplingLegacyHeightCap TriplingOrbitComponentResidual
open TriplingOneBlockBandWallet TriplingHorizonBandWallet TriplingBandCapacity
open TriplingSubWalletCoverage

/-- Compile the original four forward and one-block combinations to a single bounded path. -/
theorem join_of_improved {k : ℕ} (ok : TriplingExactWordDecision.improved k = true) :
    let B := 10+144*k
    Join B (heightCap B) := by
  let B := 10+144*k
  have pos : 0 < B := by dsimp [B]; omega
  have pu : 0 < upper B := by change 0 < 9*B-1; omega
  obtain ⟨lower, high⟩ := Bool.and_eq_true_iff.mp ok
  apply join_of_walletPaths
  · rcases Bool.or_eq_true_iff.mp lower with forward | bought
    · exact forwardCheck_walletPath pos (by omega) forward
    · exact bank_walletPath (le_rfl : B ≤ B) bought
  · rcases Bool.or_eq_true_iff.mp high with forward | bought
    · exact forwardCheck_walletPath pu (by change 9*B-1+1 ≤ 9*B; omega) forward
    · exact upper_bank_walletPath pos bought

theorem join_of_extended {k : ℕ} (ok : TriplingShortAncestorResidual.extended k = true) :
    let B := 10+144*k
    Join B (heightCap B) := by
  let B := 10+144*k
  have pos : 0 < B := by dsimp [B]; omega
  have pu : 0 < upper B := by change 0 < 9*B-1; omega
  rcases Bool.or_eq_true_iff.mp ok with old | added
  · exact join_of_improved old
  · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp added
    exact join_of_walletPaths (forwardCheck_walletPath pos (by omega) lo)
      (shortAncestor_walletPath pu hi)

theorem join_of_symmetric {k : ℕ} (ok : TriplingSymmetricResidual.test k = true) :
    let B := 10+144*k
    Join B (heightCap B) := by
  let B := 10+144*k
  have pos : 0 < B := by dsimp [B]; omega
  rcases Bool.or_eq_true_iff.mp ok with old | pair
  · exact join_of_extended old
  · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp pair
    have clk : TriplingSymmetricResidual.clock B ≤ horizon B := Nat.min_le_left _ _
    exact join_of_paired_search pos clk clk lo hi

theorem join_of_test4 {k : ℕ} (ok : TriplingFullHorizonResidual.test4 k = true) :
    let B := 10+144*k
    Join B (heightCap B) := by
  let B := 10+144*k
  have pos : 0 < B := by dsimp [B]; omega
  rcases Bool.or_eq_true_iff.mp ok with old | full
  · exact join_of_symmetric old
  · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp full
    exact join_of_paired_search pos (le_rfl : horizon B ≤ horizon B) le_rfl lo hi

theorem join_height_of_not_residual4 {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (accepted : ¬ TriplingFullHorizonResidual.Residual4 B) : Join B (heightCap B) := by
  have eq : B = 10+144*(B/144) := TriplingSparsePivotWallet.sparse_index hs
  have check : TriplingFullHorizonResidual.test4 (B/144) = true := by
    cases h : TriplingFullHorizonResidual.test4 (B/144) with
    | false => exact False.elim (accepted h)
    | true => rfl
  simpa only [← eq] using join_of_test4 check

theorem join_square_of_not_residual4 {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (accepted : ¬ TriplingFullHorizonResidual.Residual4 B) : Join B (B^2) := by
  have price : 196609 ≤ B :=
    le_of_not_gt (fun h => accepted (residual4_of_unfunded hs h))
  exact join_mono (heightCap_le_square price) (join_height_of_not_residual4 hs accepted)

#print axioms join_of_test4
#print axioms join_square_of_not_residual4

end CollatzConjecture.TriplingLegacyTestsGraph

namespace CollatzConjecture.TriplingSingleGraphResidual

open TriplingOrbitComponentResidual TriplingBandCapacity TriplingLegacyHeightCap
open TriplingLegacyTestsGraph TriplingSubWalletCoverage TriplingSubWalletTraceData
open TriplingOrbitComponentHeightRefinement TriplingOrbitHeight72154

/-- The square graph decides the old combined residual at every actual sparse parent. -/
theorem square_only_iff {B : ℕ} (hs : TriplingMersenneSupport.S B) :
    (¬ Join B (B^2)) ↔ ResidualOrbitComponents B := by
  refine ⟨fun miss => ⟨?_, miss⟩, And.right⟩
  by_contra notResidual
  exact miss (join_square_of_not_residual4 hs notResidual)

theorem triple_only_iff {B : ℕ} (hs : TriplingMersenneSupport.S B) :
    (¬ Join B (3 * B^2)) ↔ ResidualTripledHeight B := by
  refine ⟨fun miss => ⟨?_, miss⟩, And.right⟩
  by_contra notResidual
  exact miss (join_mono (by omega) (join_square_of_not_residual4 hs notResidual))

theorem outside_graph_step (cap : ℕ → ℕ) :
    OneFamilyResidual.StepOn (fun B => Join B (cap B)) := by
  intro P hp B _ hs join below
  exact join_implies_comparison hp hs below join

theorem collatz_iff_graph_at (cap : ℕ → ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn (fun B => ¬ Join B (cap B)) := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B pos hs outside below
  have join : Join B (cap B) := Decidable.byContradiction outside
  exact outside_graph_step cap P hp B pos hs join below

/-- A small cap for the legacy tests together with the checked coverage below the wallet price. -/
def replayCap (B : ℕ) : ℕ :=
  if B < 196609 then testedCap B else heightCap B

def ReplayResidual (B : ℕ) : Prop := ¬ Join B (replayCap B)

instance (B : ℕ) : Decidable (ReplayResidual B) := by
  unfold ReplayResidual
  infer_instance

theorem join_replay_of_not_residual4 {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (accepted : ¬ TriplingFullHorizonResidual.Residual4 B) : Join B (replayCap B) := by
  by_cases cheap : B < 196609
  · simpa only [replayCap, ite_eq_left cheap] using join_subwallet hs cheap
  · simpa only [replayCap, ite_eq_right cheap] using join_height_of_not_residual4 hs accepted

theorem replay_subset_of_sparse {B : ℕ} (hs : TriplingMersenneSupport.S B) (r : ReplayResidual B) :
    TriplingFullHorizonResidual.Residual4 B := by
  by_contra miss
  exact r (join_replay_of_not_residual4 hs miss)

theorem replay_excludes_subwallet {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (cheap : B < 196609) : ¬ ReplayResidual B :=
  fun miss => miss (by simpa only [replayCap, ite_eq_left cheap] using join_subwallet hs cheap)

theorem strict_replay_on_sparse :
    ∃ B, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      ¬ ReplayResidual B :=
  ⟨72154, sparse_72154, square_residual_72154.1, replay_excludes_subwallet sparse_72154 (by decide)⟩

theorem collatz_iff_replay :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn ReplayResidual :=
  collatz_iff_graph_at replayCap

#print axioms square_only_iff
#print axioms triple_only_iff
#print axioms strict_replay_on_sparse
#print axioms collatz_iff_replay

end CollatzConjecture.TriplingSingleGraphResidual
