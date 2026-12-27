import Collatz.Community.Ledger.TriplingOrbitHeight72154

namespace CollatzConjecture.TriplingOrbitComponentHeightRefinement

open TriplingOrbitComponentResidual TriplingBandCapacity TriplingSubWalletTraceData
open TriplingSubWalletCoverage TriplingOrbitHeight72154

/-- The square rule's exact two exceptions below the price, restricted to actual sparse parents. -/
theorem square_residual_subwallet_iff {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (price : B < 196609) : ResidualOrbitComponents B ↔ B = 10 ∨ B = 72154 := by
  constructor
  · intro h
    by_contra ne
    have e : testedCap B = B ^ 2 :=
      testedCap_eq_square (fun ht => ne (Or.inl ht)) (fun ht => ne (Or.inr ht))
    exact h.2 (e ▸ join_subwallet hs price)
  · rintro (rfl | rfl)
    · refine ⟨residual4_of_unfunded hs price, ?_⟩
      exact fun h => (by decide : ¬ 152 ≤ 10 ^ 2) ((join_10_iff _).mp h)
    · exact square_residual_72154

/-- Use the square test at and above the first affordable wallet position. -/
def ResidualWalletFloor (B : ℕ) : Prop := 196609 ≤ B ∧ ResidualOrbitComponents B

/-- Use one tripled square height at every parent. -/
def ResidualTripledHeight (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ ¬ Join B (3 * B ^ 2)

instance (B : ℕ) : Decidable (ResidualWalletFloor B) := by
  unfold ResidualWalletFloor
  infer_instance

instance (B : ℕ) : Decidable (ResidualTripledHeight B) := by
  unfold ResidualTripledHeight TriplingFullHorizonResidual.Residual4
  infer_instance

theorem tripled_subset_of_sparse {B : ℕ} (hs : TriplingMersenneSupport.S B)
    (h : ResidualTripledHeight B) : ResidualWalletFloor B := by
  refine ⟨le_of_not_gt ?_, h.1, ?_⟩
  · intro hp
    exact h.2 (join_tripled_subwallet hs hp)
  · intro hj
    exact h.2 (join_mono (by omega) hj)

theorem outside_floor_step : OneFamilyResidual.StepOn (fun B => ¬ ResidualWalletFloor B) := by
  intro P hp B pos hs outside below
  by_cases price : B < 196609
  · exact subwallet_step P hp B pos hs price below
  · have nres : ¬ ResidualOrbitComponents B := fun h => outside ⟨le_of_not_gt price, h⟩
    exact outside_orbit_components_step P hp B pos hs nres below

theorem outside_tripled_step :
    OneFamilyResidual.StepOn (fun B => ¬ ResidualTripledHeight B) := by
  intro P hp B pos hs outside below
  by_cases r : TriplingFullHorizonResidual.Residual4 B
  · have joined : Join B (3 * B ^ 2) := Decidable.byContradiction (fun bad => outside ⟨r, bad⟩)
    exact join_implies_comparison hp hs below joined
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pos hs r below

theorem collatz_iff_wallet_floor :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualWalletFloor :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_floor_step

theorem collatz_iff_tripled_height :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualTripledHeight :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_tripled_step

theorem strict_from_square :
    ∃ B, TriplingMersenneSupport.S B ∧ ResidualOrbitComponents B ∧
      ¬ ResidualWalletFloor B ∧ ¬ ResidualTripledHeight B := by
  refine ⟨72154, sparse_72154, square_residual_72154, ?_, ?_⟩
  · exact fun h => (by decide : ¬ 196609 ≤ 72154) h.1
  · exact fun h => h.2 ((join_72154_iff _).mpr (by decide))

#print axioms square_residual_subwallet_iff
#print axioms collatz_iff_wallet_floor
#print axioms collatz_iff_tripled_height
#print axioms strict_from_square

end CollatzConjecture.TriplingOrbitComponentHeightRefinement
