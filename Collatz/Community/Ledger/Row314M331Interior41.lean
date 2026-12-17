import Collatz.Community.Ledger.Row314M331PairedReturn
namespace CollatzConjecture.Row314M331Interior41
open Row314M331MiddleDonor (owner issuer stock)
open Row314CommonRank (Paid)
open private segment from Collatz.Community.Ledger.Row314M331PairedReturn
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

abbrev phase (w : ℕ) := 143113+531441*w
abbrev helper (w : ℕ) := 89416604575438824754+332041393326771929088*w

theorem lower (w : ℕ) : shortcutStep^[41] (helper w) = owner (phase w) := by
  change shortcutStep^[41] (89416604575438824754+332041393326771929088*w) = _
  rw [show 41=25+16 by decide, Function.iterate_add_apply, segment 16 89416604575438824754 332041393326771929088 5066549580791808 2983918978980784756 11080543933191684096 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 25=9+16 by decide, Function.iterate_add_apply, segment 16 2983918978980784756 11080543933191684096 169075682574336 298728827226149428 1109305553370218496 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 9 298728827226149428 1109305553370218496 2166612408926208 5251092666084658 19499511680335872 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem upper (w : ℕ) : shortcutStep^[41] (9*helper w-1) = 9*owner (phase w)-1 := by
  rw [show 9*helper w-1=804749441178949422785+2988372539940947361792*w by dsimp [helper]; omega]
  rw [show 41=25+16 by decide, Function.iterate_add_apply, segment 16 804749441178949422785 2988372539940947361792 45598946227126272 26855270810827062800 99724895398725156864 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 25=9+16 by decide, Function.iterate_add_apply, segment 16 26855270810827062800 99724895398725156864 1521681143169024 2688559445035344838 9983749980331966464 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 9 2688559445035344838 9983749980331966464 19499511680335872 47259833994761921 175495605123022848 w (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem registered (w : ℕ) : Row314JointInterior.Donors (helper w) := by
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,
    Row314JointInterior.b41472_28338[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change helper w % 603979776 = 1620665650 % 603979776
  dsimp [helper]; omega

/-- The public definition of LowDonors admits each Interior registration by Or.inr (Or.inl hit). -/
theorem paid (included : ∀ {x}, Row314JointInterior.Donors x → Row314LocalizedFootprints.LowDonors x)
    (w : ℕ) : Paid stock (issuer (phase w)) := by
  have price : stock (helper w) = helper w := stock_floor (by dsimp [helper]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [helper]; omega) (Or.inl (included (registered w)))
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [Row314M331MiddleDonor.parent_issuer]
  refine ⟨helper w,by dsimp [helper]; omega,by dsimp [helper]; omega,?_,⟨0,41,(lower w).symm⟩,⟨0,41,(upper w).symm⟩⟩
  rw [price]
  apply Nat.lt_of_lt_of_le _ (Row314M331MiddleDonor.owner_budget _)
  dsimp [helper,owner,phase]; omega

end CollatzConjecture.Row314M331Interior41
