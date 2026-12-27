import Collatz.Community.Ledger.Row314TariffBottom
namespace CollatzConjecture.WalletUniversalStockFloor
private theorem scaled {b w p : ℕ} (h : b≤w) (pos : 0<p) : b≤p*w :=h.trans (Nat.le_mul_of_pos_left _ pos)
theorem old (b : ℕ) : b≤ThreeRow303Closed.weight b :=by
  classical
  have price (t : ℕ) : 0<TriplingNineStackedThree.weight t :=by unfold TriplingNineStackedThree.weight;split <;> decide
  have base : b≤TriplingNineStackedThree.rank b :=by
    unfold TriplingNineStackedThree.rank;split
    · exact scaled le_rfl (price _)
    · exact scaled (scaled le_rfl (by decide)) (price _)
  have m : 0<TriplingNineStackedThree.residueMultiplier b :=by
    unfold TriplingNineStackedThree.residueMultiplier TriplingNineStackedThree.weight224;split_ifs <;> decide
  have res : b≤TriplingNineStackedThree.residueRank b :=scaled base m
  have sh : b≤ThreeSharedEndpointRank.W b :=by unfold ThreeSharedEndpointRank.W;split_ifs <;> first | exact res | exact scaled base (by decide)
  have tr : b≤ThreeHeightFourTransferRank.W b :=by unfold ThreeHeightFourTransferRank.W;split_ifs <;> first | exact sh | exact scaled sh (by decide)
  have ni : b≤ThreeHeightFourNineRank.W b :=by unfold ThreeHeightFourNineRank.W;split_ifs <;> first | exact tr | exact scaled tr (by decide)
  have al : b≤ThreeAllRowsDropRank.W b :=by unfold ThreeAllRowsDropRank.W;split_ifs <;> first | exact ni | exact scaled ni (by decide)
  have dr : b≤ThreeDeepShiftRank.W b :=by unfold ThreeDeepShiftRank.W;split_ifs <;> first | exact al | exact scaled al (by decide)
  have co : b≤ThreeCompanionSevenRank.W b :=by unfold ThreeCompanionSevenRank.W;split_ifs <;> first | exact dr | exact scaled dr (by decide)
  have si : b≤ThreeHeightSixRank.W b :=by unfold ThreeHeightSixRank.W;split_ifs <;> first | exact co | exact scaled co (by decide)
  have f : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget b :=by
    unfold ThreeLowPairRank.factor;have st : 0<ThreeLowPairRank.step ThreeRow303Closed.budget :=Nat.succ_pos _
    split_ifs <;> positivity
  exact scaled si f

theorem physical {s L : ℕ} {fee : ℕ→ℕ} (cp : 0<Row314TariffBottom.ceiling s)
    (lp : 0<L) (fp : ∀ b,0<fee b) (b : ℕ) : b≤Row314TariffBottom.weight s fee L b :=by
  classical
  unfold Row314TariffBottom.weight ThreeRow314Price.weight ThreeRow224Price.W ThreeRow314Price.coefficient
  split_ifs <;> first | exact scaled le_rfl (fp _) | exact scaled le_rfl (by positivity) | exact scaled (old _) (by positivity)
#print axioms physical
end CollatzConjecture.WalletUniversalStockFloor
