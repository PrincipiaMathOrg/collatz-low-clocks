import Collatz.Community.Ledger.TriplingLowClockListRank

namespace CollatzConjecture.TriplingLowClockNinthRank
abbrev banned : TriplingLowClockListRank.Classes := (4608,3520)::TriplingLowClockRank.banned
abbrev Free := TriplingLowClockListRank.Free banned
abbrev rank := TriplingLowClockListRank.rank banned
abbrev Prices := TriplingLowClockListRank.Prices banned

theorem free_iff {n : ℕ} : Free n ↔ TriplingLowClockRank.Free n ∧ n%4608≠3520 := by
  change (∀ c ∈ (4608,3520)::TriplingLowClockRank.banned, n%c.1≠c.2) ↔ _
  simp [TriplingLowClockRank.Free,and_comm]

theorem marked_price {n : ℕ} (mark : n%4608=3520) : rank n=152*n := by
  have h : ¬Free n := fun f => (free_iff.mp f).2 mark
  simp [rank,TriplingLowClockListRank.rank,h]

#print axioms free_iff
end CollatzConjecture.TriplingLowClockNinthRank
