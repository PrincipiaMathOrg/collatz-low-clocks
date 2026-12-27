import Collatz.Community.Ledger.Row314M331JacobiPorts
import Collatz.Community.Ledger.Row314M331Interior41

namespace CollatzConjecture.Row314M331Trit921
open Row314M331MiddleDonor (stock owner issuer owner_budget parent_issuer)
open Row314AffineWordReplay (sound)
open Row314M331JacobiPorts (height lower upper)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

abbrev parameter (n : ℕ) := 921 + 6561 * n
abbrev donor (n : ℕ) := 373138182905610242098 + 2656331146614175432704 * n

theorem registered (n : ℕ) : Row314JointInterior.Donors (donor n) := by
  refine ⟨Row314JointInterior.b41472_22194, .b41472_22194Path,
    Row314JointInterior.b41472_22194[0]'(by decide), List.getElem_mem (by decide), ?_⟩
  change donor n % 301989888 = 463603762 % 301989888
  dsimp [donor]
  omega

theorem price (n : ℕ) : stock (donor n) < stock (owner (parameter n)) := by
  have low : Row314LocalizedFootprints.LowDonors (donor n) := Or.inr (Or.inl (registered n))
  have floor : stock (donor n) = donor n := stock_floor (by dsimp [donor]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega) (Or.inl low)
  rw [floor]
  apply Nat.lt_of_lt_of_le _ (owner_budget _)
  dsimp [donor, owner, parameter]
  omega

theorem two_readings (n : ℕ) (a b : Bool) :
    Row314JacobiTwoPort.Coupon stock (height (parameter n))
      (lower (parameter n)) (upper (parameter n)) (a = true) (b = true) := by
  refine ⟨donor n, by dsimp [donor]; omega, by dsimp [donor]; omega, ?_,
    lower (parameter n), upper (parameter n), Or.inl rfl, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩
  · change stock (donor n) < stock (Row314CommonRank.parent (issuer (parameter n)))
    rw [parent_issuer]; exact price n
  · refine ⟨0, 68, ?_⟩
    have path := sound 68 373138182905610242098 2656331146614175432704 1071177286292 7625597484987 (by decide) n
    have endpoint : lower (parameter n) = 1071177286292 + 7625597484987 * n := by
      dsimp [lower, parameter]; omega
    change lower (parameter n) = _
    rw [endpoint]
    exact path.symm
  · refine ⟨0, 68, ?_⟩
    have up : 9 * donor n - 1 = 3358243646150492178881 + 23906980319527578894336 * n := by dsimp [donor]; omega
    rw [up]
    have path := sound 68 3358243646150492178881 23906980319527578894336 260296080568469 1853020188851841 (by decide) n
    have endpoint : upper (parameter n) = 260296080568469 + 1853020188851841 * n := by
      dsimp [upper, parameter]; omega
    change upper (parameter n) = _
    rw [endpoint]
    exact path.symm

theorem paid (n : ℕ) : Row314CommonRank.Paid stock (issuer (parameter n)) ∨
    Row314PaidCrossed.Crossed stock (issuer (parameter n)) :=
  Row314M331JacobiPorts.funded (two_readings n)

#print axioms registered
#print axioms two_readings
#print axioms paid
end CollatzConjecture.Row314M331Trit921
