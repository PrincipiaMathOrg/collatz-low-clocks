import Collatz.Community.Ledger.Row314M331JacobiPorts
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314BoardM331ExactPrice

namespace CollatzConjecture.Row314M331Trit3677
open Row314M331MiddleDonor (stock owner issuer owner_budget parent_issuer)
open Row314AffineWordReplay (sound)
open Row314M331JacobiPorts (height lower upper)

abbrev parameter (n : ℕ) := 3677 + 6561 * n
abbrev donor (n : ℕ) := 47646435643895644459570 + 85002596691653613846528 * n

theorem price (n : ℕ) : stock (donor n) < stock (owner (parameter n)) := by
  have floor : stock (donor n) = donor n := by
    have addr : donor n = 372019762 + 1207959552 * (39443734324554 + 70368744177664*n) := by dsimp [donor]; omega
    rw [addr]
    exact Row314Shared54Coupons.wallet7 _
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
  · refine ⟨0, 73, ?_⟩
    have path := sound 73 47646435643895644459570 85002596691653613846528 4274369889344 7625597484987 (by decide) n
    have endpoint : lower (parameter n) = 4274369889344 + 7625597484987 * n := by
      dsimp [lower, parameter]; omega
    change lower (parameter n) = _
    rw [endpoint]
    exact path.symm
  · refine ⟨0, 73, ?_⟩
    have up : 9 * donor n - 1 = 428817920795060800136129 + 765023370224882524618752 * n := by dsimp [donor]; omega
    rw [up]
    have path := sound 73 428817920795060800136129 765023370224882524618752 1038671883110105 1853020188851841 (by decide) n
    have endpoint : upper (parameter n) = 1038671883110105 + 1853020188851841 * n := by
      dsimp [upper, parameter]; omega
    change upper (parameter n) = _
    rw [endpoint]
    exact path.symm

theorem paid (n : ℕ) : Row314CommonRank.Paid stock (issuer (parameter n)) ∨
    Row314PaidCrossed.Crossed stock (issuer (parameter n)) :=
  Row314M331JacobiPorts.funded (two_readings n)

theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (Row314BoardPrefixRepresentatives.buyer (Row314BoardPrefixRepresentatives.markedIndex (parameter n)))) :
    ThreeLowPairRank.Q P (Row314BoardPrefixRepresentatives.buyer
      (Row314BoardPrefixRepresentatives.markedIndex (parameter n))) :=
  Row314BoardM331ExactPrice.physical inv _ (paid n) below

#print axioms price
#print axioms original
#print axioms two_readings
#print axioms paid
end CollatzConjecture.Row314M331Trit3677
