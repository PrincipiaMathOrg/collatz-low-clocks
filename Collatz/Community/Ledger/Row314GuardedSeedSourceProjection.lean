import Collatz.Community.Ledger.Row314GuardedSeedShield
import Collatz.Community.Ledger.Row314GuardedSeedMark

namespace CollatzConjecture.Row314GuardedSeedSourceProjection

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314GuardedSeedShield (B InCarryRay)
open Row314GuardedSeedMark (InMarkRay)

/-- On this guarded bridge the actual Source can only occur on one of the
    38 Mark rays or on one of the seven CarrySix rays. -/
theorem in_projected_rays_of_source {t : ℕ} (source : Source (2^24*t)) :
    InMarkRay t ∨ InCarryRay t := by
  classical
  by_cases hit : Thin43Transport.Mark (B t)
  · exact .inl (Row314GuardedSeedMark.in_mark_ray_of_mark hit)
  · have address : parent (2^24*t)=B t := by show 82+288*(2^24*t) = 82+4831838208*t; omega
    have shield := (Thin43Transport.source_price source (by rwa [address])).1
    exact .inr (Row314GuardedSeedShield.in_carry_ray_of_shield (by rwa [←address]))

/-- The remaining source is absent on the entire ternary class 81∣t. -/
theorem not_source_of_81_dvd {t : ℕ} (div : 81∣t) : ¬Source (2^24*t) :=
  Row314GuardedSeedShield.not_source_of_three_dvd_of_unmarked
    ((by decide : 3∣81).trans div) (Row314GuardedSeedMark.no_mark_of_81_dvd div)

#print axioms in_projected_rays_of_source
#print axioms not_source_of_81_dvd
end CollatzConjecture.Row314GuardedSeedSourceProjection
