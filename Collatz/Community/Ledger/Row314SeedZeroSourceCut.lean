import Collatz.Community.Ledger.Row314ZeroSeedTariff
import Collatz.Community.Ledger.Row314SeedZeroUnmarked

/-! Combines the exact seed-zero ternary no-Mark certificate with the
grade-one zero-seed tariff: on the guarded bridge, `81 ∣ t` and
`2^538 ∣ t` together exclude `Source (2^24*t)`. Both assumptions stay
explicit. -/

namespace CollatzConjecture.Row314SeedZeroSourceCut

open Row314ResidualBuyerRank (Source)

theorem parent_bridge (t : ℕ) :
    Row314CommonRank.parent (2^24*t) = 82+576*2^23*t := by
  show 82+288*(2^24*t) = 82+576*2^23*t
  ring

theorem not_source_of_81_dvd_of_pow538_dvd {t : ℕ}
    (three : 81∣t) (two : (2:ℕ)^538∣t) : ¬Source (2^24*t) := by
  intro source
  have unmarked : ¬Thin43Transport.Mark (Row314CommonRank.parent (2^24*t)) := by
    rw [parent_bridge]
    exact Row314SeedZeroUnmarked.no_mark_of_81_dvd three
  exact Row314ZeroSeedTariff.unmarked_source_bridge_not_dvd_538 source unmarked two

#print axioms not_source_of_81_dvd_of_pow538_dvd

end CollatzConjecture.Row314SeedZeroSourceCut
