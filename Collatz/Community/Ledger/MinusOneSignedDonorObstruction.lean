import Mathlib

namespace CollatzConjecture.MinusOneSignedDonorObstruction

open Finset

/-- Five-ray exhaustion: if none of the five literal Floor rays has a
signed donor hit at any depth, no signed donor hit exists on those rays.
The census/zero-hit input is an explicit hypothesis. -/
theorem five_rays_no_hit {ray donor : Type*}
    (rays : Finset ray)
    (hcard : rays.card = 5)
    (hit : ray → donor → ℕ → Prop)
    (hzero : ∀ r ∈ rays, ∀ d depth, ¬ hit r d depth) :
    ¬ ∃ r ∈ rays, ∃ d depth, hit r d depth := by
  rintro ⟨r, hr, d, depth, hhit⟩
  exact hzero r hr d depth hhit

/-- Registration cannot create a hit where the signed census already
has zero hits: a registered hit is in particular a signed hit. -/
theorem registered_hit_impossible {candidate : Type*}
    (signedHit registered : candidate → Prop)
    (hzero : ∀ c, ¬ signedHit c)
    (hreg : ∀ c, registered c → signedHit c) :
    ¬ ∃ c, registered c := by
  rintro ⟨c, hc⟩
  exact hzero c (hreg c hc)

/-- The 19-trit modulus, exact. -/
theorem trit_modulus : 3 ^ 19 = 1162261467 := by norm_num

/-- Minus-one address arithmetic: an affine edge landing exactly at
`-1` cannot also land at a nonnegative address. -/
theorem minus_one_not_nonneg {x : ℤ} (hx : x = -1) :
    ¬ 0 ≤ x := by
  omega

end CollatzConjecture.MinusOneSignedDonorObstruction
