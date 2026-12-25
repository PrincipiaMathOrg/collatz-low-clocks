import Collatz.Community.Ledger.Helper33RelationCore

/- 33-clock helper failure, gcd chart slice
   (lean-6f6bd21e0c65).  Distinct from
   Helper33RelationCore (buyer/helper relations):
   exact gcd and residue arithmetic for the new chart
   (257073640316928, 71494992131410) and the classes
   t = 18225 (mod 65536), helper argument
   2278 + 8192 w.  Shield/Mark exclusion, CarrySix
   gcd sweep, Safe join replay, and tariff bound
   remain explicit unproved inputs; remainder
   released. -/

namespace Helper33GcdCore

/-- The new chart pair has gcd exactly 2: both entries
    even, halves coprime.  Any common divisor of the
    chart coordinates therefore divides 2. -/
theorem chart_gcd :
    Nat.gcd 257073640316928 71494992131410 = 2 := by
  norm_num [Nat.gcd_rec]

theorem chart_halves_coprime :
    Nat.Coprime 128536820158464 35747496065705 := by
  norm_num [Nat.Coprime, Nat.gcd_rec]

/-- Residue classes: `18225 ≡ 817 (mod 1024)`,
    `18225 ≡ 1841 (mod 8192)`, and the helper argument
    `2278 + 8192 w ≡ 230 (mod 1024)`, even but not
    divisible by 4. -/
theorem residues (w : Nat) :
    18225 % 1024 = 817 ∧ 18225 % 8192 = 1841 ∧
    (2278 + 8192 * w) % 1024 = 230 ∧
    (2278 + 8192 * w) % 4 = 2 := by
  refine ⟨by norm_num, by norm_num, by omega, by omega⟩

/-- Common-divisor obstruction form: a registration
    output sharing a factor `d > 2` with both chart
    coordinates is impossible; any shared factor is
    1 or 2. -/
theorem shared_factor_le_two {d : Nat}
    (h1 : d ∣ 257073640316928)
    (h2 : d ∣ 71494992131410) : d ∣ 2 := by
  have h := Nat.dvd_gcd h1 h2
  rwa [chart_gcd] at h

/-- Assembly with Shield/Mark/sweep/replay explicit. -/
theorem package
    (shieldExclusion markExclusion sweep replay : Prop)
    (hs : shieldExclusion) (hm : markExclusion)
    (hw : sweep) (hr : replay) {d : Nat}
    (h1 : d ∣ 257073640316928)
    (h2 : d ∣ 71494992131410) :
    shieldExclusion ∧ markExclusion ∧ sweep ∧ replay ∧
      d ∣ 2 :=
  ⟨hs, hm, hw, hr, shared_factor_le_two h1 h2⟩

end Helper33GcdCore
