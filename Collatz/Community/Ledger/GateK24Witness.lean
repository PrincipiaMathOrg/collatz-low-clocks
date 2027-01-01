import Collatz.Community.Ledger.GateK24WitnessRoots
import Collatz.Community.Ledger.GateK24WitnessEdges
import Collatz.Community.Ledger.GateK24SubWitnessRoots
import Collatz.Community.Ledger.GateK24SubWitnessEdges
import Collatz.Community.Ledger.GateK24Shape

/-! # Gate ray k24 at every Shield point, original price (`e = 30`)

`B t = 2366899515154 + 7044820107264*t` (`S = 2^30*3^8`, gate `u = 20 + 64*t`). The Shield-sieved forest
`gate/k24/sieved` (agent SR2), encoded over the landed Axis40 checker:

* 2-adic part (`t % 27 ≠ 25`): 5,050 chain leaves in 126 shard roots plus 691 off roots (`GateK24Witness`:
  14,980-label table, 10,105 helpers `GateK24Helpers`); off roots by `hullOff` against the 105-cylinder hull.
* sub-ray `t = 25 + 27*s`: 4,831 chain leaves in 37 shard roots (`GateK24SubWitness`: 10,531-label table,
  7,385 helpers `GateK24SubHelpers`; SR2's 4,815-leaf forest with 28 chains re-derived on the pool restricted to
  labels `a < 2^75`, which the 96-bit word needs).

`supports_of_hull` takes the hull lemma `hhull` (HS's `GateShieldHull.hull_sound_k24`, same statement and same
hull list) and the helper premises `Fit` at the points of each part as explicit hypotheses. -/

namespace CollatzConjecture.GateK24
open Row314TwoFamilyIndependentFootprints (Shield)

/-- **Gate ray k24, every Shield point**, from the hull lemma and the helper premises. -/
theorem supports_of_hull
    (hhull : ∀ R, Shield (2366899515154 + 7044820107264 * R) →
      R % 27 = 25 ∨ ∃ q ∈ GateK24Witness.hull, R % 2 ^ q.1 = q.2)
    (hH : ∀ k, k < 10105 → ∀ R, Shield (2366899515154 + 7044820107264 * R) ∧ R % 27 ≠ 25 →
      FactoryWitness.Fit 2366899515154 7044820107264 30 R
        (GateK24Helpers.X k + 2 ^ GateK24Helpers.E k * 3 ^ GateK24Helpers.J k * R))
    (hH' : ∀ k, k < 7385 → ∀ s, Shield (178487402196754 + 190210142896128 * s) →
      FactoryWitness.Fit 178487402196754 190210142896128 30 s
        (GateK24SubHelpers.X k + 2 ^ GateK24SubHelpers.E k * 3 ^ GateK24SubHelpers.J k * s)) :
    ∀ t, Shield (2366899515154 + 7044820107264 * t) →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)
        (Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)) :=
  GateK24Shape.combine
    (GateK24Shape.two_adic (n := 10105) (D := 10) (i1 := 7) GateK24Witness.G GateK24Witness.CS
      (X := GateK24Helpers.X) (E := GateK24Helpers.E) (J := GateK24Helpers.J)
      GateK24Witness.troots GateK24Witness.roots GateK24Witness.hull hhull hH
      GateK24Witness.G_dep GateK24Witness.Es_ok GateK24Witness.Es_length GateK24Witness.G_form0
      GateK24Witness.G_form7 GateK24Witness.G_lab0_comp GateK24Witness.G_lab7_comp GateK24Witness.troots_tile
      GateK24Witness.troots_filter GateK24Witness.all_ok)
    (GateK24Shape.sub_ray (n := 7385) (D := 10) (i1 := 26) GateK24SubWitness.G GateK24SubWitness.CS
      (X := GateK24SubHelpers.X) (E := GateK24SubHelpers.E) (J := GateK24SubHelpers.J)
      GateK24SubWitness.roots hH'
      GateK24SubWitness.G_dep GateK24SubWitness.Es_ok GateK24SubWitness.Es_length GateK24SubWitness.G_form0
      GateK24SubWitness.G_form26 GateK24SubWitness.G_lab0_comp GateK24SubWitness.G_lab26_comp
      GateK24SubWitness.roots_tile GateK24SubWitness.all_ok)

/-- `supports_of_hull` from the unguarded helper premises `Ready` of both helper tables. -/
theorem supports_of_ready
    (hhull : ∀ R, Shield (2366899515154 + 7044820107264 * R) →
      R % 27 = 25 ∨ ∃ q ∈ GateK24Witness.hull, R % 2 ^ q.1 = q.2)
    (hR : GateK24Helpers.Ready) (hR' : GateK24SubHelpers.Ready) :
    ∀ t, Shield (2366899515154 + 7044820107264 * t) →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)
        (Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)) :=
  supports_of_hull hhull (fun k hk R _ => by have h := hR k hk R; unfold GateK24Helpers.Y at h; exact h)
    (fun k hk s _ => by have h := hR' k hk s; unfold GateK24SubHelpers.Y at h; exact h)

end CollatzConjecture.GateK24

#print axioms CollatzConjecture.GateK24.supports_of_hull
#print axioms CollatzConjecture.GateK24.supports_of_ready
