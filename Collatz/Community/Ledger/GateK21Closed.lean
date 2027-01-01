import Collatz.Community.Ledger.GateK21Packet005
import Collatz.Community.Ledger.GateK21Packet027
import Collatz.Community.Ledger.GateK21Packet032
import Collatz.Community.Ledger.GateK21Packet047

namespace CollatzConjecture.GateK21Closed
open Row314TwoFamilyIndependentFootprints (Shield)
theorem supports : ∀ t, Shield (165393231634 + 880602513408*t) →
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (165393231634 + 880602513408*t)
      (Row314PrepaidFrontier.old (165393231634 + 880602513408*t)) := by
  apply GateK21Shape.combine
  · apply GateK21Shape.two_adic (n := 14913) (D := 11) (i1 := 10) GateK21Witness.G GateK21Witness.CS
        (X := GateK21Helpers.X) (E := GateK21Helpers.E) (J := GateK21Helpers.J) (Es := GateK21Witness.Es)
        GateK21Witness.troots GateK21Witness.roots GateK21Witness.hull GateShieldHull.hull_sound_k21
        _ GateK21Witness.G_dep GateK21Witness.Es_ok GateK21Witness.Es_length GateK21Witness.G_form0 GateK21Witness.G_form10 GateK21Witness.G_lab0_comp GateK21Witness.G_lab10_comp
        GateK21Witness.troots_tile GateK21Witness.troots_filter GateK21Witness.all_ok
    intro k hk t _
    exact GateK21Ready.ready k hk t
  · apply GateK21Shape.sub_ray (n := 18619) (D := 11) (i1 := 12) GateK21SubWitness.G GateK21SubWitness.CS
        (X := GateK21SubHelpers.X) (E := GateK21SubHelpers.E) (J := GateK21SubHelpers.J) (Es := GateK21SubWitness.Es)
        GateK21SubWitness.roots
        _ GateK21SubWitness.G_dep GateK21SubWitness.Es_ok GateK21SubWitness.Es_length GateK21SubWitness.G_form0 GateK21SubWitness.G_form12 GateK21SubWitness.G_lab0_comp GateK21SubWitness.G_lab12_comp
        GateK21SubWitness.roots_tile GateK21SubWitness.all_ok
    intro k hk t _
    exact GateK21SubReady.ready k hk t
end CollatzConjecture.GateK21Closed
#print axioms CollatzConjecture.GateK21Closed.supports
