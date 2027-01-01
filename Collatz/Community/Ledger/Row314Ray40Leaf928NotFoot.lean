/- Ray40 leaf 928 D not Foot/Shield gate congruence (lean-f1582624f912).
   Source n-ff81b803e3, classification n-0b16f3c3b0.
   Standalone, no imports. Exact D/E leaf forms are proved here.
   The 10,542-gate CompanionBook incompatibility computation is an
   explicit catalogue hypothesis, as requested by the part goal;
   this file does not embed or recheck the catalogue. It proves
   that catalogue incompatibility implies D is not Foot, and hence
   not Shield under the explicit Shield -> Foot hypothesis.
   No callback is discharged. -/
namespace Row314Ray40Leaf928NotFoot

def D (t : Nat) : Nat := 901809459730 + 705277476864 * t
def E (t : Nat) : Nat := 6005282197906 + 4696546738176 * t
def Dleaf (m : Nat) : Nat := 655399307989522 + 722204136308736 * m
def Eleaf (m : Nat) : Nat := 4364400655225234 + 4809263859892224 * m

theorem D_leaf (m : Nat) : D (928 + 1024 * m) = Dleaf m := by
  unfold D Dleaf; omega

theorem E_leaf (m : Nat) : E (928 + 1024 * m) = Eleaf m := by
  unfold E Eleaf; omega

theorem Dleaf_slope_factor : 722204136308736 = 2 ^ 24 * 3 ^ 16 := by decide

theorem Dleaf_residues (m : Nat) :
    Dleaf m % 576 = 82 ∧ Dleaf m % 9 = 1 ∧ Dleaf m % 4 = 2 := by
  unfold Dleaf; omega

theorem Eleaf_residues (m : Nat) :
    Eleaf m % 576 = 82 ∧ Eleaf m % 9 = 1 := by
  unfold Eleaf; omega

theorem Dleaf_lt_Eleaf (m : Nat) : Dleaf m < Eleaf m := by
  unfold Dleaf Eleaf; omega

/-- A catalogue gate form `const + slope * z`. -/
structure Gate where
  const : Nat
  slope : Nat
deriving DecidableEq

/-- Compatibility of the D leaf with one gate form. -/
def Compatible (g : Gate) : Prop :=
  ∃ m z : Nat, Dleaf m = g.const + g.slope * z

/-- Foot membership relative to an explicit gate catalogue. -/
def FootOf (gates : List Gate) (x : Nat) : Prop :=
  ∃ g ∈ gates, ∃ z : Nat, x = g.const + g.slope * z

/-- The catalogue computation from n-ff81b803e3, as explicit input:
    none of the 10,542 CompanionBook Foot gates is compatible with
    the D leaf. The list itself is supplied by the consumer. -/
def CatalogueIncompatible (gates : List Gate) : Prop :=
  ∀ g ∈ gates, ¬ Compatible g

/-- Necessary gcd congruence for any compatible gate. This is the
    congruence checked gate-by-gate in the catalogue computation. -/
theorem compatible_mod_gcd {g : Gate} (h : Compatible g) :
    655399307989522 % Nat.gcd 722204136308736 g.slope =
      g.const % Nat.gcd 722204136308736 g.slope := by
  obtain ⟨m, z, hmz⟩ := h
  generalize hd : Nat.gcd 722204136308736 g.slope = d
  have hdvdS : d ∣ 722204136308736 := by
    rw [← hd]; exact Nat.gcd_dvd_left _ _
  have hdvdg : d ∣ g.slope := by
    rw [← hd]; exact Nat.gcd_dvd_right _ _
  obtain ⟨a, ha⟩ := hdvdS
  obtain ⟨b, hb⟩ := hdvdg
  have hleft : Dleaf m % d = 655399307989522 % d := by
    have e : Dleaf m = 655399307989522 + d * (a * m) := by
      unfold Dleaf
      rw [ha, Nat.mul_assoc]
    rw [e, Nat.add_mul_mod_self_left]
  have hright : (g.const + g.slope * z) % d = g.const % d := by
    have e : g.const + g.slope * z = g.const + d * (b * z) := by
      rw [hb, Nat.mul_assoc]
    rw [e, Nat.add_mul_mod_self_left]
  rw [hmz] at hleft
  exact hleft.symm.trans hright

theorem Dleaf_not_foot {gates : List Gate}
    (hcat : CatalogueIncompatible gates) (m : Nat) :
    ¬ FootOf gates (Dleaf m) := by
  rintro ⟨g, hg, z, hz⟩
  exact hcat g hg ⟨m, z, hz⟩

theorem D_not_foot_leaf {gates : List Gate}
    (hcat : CatalogueIncompatible gates) (m : Nat) :
    ¬ FootOf gates (D (928 + 1024 * m)) := by
  rw [D_leaf]
  exact Dleaf_not_foot hcat m

/-- Shield exclusion under the explicit landed-route hypothesis
    Shield -> Foot for the same catalogue. -/
theorem Dleaf_not_shield {gates : List Gate} {Shield : Nat → Prop}
    (hcat : CatalogueIncompatible gates)
    (shield_foot : ∀ x : Nat, Shield x → FootOf gates x) (m : Nat) :
    ¬ Shield (Dleaf m) :=
  fun h => Dleaf_not_foot hcat m (shield_foot _ h)

theorem D_not_shield_leaf {gates : List Gate} {Shield : Nat → Prop}
    (hcat : CatalogueIncompatible gates)
    (shield_foot : ∀ x : Nat, Shield x → FootOf gates x) (m : Nat) :
    ¬ Shield (D (928 + 1024 * m)) := by
  rw [D_leaf]
  exact Dleaf_not_shield hcat shield_foot m

#print axioms D_leaf
#print axioms E_leaf
#print axioms compatible_mod_gcd
#print axioms Dleaf_not_foot
#print axioms D_not_shield_leaf

end Row314Ray40Leaf928NotFoot
