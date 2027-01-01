import Collatz.Community.Ledger.Row314HeightOneMissingShield
import Collatz.Community.Ledger.TransportFamilyContacts

/-!
Not Foot / not Shield for the transport family of n-6c993aefb2 (part lean-4f1d13884791,
paper n-fd45a7adf3). For every `u`, with `B1 u = 22957714 + 42467328*u` and
`B2 u = 103309714 + 191102976*u`:
* `B1 u % 2654208 = 1724050` (`2654208 = 2^15*3^4` divides the step `42467328`),
* `B2 u % 21233664 = 18375058` (`21233664 = 2^18*3^4` divides the step `191102976`),
* every `CompanionBook` gate mismatches these residues modulo `gcd slope M`,
so neither is `Row314FootRank.Foot`, hence neither is
`Row314TwoFamilyIndependentFootprints.Shield` (route `previous_shield`, `shield_foot`).
-/

namespace CollatzConjecture.TransportFamilyNotShield
open ThreeHeightSixGateCertificates (Gate)
open TransportFamilyContacts (B1 B2)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- A gate cannot meet a number with residue `r` modulo `M` when the two residues
already differ modulo `gcd slope M`. -/
def avoids (M r : ℕ) (g : Gate) : Bool :=
  decide (r % Nat.gcd g.form.slope M ≠ g.form.constant % Nat.gcd g.form.slope M)

theorem companion_ok_B1 {gs : List Gate} (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoids 2654208 1724050) = true := by
  cases h <;> decide +kernel

theorem companion_ok_B2 {gs : List Gate} (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoids 21233664 18375058) = true := by
  cases h <;> decide +kernel

theorem not_foot_of {b M r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs → gs.all (avoids M r) = true)
    (hb : b % M = r) : ¬Row314FootRank.Foot b := by
  rintro ⟨gs, book, g, mem, hit⟩
  have hall := List.all_eq_true.1 (ok gs book) g mem
  unfold avoids at hall
  rw [decide_eq_true_eq] at hall
  set d := Nat.gcd g.form.slope M with hd
  have hdvd_slope : d ∣ g.form.slope := Nat.gcd_dvd_left _ _
  have hdvd_mod : d ∣ M := Nat.gcd_dvd_right _ _
  have left : b % d = g.form.constant % d := by
    have h := congrArg (fun x : ℕ => x % d) hit
    rwa [Nat.mod_mod_of_dvd b hdvd_slope,
      Nat.mod_mod_of_dvd g.form.constant hdvd_slope] at h
  have right : b % d = r % d := by
    have h := congrArg (fun x : ℕ => x % d) hb
    rwa [Nat.mod_mod_of_dvd b hdvd_mod] at h
  exact hall (right.symm.trans left)

theorem B1_mod (u : ℕ) : B1 u % 2654208 = 1724050 := by
  unfold B1; omega

theorem B2_mod (u : ℕ) : B2 u % 21233664 = 18375058 := by
  unfold B2; omega

theorem B1_not_foot (u : ℕ) : ¬Row314FootRank.Foot (B1 u) :=
  not_foot_of (fun _ book => companion_ok_B1 book) (B1_mod u)

theorem B2_not_foot (u : ℕ) : ¬Row314FootRank.Foot (B2 u) :=
  not_foot_of (fun _ book => companion_ok_B2 book) (B2_mod u)

theorem B1_not_shield (u : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (B1 u) :=
  fun h => B1_not_foot u (Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield h))

theorem B2_not_shield (u : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (B2 u) :=
  fun h => B2_not_foot u (Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield h))

end CollatzConjecture.TransportFamilyNotShield
