import Collatz.Community.Ledger.Row314HeightOneMissingReceipts

namespace CollatzConjecture.Row314HeightOneMissingShield
open ThreeHeightSixGateCertificates (Gate)
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- A gate cannot meet a number with residue `r` modulo `429981696 = 2^16 * 3^8`
when the two residues already differ modulo `gcd (slope) 429981696`. -/
def avoidsResidue (r : ℕ) (g : Gate) : Bool :=
  decide (r % Nat.gcd g.form.slope 429981696 ≠
    g.form.constant % Nat.gcd g.form.slope 429981696)

private theorem companion_ok_c2 {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 275162770) = true := by
  cases h <;> decide +kernel

private theorem companion_ok_c3 {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 322938514) = true := by
  cases h <;> decide +kernel

private theorem companion_ok_c4 {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 115910290) = true := by
  cases h <;> decide +kernel

private theorem not_foot_of {b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (avoidsResidue r) = true)
    (hb : b % 429981696 = r) : ¬Row314FootRank.Foot b := by
  rintro ⟨gs, book, g, mem, hit⟩
  have hall := List.all_eq_true.1 (ok gs book) g mem
  unfold avoidsResidue at hall
  rw [decide_eq_true_eq] at hall
  set d := Nat.gcd g.form.slope 429981696 with hd
  have hdvd_slope : d ∣ g.form.slope := Nat.gcd_dvd_left _ _
  have hdvd_mod : d ∣ 429981696 := Nat.gcd_dvd_right _ _
  have left : b % d = g.form.constant % d := by
    have h := congrArg (fun x : ℕ => x % d) hit
    rwa [Nat.mod_mod_of_dvd b hdvd_slope,
      Nat.mod_mod_of_dvd g.form.constant hdvd_slope] at h
  have right : b % d = r % d := by
    have h := congrArg (fun x : ℕ => x % d) hb
    rwa [Nat.mod_mod_of_dvd b hdvd_mod] at h
  exact hall (right.symm.trans left)

private theorem chart_mod (x d z M r : ℕ) (initial : x % M = r)
    (stride : d % M = 0) : (x + d * z) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod,
    add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x + m * y - d) / m = (x - d) / m + y := by
  rw [show x + m * y - d = x - d + m * y by omega,
    Nat.add_mul_div_left _ _ pm]

theorem c2_caller_mod (z : ℕ) :
    Row314HeightOneMissingReceipts.C2.caller z % 429981696 = 275162770 := by
  have eq : Row314HeightOneMissingReceipts.C2.caller z =
      194449215477004533950045706888850 + (11 * 2 ^ 86 * 3 ^ 15) * z := by
    rw [(Row314HeightOneMissingReceipts.C2.coordinates z).1]
    have cAdd : (11 : ℕ) * 2 ^ 86 * (55518811 + 3486784401 * z) =
        11 * 2 ^ 86 * 55518811 + 243 * ((11 * 2 ^ 86 * 3 ^ 15) * z) := by
      rw [mul_add]
      have step : (11 : ℕ) * 2 ^ 86 * 3486784401 =
          243 * (11 * 2 ^ 86 * 3 ^ 15) := by decide +kernel
      rw [← mul_assoc, step]
      exact congrArg (fun n : ℕ => _ + n) (Nat.mul_assoc _ _ _)
    rw [cAdd, shifted_div _ _ _ _
      (by decide +kernel : 2003231594 ≤ 11 * (2 : ℕ) ^ 86 * 55518811)
      (by decide : 0 < 243)]
    congr 1
  rw [eq]
  exact chart_mod _ _ z _ _ (by decide +kernel) (by decide +kernel)

theorem c3_caller_mod (z : ℕ) :
    Row314HeightOneMissingReceipts.C3.caller z % 429981696 = 322938514 := by
  have eq : Row314HeightOneMissingReceipts.C3.caller z =
      393920756299495622535140497719666322 + (11 * 2 ^ 86 * 3 ^ 19) * z := by
    rw [(Row314HeightOneMissingReceipts.C3.coordinates z).1]
    have cAdd : (11 : ℕ) * 2 ^ 86 * (112471587835 + 282429536481 * z) =
        11 * 2 ^ 86 * 112471587835 + 243 * ((11 * 2 ^ 86 * 3 ^ 19) * z) := by
      rw [mul_add]
      have step : (11 : ℕ) * 2 ^ 86 * 282429536481 =
          243 * (11 * 2 ^ 86 * 3 ^ 19) := by decide +kernel
      rw [← mul_assoc, step]
      exact congrArg (fun n : ℕ => _ + n) (Nat.mul_assoc _ _ _)
    rw [cAdd, shifted_div _ _ _ _
      (by decide +kernel : 2003231594 ≤ 11 * (2 : ℕ) ^ 86 * 112471587835)
      (by decide : 0 < 243)]
    congr 1
  rw [eq]
  exact chart_mod _ _ z _ _ (by decide +kernel) (by decide +kernel)

theorem c4_caller_mod (z : ℕ) :
    Row314HeightOneMissingReceipts.C4.caller z % 429981696 = 115910290 := by
  have eq : Row314HeightOneMissingReceipts.C4.caller z =
      4233593773921618708270558842717841042 + (11 * 2 ^ 86 * 3 ^ 21) * z := by
    rw [(Row314HeightOneMissingReceipts.C4.coordinates z).1]
    have cAdd : (11 : ℕ) * 2 ^ 86 * (1208768531200 + 2541865828329 * z) =
        11 * 2 ^ 86 * 1208768531200 + 243 * ((11 * 2 ^ 86 * 3 ^ 21) * z) := by
      rw [mul_add]
      have step : (11 : ℕ) * 2 ^ 86 * 2541865828329 =
          243 * (11 * 2 ^ 86 * 3 ^ 21) := by decide +kernel
      rw [← mul_assoc, step]
      exact congrArg (fun n : ℕ => _ + n) (Nat.mul_assoc _ _ _)
    rw [cAdd, shifted_div _ _ _ _
      (by decide +kernel : 2003231594 ≤ 11 * (2 : ℕ) ^ 86 * 1208768531200)
      (by decide : 0 < 243)]
    congr 1
  rw [eq]
  exact chart_mod _ _ z _ _ (by decide +kernel) (by decide +kernel)

theorem c2_not_foot (z : ℕ) :
    ¬Row314FootRank.Foot (Row314HeightOneMissingReceipts.C2.caller z) :=
  not_foot_of (fun gs book => companion_ok_c2 book) (c2_caller_mod z)

theorem c3_not_foot (z : ℕ) :
    ¬Row314FootRank.Foot (Row314HeightOneMissingReceipts.C3.caller z) :=
  not_foot_of (fun gs book => companion_ok_c3 book) (c3_caller_mod z)

theorem c4_not_foot (z : ℕ) :
    ¬Row314FootRank.Foot (Row314HeightOneMissingReceipts.C4.caller z) :=
  not_foot_of (fun gs book => companion_ok_c4 book) (c4_caller_mod z)

theorem c2_not_shield (z : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield
      (Row314HeightOneMissingReceipts.C2.caller z) := by
  intro h
  exact c2_not_foot z
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

theorem c3_not_shield (z : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield
      (Row314HeightOneMissingReceipts.C3.caller z) := by
  intro h
  exact c3_not_foot z
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

theorem c4_not_shield (z : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield
      (Row314HeightOneMissingReceipts.C4.caller z) := by
  intro h
  exact c4_not_foot z
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

/-- C3 is not an Explicit callback member: at its even `h`, Tight would
require Shield of the caller, which `c3_not_shield` refutes. -/
theorem c3_not_explicit (z : ℕ) :
    ∃ h, Row314HeightOneMissingReceipts.C3.caller z = 82 + 288 * h ∧
      h % 2 = 0 ∧ h % 32768 = 27682 ∧ h % 32768 ≠ 20871 ∧
      ¬Row314CompSixCuts.Six h ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked h ∧
      ¬Row314TwoFamilyIndependentFootprints.Shield
        (Row314HeightOneMissingReceipts.C3.caller z) ∧
      ¬Row314TwoFamilyIndependentFootprints.Explicit h := by
  obtain ⟨h, form, even, phase, special, six, checked⟩ :=
    Row314HeightOneMissingReceipts.C3.receipt z
  refine ⟨h, form, even, phase, special, six, checked, c3_not_shield z, ?_⟩
  rintro ⟨tight, -, -, -⟩
  rcases tight with ⟨-, shield⟩ | ⟨odd, -⟩
  · apply c3_not_shield z
    have parent_eq : Row314TariffBottom.parent h =
        Row314HeightOneMissingReceipts.C3.caller z := by
      unfold Row314TariffBottom.parent
      omega
    rwa [parent_eq] at shield
  omega

/-- C4 is not an Explicit callback member, by the same Tight/Shield argument. -/
theorem c4_not_explicit (z : ℕ) :
    ∃ h, Row314HeightOneMissingReceipts.C4.caller z = 82 + 288 * h ∧
      h % 2 = 0 ∧ h % 32768 = 27682 ∧ h % 32768 ≠ 20871 ∧
      ¬Row314CompSixCuts.Six h ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked h ∧
      ¬Row314TwoFamilyIndependentFootprints.Shield
        (Row314HeightOneMissingReceipts.C4.caller z) ∧
      ¬Row314TwoFamilyIndependentFootprints.Explicit h := by
  obtain ⟨h, form, even, phase, special, six, checked⟩ :=
    Row314HeightOneMissingReceipts.C4.receipt z
  refine ⟨h, form, even, phase, special, six, checked, c4_not_shield z, ?_⟩
  rintro ⟨tight, -, -, -⟩
  rcases tight with ⟨-, shield⟩ | ⟨odd, -⟩
  · apply c4_not_shield z
    have parent_eq : Row314TariffBottom.parent h =
        Row314HeightOneMissingReceipts.C4.caller z := by
      unfold Row314TariffBottom.parent
      omega
    rwa [parent_eq] at shield
  omega

#print axioms c2_not_shield
#print axioms c3_not_shield
#print axioms c4_not_shield
#print axioms c3_not_explicit
#print axioms c4_not_explicit
end CollatzConjecture.Row314HeightOneMissingShield
