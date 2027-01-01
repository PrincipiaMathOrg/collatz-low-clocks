import Collatz.Community.Ledger.CGCost
/-! Not-Shield for rows C-G of the 71 pure binary-slope helper forms
(notes n-2d3dd0019b, n-43c0fecfba). Shield implies Foot
(previous_shield then shield_foot), and Foot is excluded by a
modulus certificate modulo 127401984 = 2^19 * 3^5: each helper
progression is constant modulo that modulus (its t-step is a
multiple of it), and every gate in every CompanionBook mismatches
that residue modulo gcd slope modulus, by kernel decide, as in
Row314HeightOneMissingShield. Hence the CGCost cost comparison is
unconditional on Shield, and Discounted on C-G follows from
not-Paid and terminal alone. Terminal, necessity projection and
the two iff statements remain open. -/
namespace CollatzConjecture.CGNotShield
open ThreeHeightSixGateCertificates (Gate)
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

def avoidsResidue (r : ℕ) (g : Gate) : Bool :=
  decide (r % Nat.gcd g.form.slope 127401984 ≠
    g.form.constant % Nat.gcd g.form.slope 127401984)

private theorem not_foot_of {b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (avoidsResidue r) = true)
    (hb : b % 127401984 = r) : ¬ Row314FootRank.Foot b := by
  rintro ⟨gs, book, g, mem, hit⟩
  have hall := List.all_eq_true.1 (ok gs book) g mem
  unfold avoidsResidue at hall
  rw [decide_eq_true_eq] at hall
  set d := Nat.gcd g.form.slope 127401984 with hd
  have hdvd_slope : d ∣ g.form.slope := Nat.gcd_dvd_left _ _
  have hdvd_mod : d ∣ 127401984 := Nat.gcd_dvd_right _ _
  have left : b % d = g.form.constant % d := by
    have h := congrArg (fun x : ℕ => x % d) hit
    rwa [Nat.mod_mod_of_dvd b hdvd_slope,
      Nat.mod_mod_of_dvd g.form.constant hdvd_slope] at h
  have right : b % d = r % d := by
    have h := congrArg (fun x : ℕ => x % d) hb
    rwa [Nat.mod_mod_of_dvd b hdvd_mod] at h
  exact hall (right.symm.trans left)

private theorem not_shield_of {b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (avoidsResidue r) = true)
    (hb : b % 127401984 = r) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield b := by
  intro h
  exact not_foot_of ok hb
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

theorem companion_ok_C {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 17444242) = true := by
  cases h <;> decide +kernel

theorem cC_mod (t : ℕ) :
    CGRowArithmetic.cC t % 127401984 = 17444242 := by
  have e : CGRowArithmetic.cC t =
      17444242 + 127401984 * (8949808184705111766 + 12465611924840644608 * t) := by
    unfold CGRowArithmetic.cC CGRowArithmetic.wC
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_C (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cC t) :=
  not_shield_of (fun gs book => companion_ok_C book) (cC_mod t)

theorem cost_C (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hC t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cC t) :=
  CGCost.cost_C t (not_shield_C t)

theorem discounted_C (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hC t)
      (CGRowArithmetic.cC t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cC t) :=
  CGCost.discounted_C t unpaid term (not_shield_C t)

theorem companion_ok_D {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 81550162) = true := by
  cases h <;> decide +kernel

theorem cD_mod (t : ℕ) :
    CGRowArithmetic.cD t % 127401984 = 81550162 := by
  have e : CGRowArithmetic.cD t =
      81550162 + 127401984 * (542885709336032788777 + 673143043941394808832 * t) := by
    unfold CGRowArithmetic.cD CGRowArithmetic.wD
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_D (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cD t) :=
  not_shield_of (fun gs book => companion_ok_D book) (cD_mod t)

theorem cost_D (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hD t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cD t) :=
  CGCost.cost_D t (not_shield_D t)

theorem discounted_D (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hD t)
      (CGRowArithmetic.cD t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cD t) :=
  CGCost.discounted_D t unpaid term (not_shield_D t)

theorem companion_ok_E {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 9822610) = true := by
  cases h <;> decide +kernel

theorem cE_mod (t : ℕ) :
    CGRowArithmetic.cE t % 127401984 = 9822610 := by
  have e : CGRowArithmetic.cE t =
      9822610 + 127401984 * (59269535327312850 + 60798594969501696 * t) := by
    unfold CGRowArithmetic.cE CGRowArithmetic.wE
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_E (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cE t) :=
  not_shield_of (fun gs book => companion_ok_E book) (cE_mod t)

theorem cost_E (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hE t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cE t) :=
  CGCost.cost_E t (not_shield_E t)

theorem discounted_E (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hE t)
      (CGRowArithmetic.cE t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cE t) :=
  CGCost.discounted_E t unpaid term (not_shield_E t)

theorem companion_ok_F {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 9822610) = true := by
  cases h <;> decide +kernel

theorem cF_mod (t : ℕ) :
    CGRowArithmetic.cF t % 127401984 = 9822610 := by
  have e : CGRowArithmetic.cF t =
      9822610 + 127401984 * (18737138680978386 + 60798594969501696 * t) := by
    unfold CGRowArithmetic.cF CGRowArithmetic.wF
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_F (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cF t) :=
  not_shield_of (fun gs book => companion_ok_F book) (cF_mod t)

theorem cost_F (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hF t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cF t) :=
  CGCost.cost_F t (not_shield_F t)

theorem discounted_F (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hF t)
      (CGRowArithmetic.cF t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cF t) :=
  CGCost.discounted_F t unpaid term (not_shield_F t)

theorem companion_ok_G {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsResidue 97171858) = true := by
  cases h <;> decide +kernel

theorem cG_mod (t : ℕ) :
    CGRowArithmetic.cG t % 127401984 = 97171858 := by
  have e : CGRowArithmetic.cG t =
      97171858 + 127401984 * (147430698070876474219853 + 193865196655121704943616 * t) := by
    unfold CGRowArithmetic.cG CGRowArithmetic.wG
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_G (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cG t) :=
  not_shield_of (fun gs book => companion_ok_G book) (cG_mod t)

theorem cost_G (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cG t) :=
  CGCost.cost_G t (not_shield_G t)

theorem discounted_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hG t)
      (CGRowArithmetic.cG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  CGCost.discounted_G t unpaid term (not_shield_G t)

#print axioms not_shield_C
#print axioms not_shield_G
#print axioms cost_C
#print axioms discounted_G
end CollatzConjecture.CGNotShield
