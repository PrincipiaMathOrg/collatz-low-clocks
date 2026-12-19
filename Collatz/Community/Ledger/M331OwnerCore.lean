import Collatz.Community.Ledger.H2TariffAnchor

/-! M331 owner line (n-70fefdd0c5, source n-72c02959c0).
P(s)=23186861362+36691771392s = parent h(s), h(s)=80509935+127401984s, B(s)=82944P(s)+75538.
Uniform identities hold for all s. Guard h(s) holds for all s, since v₂(3P(s)-278)=7.
Under the catalogue facts Foot (P s) and ¬LowDonors (P s), kept as explicit hypotheses,
the fee is exactly 2^65 and W (P s) = 2^65*P(s). -/
namespace CollatzConjecture.M331OwnerCore
open Row314TwoFamilyIndependentPointed (fee)
open Row314LocalizedFootprints (LowDonors)
open H2TariffAnchor (W)

def P (s : ℕ) : ℕ := 23186861362+36691771392*s
def h (s : ℕ) : ℕ := 80509935+127401984*s
def B (s : ℕ) : ℕ := 1923211028885266+3043362286338048*s

theorem identities (s : ℕ) :
    P s % 2304 = 2098 ∧ P s % 150994944 = 84634930 ∧ h s % 128 = 111 ∧ h s % 288 = 111 ∧
    h s % 1728 = 687 ∧ P s = 82+288*h s ∧ B s = 82944*P s+75538 := by
  simp only [P, h, B]; omega

theorem v2 (s : ℕ) : 2^7 ∣ 3*P s-278 ∧ ¬2^8 ∣ 3*P s-278 := by
  simp only [P]; constructor <;> omega

theorem weight_literal (s : ℕ) : 2^65*P s =
    855444194834796964750750121984+1353687432958563330602192338944*s := by
  simp only [P]; ring

theorem guard (s : ℕ) : Row314CommonRank.Guard (h s) := by
  rintro (a | b | ⟨g, w, e, _⟩)
  · simp only [h] at a; omega
  · simp only [h] at b; omega
  · have d : 256 ∣ 4^(g+11) :=
      (show 256 ∣ 4^11 by norm_num).trans (pow_dvd_pow 4 (by omega))
    obtain ⟨c, hc⟩ := d
    change 3*(82+288*h s) = 278+4^(g+11)*w at e
    rw [hc, mul_assoc] at e
    generalize c*w = X at e
    simp only [h] at e
    omega

theorem not_raised (s : ℕ) : ¬Row314OwnThreeFourFive.Raised (P s) := by
  change ¬(_ % 2304 = 1522 ∨ _ % 4608 = 370 ∨ _ % 9216 = 2674 ∨ _ % 9437184 = 6010930)
  simp only [P]; omega

theorem not_floor (s : ℕ) (nolow : ¬LowDonors (P s)) : ¬Row314StratifiedPrice.Floor LowDonors (P s) := by
  rintro (a | ⟨t, e, _⟩ | ⟨t, e, _⟩)
  · exact nolow a
  · change P s = 82+288*(127+288*t) at e
    simp only [P] at e; omega
  · change P s = 82+288*(1007+1728*t) at e
    simp only [P] at e; omega

theorem fee_P (s : ℕ) (foot : Row314FootRank.Foot (P s)) (nolow : ¬LowDonors (P s)) :
    fee (P s) = 2^65 := by
  classical
  have five := (identities s).1
  rw [H2TariffAnchor.fee_eq (by omega) (by omega), Row314StratifiedPrice.price,
    if_pos ⟨five, not_raised s⟩, if_neg (not_not_intro (Row314JointPrice.keep_of_foot foot)),
    if_neg (not_floor s nolow),
    if_pos (show Row314StratifiedPrice.Middle (P s) from Or.inl foot)]
  rfl

theorem weight_P (s : ℕ) (foot : Row314FootRank.Foot (P s)) (nolow : ¬LowDonors (P s)) :
    W (P s) = 2^65*P s := by
  have row : P s % 288 = 82 := by simp only [P]; omega
  have e : P s = Row314CommonRank.parent (h s) := (identities s).2.2.2.2.2.1
  have live := H2TariffAnchor.live_of_guard (guard s)
  rw [← e] at live
  rw [H2TariffAnchor.W_eq live row, fee_P s foot nolow]

#print axioms identities
#print axioms guard
#print axioms fee_P
#print axioms weight_P
end CollatzConjecture.M331OwnerCore
