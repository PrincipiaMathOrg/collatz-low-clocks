import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees

namespace CollatzConjecture.Row314Pow66Promotion

open Row314LocalizedFootprints (LowDonors)
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

def B (z : ℕ) : ℕ := 140871983016552219442 + 2^548*3^8*z
def h (z : ℕ) : ℕ := 489138829918584095 + 2^543*3^6*z

private theorem stable (a s m z : ℕ) (dvd : m ∣ s) : (a+s*z)%m=a%m := by
  obtain ⟨k,rfl⟩ := dvd
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem parent_eq (z : ℕ) : B z = 82+288*h z := by
  unfold B h
  rw [Nat.mul_add, ← Nat.mul_assoc,
    show 288*((2 : ℕ)^543*3^6)=2^548*3^8 by decide +kernel,
    ← Nat.add_assoc, show 82+288*489138829918584095=140871983016552219442 by decide +kernel]

theorem companion_five (z : ℕ) : B z % 2304 = 2098 := by
  unfold B
  rw [stable _ (2^548*3^8) 2304 z (by decide +kernel)]

theorem not_raised (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (B z) := by
  unfold Row314OwnThreeFourFive.Raised B
  rw [stable _ (2^548*3^8) 2304 z (by decide +kernel), stable _ (2^548*3^8) 4608 z (by decide +kernel),
    stable _ (2^548*3^8) 9216 z (by decide +kernel), stable _ (2^548*3^8) 9437184 z (by decide +kernel)]
  decide +kernel

theorem index_mod_288 (z : ℕ) : h z % 288 = 191 := by
  unfold h
  rw [stable _ (2^543*3^6) 288 z (by decide +kernel)]

theorem index_mod_1728 (z : ℕ) : h z % 1728 = 1055 := by
  unfold h
  rw [stable _ (2^543*3^6) 1728 z (by decide +kernel)]

theorem nonspecial (z : ℕ) : h z % 32768 ≠ 20871 := by
  unfold h
  rw [stable _ (2^543*3^6) 32768 z (by decide +kernel)]
  decide +kernel

theorem no_image {A : ℕ → Prop} (z : ℕ) :
    ¬Row314StratifiedPrice.Image A (B z) := by
  rintro ⟨t,eq,_⟩
  change B z = 82+288*(1007+1728*t) at eq
  rw [parent_eq] at eq
  have hEq : h z = 1007+1728*t := by omega
  have residue := congrArg (fun n : ℕ => n%1728) hEq
  rw [index_mod_1728, Nat.add_mul_mod_self_left] at residue
  omega

theorem not_floor_of_not_low (z : ℕ) (notLow : ¬LowDonors (B z)) :
    ¬Row314StratifiedPrice.Floor LowDonors (B z) := by
  rintro (low | ⟨t,eq,_⟩ | img)
  · exact notLow low
  · change B z = 82+288*(127+288*t) at eq
    rw [parent_eq] at eq
    have hEq : h z = 127+288*t := by omega
    have residue := congrArg (fun n : ℕ => n%288) hEq
    rw [index_mod_288, Nat.add_mul_mod_self_left] at residue
    omega
  · exact no_image z img

theorem no_legacy (z : ℕ) : ¬Row314MiddleLegacy.Legacy (B z) :=
  no_image (A:=Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors) z

private theorem avoid_head (z : ℕ) {a m : ℕ}
    (remainder : 140871983016552219442 % Nat.gcd (2^548*3^8) m ≠
      a % Nat.gcd (2^548*3^8) m) (t : ℕ) :
    B z ≠ a+m*t := by
  intro eq
  have cmp := congrArg (fun n : ℕ => n%m) eq
  rw [Nat.add_mul_mod_self_left] at cmp
  exact Row314RebookedCrossedCells1533Fees.avoid remainder z cmp

theorem no_middle_images (z : ℕ) : ¬Row314RaisedFiveLower.MiddleImages (B z) := by
  intro hit
  generalize he : B z = b at hit
  cases hit <;> exact avoid_head z (by decide +kernel) _ he

theorem middle (z : ℕ) : Row314StratifiedPrice.Middle (B z) := by
  apply Or.inl
  refine ⟨Row314FootRank.b6561_3836, .of6561_3836,
    Row314FootRank.b6561_3836[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change B z % 521838526464 = 826956628786 % 521838526464
  unfold B
  rw [stable _ (2^548*3^8) 521838526464 z (by decide +kernel)]

theorem promoted_of_checks (z : ℕ) (middle : Row314StratifiedPrice.Middle (B z))
    (notLow : ¬LowDonors (B z)) (allowed : Row314MiddleFootprints.Allowed (B z)) :
    Row314MiddleFootprints.Promoted (B z) :=
  ⟨companion_five z,not_raised z,middle,not_floor_of_not_low z notLow,allowed⟩

theorem buyer_promoted_of_middle (L z : ℕ) (hit : Row314MiddleFootprints.Promoted (B z)) :
    Row314BuyerFootprints.Promoted L (B z) :=
  ⟨hit.1, hit.2.1, hit.2.2.1, hit.2.2.2.1, Or.inl hit.2.2.2.2⟩


private def apartAt (M r a d : ℕ) : Prop :=
  r % Nat.gcd M d ≠ a % Nat.gcd M d

private instance (M r a d : ℕ) : Decidable (apartAt M r a d) := by
  unfold apartAt
  infer_instance

private theorem congruence_gate {x M r a d : ℕ}
    (hx : x % M = r) (hit : x % d = a % d) :
    r % Nat.gcd M d = a % Nat.gcd M d := by
  rw [← hx, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _)]
  have eq := congrArg (fun n : ℕ => n % Nat.gcd M d) hit
  rwa [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _),
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)] at eq

private theorem b_mod {M : ℕ} (z : ℕ) (dvd : M ∣ (2 : ℕ)^548*3^8) :
    B z % M = 140871983016552219442 % M :=
  stable _ _ _ _ dvd

set_option maxHeartbeats 30000000 in
theorem not_low (z : ℕ) : ¬LowDonors (B z) := by
  have hx : B z % 262144 = 49970 := b_mod z (by decide +kernel)
  intro low
  rcases Row314LocalizedFootprints.lowDonors_subset low with cheap | interior
  · obtain ⟨gs, tag, g, mem, hit⟩ := cheap
    have scan : gs.all (fun g => decide (apartAt 262144 49970 g.form.constant g.form.slope)) = true := by
      cases tag <;> decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp scan g mem)) (congruence_gate hx hit)
  · obtain ⟨rs, tag, g, mem, hit⟩ := interior
    have scan : rs.all (fun g => decide (apartAt 262144 49970 g.gate.form.constant g.gate.form.slope)) = true := by
      cases tag <;> decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp scan g mem)) (congruence_gate hx hit)

theorem not_floor (z : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (B z) :=
  not_floor_of_not_low z (not_low z)


open ThreeHeightSixGateCertificates (value)

private def parameter (z : ℕ) : ℕ := 269953204 + 2^517*3^3*z
def source (z : ℕ) : ℕ := 8161519020324274 + 2^526*3^13*z

private theorem source_mod {M : ℕ} (z : ℕ) (dvd : M ∣ (2 : ℕ)^526*3^13) :
    source z % M = 8161519020324274 % M :=
  stable _ _ _ _ dvd

private theorem b_parameter (z : ℕ) :
    B z = 826956628786 + 521838526464 * parameter z := by
  unfold B parameter
  rw [Nat.mul_add, ← Nat.mul_assoc,
    show 521838526464 * (2^517*3^3 : ℕ) = 2^548*3^8 by decide +kernel,
    ← Nat.add_assoc,
    show 826956628786 + 521838526464 * 269953204 = (140871983016552219442 : ℕ) by decide +kernel]

private theorem source_parameter (z : ℕ) :
    source z = 47910322 + 30233088 * parameter z := by
  unfold source parameter
  rw [Nat.mul_add, ← Nat.mul_assoc,
    show 30233088 * (2^517*3^3 : ℕ) = 2^526*3^13 by decide +kernel,
    ← Nat.add_assoc,
    show 47910322 + 30233088 * 269953204 = (8161519020324274 : ℕ) by decide +kernel]

private theorem source_index (z : ℕ) :
    (source z - 946) / 4608 = 3836 + 6561 * (1 + parameter z) := by
  rw [source_parameter]
  generalize parameter z = q
  omega

private theorem congruence_value {x M r : ℕ} {f : ThreeHeightSixGateCertificates.Form} {t : ℕ}
    (hx : x % M = r) (hit : x = value f t) :
    r % Nat.gcd M f.slope = f.constant % Nat.gcd M f.slope := by
  apply congruence_gate hx
  rw [hit]
  unfold value
  exact Nat.add_mul_mod_self_left _ _ _

private def relevantEdge (a d p q : ℕ) : Prop :=
  apartAt 2097152 1360690 a d ∨
    (p = 47910322 ∧ q = 30233088 ∧ a = 826956628786 ∧ d = 521838526464)

private instance (a d p q : ℕ) : Decidable (relevantEdge a d p q) := by
  unfold relevantEdge
  infer_instance

set_option maxHeartbeats 100000000 in
private theorem incoming_scan {f gs} (tag : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (relevantEdge g.form.constant g.form.slope f.constant f.slope ∧
      apartAt 2048 1458 g.form.constant g.form.slope)) = true := by
  cases tag <;> decide +kernel

theorem incoming (z : ℕ) : Row314CarrySix.Edge (source z) (B z) := by
  refine ⟨⟨47910322,30233088⟩, Row314FootRank.b6561_3836, .b6561_3836,
    Row314FootRank.b6561_3836[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    parameter z, source_parameter z, ?_⟩
  change B z = 826956628786 + 521838526464 * parameter z
  exact b_parameter z

theorem incoming_unique (z a : ℕ) (edge : Row314CarrySix.Edge a (B z)) :
    a = source z := by
  obtain ⟨f, gs, tag, g, mem, t, fromEq, toEq⟩ := edge
  have hx : B z % 2097152 = 1360690 := b_mod z (by decide +kernel)
  have hit := congruence_value hx toEq
  have scan := List.all_eq_true.mp (incoming_scan tag) g mem
  have guard : relevantEdge g.form.constant g.form.slope f.constant f.slope ∧
      apartAt 2048 1458 g.form.constant g.form.slope := of_decide_eq_true scan
  rcases guard.1 with
    apart | ⟨p, q, a0, d⟩
  · exact False.elim (apart hit)
  · unfold value at toEq fromEq
    rw [a0, d, b_parameter] at toEq
    have tEq : parameter z = t :=
      Nat.mul_left_cancel (by decide) (Nat.add_left_cancel toEq)
    rw [source_parameter, fromEq, p, q, tEq]

theorem source_no_incoming (z a : ℕ) : ¬Row314CarrySix.Edge a (source z) := by
  rintro ⟨f, gs, tag, g, mem, t, _, eq⟩
  have hx : source z % 2048 = 1458 := source_mod z (by decide +kernel)
  have scan := List.all_eq_true.mp (incoming_scan tag) g mem
  have guard : relevantEdge g.form.constant g.form.slope f.constant f.slope ∧
      apartAt 2048 1458 g.form.constant g.form.slope := of_decide_eq_true scan
  exact guard.2 (congruence_value hx eq)

set_option maxHeartbeats 100000000 in
private theorem used_scan {rs} (tag : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (apartAt 65536 49970 r.gate.form.constant r.gate.form.slope ∧
      apartAt 113246208 25736626 r.gate.form.constant r.gate.form.slope)) = true := by
  cases tag <;> decide +kernel

theorem not_five_donor (z : ℕ) : ¬Row314MiddleOwnOne.FiveDonor (B z) := by
  rintro ⟨_, rs, tag, r, mem, t, eq⟩
  have hx : B z % 65536 = 49970 := b_mod z (by decide +kernel)
  have scan := List.all_eq_true.mp (used_scan tag) r mem
  have apart : apartAt 65536 49970 r.gate.form.constant r.gate.form.slope ∧
      apartAt 113246208 25736626 r.gate.form.constant r.gate.form.slope := of_decide_eq_true scan
  exact apart.1 (congruence_value hx eq)

theorem source_not_six_donor (z : ℕ) :
    ¬Row314TwoFamilyIndependentOne.SixDonor (source z) := by
  rintro ⟨_, rs, tag, r, mem, t, eq⟩
  have hx : source z % 113246208 = 25736626 := source_mod z (by decide +kernel)
  have scan := List.all_eq_true.mp (used_scan tag) r mem
  have apart : apartAt 65536 49970 r.gate.form.constant r.gate.form.slope ∧
      apartAt 113246208 25736626 r.gate.form.constant r.gate.form.slope := of_decide_eq_true scan
  exact apart.2 (congruence_value hx eq)

private theorem source_avoid_head (z : ℕ) {a d : ℕ} (t : ℕ)
    (apart : apartAt 113246208 25736626 a d) : source z ≠ a+d*t := by
  intro eq
  have hx : source z % 113246208 = 25736626 := source_mod z (by decide +kernel)
  exact apart (congruence_value (f := ⟨a,d⟩) hx eq)

theorem source_not_six_image (z : ℕ) : ¬Row314TwoFamilyLower.SixImages (source z) := by
  intro hit
  generalize he : source z = b at hit
  cases hit <;> exact source_avoid_head z _ (by decide +kernel) he

theorem source_not_earlier (z : ℕ) :
    ¬Row314ChooseSix.Earlier Row314TwoFamilyIndependentFootprints.CheapSix (source z) := by
  rintro ((donor | ⟨_, a, edge⟩ | image) | notSelected)
  · exact source_not_six_donor z donor
  · exact source_no_incoming z a edge
  · exact source_not_six_image z image
  · apply notSelected
    rw [source_index]
    exact .of23 (.ray6561_3836 (1 + parameter z))

theorem allowed (z : ℕ) : Row314MiddleFootprints.Allowed (B z) := by
  rintro (⟨a, earlier, edge⟩ | five | image | legacy)
  · rw [incoming_unique z a edge] at earlier
    exact source_not_earlier z earlier
  · exact not_five_donor z five
  · exact no_middle_images z image
  · exact no_legacy z legacy

theorem promoted (z : ℕ) : Row314MiddleFootprints.Promoted (B z) :=
  promoted_of_checks z (middle z) (not_low z) (allowed z)

theorem not_kept (z : ℕ) : ¬Row314MiddleFootprints.Kept (B z) :=
  fun kept => kept.2 (promoted z)

theorem buyer_promoted (L z : ℕ) : Row314BuyerFootprints.Promoted L (B z) :=
  buyer_promoted_of_middle L z (promoted z)

end CollatzConjecture.Row314Pow66Promotion
