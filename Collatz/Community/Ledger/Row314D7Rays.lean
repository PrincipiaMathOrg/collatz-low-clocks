import Collatz.Community.Ledger.Row314ShieldFloorDiscount
import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.TwoHelperBook

/-! Building on @ryansandford’s row 7 question (n-962c672f88), a two-receipt Row 7 chart on `t = 2026 + 729 * 2^65 * z` at the
original joint rank. Both receipts belong to the existing b41472_6834
Interior book. The caller is Shield via b729_278 and replacement 729/713. -/

namespace CollatzConjecture.Row314D7InteriorSibling

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TariffBottom (parent Goal)
open Row314ShieldFloor (joint joint_mono)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314LocalizedFootprints (LowDonors)
open AffineHelperChain (Chain)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

def parameter (z : ℕ) : ℕ := 2026 + 729 * 2^65 * z
def index (z : ℕ) : ℕ := 132818586 + 2^81 * 3^6 * z

def caller : Form := ⟨38251752850, 2^86 * 3^8⟩
def first : Form := ⟨50960129842, 2^88 * 3^7⟩
def second : Form := ⟨687961755442, 2^87 * 3^10⟩

theorem outside_full (z : ℕ) : parameter z % 16 = 10 := by
  unfold parameter
  norm_num <;> omega

theorem caller_eq (z : ℕ) : value caller z = parent (index z) := by
  unfold value caller parent index
  norm_num <;> omega

theorem row7 (z : ℕ) : value caller z = TwoHelperBook.B 7 (parameter z) := by
  change 38251752850 + (2^86 * 3^8) * z = 12283282 + 18874368 * parameter z
  unfold parameter
  norm_num <;> omega

private abbrev receipts := Row314JointInterior.b41472_6834
private def firstReceipt : Row314FootInterior.Receipt := receipts[15]'(by decide +kernel)
private def secondReceipt : Row314FootInterior.Receipt := receipts[12]'(by decide +kernel)

private theorem first_form : firstReceipt.gate.form = (⟨669435420466, 309237645312⟩ : Form) := by
  decide +kernel

private theorem second_form : secondReceipt.gate.form = (⟨9037378178866, 4174708211712⟩ : Form) := by
  decide +kernel

private theorem first_donor (z : ℕ) : LowDonors (value first z) := by
  apply Or.inr
  apply Or.inl
  refine ⟨receipts, .b41472_6834Path, firstReceipt, List.getElem_mem (by decide +kernel), ?_⟩
  rw [first_form]
  exact mod_val first z 309237645312 (669435420466 % 309237645312) (by decide +kernel) (by decide +kernel)

private theorem second_donor (z : ℕ) : LowDonors (value second z) := by
  apply Or.inr
  apply Or.inl
  refine ⟨receipts, .b41472_6834Path, secondReceipt, List.getElem_mem (by decide +kernel), ?_⟩
  rw [second_form]
  exact mod_val second z 4174708211712 (9037378178866 % 4174708211712) (by decide +kernel) (by decide +kernel)

private theorem first_unit (L z : ℕ) : joint L (value first z) = value first z := by
  have five : value first z % 2304 = 2098 := mod_val first z _ _ (by decide) (by decide)
  have ordinary : value first z % 9437184 = 8773426 := mod_val first z _ _ (by decide) (by decide)
  rw [Row314ShieldFloorCuts.low_same (first_donor z) L]
  exact Cell28MiddleRows.unit L _ five (by unfold Row314OwnThreeFourFive.Raised; omega) (first_donor z)

private theorem second_unit (L z : ℕ) : joint L (value second z) = value second z := by
  have five : value second z % 2304 = 2098 := mod_val second z _ _ (by decide) (by decide)
  have ordinary : value second z % 9437184 = 479026 := mod_val second z _ _ (by decide) (by decide)
  rw [Row314ShieldFloorCuts.low_same (second_donor z) L]
  exact Cell28MiddleRows.unit L _ five (by unfold Row314OwnThreeFourFive.Raised; omega) (second_donor z)

private def callerGate : Gate := Row314FootRank.b729_278[8]'(by decide +kernel)
private def buyerTicket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel)
private def gateParameter (z : ℕ) : ℕ := 1422 + 2^74 * z
private def shieldBuyer (z : ℕ) : ℕ := 4781469106 + (2^83 * 3^8) * z

private theorem caller_gate_form : callerGate.form = (⟨37129618, 26873856⟩ : Form) := by
  decide +kernel

private theorem caller_gate_eq (z : ℕ) : value caller z = value callerGate.form (gateParameter z) := by
  rw [caller_gate_form]
  unfold value caller gateParameter
  norm_num <;> omega

private theorem buyer_cheap (z : ℕ) : CheapSix (shieldBuyer z) := by
  apply Or.inl
  have phase : shieldBuyer z % 4608 = 946 := by
    unfold shieldBuyer
    norm_num <;> omega
  refine ⟨phase, _, .breplace729_713, buyerTicket, List.getElem_mem (by decide +kernel), 1199 + 2^69 * 3^3 * z, ?_⟩
  have form : buyerTicket.gate.form = (⟨7876018, 3981312⟩ : Form) := by decide +kernel
  rw [form]
  unfold value shieldBuyer
  norm_num <;> omega

private theorem phase (z : ℕ) : value caller z % 576 = 82 := mod_val caller z _ _ (by decide) (by decide)

theorem shield (z : ℕ) : Shield (value caller z) := by
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_278 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have residue : value caller z % callerGate.form.slope = callerGate.form.constant % callerGate.form.slope := by
    rw [caller_gate_form]
    exact mod_val caller z 26873856 (37129618 % 26873856) (by decide +kernel) (by decide +kernel)
  have member : callerGate ∈ Row314FootRank.b729_278 := List.getElem_mem (by decide +kernel)
  apply Row314CarrySixShield.Shield.seed (.seed (.inl ⟨phase z, _, .of729_278, different, callerGate, member, residue⟩))
  refine Or.inr ⟨shieldBuyer z, buyer_cheap z, ⟨4641202, 3359232⟩, _, .b729_278,
    callerGate, member, gateParameter z, ?_, caller_gate_eq z⟩
  unfold value shieldBuyer gateParameter
  norm_num <;> omega

private theorem caller_min (L z : ℕ) : 2^30 * value caller z ≤ joint L (value caller z) := by
  apply le_trans _ (joint_mono L _)
  exact (Row314TwoDonorCuts.h1_weight Row314MiddleFootprints.Allowed L _ (phase z) (shield z)).ge

private theorem first_cheap (L z : ℕ) : joint L (value first z) < joint L (value caller z) := by
  rw [first_unit]
  apply lt_of_lt_of_le _ (caller_min L z)
  unfold value first caller
  norm_num <;> omega

private theorem second_cheap (L z : ℕ) : joint L (value second z) < joint L (value caller z) := by
  rw [second_unit]
  apply lt_of_lt_of_le _ (caller_min L z)
  unfold value second caller
  norm_num <;> omega

def chart : Chain := ⟨caller, 67, [⟨first, false, 69, 38⟩, ⟨second, true, 37, 87⟩], 86⟩

theorem chart_valid : chart.Valid := by decide +kernel

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (value caller z)) :
    ThreeLowPairRank.Q P (value caller z) := by
  apply AffineHelperChain.Chain.pay inv chart_valid z _ below
  intro h mem
  simp only [chart, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨by unfold value first; norm_num <;> omega, mod_val first z 9 1 (by decide) (by decide), first_cheap L z⟩
  · exact ⟨by unfold value second; norm_num <;> omega, mod_val second z 9 1 (by decide) (by decide), second_cheap L z⟩

def Cut (h : ℕ) : Prop := ∃ z, h = index z

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : Cut h) : Goal (joint L) P h := by
  obtain ⟨z, rfl⟩ := cut
  change TriplingAgreementBelowWith (joint L) P (parent (index z)) → ThreeLowPairRank.Q P (parent (index z))
  rw [← caller_eq]
  exact pay inv L z

def Suite (L h : ℕ) : Prop := Row314ShieldFloorCuts.Suite L h ∨ Cut h

theorem purchases {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (joint L) Shield Row314ShieldFloor.Kept' (Suite L) P := by
  have prior := Row314ShieldFloorCuts.all_purchases (L := L) inv
  refine ⟨prior.six, prior.one, prior.five, prior.legacy, ?_⟩
  intro h hit live
  rcases hit with old | sibling
  · exact prior.extra h old live
  · exact goal inv L sibling

theorem open_steps_iff_suite {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (joint L) Shield Row314ShieldFloor.Kept' (Suite L) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (Row314ShieldFloor.protected_tariff Row314MiddleFootprints.Allowed) (purchases invariant)

#print axioms chart_valid
#print axioms shield
#print axioms goal
#print axioms open_steps_iff_suite

end CollatzConjecture.Row314D7InteriorSibling

/-! An explicit one-purchase crossed Row 7 certificate on the existing
b729_591 Shield pencil. The parameter is `t = 2253 + 729 * 2^98 * z`,
so this ray is disjoint from the five-receipt `t = 12 mod 16` ray. -/

namespace CollatzConjecture.Row314D7Crossed

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314ShieldFloor (joint joint_mono)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (Shield)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

def parameter (z : ℕ) : ℕ := 2253 + 729 * 2^98 * z

def pencil (z : ℕ) : ℕ := 49 + 2^102 * z

def index (z : ℕ) : ℕ := Row314ShieldCatalogueCoverage.index (pencil z)

def caller : Form := ⟨42536234386, 2^119 * 3^8⟩

def helper : Form := ⟨127766089522, 2^119 * 3^9⟩

theorem outside_full (z : ℕ) : parameter z % 16 = 13 := by
  change (2253 + 231029321891594808422774159179776 * z) % 16 = 13
  omega

theorem row7 (z : ℕ) : value caller z = 12283282 + 18874368 * parameter z := by
  change 42536234386 + 4360532440172416521060939061249670381568 * z =
    12283282 + 18874368 * (2253 + 231029321891594808422774159179776 * z)
  omega

theorem pencil_eq (z : ℕ) :
    value caller z = value Row314ShieldCatalogueCoverage.caller (pencil z) := by
  change 42536234386 + 4360532440172416521060939061249670381568 * z =
    398028178 + 859963392 * (49 + 5070602400912917605986812821504 * z)
  omega

theorem caller_eq (z : ℕ) : value caller z = parent (index z) := by
  rw [pencil_eq]
  exact Row314ShieldCatalogueCoverage.owner _

theorem shield (z : ℕ) : Shield (value caller z) := by
  rw [pencil_eq]
  exact Row314ShieldOutsideAtMiddle.caller_shield _

theorem explicit_location (z : ℕ) : Row314ShieldFloor.Explicit' (index z) := by
  obtain ⟨_, special, six, checked⟩ := Row314ShieldOutsideAtMiddle.explicit_location (pencil z)
  have even : index z % 2 = 0 := by
    change (1382042 + 2985984 * pencil z) % 2 = 0
    omega
  have shield_at_parent : Shield (parent (index z)) := by
    rw [← caller_eq z]
    exact shield z
  exact ⟨Or.inl ⟨even, shield_at_parent⟩, special, six, checked⟩

theorem helper_gate (z : ℕ) :
    value helper z = 31129325362 + 19327352832 * (5 + (2^88 * 3^7) * z) := by
  change 127766089522 + 13081597320517249563182817183749011144704 * z =
    31129325362 + 19327352832 * (5 + 676843716479281665301096169472 * z)
  omega

theorem helper_donor (z : ℕ) : Row314DirectSupport.Donors (value helper z) := by
  rw [helper_gate]
  exact .gate0 _

private theorem lower_contact : endpoint caller 119 = endpoint (upper helper) 119 := by
  decide +kernel

private theorem upper_contact : endpoint (upper caller) 92 = endpoint helper 92 := by
  decide +kernel

theorem contacts (z : ℕ) :
    shortcutStep^[92] (9 * value caller z - 1) = shortcutStep^[92] (value helper z) ∧
    shortcutStep^[119] (value caller z) = shortcutStep^[119] (9 * value helper z - 1) := by
  constructor
  · rw [← upper_value caller z (by decide), endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel), upper_contact]
  · rw [← upper_value helper z (by decide), endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel), lower_contact]

theorem uniform_order (z : ℕ) : value helper z < 4 * value caller z := by
  change 127766089522 + 13081597320517249563182817183749011144704 * z <
    4 * (42536234386 + 4360532440172416521060939061249670381568 * z)
  omega

theorem swapped (L z : ℕ) : Original54CrossedRank.Swapped (joint L) (value caller z) := by
  obtain ⟨up, low⟩ := contacts z
  have positive : 0 < value helper z := by
    rw [helper_gate]
    omega
  have phase : value helper z % 9 = 1 := mod_val helper z _ _ (by decide) (by decide)
  refine ⟨value helper z, 92, 92, 119, 119, positive, phase, ?_, up, low⟩
  rw [Row314ShieldFloorCuts.direct_support_unit (helper_donor z) L]
  apply (uniform_order z).trans_le
  apply le_trans _ (joint_mono L _)
  change _ ≤ Row314MiddleRaise.weight Row314MiddleFootprints.Allowed L _
  rw [pencil_eq, Row314ShieldOutsideAtMiddle.middle_caller_weight]
  exact Nat.mul_le_mul_right _ (by decide)

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (joint L) P (index z) := by
  unfold Goal
  rw [← caller_eq z]
  exact Original54CrossedRank.buy inv (swapped L z)

/-- The semantic crossed branch of the existing suite already covers this ray. -/
theorem suite (L z : ℕ) : Row314ShieldFloorCuts.Suite L (index z) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
  rw [← caller_eq z]
  exact swapped L z

/-- The same purchase applies after any discount confined to own-one cells. -/
theorem discount_swapped {A : ℕ → Prop} (only_one : ∀ ⦃n⦄, A n → n % 576 = 82)
    (L z : ℕ) : Original54CrossedRank.Swapped (Row314ShieldFloorDiscount.weight A L) (value caller z) := by
  obtain ⟨up, low⟩ := contacts z
  have positive : 0 < value helper z := by
    rw [helper_gate]
    omega
  have phase : value helper z % 9 = 1 := mod_val helper z _ _ (by decide) (by decide)
  have off : ¬A (value helper z) := by
    intro hit
    have row : value helper z % 576 = 370 := mod_val helper z _ _ (by decide) (by decide)
    have one := only_one hit
    omega
  have one : value caller z % 576 = 82 := mod_val caller z _ _ (by decide) (by decide)
  refine ⟨value helper z, 92, 92, 119, 119, positive, phase, ?_, up, low⟩
  rw [Row314ShieldFloorDiscount.weight_eq_of_out L off]
  change joint L (value helper z) < Row314ShieldFloorDiscount.weight A L (value caller z)
  rw [Row314ShieldFloorCuts.direct_support_unit (helper_donor z) L,
    Row314ShieldFloorDiscount.one_weight L one (Or.inl (shield z))]
  exact (uniform_order z).trans_le (Nat.mul_le_mul_right _ (by decide))

/-- The ray contains a buyer whose lower and upper arms enter opposite cycle phases. -/
theorem unmerged_member : ¬OriginalPaidRayResidual.Merged (value caller 2) := by
  apply not_merged_of_phases (s:=610)
  exact Or.inr (by decide +kernel)

#print axioms goal
#print axioms discount_swapped
#print axioms unmerged_member
#print axioms explicit_location
#print axioms suite

end CollatzConjecture.Row314D7Crossed
