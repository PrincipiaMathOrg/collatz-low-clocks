import Collatz.Community.Ledger.Row314FifthBatchTerminalAvoid
import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314MiddleQuarterCriterion

/-! Three fifth-word crossed progressions at the actual costed Batch rank.
The caller is absent from the terminal graph for every choice of the extra
guard. Each refined donor is a literal helper of a cheap companion-six buyer. -/
namespace CollatzConjecture.Row314FifthBatchPayments

open Function
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314CommonRank (parent Below)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private own_floor from Collatz.Community.Ledger.Row314MiddleQuarterCriterion
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale
noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

def caller : Fin 3 → Form := ![⟨78084352943934215165074, 145398897491341278707712⟩, ⟨336630213434217902511250, 581595589965365114830848⟩, ⟨39313558919047527290962, 48466299163780426235904⟩]
def donor : Fin 3 → Form := ![⟨86956433839140480658, 161919374795459002368⟩, ⟨281159045754334848658, 485758124386377007104⟩, ⟨65670651473155419538, 80959687397729501184⟩]
def index : Fin 3 → Form := ![⟨271126225499771580434, 504857282956046106624⟩, ⟨1168854907757701050386, 2019429131824184426496⟩, ⟨136505412913359469760, 168285760985348702208⟩]
def sourceParameter : Fin 3 → Form := ![⟨4654190119739426, 8666449635704832⟩, ⟨20064724292410487, 34665798542819328⟩, ⟨149969325710477933, 184884258895036416⟩]
private def buyer : Fin 3 → Form := ![⟨48912994034516520370, 91079648322445688832⟩, ⟨158151963236813352370, 273238944967337066496⟩, ⟨8208831434144427442, 10119960924716187648⟩]
private def gateParameter : Fin 3 → Form := ![⟨131046901884313, 244019119519584⟩, ⟨423718179968313, 732057358558752⟩, ⟨2443663145070, 3012581722464⟩]
private def ticketParameter : Fin 3 → Form := ![⟨12285647051653, 22876792454961⟩, ⟨39723579372028, 68630377364883⟩, ⟨2061840778652, 2541865828329⟩]
def clock : Fin 3 → ℕ := ![32, 34, 33]

theorem caller_eq (i : Fin 3) (z : ℕ) : parent (value (index i) z) = value (caller i) z := by
  fin_cases i <;> norm_num [parent, index, caller, value] <;> omega

private theorem caller_row (i : Fin 3) (z : ℕ) : value (caller i) z % 576 = 82 :=
  mod_val (caller i) z _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private theorem donor_row (i : Fin 3) (z : ℕ) : value (donor i) z % 576 = 82 :=
  mod_val (donor i) z _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private theorem legacy (i : Fin 3) (z : ℕ) : Row314RebookCompSix.LegacyH1 (value (donor i) z) := by
  fin_cases i
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    exact ⟨donor_row _ z, gs, .of81_19, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) z _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    exact ⟨donor_row _ z, gs, .of81_19, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) z _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b729_278
    let g := gs[8]'(by decide +kernel)
    exact ⟨donor_row _ z, gs, .of729_278, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) z _ _ (by decide) (by decide +kernel)⟩

private theorem buyer_cheap (i : Fin 3) (z : ℕ) : CheapSix (value (buyer i) z) := by
  apply Or.inl
  refine ⟨mod_val (buyer i) z _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide), ?_⟩
  fin_cases i
  · let ts := Row314DeepStableOwnOne.replace729_335
    let t := ts[0]'(by decide +kernel)
    refine ⟨ts, .breplace729_335, t, List.getElem_mem (by decide +kernel), value (ticketParameter (0 : Fin 3)) z, ?_⟩
    change 48912994034516520370 + 91079648322445688832 * z = 5811634 + 3981312 * (12285647051653 + 22876792454961 * z)
    omega
  · let ts := Row314DeepStableOwnOne.replace729_335
    let t := ts[0]'(by decide +kernel)
    refine ⟨ts, .breplace729_335, t, List.getElem_mem (by decide +kernel), value (ticketParameter (1 : Fin 3)) z, ?_⟩
    change 158151963236813352370 + 273238944967337066496 * z = 5811634 + 3981312 * (39723579372028 + 68630377364883 * z)
    omega
  · let ts := Row314DeepStableOwnOne.replace729_713
    let t := ts[0]'(by decide +kernel)
    refine ⟨ts, .breplace729_713, t, List.getElem_mem (by decide +kernel), value (ticketParameter (2 : Fin 3)) z, ?_⟩
    change 8208831434144427442 + 10119960924716187648 * z = 7876018 + 3981312 * (2061840778652 + 2541865828329 * z)
    omega

private theorem buyer_uses (i : Fin 3) (z : ℕ) :
    Row314CarrySix.Edge (value (buyer i) z) (value (donor i) z) := by
  fin_cases i
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    refine ⟨⟨461746, 373248⟩, gs, .b81_19, g, List.getElem_mem (by decide +kernel),
      value (gateParameter (0 : Fin 3)) z, ?_, ?_⟩
    · change 48912994034516520370 + 91079648322445688832 * z = 461746 + 373248 * (131046901884313 + 244019119519584 * z)
      omega
    · change 86956433839140480658 + 161919374795459002368 * z = 820882 + 663552 * (131046901884313 + 244019119519584 * z)
      omega
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    refine ⟨⟨461746, 373248⟩, gs, .b81_19, g, List.getElem_mem (by decide +kernel),
      value (gateParameter (1 : Fin 3)) z, ?_, ?_⟩
    · change 158151963236813352370 + 273238944967337066496 * z = 461746 + 373248 * (423718179968313 + 732057358558752 * z)
      omega
    · change 281159045754334848658 + 485758124386377007104 * z = 820882 + 663552 * (423718179968313 + 732057358558752 * z)
      omega
  · let gs := Row314FootRank.b729_278
    let g := gs[8]'(by decide +kernel)
    refine ⟨⟨4641202, 3359232⟩, gs, .b729_278, g, List.getElem_mem (by decide +kernel),
      value (gateParameter (2 : Fin 3)) z, ?_, ?_⟩
    · change 8208831434144427442 + 10119960924716187648 * z = 4641202 + 3359232 * (2443663145070 + 3012581722464 * z)
      omega
    · change 65670651473155419538 + 80959687397729501184 * z = 37129618 + 26873856 * (2443663145070 + 3012581722464 * z)
      omega

theorem donor_shield (i : Fin 3) (z : ℕ) : Shield (value (donor i) z) :=
  .seed (.seed (Or.inl (legacy i z))) (Or.inr ⟨value (buyer i) z, buyer_cheap i z, buyer_uses i z⟩)

theorem contacts (i : Fin 3) (z : ℕ) :
    shortcutStep^[clock i] (value (caller i) z) = 9 * value (donor i) z - 1 ∧
    shortcutStep^[clock i] (9 * value (caller i) z - 1) = value (donor i) z := by
  have cp : 0 < (caller i).constant := by fin_cases i <;> decide
  have dp : 0 < (donor i).constant := by fin_cases i <;> decide
  have lo : 2 ^ clock i ∣ (caller i).slope := by fin_cases i <;> decide +kernel
  have hi : 2 ^ clock i ∣ (upper (caller i)).slope := by fin_cases i <;> decide +kernel
  have l : endpoint (caller i) (clock i) = upper (donor i) := by fin_cases i <;> decide +kernel
  have r : endpoint (upper (caller i)) (clock i) = donor i := by fin_cases i <;> decide +kernel
  constructor
  · rw [endpoint_value (caller i) _ z lo, l, upper_value (donor i) z dp]
  · rw [← upper_value (caller i) z cp, endpoint_value (upper (caller i)) _ z hi, r]

theorem no_discount (extra : ℕ → Prop) (i : Fin 3) (z : ℕ) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (value (caller i) z) := by
  have addr : value (caller i) z % Row314FifthBatchTerminalAvoid.modulus ∈
      Row314FifthBatchTerminalAvoid.excluded := by
    rw [mod_val (caller i) z _ ((caller i).constant % Row314FifthBatchTerminalAvoid.modulus) rfl
      (by fin_cases i <;> decide +kernel)]
    fin_cases i <;> decide +kernel
  rintro ⟨_, h, _, _, _, ⟨u, _, used, _⟩, _⟩
  exact Row314FifthBatchTerminalAvoid.terminals Row314FifthBatchTerminalAvoid.safe used addr

theorem pay {P : ℕ → Prop} (extra : ℕ → Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : Fin 3) (z : ℕ)
    (below : Below (cost extra) P (value (caller i) z)) : Q P (value (caller i) z) := by
  classical
  have hn := no_discount extra i z
  have old : Below stock P (value (caller i) z) :=
    Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible
      (Nat.succ_pos _) (fun _ _ => positive _) hn below
  have bounds : value (donor i) z < value (caller i) z := by
    apply Nat.add_lt_add_of_lt_of_le
    · fin_cases i <;> decide +kernel
    · exact Nat.mul_le_mul_right z (by fin_cases i <;> decide +kernel)
  have floor : 2 ^ 30 * value (caller i) z ≤ stock (value (caller i) z) :=
    own_floor (caller_row i z)
  have oldFee : stock (value (donor i) z) = 2 ^ 30 * value (donor i) z :=
    shield_stock (donor_row i z) (donor_shield i z)
  have paid := old _ (by have r := donor_row i z; omega) (by have r := donor_row i z; omega)
    (oldFee.trans_lt ((Nat.mul_lt_mul_of_pos_left bounds (by decide : 0 < (2:ℕ)^30)).trans_le floor))
  have lo := OriginalGate54Contacts.labels inv (clock i) (value (caller i) z)
  have hi := OriginalGate54Contacts.labels inv (clock i) (9 * value (caller i) z - 1)
  rw [(contacts i z).1] at lo
  rw [(contacts i z).2] at hi
  exact lo.trans (paid.symm.trans hi.symm)

def Cut (h : ℕ) : Prop := ∃ i : Fin 3, ∃ z : ℕ, h = value (index i) z

theorem filter {P : ℕ → Prop} (extra : ℕ → Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (guard : ℕ → Prop) :
    (∀ h, guard h → Below (cost extra) P (parent h) → Q P (parent h)) ↔
    (∀ h, guard h → ¬Cut h → Below (cost extra) P (parent h) → Q P (parent h)) := by
  constructor
  · exact fun old h g _ => old h g
  · intro remaining h g below
    by_cases hit : Cut h
    · obtain ⟨i, z, rfl⟩ := hit
      rw [caller_eq] at below ⊢
      exact pay extra inv i z below
    · exact remaining h g hit below

#print axioms donor_shield
#print axioms no_discount
#print axioms pay
#print axioms filter
end CollatzConjecture.Row314FifthBatchPayments
