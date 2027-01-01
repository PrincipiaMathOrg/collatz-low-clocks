import Collatz.Community.Ledger.FifthShieldRebooked
import Collatz.Community.Ledger.FifthRowBook
import Collatz.Community.Ledger.OriginalGate54Contacts

/-! The four fifth-word crossed receipts from lean-66fab09703f7.
Each orbit and fee is evaluated at its original physical caller. -/
namespace CollatzConjecture.FifthShieldFour

open Function
open ThreeHeightSixGateCertificates (Form Gate value endpoint upper)
open ThreeLowPairRank (Q)
open Row314RebookedFootprints (Shield)
open Row314CommonRank (parent)
open Row314LocalizedFootprints (LowDonors GradedDonors Checked)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private price from Collatz.Community.Ledger.FifthShieldRebooked
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

def caller : Fin 4 → Form := ![⟨841188651659160851602, 4543715546604414959616⟩, ⟨9482694078700025418898, 18174862186417659838464⟩, ⟨1449262697344069294162, 1514571848868138319872⟩, ⟨436723027804372904146, 2127464435172803346432⟩]
def donor : Fin 4 → Form := ![⟨936765979052885650, 5059980462358093824⟩, ⟨7920100786997782162, 15179941387074281472⟩, ⟨2420895693679246738, 2529990231179046912⟩, ⟨38470591105017490, 187406683791040512⟩]
def indices : Fin 4 → Form := ![⟨2920793929372086290, 15776790092376440832⟩, ⟨32926021106597310482, 63107160369505763328⟩, ⟨5032162143555796160, 5258930030792146944⟩, ⟨1516399402098517028, 7387029288794456064⟩]
def params : Fin 4 → Form := ![⟨50138750771234, 270826551115776⟩, ⟨565212612074615, 1083306204463104⟩, ⟨5528498448730733, 5777633090469888⟩, ⟨3253840117189, 15850845241344⟩]
def clocks : Fin 4 → ℕ := ![32, 34, 33, 42]
def margin : Fin 4 → ℕ := ![897, 1197, 598, 11352]
def sourceGate : Fin 4 → TriplingAffineRoute.Form := ![(437654674, 905969664), (890639506, 905969664), (13916242, 14155776), (951101650, 2415919104)]
def h (i : Fin 4) (t : ℕ) : ℕ := value (indices i) t
def q (i : Fin 4) (t : ℕ) : ℕ := value (params i) t

theorem caller_eq (i : Fin 4) (t : ℕ) : parent (h i t) = value (caller i) t := by
  fin_cases i <;> norm_num [parent, h, value, indices, caller] <;> omega

private theorem caller_row (i : Fin 4) (t : ℕ) : value (caller i) t % 576 = 82 :=
  mod_val (caller i) t _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private theorem donor_row (i : Fin 4) (t : ℕ) : value (donor i) t % 576 = 82 :=
  mod_val (donor i) t _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem caller_legacy (i : Fin 4) (t : ℕ) : Row314RebookCompSix.LegacyH1 (value (caller i) t) := by
  fin_cases i
  · let gs := Row314FootRank.b243_203
    let g := gs[4]'(by decide +kernel)
    exact ⟨caller_row _ t, gs, .of243_203, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (caller _) t _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b243_203
    let g := gs[4]'(by decide +kernel)
    exact ⟨caller_row _ t, gs, .of243_203, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (caller _) t _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b729_504
    let g := gs[8]'(by decide +kernel)
    exact ⟨caller_row _ t, gs, .of729_504, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (caller _) t _ _ (by decide) (by decide +kernel)⟩

  · let gs := Row314FootRank.b243_65
    let g := gs[4]'(by decide +kernel)
    exact ⟨caller_row _ t, gs, .of243_65, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (caller _) t _ _ (by decide) (by decide +kernel)⟩

theorem donor_legacy (i : Fin 4) (t : ℕ) : Row314RebookCompSix.LegacyH1 (value (donor i) t) := by
  fin_cases i
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    exact ⟨donor_row _ t, gs, .of81_19, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) t _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b81_19
    let g := gs[0]'(by decide +kernel)
    exact ⟨donor_row _ t, gs, .of81_19, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) t _ _ (by decide) (by decide +kernel)⟩
  · let gs := Row314FootRank.b729_278
    let g := gs[8]'(by decide +kernel)
    exact ⟨donor_row _ t, gs, .of729_278, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) t _ _ (by decide) (by decide +kernel)⟩

  · let gs := Row314FootRank.b81_37
    let g := gs[0]'(by decide +kernel)
    exact ⟨donor_row _ t, gs, .of81_37, by decide +kernel, g,
      List.getElem_mem (by decide +kernel), mod_val (donor _) t _ _ (by decide) (by decide +kernel)⟩

theorem legs (i : Fin 4) (t : ℕ) :
    shortcutStep^[clocks i] (value (caller i) t) = 9 * value (donor i) t - 1 ∧
    shortcutStep^[clocks i] (9 * value (caller i) t - 1) = value (donor i) t := by
  have posB : 0 < (caller i).constant := by fin_cases i <;> decide
  have posD : 0 < (donor i).constant := by fin_cases i <;> decide
  have lo : 2 ^ clocks i ∣ (caller i).slope := by fin_cases i <;> decide +kernel
  have hi : 2 ^ clocks i ∣ (upper (caller i)).slope := by fin_cases i <;> decide +kernel
  have left : endpoint (caller i) (clocks i) = upper (donor i) := by fin_cases i <;> decide +kernel
  have right : endpoint (upper (caller i)) (clocks i) = donor i := by fin_cases i <;> decide +kernel
  constructor
  · rw [endpoint_value (caller i) _ t lo, left, upper_value (donor i) t posD]
  · rw [← upper_value (caller i) t posB, endpoint_value (upper (caller i)) _ t hi, right]

theorem margin_size (i : Fin 4) (t : ℕ) : margin i * value (donor i) t < value (caller i) t := by
  unfold value
  rw [Nat.mul_add, ← Nat.mul_assoc]
  apply Nat.add_lt_add_of_lt_of_le
  · fin_cases i <;> decide +kernel
  · apply Nat.mul_le_mul_right
    fin_cases i <;> decide +kernel

theorem purchase {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : Fin 4) (t : ℕ) :
    Q P (value (donor i) t) → Q P (value (caller i) t) := by
  intro paid
  have left := OriginalGate54Contacts.labels inv (clocks i) (value (caller i) t)
  have right := OriginalGate54Contacts.labels inv (clocks i) (9 * value (caller i) t - 1)
  rw [(legs i t).1] at left
  rw [(legs i t).2] at right
  exact left.trans (paid.symm.trans right.symm)

noncomputable abbrev weight (L : ℕ) := Row314FlexibleCriterion.Here Shield L

theorem pay_rebooked {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (i : Fin 4) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value (caller i) t)) :
    Q P (value (caller i) t) := by
  have c := caller_row i t
  have d := donor_row i t
  have left := price c (Shield.seed (Or.inl (caller_legacy i t))) L
  have right := price d (Shield.seed (Or.inl (donor_legacy i t))) L
  have small := margin_size i t
  have mp : 1 ≤ margin i := by fin_cases i <;> decide
  have le : value (donor i) t ≤ margin i * value (donor i) t := Nat.le_mul_of_pos_left _ mp
  have less := le.trans_lt small
  apply purchase inv i t
  apply below _ (by omega) (by omega)
  calc
    weight L (value (donor i) t) = 2^30 * value (donor i) t := right
    _ < 2^30 * value (caller i) t := Nat.mul_lt_mul_of_pos_left less (by decide)
    _ = weight L (value (caller i) t) := left.symm

private theorem even (i : Fin 4) (t : ℕ) : h i t % 2 = 0 :=
  mod_val (indices i) t _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem off_special (i : Fin 4) (t : ℕ) : h i t % 32768 ≠ 20871 := by
  have hp := even i t
  omega

theorem off_six (i : Fin 4) (t : ℕ) : ¬Row314CompSixCuts.Six (h i t) := by
  fin_cases i <;> rintro ⟨v, s | s | s | s | s | s⟩ <;>
    norm_num [h, indices, value] at s <;> omega

private theorem safe_checks (i : Fin 4) : RebookedCrossedCuts.oldOne.all
    (fun p => decide (RebookedCrossedCuts.separated (indices i).constant (indices i).slope p.1 p.2)) = true := by
  fin_cases i <;> decide +kernel

theorem off_checked (i : Fin 4) (t : ℕ) : ¬Checked (h i t) :=
  FifthShieldRebooked.clear_of_test (even i t) fun a m mem =>
    RebookedCrossedCuts.excludes (of_decide_eq_true (List.all_eq_true.mp (safe_checks i) (a,m) mem)) t

private theorem chosen (i : Fin 4) (t : ℕ) :
    FifthRowBook.select (q i t) = FifthRowBook.select ((params i).constant % 486) := by
  have mod := mod_val (params i) t 486 ((params i).constant % 486) rfl (by fin_cases i <;> decide)
  unfold FifthRowBook.select
  rw [show q i t % 486 = (params i).constant % 486 from mod]
  simp only [Nat.mod_mod]

theorem physical_gate (i : Fin 4) (t : ℕ) :
    sourceGate i ∈ (FifthRowBook.select (q i t)).endpoints ∧
      TriplingAffineRoute.value (sourceGate i) (q i t / (FifthRowBook.select (q i t)).old.step) =
        value (caller i) t := by
  rw [chosen]
  constructor
  · fin_cases i <;> decide +kernel
  · fin_cases i
    · change 437654674 + 905969664 * ((50138750771234 + 270826551115776 * t) / 54) = _
      change _ = 841188651659160851602 + 4543715546604414959616 * t
      omega
    · change 890639506 + 905969664 * ((565212612074615 + 1083306204463104 * t) / 54) = _
      change _ = 9482694078700025418898 + 18174862186417659838464 * t
      omega
    · change 13916242 + 14155776 * ((5528498448730733 + 5777633090469888 * t) / 54) = _
      change _ = 1449262697344069294162 + 1514571848868138319872 * t
      omega


    · change 951101650 + 2415919104 * ((3253840117189 + 15850845241344 * t) / 18) = _
      change _ = 436723027804372904146 + 2127464435172803346432 * t
      omega

theorem explicit (i : Fin 4) (t : ℕ) :
    Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors) (h i t) ∧
      h i t % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (h i t) ∧ ¬Checked (h i t) := by
  refine ⟨Or.inl ⟨even i t, ?_⟩, off_special i t, off_six i t, off_checked i t⟩
  change Shield (parent (h i t))
  rw [caller_eq]
  exact .seed (Or.inl (caller_legacy i t))

/-- Keep the existing guards and Paid test, and remove the old fifth-word
ray together with the four new physical callers. -/
def Cut (a : ℕ) : Prop :=
  (∃ z, a = FifthShieldContacts.h z) ∨ ∃ i t, a = h i t

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a, Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors) a →
    a % 32768 ≠ 20871 → ¬Row314CompSixCuts.Six a →
    ¬Row314CommonRank.Paid (weight L) a → ¬Checked a → ¬Cut a →
    Row314TariffBottom.Goal (weight L) P a

theorem remaining_iff (L : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314RebookedFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old a scope special six paid checked _
    exact old a scope special six paid checked
  · intro remaining a scope special six paid checked
    by_cases cut : Cut a
    · rcases cut with ⟨z, rfl⟩ | ⟨i, t, rfl⟩
      · intro below
        change TriplingAgreementBelowWith (weight L) P (parent (FifthShieldContacts.h z)) at below
        change Q P (parent (FifthShieldContacts.h z))
        have eq : parent (FifthShieldContacts.h z) = FifthShieldContacts.b z := by
          obtain ⟨one, _⟩ := FifthShieldContacts.source z
          exact one.symm
        rw [eq] at below ⊢
        exact FifthShieldRebooked.paid inv L z below
      · intro below
        change TriplingAgreementBelowWith (weight L) P (parent (h i t)) at below
        change Q P (parent (h i t))
        rw [caller_eq] at below ⊢
        exact pay_rebooked inv L i t below
    · exact remaining a scope special six paid checked cut

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314RebookedFootprints.open_steps_iff_remaining big).trans (remaining_iff L invariant)

#print axioms legs
#print axioms pay_rebooked
#print axioms off_checked
#print axioms physical_gate
#print axioms explicit
#print axioms open_steps_iff_remaining
end CollatzConjecture.FifthShieldFour
