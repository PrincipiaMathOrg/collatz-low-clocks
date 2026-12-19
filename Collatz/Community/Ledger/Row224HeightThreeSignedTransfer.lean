import Collatz.Community.Ledger.CollatzSingleHeightReduction
import Collatz.Community.Ledger.HeightThreeNormalForm

namespace CollatzConjecture.Row224HeightThreeSignedTransfer
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (SingleHeight weight)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private live224 from Collatz.Community.Ledger.CollatzSingleHeightReduction
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 1200000

def caller (t : ℕ) : ℕ := 244 + 576 * t

structure Receipt where
  seed : ℕ
  period : ℕ
  helper : Form
  helperClock : ℕ

def Receipt.source (r : Receipt) : Form := ⟨caller r.seed, 576 * r.period⟩

def old : Receipt := ⟨3 * 2^45 - 2, 3 * 2^45,
  ⟨2^52 * 9 - 908, 2^52 * 9⟩, 52⟩

def shifted : Receipt := ⟨2^45 - 2, 9 * 2^45,
  ⟨2^54 - 2700, 2^54 * 9⟩, 54⟩

structure Centre where
  magnitude : ℕ
  depth : ℕ
  residue : ℕ
  clock : ℕ

def Centre.receipt (c : Centre) : Receipt :=
  ⟨2^45 * c.residue - 2, 2^45 * (9 * 3^c.depth),
    ⟨(2^c.clock * c.residue - c.magnitude) / 3^c.depth, 9 * 2^c.clock⟩, c.clock⟩

def centres : List Centre := [
  ⟨2700, 0, 1, 54⟩, ⟨1828, 1, 22, 54⟩, ⟨16300, 2, 7, 56⟩, ⟨32428, 2, 35, 57⟩,
  ⟨3884, 2, 40, 51⟩, ⟨4588, 2, 41, 53⟩, ⟨6124, 2, 58, 54⟩, ⟨124036, 3, 13, 56⟩,
  ⟨123076, 3, 16, 56⟩, ⟨61828, 3, 26, 55⟩, ⟨323204, 3, 38, 58⟩, ⟨49028, 3, 67, 57⟩,
  ⟨7748, 3, 77, 52⟩, ⟨246148, 3, 83, 57⟩, ⟨73348, 3, 110, 57⟩, ⟨145796, 3, 128, 58⟩,
  ⟨97924, 3, 133, 58⟩, ⟨246020, 3, 148, 57⟩, ⟨492164, 3, 149, 58⟩, ⟨146564, 3, 176, 58⟩,
  ⟨123140, 3, 194, 56⟩, ⟨246404, 3, 196, 57⟩, ⟨32708, 3, 214, 57⟩, ⟨36740, 3, 221, 56⟩,
  ⟨4364, 4, 2, 50⟩, ⟨1012108, 4, 8, 59⟩, ⟨1114508, 4, 17, 58⟩, ⟨123980, 4, 53, 56⟩,
  ⟨4458380, 4, 68, 60⟩, ⟨984076, 4, 104, 59⟩, ⟨73804, 4, 113, 57⟩, ⟨985228, 4, 140, 59⟩,
  ⟨1975052, 4, 146, 60⟩, ⟨1970764, 4, 160, 60⟩, ⟨41036, 4, 187, 55⟩, ⟨110732, 4, 193, 57⟩,
  ⟨987532, 4, 212, 59⟩, ⟨46156, 4, 229, 54⟩, ⟨1980812, 4, 236, 60⟩, ⟨123788, 4, 248, 56⟩,
  ⟨247948, 4, 254, 57⟩, ⟨18188, 4, 257, 52⟩, ⟨492620, 4, 272, 58⟩, ⟨92300, 4, 304, 55⟩,
  ⟨73420, 4, 308, 57⟩, ⟨1939340, 4, 317, 60⟩, ⟨291724, 4, 338, 59⟩, ⟨17420, 4, 344, 52⟩,
  ⟨492556, 4, 349, 58⟩, ⟨1967692, 4, 355, 60⟩, ⟨97484, 4, 362, 58⟩, ⟨36812, 4, 374, 56⟩,
  ⟨2229388, 4, 383, 59⟩, ⟨9100, 4, 386, 51⟩, ⟨128908, 4, 394, 56⟩, ⟨294028, 4, 410, 59⟩,
  ⟨493708, 4, 421, 58⟩, ⟨984716, 4, 448, 59⟩, ⟨247564, 4, 449, 57⟩, ⟨495500, 4, 452, 58⟩,
  ⟨41612, 4, 475, 55⟩, ⟨988300, 4, 479, 59⟩, ⟨125708, 4, 485, 56⟩, ⟨1114700, 4, 515, 58⟩,
  ⟨1968908, 4, 536, 60⟩, ⟨147020, 4, 542, 58⟩, ⟨990604, 4, 551, 59⟩, ⟨1970060, 4, 554, 60⟩,
  ⟨147596, 4, 578, 58⟩, ⟨49676, 4, 580, 57⟩, ⟨291916, 4, 587, 59⟩, ⟨494156, 4, 611, 58⟩,
  ⟨293644, 4, 641, 59⟩, ⟨371084, 4, 661, 57⟩, ⟨30796, 4, 664, 54⟩, ⟨1292876, 4, 665, 60⟩,
  ⟨20684, 4, 677, 54⟩, ⟨984332, 4, 679, 59⟩
]

def Receipt.Valid (r : Receipt) : Prop :=
  r.seed < r.period ∧ 0 < r.helper.constant ∧ r.helper.constant % 576 = 244 ∧
  576 ∣ r.helper.slope ∧ r.helper.constant < r.source.constant ∧ r.helper.slope ≤ r.source.slope ∧
  2^51 ∣ r.source.slope ∧ 2^r.helperClock ∣ r.helper.slope ∧
  endpoint r.source 51 = endpoint r.helper r.helperClock ∧
  endpoint (upper r.source) 51 = endpoint (upper r.helper) r.helperClock

instance (r : Receipt) : Decidable r.Valid := by
  unfold Receipt.Valid
  infer_instance

theorem old_valid : old.Valid := by decide +kernel
theorem shifted_valid : shifted.Valid := by decide +kernel

private theorem centres_valid : centres.all (fun c => decide c.receipt.Valid) = true := by
  decide +kernel

theorem Centre.valid {c : Centre} (h : c ∈ centres) : c.receipt.Valid :=
  of_decide_eq_true (List.all_eq_true.mp centres_valid c h)

private theorem Receipt.source_value (r : Receipt) (u : ℕ) :
    value r.source u = caller (r.seed + r.period * u) := by
  unfold Receipt.source value caller
  ring

private theorem helper_row (r : Receipt) (u : ℕ) (h : r.Valid) :
    value r.helper u % 576 = 244 := by
  have hm := Nat.dvd_iff_mod_eq_zero.mp h.2.2.2.1
  unfold value
  rw [Nat.add_mod, Nat.mul_mod, hm, Nat.zero_mul, Nat.zero_mod, Nat.add_zero,
    Nat.mod_mod, h.2.2.1]

private theorem new_weight (L b : ℕ) (h : b % 576 = 244) : weight L b = b := by
  have row : b % 288 = 244 := by omega
  have low : b % 64 ≠ 20 := by omega
  have live : ThreeRow224Price.Live b := live224 row (by omega)
  rw [weight,ThreeRow224Price.at_live live]
  have grade : CollatzSingleHeightReduction.grade b = 0 := by
    unfold CollatzSingleHeightReduction.grade
    rw [ite_eq_left row, ite_eq_left low]
  rw [grade,pow_zero,Nat.one_mul]

private theorem original_weight (b : ℕ) (h : b % 576 = 244) :
    EvenCoverActualParent.W b = 81000 * b := by
  have eq : b = HeightThreeNormalForm.source (b / 576) := by
    unfold HeightThreeNormalForm.source
    omega
  rw [eq, HeightThreeNormalForm.price]

private theorem receipt_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {r : Receipt} (h : r.Valid) (scale : ℕ) (scale_pos : 0 < scale)
    (tariff : ∀ b, b % 576 = 244 → W b = scale * b) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (caller (r.seed + r.period * u))) :
    Q P (caller (r.seed + r.period * u)) := by
  have shape := r.source_value u
  have other := helper_row r u h
  obtain ⟨_, hp, _, _, smaller, slope, b_precise, c_precise, low, high⟩ := h
  have cheap : value r.helper u < value r.source u :=
    Nat.add_lt_add_of_lt_of_le smaller (Nat.mul_le_mul_right u slope)
  have row : caller (r.seed + r.period * u) % 576 = 244 := by
    unfold caller
    omega
  have hd : Q P (value r.helper u) := by
    apply below _ (by unfold value; omega) (by omega)
    rw [tariff _ other,tariff _ row]
    rw [shape] at cheap
    exact Nat.mul_lt_mul_of_pos_left cheap scale_pos
  have pos : 0 < r.source.constant := by
    change 0 < 244 + 576 * r.seed
    omega
  have ⟨bl,bh⟩ := endpoints_labels inv (j:=51) (k:=u) pos b_precise
  have ⟨cl,ch⟩ := endpoints_labels inv (j:=r.helperClock) (k:=u) hp c_precise
  rw [low,shape] at bl
  rw [high,shape] at bh
  exact bl.trans (cl.symm.trans (hd.trans (ch.trans bh.symm)))

theorem current_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : Receipt} (h : r.Valid) (L u : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (caller (r.seed + r.period * u))) :
    Q P (caller (r.seed + r.period * u)) := by
  apply receipt_sound inv h 1 (by decide) _ u below
  intro b row
  rw [new_weight L b row,Nat.one_mul]

theorem original_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : Receipt} (h : r.Valid) (u : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (caller (r.seed + r.period * u))) :
    Q P (caller (r.seed + r.period * u)) :=
  receipt_sound inv h 81000 (by decide) original_weight u below

def Receipt.matches (r : Receipt) (t : ℕ) : Bool := decide (t % r.period = r.seed)

def covered (t : ℕ) : Bool := old.matches t || centres.any (fun c => c.receipt.matches t)

theorem cofactor_count :
    ((List.range 729).filter (fun y => covered (2^45 * (y + 1) - 2))).length = 501 := by
  decide +kernel

private theorem covered_pay_of {P : ℕ → Prop} {W : ℕ → ℕ}
    (payReceipt : ∀ {r : Receipt}, r.Valid → ∀ u,
      TriplingAgreementBelowWith W P (caller (r.seed + r.period * u)) →
        Q P (caller (r.seed + r.period * u)))
    (t : ℕ) (hit : covered t = true)
    (below : TriplingAgreementBelowWith W P (caller t)) : Q P (caller t) := by
  have pay {r : Receipt} (valid : r.Valid) (hr : t % r.period = r.seed) : Q P (caller t) := by
    have eq : r.seed + r.period * (t / r.period) = t := by
      rw [← hr, Nat.mod_add_div]
    rw [← eq] at below ⊢
    exact payReceipt valid _ below
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact pay old_valid (of_decide_eq_true h)
  · obtain ⟨c,mem,matchHit⟩ := List.any_eq_true.mp h
    exact pay (Centre.valid mem) (of_decide_eq_true matchHit)

theorem original_covered_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (hit : covered t = true)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (caller t)) :
    Q P (caller t) :=
  covered_pay_of (fun valid u below => original_paid inv valid u below) t hit below

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, covered t = false → TriplingAgreementBelowWith (weight L) P (caller t) → Q P (caller t)

theorem single_height_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) : SingleHeight L P ↔ Remaining L P := by
  constructor
  · intro all t _ below
    exact all t below
  · intro remaining t below
    change Q P (caller t)
    cases hit : covered t with
    | false => exact remaining t hit below
    | true => exact covered_pay_of (fun valid u below => current_paid inv valid L u below) t hit below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (single_height_iff_remaining invariant L)

#print axioms shifted_valid
#print axioms cofactor_count
#print axioms current_paid
#print axioms original_paid
#print axioms original_covered_paid
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row224HeightThreeSignedTransfer
