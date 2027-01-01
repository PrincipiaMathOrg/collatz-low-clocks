import Collatz.Community.Ledger.Row314RepeatedReturnNonFloor
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

/-! # A cheaper own-one receiver pays the whole 70-return chart (part lean-e0b817d12e55)

On the 70-repeat chart of `Row314RepeatedReturnNonFloor` the caller is
`B v = value Bform v = parent (hB v)`, with `hB v = 7 + 8 (sourcePhase + 2^1696 v)`.
The receiver is the affine form `h v = value Hform v`. Its slope is `2^57 * 3^700 / 19683`, and it
satisfies `T^33 h = C`. The following hold for **every** `v`:

* `contacts`: `T^1691 B = T^44 h` and `T^1691 (9B-1) = T^44 (9h-1)`.
* `h ≡ 30610 (mod 41472)`, so `h%576 = 82`, `h%4608 = 2962` and `h%9 = 1`. Then `h = parent H` with
  `H` even, and `h` is `Live` by `own1_live`.
* `fee_le`: `price' Allowed h = old h ≤ factor (grade (idx h)) ≤ 2^352`. The receiver is not
  companion-five and not six, and every own-one grade is at most 8.
* `strict`: `2^352 * h < B`, compared coefficientwise.

Hence `Paid (Row314ShieldFloor.joint L) (hB v)` holds for every `v`. The bound `fee B ≥ 1` suffices,
so no Floor hypothesis on the caller is needed. In particular this covers the whole retained Floor branch
`v = 14742 + 19683 z`, including the part outside the 78-period. -/

namespace CollatzConjecture.Row314SeventyReturnFloorReceiver

open Function
open Row314CommonRank (parent Guard Paid)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314OwnOneFullGradeTable (grade grades)
open Row314RepeatedReturnNonFloor (Bform hB sourcePhase period hB_phase)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 5000

/-- The receiver `h v`, written as an affine form in the chart variable `v`. -/
def Hform : Form := ⟨21324024295851123315068333364353246838921357928135595416810158249576032092348816431250017296471724560759375817215311249100545346202399600053730453796768206048441604362431308990743055754251772010467073826818707695638205167525476039203233157903372366971944604261928526539490975100650838271306321790128975511416007779158174908020155935042401839184786, 70712593196707038800619657701490410649439575546109628320587528334804078479831347392595639984271156980545905690643992613220731642945529729541908473853624342882696338596444749194605958762374422076878535170099510559794959564923219543708230338254661365526484441442668096544618476137732908244781657069971063090908828898707132186949876433587924667203584⟩

private theorem caller_address (v : ℕ) : value Bform v=parent (hB v) := by
  simp only [value, Bform, hB, parent, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem live_of_phase {h : ℕ} (phase : h%16=7) : Live (parent h) := by
  refine ⟨Or.inr (Or.inr ⟨h,rfl,?_⟩),Or.inr (by unfold parent; omega)⟩
  change Guard h
  rintro (own|six|⟨g,w,eq,_⟩)
  · change (64:ℕ) ∣ 46+162*h at own
    omega
  · change (128:ℕ) ∣ 56+216*h at six
    omega
  · obtain ⟨k,hk⟩ : (4:ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11)=256*k at hk
    rw [hk,Nat.mul_assoc] at eq
    change 3*(82+288*h)=278+256*(k*w) at eq
    omega

theorem receiver_residue (v : ℕ) : value Hform v % 41472 = 30610 := by
  have hconst : Hform.constant % 41472 = 30610 := by decide +kernel
  obtain ⟨k,hk⟩ : 41472 ∣ Hform.slope*v := Dvd.dvd.mul_right (by decide +kernel) v
  simp only [value]
  rw [hk]
  omega

theorem receiver_live (v : ℕ) : Live (value Hform v) := by
  have r := receiver_residue v
  have e : value Hform v = parent ((value Hform v-82)/288) := by unfold parent; omega
  rw [e]
  exact Row314OwnOneTwinVariableClock.own1_live (by omega)

theorem grade_le (q : ℕ) : grade q ≤ 8 := by
  have every : ∀ i : Fin 729, grades.getD i.val 0 ≤ 8 := by decide +kernel
  exact every ⟨q % 729, Nat.mod_lt _ (by decide)⟩

/-- The receiver's fee is at most `2^352` at every promoted tariff of the shield. -/
theorem fee_le (E : ℕ → Prop) (v : ℕ) : Row314ShieldFloor.price' E (value Hform v) ≤ 2^352 := by
  have r := receiver_residue v
  rw [Row314ShieldFloor.non_five (by omega)]
  unfold Row314MiddleRaise.old
  rw [Row314TwoFamilyPrice.off_six grade (by omega)]
  refine (Row314FlexiblePrice.own_cap grade (by omega)).trans ?_
  unfold Row314FootRank.factor
  apply Nat.pow_le_pow_right (by decide)
  have := grade_le (Row314FootRank.idx (value Hform v))
  omega

theorem contacts (v : ℕ) :
    shortcutStep^[1691] (value Bform v)=shortcutStep^[44] (value Hform v) ∧
      shortcutStep^[1691] (9*value Bform v-1)=shortcutStep^[44] (9*value Hform v-1) := by
  have lower : endpoint Bform 1691=endpoint Hform 44 := by decide +kernel
  have upper' : endpoint (upper Bform) 1691=endpoint (upper Hform) 44 := by decide +kernel
  constructor
  · rw [endpoint_value Bform 1691 v (by decide +kernel),lower,
      endpoint_value Hform 44 v (by decide +kernel)]
  · rw [←upper_value Bform v (by decide +kernel),←upper_value Hform v (by decide +kernel),
      endpoint_value (upper Bform) 1691 v (by decide +kernel),upper',
      endpoint_value (upper Hform) 44 v (by decide +kernel)]

theorem strict (v : ℕ) : 2^352*value Hform v < value Bform v := by
  simp only [value,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : 2^352*Hform.constant<Bform.constant)
    (Nat.mul_le_mul_right v (by decide +kernel : 2^352*Hform.slope≤Bform.slope))

private theorem paid_of_fee {fee : ℕ → ℕ} {L v : ℕ}
    (feeH : fee (value Hform v) ≤ 2^352)
    (feeB : 0 < fee (value Bform v)) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (hB v) := by
  have liveB : Live (value Bform v) := by
    rw [caller_address]
    exact live_of_phase (hB_phase v)
  have liveH := receiver_live v
  have r := receiver_residue v
  have rowB : value Bform v%288=82 := by rw [caller_address]; unfold parent; omega
  have rowH : value Hform v%288=82 := by omega
  have pos : 0<value Hform v := by omega
  refine Or.inr (Or.inr (Or.inl ⟨value Hform v,pos,by omega,?_,?_,?_⟩))
  · rw [←caller_address]
    change ThreeRow314Price.weight L fee _ (value Hform v)<ThreeRow314Price.weight L fee _ (value Bform v)
    rw [ThreeRow314Price.at_open314 liveH rowH,ThreeRow314Price.at_open314 liveB rowB]
    calc
      fee (value Hform v)*value Hform v ≤ 2^352*value Hform v :=
        Nat.mul_le_mul_right _ feeH
      _ < value Bform v := strict v
      _ ≤ fee (value Bform v)*value Bform v := Nat.le_mul_of_pos_left _ feeB
  · rw [←caller_address]
    exact ⟨1691,44,(contacts v).1⟩
  · rw [←caller_address]
    exact ⟨1691,44,(contacts v).2⟩

/-- Every caller on the 70-repeat chart is paid at the joint shield weight, with no Floor hypothesis. -/
theorem paid_at_joint {L : ℕ} (v : ℕ) : Paid (Row314ShieldFloor.joint L) (hB v) :=
  paid_of_fee (fee:=Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
    (fee_le _ v) (Row314ShieldFloor.positive _ _)

/-- The retained Floor branch `v = 14742 + 19683 z`. -/
theorem paid_floor_branch {L : ℕ} (z : ℕ) :
    Paid (Row314ShieldFloor.joint L) (hB (14742+19683*z)) :=
  paid_at_joint _

/-- Phase form: every `t` in the 70-repeat cylinder is paid at the joint weight. -/
theorem paid_on_cylinder {L t : ℕ} (phase : t % period = sourcePhase) :
    Paid (Row314ShieldFloor.joint L) (7+8*t) := by
  have literal : sourcePhase+period*(t/period)=t := by
    rw [←phase]
    exact Nat.mod_add_div t period
  simpa only [hB,literal] using paid_at_joint (L:=L) (t/period)

#print axioms contacts
#print axioms fee_le
#print axioms paid_at_joint
#print axioms paid_on_cylinder
end CollatzConjecture.Row314SeventyReturnFloorReceiver
