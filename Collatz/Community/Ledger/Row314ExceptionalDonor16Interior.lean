import Collatz.Community.Ledger.Row314ExceptionalBatchTernary

/-!
Donor line 16 of the b729_288 Ternary book, on the residue class `w ≡ 1567370 (mod 3^13)`.
On this class the donor `D(w)=18327765154706314034+2^64*w` lies on gate index 7 of the
JointInterior receipt `b124416_103090` (form `⟨591094305586,2^17*3^13⟩`), so it sits at the
LowDonors floor and its stock price is itself.  The crossed contacts (30,56,34,60) and
`D<2^30*B` then give a swapped purchase at both the Batch rank and the joint rank.
-/

namespace CollatzConjecture.Row314ExceptionalDonor16Interior
open Function
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback Discounted weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u caller_shield)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private affine_contact from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private ordinary_price marked_price shield_stock stock
  from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open Row314ExceptionalBatchRefined (Receipt rim)
open private source_eq from Collatz.Community.Ledger.Row314ExceptionalBatchRefined
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- The class `w=1567370+3^13*v` with donor line 16 of the Ternary book. -/
def receipt : Receipt :=
  ⟨1567370,1594323,0,0,
    ⟨18327765154706314034+18446744073709551616*1567370,18446744073709551616*1594323⟩,30,56,34,60⟩

noncomputable abbrev joint := Row314ExceptionalBatchTernary.joint

private theorem certificate :
    2^receipt.high ∣ (upper receipt.source).slope ∧ 2^receipt.lowMate ∣ receipt.donor.slope ∧
    2^receipt.low ∣ receipt.source.slope ∧ 2^receipt.highMate ∣ (upper receipt.donor).slope ∧
    endpoint (upper receipt.source) receipt.high = endpoint receipt.donor receipt.lowMate ∧
    endpoint receipt.source receipt.low = endpoint (upper receipt.donor) receipt.highMate ∧
    0 < receipt.donor.constant ∧ receipt.donor.constant < 2^30*receipt.source.constant ∧
    receipt.donor.slope ≤ 2^30*receipt.source.slope := by
  decide +kernel

private theorem gate_form :
    (Row314JointInterior.b124416_103090[7]'(by decide)).gate.form = ⟨591094305586,208971104256⟩ := rfl

/-- On the class, the donor is a JointInterior donor through receipt `b124416_103090`. -/
theorem interior (v : ℕ) : Row314JointInterior.Donors (value receipt.donor v) := by
  refine ⟨_,.b124416_103090Path,_,List.getElem_mem (by decide : 7 < Row314JointInterior.b124416_103090.length),?_⟩
  rw [gate_form]
  change (18327765154706314034+18446744073709551616*1567370+18446744073709551616*1594323*v)%208971104256 =
    591094305586%208971104256
  omega

theorem floor (v : ℕ) :
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (value receipt.donor v) :=
  Or.inl (Or.inr (Or.inl (interior v)))

private theorem phase (v : ℕ) : value receipt.donor v%2304=2098 := by
  change (18327765154706314034+18446744073709551616*1567370+18446744073709551616*1594323*v)%2304=2098
  omega

private theorem ordinary (v : ℕ) : ¬Row314OwnThreeFourFive.Raised (value receipt.donor v) := by
  have e : value receipt.donor v =
      18327765154706314034+18446744073709551616*1567370+18446744073709551616*1594323*v := rfl
  rw [e]
  unfold Row314OwnThreeFourFive.Raised
  omega

private theorem donor_stock (v : ℕ) : stock (value receipt.donor v) = value receipt.donor v := by
  have fl := floor v
  have five := phase v
  have nr := ordinary v
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl fl)
  have eqn : value receipt.donor v=2098+2304*(value receipt.donor v/2304) := by omega
  have live : ThreeRow224Price.Live (value receipt.donor v) := eqn ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight scale _ _ (value receipt.donor v)=_
  rw [ThreeRow314Price.at_open314 live (by omega)]
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five nr keep fl,Nat.one_mul]

private theorem donor_joint (v : ℕ) : joint (value receipt.donor v) = value receipt.donor v := by
  have off : ¬Row314MiddleFootprints.Promoted (value receipt.donor v) :=
    fun hit => hit.2.2.2.1 (floor v)
  change Row314MiddleRaise.weight Row314MiddleFootprints.Allowed scale (value receipt.donor v) = _
  rw [Row314MiddleRaise.weight_eq off]
  exact donor_stock v

private theorem both (v : ℕ) :
    Original54CrossedRank.Swapped weight (buyer (u (rim receipt v))) ∧
    Original54CrossedRank.Swapped joint (buyer (u (rim receipt v))) := by
  let r := receipt
  let w := rim r v
  obtain ⟨a,b,c,d,hi,lo,pos,small,rate⟩ := certificate
  have dcost : weight (value r.donor v) ≤ Row314CostedPointed.K*value r.donor v := by
    by_cases mark : Discounted (value r.donor v)
    · rw [marked_price mark]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [ordinary_price mark,donor_stock v]
  have bphase : buyer (u w)%576=82 := by
    change (1069882424722+5566277615616*(2897+2916*w))%576=82
    omega
  have costB : weight (buyer (u w)) = Row314CostedPointed.K*(2^30*buyer (u w)) := by
    rw [ordinary_price (Row314WideBatchFrontier.unmarked _),shield_stock bphase (caller_shield w)]
  have room : value r.donor v < 2^30*buyer (u w) := by
    rw [←source_eq r v]
    change r.donor.constant+r.donor.slope*v < 2^30*(r.source.constant+r.source.slope*v)
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right v rate)
  have strict : weight (value r.donor v) < weight (buyer (u w)) := by
    rw [costB]
    exact dcost.trans_lt (Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _))
  have sb : 0 < r.source.constant := by change 0 < 16126576134864274+16231265527136256*r.seed; omega
  have low := affine_contact c d lo v
  have high := affine_contact a b hi v
  rw [source_eq] at low
  rw [upper_value _ _ sb,source_eq] at high
  rw [upper_value _ _ pos] at low
  have positive : 0 < value r.donor v := Nat.add_pos_left pos _
  have residue : value r.donor v % 9 = 1 := by
    change (18327765154706314034+18446744073709551616*1567370+18446744073709551616*1594323*v)%9=1
    omega
  have bound : 2^30*buyer (u w) ≤ joint (buyer (u w)) := by
    rw [← shield_stock bphase (caller_shield w)]
    exact Row314MiddleRaise.weight_le Row314MiddleFootprints.Allowed scale _
  have joint_lt : joint (value r.donor v) < joint (buyer (u w)) := by
    rw [donor_joint v]
    exact room.trans_le bound
  constructor
  · exact ⟨_,r.high,r.lowMate,r.low,r.highMate,positive,residue,strict,high,low⟩
  · exact ⟨_,r.high,r.lowMate,r.low,r.highMate,positive,residue,joint_lt,high,low⟩

theorem purchase (v : ℕ) : Original54CrossedRank.Swapped weight (buyer (u (rim receipt v))) :=
  (both v).1

theorem joint_purchase (v : ℕ) : Original54CrossedRank.Swapped joint (buyer (u (rim receipt v))) :=
  (both v).2

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : Below weight P (parent (index (u (rim receipt v))))) :
    Q P (parent (index (u (rim receipt v)))) := by
  rw [Row314CrossedFamilyPurchases.physical] at below ⊢
  exact Original54CrossedRank.buy inv (purchase v) below

def Covered (h : ℕ) : Prop := ∃ v : ℕ, h=index (u (rim receipt v))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h → ¬Row314ExceptionalBatchFloor.Covered h →
    ¬Row314ExceptionalBatchRefined.Covered h → ¬Row314ExceptionalBatchTernary.Covered h →
    ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchTernary.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h guard cb unpaid seed wide first refined ternary _ below
    exact prev h guard cb unpaid seed wide first refined ternary below
  · intro rest h guard cb unpaid seed wide first refined ternary below
    by_cases hit : Covered h
    · obtain ⟨v,rfl⟩ := hit
      exact paid inv v below
    · exact rest h guard cb unpaid seed wide first refined ternary hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ExceptionalBatchTernary.open_steps_iff.trans (remaining_iff invariant)

def JointRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314MiddleFootprints.Kept h →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h → ¬Paid joint h →
    ¬Row314TwoFamilyIndependentFootprints.Checked h → ¬Row314ExceptionalBatchTernary.Covered h →
    ¬Covered h → Below joint P (parent h) → Q P (parent h)

theorem joint_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchTernary.JointRemaining P ↔ JointRemaining P := by
  constructor
  · intro prev h tight ns six unpaid extra ternary _ below
    exact prev h tight ns six unpaid extra ternary below
  · intro rest h tight ns six unpaid extra ternary below
    by_cases hit : Covered h
    · obtain ⟨v,rfl⟩ := hit
      rw [Row314CrossedFamilyPurchases.physical] at below ⊢
      exact Original54CrossedRank.buy inv (joint_purchase v) below
    · exact rest h tight ns six unpaid extra ternary hit below

theorem joint_open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ JointRemaining ReachesOne :=
  Row314ExceptionalBatchTernary.joint_open_steps_iff.trans (joint_iff invariant)

#print axioms open_steps_iff
#print axioms joint_open_steps_iff

end CollatzConjecture.Row314ExceptionalDonor16Interior
