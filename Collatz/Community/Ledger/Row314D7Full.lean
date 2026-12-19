import Collatz.Community.Ledger.Row314D22AtCaller
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314D7Full

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open AffineHelperChain (Chain)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

def b (u : ℕ) := 238775698+301989888*u
def index (u : ℕ) := 829082+1048576*u

theorem caller_eq (u : ℕ) : parent (index u) = b u := by
  unfold parent index b
  omega

private abbrev rs := Row314JointInterior.b13824_10930

private theorem slot_lt (i : Fin 5) : 5-i.val < rs.length := by
  change 5-i.val < 6
  omega

private def ticket (i : Fin 5) : Row314FootInterior.Receipt :=
  rs[5-i.val]'(slot_lt i)

private def c (i : Fin 5) : Form :=
  let f := (ticket i).gate.form
  ⟨f.constant-2*f.slope,f.slope⟩

private theorem c_ready (i : Fin 5) (u : ℕ) : 0<value (c i) u ∧ value (c i) u%9=1 := by
  obtain ⟨pos,phase,flat⟩ := (by decide +kernel : ∀ i : Fin 5,
    0<(c i).constant ∧ (c i).constant%9=1 ∧ (c i).slope%9=0) i
  exact ⟨by unfold value; omega, mod_val (c i) u _ _ phase flat⟩

private theorem c_fee (F : ℕ→Prop) (L : ℕ) (i : Fin 5) (u : ℕ) :
    Row314MiddleRaise.weight F L (value (c i) u) = value (c i) u := by
  obtain ⟨a,d,n,flat⟩ := (by decide +kernel : ∀ i : Fin 5,
    (c i).constant%2304=2098 ∧ (c i).slope%2304=0 ∧
    (c i).constant%9437184≠6010930 ∧ (c i).slope%9437184=0) i
  let y := value (c i) u
  have five : y%2304=2098 := mod_val (c i) u _ _ a d
  have phase : y%9437184=(c i).constant%9437184 := mod_val (c i) u _ _ rfl flat
  have nr : ¬Row314OwnThreeFourFive.Raised y := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have live : Live y := by
    have eq : y=2098+2304*(y/2304) := by omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  have low : LowDonors y := by
    let r := ticket i
    have member : r ∈ rs :=
      List.getElem_mem (slot_lt i)
    obtain ⟨base,period⟩ := (by decide +kernel : ∀ j : Fin 5,
      (c j).constant % (ticket j).gate.form.slope =
        (ticket j).gate.form.constant % (ticket j).gate.form.slope ∧
      (c j).slope % (ticket j).gate.form.slope = 0) i
    exact Or.inr (Or.inl ⟨rs,Row314JointInterior.PathData.b13824_10930Path,r,member,
      mod_val (c i) u _ _ base period⟩)
  change ThreeRow314Price.weight L (Row314MiddleRaise.price F) _ y = y
  rw [ThreeRow314Price.at_open314 live (by omega),Row314MiddleRaise.at_floor (Or.inl low),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega),Row314StratifiedPrice.of_A grade five nr low,Nat.one_mul]

private theorem b_min (F : ℕ→Prop) (L u : ℕ) : 2^30*b u ≤ Row314MiddleRaise.weight F L (b u) := by
  have phase : b u%576=82 := mod_val ⟨238775698,301989888⟩ u _ _ (by decide) (by decide)
  have live : Live (b u) := by
    have eq : b u=82+576*(b u/576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  change 2^30*b u ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price F) _ (b u)
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314MiddleRaise.non_five (by omega),
    Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega)]
  apply Nat.mul_le_mul_right
  by_cases held : Shield (b u)
  · rw [Row314FlexiblePrice.at_low grade phase held]
    exact le_rfl
  · rw [Row314FlexiblePrice.at_grade grade phase held]
    change (2:ℕ)^30 ≤ 2^(96+32*min 15 _)
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem c_cheap (F : ℕ→Prop) (L : ℕ) (i : Fin 5) (u : ℕ) :
    Row314MiddleRaise.weight F L (value (c i) u) < Row314MiddleRaise.weight F L (b u) := by
  rw [c_fee]
  apply lt_of_lt_of_le _ (b_min F L u)
  have ⟨a,d⟩ := (by decide +kernel : ∀ i : Fin 5,
    (c i).constant < 2^30*238775698 ∧ (c i).slope ≤ 2^30*301989888) i
  unfold value b
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ d)

/-- The five Interior donor forms after canceling the two passes through the
same own-one comparison. The chart is valid for the entire t = 12 + 16u ray. -/
def chart : Chain :=
  ⟨⟨238775698,301989888⟩,19,
    [⟨c 0,false,28,33⟩,⟨c 1,true,25,22⟩,⟨c 2,true,28,19⟩,
     ⟨c 3,true,17,27⟩,⟨c 4,true,32,31⟩],21⟩

theorem chart_valid : chart.Valid := by decide +kernel

theorem row7_pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (F : ℕ→Prop) (L u : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight F L) P (b u)) : Q P (b u) := by
  apply AffineHelperChain.Chain.pay inv chart_valid u _ below
  intro h mem
  simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨(c_ready 0 u).1,(c_ready 0 u).2,c_cheap F L 0 u⟩
  · exact ⟨(c_ready 1 u).1,(c_ready 1 u).2,c_cheap F L 1 u⟩
  · exact ⟨(c_ready 2 u).1,(c_ready 2 u).2,c_cheap F L 2 u⟩
  · exact ⟨(c_ready 3 u).1,(c_ready 3 u).2,c_cheap F L 3 u⟩
  · exact ⟨(c_ready 4 u).1,(c_ready 4 u).2,c_cheap F L 4 u⟩

theorem buyer_paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (Row314BuyerFootprints.weight L) P (index u) := by
  unfold Goal
  rw [caller_eq u]
  exact row7_pay inv (Row314BuyerFootprints.Allowed L) L u

theorem middle_paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (Row314MiddleFootprints.weight L) P (index u) := by
  unfold Goal
  rw [caller_eq u]
  exact row7_pay inv Row314MiddleFootprints.Allowed L u

def Cut (h : ℕ) : Prop := ∃ u, h=index u

def Remaining (L : ℕ) (P : ℕ→Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BuyerCrossedShield.BoughtE h →
    ¬Row314D22AtCaller.Cut h → ¬Cut h → Goal (Row314BuyerFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  apply (Row314D22AtCaller.open_steps_iff_remaining big).trans
  constructor
  · intro old h ex paid ordinary crossed row22 _
    exact old h ex paid ordinary crossed row22
  intro rest h ex paid ordinary crossed row22
  by_cases row7 : Cut h
  · obtain ⟨u,rfl⟩ := row7
    exact buyer_paid invariant L u
  exact rest h ex paid ordinary crossed row22 row7

#print axioms chart_valid
#print axioms buyer_paid
#print axioms middle_paid
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314D7Full
